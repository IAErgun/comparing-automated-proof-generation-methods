"""
Theorem-prover benchmarking pipeline for Coq (the Rocq Prover).

Author: Aylin Ergun

Parses theorem statements from a Coq source file, runs pluggable solvers
against every statement, and records a per-problem outcome and wall-clock
time.  A proof counts as a success only if `coqc` accepts it, so every solver
is held to the same kernel-checked standard.

Usage:
    python3 pipeline.py <problem_file> [--solvers NAME ...] [--output-dir DIR]
                        [--timeout SECONDS] [--coqc PATH]

Example:
    python3 pipeline.py benchmarks/ZorderLpar23.v --solvers smt_tactic hammer

Extending:
    Subclass `Solver`, implement `solve`, and add the class to SOLVER_REGISTRY.

POSIX only: coqc runs in its own process group so that the external provers
it spawns can be killed on timeout.
"""

import argparse
import csv
import json
import logging
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from abc import ABC, abstractmethod
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path


# ---------------------------------------------------------------------------
# Toolchain
# ---------------------------------------------------------------------------

# The coqc binary comes from --coqc, else $COQC, else the PATH.  The solvers
# need SMTCoq and CoqHammer installed where that coqc can find them; with an
# opam install it locates them through findlib, so no -R flags are needed.
# Developed against Coq 8.20.1, SMTCoq 2.3+8.20 and CoqHammer 1.3.2+8.20.
DEFAULT_COQC = os.environ.get("COQC", "coqc")

# Sentinel return codes, used alongside coqc's own exit status.
RC_TIMEOUT = -1
RC_NO_COQC = -2


def _run_coqc(coq_bin: str, coq_file: str, timeout: int) -> tuple[int, str]:
    """Run coqc in its own process group so cvc5/veriT children are killed on exit."""
    proc = subprocess.Popen(
        [coq_bin, coq_file],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        start_new_session=True,
    )
    pgid = proc.pid   # session leader, so its pid is also the process group id
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        rc = proc.returncode
        output = (stdout.decode(errors="replace") + stderr.decode(errors="replace")).strip()
    except subprocess.TimeoutExpired:
        # Kill the process group first, then drain pipes — reversing this order
        # deadlocks because communicate() blocks until all child processes
        # (eprover, cvc5) close their pipe handles.
        try:
            os.killpg(pgid, signal.SIGKILL)
        except (ProcessLookupError, OSError):
            pass
        stdout, stderr = proc.communicate()
        rc = RC_TIMEOUT
        output = "TIMEOUT"
    finally:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except (ProcessLookupError, OSError):
            pass
    return rc, output


def _run_src(src: str, coq_bin: str, timeout: int) -> tuple[int, str]:
    """
    Compile `src` with coqc and return (returncode, output).

    The source is written to a throwaway directory so that the .glob/.aux/.vo
    files coqc leaves next to it are removed as well.  The return code is 0 if
    coqc accepted the file, RC_TIMEOUT or RC_NO_COQC, or coqc's exit status.
    """
    with tempfile.TemporaryDirectory(prefix="coqbench_",
                                     ignore_cleanup_errors=True) as tmp:
        coq_file = os.path.join(tmp, "attempt.v")
        with open(coq_file, "w", encoding="utf-8") as f:
            f.write(src)
        try:
            return _run_coqc(coq_bin, coq_file, timeout)
        except FileNotFoundError:
            return RC_NO_COQC, "`coqc` not found"


# ---------------------------------------------------------------------------
# Data model
# ---------------------------------------------------------------------------

class Outcome(str, Enum):
    SUCCESS     = "success"
    TIMEOUT     = "timeout"
    FAILURE     = "failure"
    UNSUPPORTED = "unsupported"
    ERROR       = "error"
    SKIPPED     = "skipped"


@dataclass
class Problem:
    """A single theorem / lemma extracted from a source file."""
    name: str
    kind: str                          # "Theorem", "Lemma", etc.
    signature: str                     # full type signature (statement)
    proof_body: str                    # raw proof text as written in the file
    source_file: str
    line_number: int
    trailing_declarations: str = ""   # Hint/Notation/Register lines after this proof

    @property
    def statement(self) -> str:
        """The declaration as a Coq sentence, e.g. `Theorem foo : forall n, P n.`"""
        return f"{self.kind} {self.name} {self.signature}."


@dataclass
class Result:
    """What one solver produced for one problem."""
    solver: str
    problem: str
    source_file: str
    outcome: Outcome
    elapsed_seconds: float
    notes: str = ""


@dataclass
class RunReport:
    """Aggregated report for one solver over the full problem set."""
    solver: str
    timestamp: str
    total: int
    counts: dict = field(default_factory=dict)   # Outcome -> int
    results: list = field(default_factory=list)  # list[Result]


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------

# Matches a theorem with a proof body (standard .v format)
_BLOCK_RE = re.compile(
    r"""
    (?:\(\*[^\*]*?\*\)\s*\n)?                      # skip any (* comment *) before declaration
    \s*
    (?P<kind>Theorem|Lemma|Proposition|Corollary|Fact|Remark)\s+
    (?P<name>\w+)\s+
    (?P<sig>.*?)\.[ \t]*\n                         # signature: any chars up to first '.\n'
    (?:\s*Proof\.\s*)?                             # optional Proof. keyword
    (?P<proof>.*?)                                 # proof body
    (?:Qed|Defined|Admitted)\s*\.                 # closing keyword
    """,
    re.VERBOSE | re.DOTALL,
)

# Matches a bare declaration with no proof body (specification-only format)
_DECL_RE = re.compile(
    r"""
    (?:\#[^\n]*\n)?                                # skip # section comment
    \s*
    (?P<kind>Theorem|Lemma|Proposition|Corollary|Fact|Remark)\s+
    (?P<name>\w+)\s+
    (?P<sig>.*?)\.(?=[ \t]*(?:\n|$))              # sig: up to '.' followed by whitespace/EOL
    """,
    re.VERBOSE | re.DOTALL,
)

# Lines between theorems worth preserving as context for later proofs
_KEEP_TRAILING = re.compile(
    r"^\s*(Hint\b|#\[|Notation\b|Register\b)"
)


def _clean_preamble(text: str) -> str:
    """Normalise a file header for use as a coqc preamble."""
    lines = []
    for line in text.splitlines():
        if line.strip().startswith("#"):       # markdown section headers
            continue
        # Fix deprecated 'Open Local Scope' → 'Local Open Scope'
        line = re.sub(r"\bOpen Local Scope\b", "Local Open Scope", line)
        lines.append(line)
    return "\n".join(lines).strip()


def _clean_trailing(text: str) -> str:
    """Keep only Hint / Notation / Register lines from inter-theorem text."""
    return "\n".join(
        line for line in text.splitlines()
        if _KEEP_TRAILING.match(line)
    )


def parse_problems(path: Path) -> tuple[str, list[Problem]]:
    """
    Extract all provable items from a Coq source file.

    Returns
    -------
    preamble : str            everything before the first theorem, cleaned
    problems : list[Problem]
    """
    source = path.read_text(encoding="utf-8", errors="replace")
    matches = list(_BLOCK_RE.finditer(source))

    # Fall back to bare-declaration regex for specification-only files
    bare = not matches
    if bare:
        matches = list(_DECL_RE.finditer(source))

    preamble = _clean_preamble(source[: matches[0].start()] if matches else "")

    problems: list[Problem] = []
    for i, m in enumerate(matches):
        line_number = source[: m.start()].count("\n") + 1

        end        = m.end()
        next_start = matches[i + 1].start() if i + 1 < len(matches) else len(source)
        trailing   = _clean_trailing(source[end:next_start])

        problems.append(Problem(
            name                  = m.group("name").strip(),
            kind                  = m.group("kind").strip(),
            signature             = m.group("sig").strip(),
            proof_body            = "" if bare else m.group("proof").strip(),
            source_file           = path.name,
            line_number           = line_number,
            trailing_declarations = trailing,
        ))

    return preamble, problems


# ---------------------------------------------------------------------------
# Solver interface
# ---------------------------------------------------------------------------

class Solver(ABC):
    """
    Abstract base class for all solvers.

    Subclasses must implement `solve(problem) -> (Outcome, notes)`.
    Timing is handled by the pipeline harness, not the solver itself.

    The harness passes every solver the same keyword arguments (timeout,
    coq_bin, preamble, all_problems, model); each constructor picks the ones
    it needs and ignores the rest.
    """

    #: Human-readable name used in reports and CLI selection
    name: str = "base"

    #: Coq source placed before every problem (imports, scopes, notations)
    preamble: str = ""

    def __init__(self, timeout: int = 30, coq_bin: str = DEFAULT_COQC, **_):
        self.timeout = timeout    # seconds, per coqc invocation
        self.coq_bin = coq_bin

    def compile(self, src: str) -> tuple[int, str]:
        """Compile Coq source with this solver's coqc and timeout."""
        return _run_src(src, self.coq_bin, self.timeout)

    def verdict(self, rc: int, output: str) -> tuple[Outcome, str]:
        """Map the result of a single `compile` call to an (outcome, notes) pair."""
        if rc == 0:
            return Outcome.SUCCESS, ""
        if rc == RC_TIMEOUT:
            return Outcome.TIMEOUT, f"Exceeded {self.timeout}s"
        if rc == RC_NO_COQC:
            return Outcome.ERROR, "`coqc` not found — is Coq installed?"
        return Outcome.FAILURE, output[:400]

    def unavailable_reason(self) -> str | None:
        """
        Why this solver cannot run in the current environment, or None if it can.

        Compiles the preamble on its own.  If that fails (coqc missing, or a
        plugin such as SMTCoq not installed for this coqc) every problem would
        be recorded as a failure, which is a setup error rather than a result.
        """
        rc, output = self.compile(self.preamble)
        if rc == 0:
            return None
        if rc == RC_NO_COQC:
            return f"coqc binary {self.coq_bin!r} not found (use --coqc or set $COQC)"
        if rc == RC_TIMEOUT:
            return f"preamble did not compile within {self.timeout}s"
        last_line = output.splitlines()[-1] if output else f"coqc exited with status {rc}"
        return f"preamble rejected by {self.coq_bin}: {last_line}"

    @abstractmethod
    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        """
        Attempt to prove `problem`.

        Returns
        -------
        outcome : Outcome
        notes   : str   free-form string with details (error message, score, etc.)
        """


# ---------------------------------------------------------------------------
# Preambles for the statement-only solvers
# ---------------------------------------------------------------------------

# Old-style names that still occur in Zorder statements.  The notations are
# `only parsing`, so the solver back-ends only ever see the modern names.
_Z_COMPAT = (
    "Local Open Scope Z_scope.\n"
    "Notation Zsucc    := Z.succ   (only parsing).\n"
    "Notation Zpred    := Z.pred   (only parsing).\n"
    "Notation Z_of_nat := Z.of_nat (only parsing).\n"
    "Definition Zne (x y : Z) : Prop := x <> y.\n"
)


def _smtcoq_preamble(*, lia: bool) -> str:
    """Imports for the SMTCoq-based solvers, with or without the `lia` tactic."""
    zarith = "ZArith Lia" if lia else "ZArith"
    return (
        f"Require Import BinPos BinInt BinNat {zarith} Decidable Zcompare.\n"
        "Require Import Arith_base Nnat Pnat.\n"
        "Require Import SMTCoq.SMTCoq.\n"
        + _Z_COMPAT
    )


# ---------------------------------------------------------------------------
# Built-in solver implementations
# ---------------------------------------------------------------------------

class CoqSubprocessSolver(Solver):
    """
    Replays each problem's original proof through `coqc`.

    The preamble is extracted automatically from the source file header.
    Each problem is compiled with all preceding problems included as context
    (their actual proofs + any Hint/Notation lines between them), so
    inter-proof dependencies are satisfied.

    The file is replayed as one flat sequence of lemmas: Section and Module
    structure is not reproduced, so this solver is only meaningful for files
    without it (such as the Zorder files).
    """
    name = "coqc"

    _DEFAULT_PREAMBLE = (
        "Require Import BinPos BinInt BinNat ZArith Decidable Zcompare.\n"
        "Require Import Arith_base Nnat Pnat.\n"
        "Require Import SMTCoq.SMTCoq.\n"
        "Require Import String.\n"
        "Local Open Scope Z_scope.\n"
    )

    def __init__(self, timeout: int = 30, coq_bin: str = DEFAULT_COQC,
                 preamble: str = "", all_problems: list[Problem] | None = None,
                 **_):
        super().__init__(timeout, coq_bin)
        self.all_problems = all_problems or []
        self.preamble     = preamble if preamble else self._DEFAULT_PREAMBLE

    def _build_context(self, problem: Problem) -> str:
        """Return Coq source for all problems that precede `problem`."""
        idx = next(
            (i for i, p in enumerate(self.all_problems) if p.name == problem.name),
            -1,
        )
        parts = []
        for p in self.all_problems[: max(0, idx)]:
            parts.append(f"{p.statement}\nProof.\n{p.proof_body}\nQed.\n")
            if p.trailing_declarations:
                parts.append(p.trailing_declarations + "\n")
        return "".join(parts)

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        context   = self._build_context(problem)
        proof_src = (
            f"{self.preamble}\n"
            f"{context}"
            f"{problem.statement}\n"
            f"Proof.\n{problem.proof_body}\nQed.\n"
        )
        return self.verdict(*self.compile(proof_src))


class SmtTacticSolver(Solver):
    """
    Attempts to prove each theorem statement using the SMTCoq `smt` tactic,
    ignoring the original proof body entirely.

    Because only the statement is used, this also works on files such as
    zorder-original.txt whose proofs were written against an old Coq API and
    no longer compile.  The solver needs no inter-proof context: `smt` works
    from the goal alone and does not use earlier lemmas.
    """
    name = "smt_tactic"

    preamble = _smtcoq_preamble(lia=False)

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        proof_src = (
            f"{self.preamble}\n"
            f"{problem.statement}\n"
            f"Proof. smt. Qed.\n"
        )
        return self.verdict(*self.compile(proof_src))


class HammerSolver(Solver):
    """
    Attempts to prove each theorem statement using CoqHammer's `hammer` tactic,
    ignoring the original proof body entirely.

    CoqHammer translates the goal and a selection of library lemmas to
    first-order logic, calls whichever external provers it finds installed
    (E, Vampire, CVC4, Z3) and reconstructs the proof it gets back in Coq.
    Like SmtTacticSolver it only needs the theorem statement.
    """
    name = "hammer"

    #: Time limit CoqHammer gives each external prover, in seconds
    ATP_LIMIT = 10

    preamble = (
        "Require Import BinPos BinInt BinNat ZArith Lia Decidable Nnat Pnat.\n"
        "Require Import Hammer.Plugin.Hammer.\n"
        f"Set Hammer ATPLimit {ATP_LIMIT}.\n"
        + _Z_COMPAT
    )

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        proof_src = (
            f"{self.preamble}\n"
            f"{problem.statement}\n"
            f"Proof. hammer. Qed.\n"
        )
        return self.verdict(*self.compile(proof_src))


class AbduceSolver(Solver):
    """
    smt + abduction, automating the interactive workflow of Barbosa et al.
    (LPAR 2023).

    Phase 1 — attempt `smt.` directly.  If it succeeds, done.
    Phase 2 — run `abduce N.` to collect candidate hypotheses from cvc5's
               abduction engine (SyGuS-based).  These are facts that, if true,
               would allow smt to close the goal.
    Phase 3 — for each suggestion, attempt to *prove* it with a portfolio of
               tactics (smt, lia, unfold Z.succ/Z.pred + smt/lia), then close
               the main goal with smt.  A clean exit-0 from coqc means both
               the abduct and the main goal were genuinely proved.

    This mirrors the paper's workflow:
        assert (<abduct>). { unfold Z.succ. smt. }
        smt.
    where the abduct is actually verified rather than admitted.  In the paper
    the user chooses and proves the abduct by hand; here that step is limited
    to the fixed tactic portfolio below.
    """
    name = "abduce"

    N_ABDUCTIONS = 3

    preamble = _smtcoq_preamble(lia=True)

    # Tactics tried in order to prove each abduced hypothesis.
    # Mirrors the paper: unfold the uninterpreted definition then call smt/lia.
    _ABDUCT_TACTICS = [
        "smt.",
        "lia.",
        "unfold Z.succ; smt.",
        "unfold Z.pred; smt.",
        "unfold Z.succ; unfold Z.pred; smt.",
        "unfold Z.succ; lia.",
        "unfold Z.pred; lia.",
        "unfold Z.succ; unfold Z.pred; lia.",
    ]

    # ------------------------------------------------------------------
    # Helpers
    # ------------------------------------------------------------------

    def _parse_suggestions(self, output: str) -> list[str]:
        """Extract lines after 'would make it provable:' in abduce output."""
        suggestions, collecting = [], False
        for line in output.splitlines():
            if "would make it provable:" in line:
                collecting = True
                continue
            if collecting:
                s = line.strip()
                if s:
                    suggestions.append(s)
                else:
                    break
        return suggestions

    @staticmethod
    def _to_coq_prop(sugg: str) -> str:
        """Convert cvc5 Prop-style suggestion to Coq syntax."""
        if sugg.startswith("(not ") and sugg.endswith(")"):
            return f"~ ({sugg[5:-1]})"
        return sugg

    # ------------------------------------------------------------------
    # Main solve
    # ------------------------------------------------------------------

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        base = f"{self.preamble}\n{problem.statement}\n"

        # Phase 1: plain smt
        rc, out = self.compile(base + "Proof. smt. Qed.\n")
        if rc == RC_TIMEOUT:
            return Outcome.TIMEOUT, f"Exceeded {self.timeout}s"
        if rc == RC_NO_COQC:
            return Outcome.ERROR, out
        if rc == 0:
            return Outcome.SUCCESS, "smt"

        # Phase 2: collect abduction suggestions from cvc5
        abd_rc, abd_out = self.compile(
            base + f"Proof. abduce {self.N_ABDUCTIONS}. Admitted.\n"
        )
        if abd_rc == RC_TIMEOUT:
            return Outcome.TIMEOUT, f"abduce timed out after {self.timeout}s"
        suggestions = self._parse_suggestions(abd_out)

        if not suggestions:
            return Outcome.FAILURE, "smt failed; abduce gave no suggestions"

        # Phase 3: for each suggestion, try to *prove* it with real tactics
        # then close the main goal with smt — exit 0 means genuine success
        for i, sugg in enumerate(suggestions):
            coq_prop = self._to_coq_prop(sugg)
            for tactic in self._ABDUCT_TACTICS:
                src = (
                    base
                    + f"Proof.\n"
                    f"  assert (H_abd_{i} : {coq_prop}). {{ {tactic} }}\n"
                    f"  smt.\n"
                    f"Qed.\n"
                )
                rc, _ = self.compile(src)
                if rc == 0:
                    return Outcome.SUCCESS, (
                        f"abduce: proved {coq_prop!r} via '{tactic}'"
                    )
                if rc == RC_TIMEOUT:
                    return Outcome.TIMEOUT, f"abduce Phase 3 timed out after {self.timeout}s"

        return Outcome.FAILURE, (
            f"smt+abduce failed on all {len(suggestions)} suggestions: "
            + ", ".join(repr(s) for s in suggestions)
        )


class ZArithTacticSolver(Solver):
    """
    Exploratory baseline: tries a fixed portfolio of Z-arithmetic tactics
    directly against each goal.

    Intended for the division and coercion benchmarks (Zdiv, Znat), where smt
    fails but goals may be provable by direct application of standard library
    division or coercion lemmas.  It quantifies how many goals are recoverable
    by stock automation, without abduction or a hammer.
    """
    name = "zarith_tactic"

    preamble = _smtcoq_preamble(lia=True)

    # Each entry is a complete proof body (without Proof./Qed.) tried in order.
    _TACTICS = [
        "smt.",
        "lia.",
        "auto with zarith.",
        "eauto with zarith.",
        "ring.",
        "intros *; lia.",
        "intros *; auto with zarith.",
        "intros *; ring.",
        "intros *; ring_simplify; lia.",
        "intros *; apply Z.div_mod; lia.",
        "intros *; apply Z.div_mod; assumption.",
        "intros *; apply Z.mod_pos_bound; lia.",
        "intros *; apply Z.mod_pos_bound; assumption.",
        "intros *; apply Z.mod_nonneg; lia.",
        "intros *; apply Z.div_pos; lia.",
        "intros *; apply Z.mod_lt; lia.",
        "intros *; apply Z.mul_comm.",
        "intros *; apply Z.mul_assoc.",
        "intros *; intuition lia.",
        "intros *; intuition auto with zarith.",
        "intros *; pose proof (Z.div_mod _ _ ltac:(lia)); lia.",
        "intros *; pose proof (Z.mod_pos_bound _ _ ltac:(lia)); lia.",
        "intros *; pose proof (Z.mod_pos_bound _ _ ltac:(assumption)); lia.",
        "firstorder (auto with zarith).",
        "tauto.",
    ]

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        base = f"{self.preamble}\n{problem.statement}\n"
        for tactic in self._TACTICS:
            rc, out = self.compile(base + f"Proof. {tactic} Qed.\n")
            if rc == 0:
                return Outcome.SUCCESS, f"closed by '{tactic}'"
            if rc == RC_TIMEOUT:
                return Outcome.TIMEOUT, f"Exceeded {self.timeout}s on '{tactic}'"
            if rc == RC_NO_COQC:
                return Outcome.ERROR, out
        return Outcome.FAILURE, f"all {len(self._TACTICS)} tactics failed"


class AbduceNIASolver(AbduceSolver):
    """
    Exploratory variant of AbduceSolver for the division and coercion
    benchmarks (Zdiv, Znat).

    Two changes over AbduceSolver:

    1. Phase 2 tries 'intros *; abduce N' before 'abduce N'.  Introducing all
       universally-quantified variables first gives cvc5 a concrete goal with named
       variables and hypotheses, which produces more useful abducts.

    2. Phase 3 uses a richer tactic portfolio (Z.div/Z.modulo lemma applications)
       and also varies the closing tactic (smt, lia, auto with zarith), because
       after asserting an abduct about a division operation, smt alone cannot close
       the remaining goal — lia or auto with zarith may succeed where smt cannot.

    The goal is still sent to the solver as written.  Hiding Z.div/Z.modulo
    behind uninterpreted symbols and abducing lemmas about them, as Barbosa
    et al. do for multiplication, is not implemented here.
    """
    name = "abduce_nia"

    # Extended abduct-proving tactics
    _ABDUCT_TACTICS = [
        # From base solver
        "smt.", "lia.",
        "unfold Z.succ; smt.", "unfold Z.pred; smt.",
        "unfold Z.succ; lia.", "unfold Z.pred; lia.",
        # General automation
        "auto with zarith.", "intros; auto with zarith.",
        "ring.", "intros; ring.",
        "ring_simplify; lia.", "intros; ring_simplify; lia.",
        # Key Z.div / Z.modulo lemma applications
        "apply Z.div_mod; lia.", "apply Z.div_mod; assumption.",
        "intros; apply Z.div_mod; lia.",
        "apply Z.mod_pos_bound; lia.", "apply Z.mod_pos_bound; assumption.",
        "intros; apply Z.mod_pos_bound; lia.",
        "apply Z.mod_nonneg; lia.",
        "apply Z.div_pos; lia.",
        "apply Z.mod_lt; lia.",
        # Coercion lemmas for Znat
        "apply Nat2Z.inj_add.", "apply Nat2Z.inj_mul.",
        "apply Nat2Z.is_nonneg.",
        # Combined
        "firstorder (auto with zarith).",
    ]

    # Closing tactics tried after each abduct is asserted.
    # smt alone fails on NIA goals; lia and auto may succeed.
    _CLOSE_TACTICS = ["smt.", "lia.", "auto with zarith."]

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        base = f"{self.preamble}\n{problem.statement}\n"

        # Phase 1: plain smt
        rc, out = self.compile(base + "Proof. smt. Qed.\n")
        if rc == 0:
            return Outcome.SUCCESS, "smt"
        if rc == RC_TIMEOUT:
            return Outcome.TIMEOUT, f"Exceeded {self.timeout}s"
        if rc == RC_NO_COQC:
            return Outcome.ERROR, out

        # Phase 2: try 'intros *; abduce N' first to give cvc5 a concrete goal,
        # then fall back to bare 'abduce N'.
        suggestions = []
        for phase2_script in [
            f"Proof. intros *. abduce {self.N_ABDUCTIONS}. Admitted.\n",
            f"Proof. abduce {self.N_ABDUCTIONS}. Admitted.\n",
        ]:
            abd_rc, abd_out = self.compile(base + phase2_script)
            if abd_rc == RC_TIMEOUT:
                return Outcome.TIMEOUT, f"abduce timed out after {self.timeout}s"
            s = self._parse_suggestions(abd_out)
            if s:
                suggestions = s
                break

        if not suggestions:
            return Outcome.FAILURE, "smt failed; abduce gave no suggestions"

        # Phase 3: prove each abduct with extended portfolio, close with varied tactics
        for i, sugg in enumerate(suggestions):
            coq_prop = self._to_coq_prop(sugg)
            for abduct_tac in self._ABDUCT_TACTICS:
                for close_tac in self._CLOSE_TACTICS:
                    src = (
                        base
                        + f"Proof.\n"
                        f"  assert (H_abd_{i} : {coq_prop}). {{ {abduct_tac} }}\n"
                        f"  {close_tac}\n"
                        f"Qed.\n"
                    )
                    rc, _ = self.compile(src)
                    if rc == 0:
                        return Outcome.SUCCESS, (
                            f"abduce_nia: proved {coq_prop!r} via "
                            f"'{abduct_tac}', closed with '{close_tac}'"
                        )
                    if rc == RC_TIMEOUT:
                        return Outcome.TIMEOUT, "Phase 3 timed out"

        return Outcome.FAILURE, (
            f"smt+abduce_nia failed on all {len(suggestions)} suggestions: "
            + ", ".join(repr(s) for s in suggestions)
        )


class LLMTacticSolver(Solver):
    """
    Whole-proof generation with a large language model: sends the theorem
    statement to a Claude model and asks it for a complete Coq proof body.
    Each candidate is compiled with coqc; the first that succeeds terminates
    the search.  A rejected candidate and coqc's error message are fed back
    to the model for the next attempt, up to `n_candidates` attempts.

    This follows the generate-and-verify paradigm used by Baldur: the LLM
    proposes bespoke multi-step proofs, the proof assistant verifies.
    An invalid proof script is rejected by coqc.  The reply is inserted as it
    is and not inspected, so a reply that declares an axiom, or that gives up
    the lemma and proves a different goal, would also be accepted.

    Requires the `anthropic` package and ANTHROPIC_API_KEY in the environment.
    """
    name = "llm_tactic"

    # Kept exactly as used for the reported runs.  Note that the prompt below
    # lists Lia among the imports but this preamble does not import it, so
    # candidate proofs that call `lia` are rejected by coqc.
    preamble = _smtcoq_preamble(lia=False)

    _SYSTEM_PROMPT = (
        "You are a Coq/ZArith proof engineer. "
        "Given a theorem statement, produce exactly one proof body "
        "(the content that goes between Proof. and Qed.). "
        "Wrap it in a ```coq``` fence. Do not include Proof. or Qed."
    )

    def __init__(self, timeout: int = 30, coq_bin: str = DEFAULT_COQC,
                 model: str = "claude-haiku-4-5-20251001", n_candidates: int = 3, **_):
        super().__init__(timeout, coq_bin)
        self.model        = model
        self.n_candidates = n_candidates
        self._client      = None   # lazy-initialised

    def unavailable_reason(self) -> str | None:
        if not os.environ.get("ANTHROPIC_API_KEY"):
            return "ANTHROPIC_API_KEY is not set"
        try:
            import anthropic  # noqa: F401
        except ImportError:
            return "the `anthropic` package is not installed (pip install anthropic)"
        return super().unavailable_reason()

    def _get_client(self):
        if self._client is None:
            import anthropic   # imported lazily: only this solver needs it
            api_key = os.environ.get("ANTHROPIC_API_KEY")
            if not api_key:
                raise EnvironmentError(
                    "ANTHROPIC_API_KEY is not set — cannot use LLMTacticSolver"
                )
            self._client = anthropic.Anthropic(api_key=api_key)
        return self._client

    def _query_llm_once(self, problem: Problem,
                        prior_failures: list[tuple[str, str]]) -> str | None:
        """Make one API call and return a single proof body string, or None on parse failure."""
        user_parts = [f"Imports: ZArith, SMTCoq, Lia, Decidable.\n{problem.statement}"]
        if prior_failures:
            attempts = "\n".join(
                f"Attempt {i+1}:\n```coq\n{body}\n```\ncoqc error: {err}"
                for i, (body, err) in enumerate(prior_failures)
            )
            user_parts.append(
                f"\nThe following proof bodies were already tried and rejected by coqc "
                f"— produce a meaningfully different approach:\n{attempts}"
            )
        response = self._get_client().messages.create(
            model=self.model,
            max_tokens=1024,
            system=[{
                "type": "text",
                "text": self._SYSTEM_PROMPT,
                "cache_control": {"type": "ephemeral"},
            }],
            messages=[{"role": "user", "content": "".join(user_parts)}],
        )
        logging.debug(
            "[llm_tactic] cache_creation=%d cache_read=%d uncached=%d",
            response.usage.cache_creation_input_tokens or 0,
            response.usage.cache_read_input_tokens or 0,
            response.usage.input_tokens,
        )
        raw = response.content[0].text
        blocks = re.findall(r"```(?:coq)?\s*\n(.*?)```", raw, re.DOTALL)
        proofs = [b.strip() for b in blocks if b.strip()]
        return proofs[0] if proofs else raw.strip() or None

    def _try_proof(self, problem: Problem, proof_body: str) -> tuple[bool, str]:
        """Compile proof_body between Proof./Qed.; return (success, coqc_error)."""
        src = (
            f"{self.preamble}\n"
            f"{problem.statement}\n"
            f"Proof.\n{proof_body}\nQed.\n"
        )
        rc, output = self.compile(src)
        if rc == RC_NO_COQC:
            raise FileNotFoundError(output)
        # Strip the "File /tmp/..., line N" header — it's noise for the LLM
        lines = [l for l in output.splitlines() if not l.startswith("File ")]
        err = "\n".join(lines).strip()[:300]
        return rc == 0, err

    def solve(self, problem: Problem) -> tuple[Outcome, str]:
        tried: list[tuple[str, str]] = []  # (proof_body, coqc_error)

        for attempt in range(self.n_candidates):
            try:
                proof_body = self._query_llm_once(problem, tried)
            except EnvironmentError as e:
                return Outcome.ERROR, str(e)
            except Exception as e:
                return Outcome.ERROR, f"LLM query failed: {e}"

            if not proof_body:
                continue

            try:
                ok, err = self._try_proof(problem, proof_body)
                if ok:
                    first_line = proof_body.splitlines()[0][:60]
                    return Outcome.SUCCESS, f"proof (attempt {attempt+1}): {first_line!r}..."
            except FileNotFoundError:
                return Outcome.ERROR, "`coqc` not found — is Coq installed?"
            except Exception as e:
                err = str(e)

            tried.append((proof_body, err))

        if not tried:
            return Outcome.FAILURE, "LLM returned no proof candidates"

        return Outcome.FAILURE, (
            f"All {len(tried)} LLM candidates failed: "
            + ", ".join(repr(p.splitlines()[0][:40]) for p, _ in tried)
        )


# ---------------------------------------------------------------------------
# Registry
# ---------------------------------------------------------------------------

SOLVER_REGISTRY: dict[str, type[Solver]] = {
    s.name: s for s in [
        CoqSubprocessSolver,
        SmtTacticSolver,
        AbduceSolver,
        AbduceNIASolver,
        ZArithTacticSolver,
        HammerSolver,
        LLMTacticSolver,
    ]
}


# ---------------------------------------------------------------------------
# Pipeline harness
# ---------------------------------------------------------------------------

def run_solver(solver: Solver, problems: list[Problem]) -> RunReport:
    """Run one solver over every problem and return an aggregated report."""
    results: list[Result] = []
    counts: dict[str, int] = {o.value: 0 for o in Outcome}

    for prob in problems:
        t0 = time.perf_counter()
        try:
            outcome, notes = solver.solve(prob)
        except Exception as exc:
            outcome, notes = Outcome.ERROR, str(exc)
        elapsed = time.perf_counter() - t0

        result = Result(
            solver          = solver.name,
            problem         = prob.name,
            source_file     = prob.source_file,
            outcome         = outcome,
            elapsed_seconds = round(elapsed, 4),
            notes           = notes,
        )
        results.append(result)
        counts[outcome.value] += 1

        logging.info(
            "[%s] %-40s -> %-12s  (%.3fs)%s",
            solver.name, prob.name, outcome.value, elapsed,
            f"  {notes}" if notes else "",
        )

    return RunReport(
        solver    = solver.name,
        timestamp = datetime.now(timezone.utc).isoformat(timespec="seconds"),
        total     = len(problems),
        counts    = counts,
        results   = results,
    )


# ---------------------------------------------------------------------------
# Output helpers
# ---------------------------------------------------------------------------

def write_json(report: RunReport, output_dir: Path) -> Path:
    data = asdict(report)
    out  = output_dir / f"{report.solver}_results.json"
    out.write_text(json.dumps(data, indent=2), encoding="utf-8")
    return out


def write_csv(report: RunReport, output_dir: Path) -> Path:
    out = output_dir / f"{report.solver}_results.csv"
    with out.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["solver", "problem", "source_file", "outcome", "elapsed_seconds", "notes"]
        )
        writer.writeheader()
        for r in report.results:
            writer.writerow(asdict(r))
    return out


def print_summary(report: RunReport) -> None:
    bar = "=" * 60
    print(f"\n{bar}")
    print(f"  Solver : {report.solver}")
    print(f"  Time   : {report.timestamp}")
    print(f"  Total  : {report.total} problems")
    print("  Results:")
    for outcome, count in sorted(report.counts.items()):
        if count:
            pct = 100 * count / report.total if report.total else 0
            print(f"    {outcome:<14} {count:>4}  ({pct:.1f}%)")
    print(bar)


def write_comparison_csv(reports: list[RunReport], output_dir: Path) -> Path:
    """
    Side-by-side outcome comparison across all solvers, one row per problem.

    Rows are aligned by position in the file rather than by lemma name,
    because names repeat across modules (Znat has an `inj_add` in each of
    Nat2Z, N2Z, Pos2Z, ...).
    """
    out = output_dir / "comparison.csv"
    with out.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", *(rep.solver for rep in reports)])
        for row in zip(*(rep.results for rep in reports)):
            writer.writerow([row[0].problem, *(r.outcome.value for r in row)])
    return out


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Theorem prover benchmarking pipeline")
    p.add_argument("problem_file", type=Path,
                   help="Coq source file (.v or .txt) containing theorems")
    p.add_argument("--solvers", nargs="+",
                   default=list(SOLVER_REGISTRY.keys()),
                   choices=list(SOLVER_REGISTRY.keys()),
                   help="Which solvers to run (default: all)")
    p.add_argument("--output-dir", type=Path, default=Path("./results"),
                   help="Directory for JSON / CSV output (created if absent)")
    p.add_argument("--timeout", type=int, default=30,
                   help="Timeout in seconds for each coqc invocation (default: 30)")
    p.add_argument("--coqc", default=DEFAULT_COQC,
                   help="coqc binary to use (default: $COQC if set, else `coqc` on the PATH)")
    p.add_argument("--llm-model", default="claude-haiku-4-5-20251001",
                   help="Claude model ID for the llm_tactic solver (default: claude-haiku-4-5-20251001)")
    p.add_argument("--log-level", default="INFO",
                   choices=["DEBUG", "INFO", "WARNING", "ERROR"])
    return p


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()

    logging.basicConfig(
        level=getattr(logging, args.log_level),
        format="%(asctime)s  %(levelname)-8s  %(message)s",
        datefmt="%H:%M:%S",
    )

    if not args.problem_file.is_file():
        parser.error(f"problem file not found: {args.problem_file}")

    # --- Parse problems ---
    logging.info("Parsing problems from %s …", args.problem_file)
    preamble, problems = parse_problems(args.problem_file)
    logging.info("Found %d problems", len(problems))
    if preamble:
        logging.debug("Extracted preamble (%d chars)", len(preamble))
    if not problems:
        logging.error("No problems found — check the input file format.")
        return 1

    args.output_dir.mkdir(parents=True, exist_ok=True)

    # --- Run solvers ---
    all_reports: list[RunReport] = []
    skipped: list[str] = []
    for solver_name in args.solvers:
        cls = SOLVER_REGISTRY[solver_name]
        solver = cls(timeout=args.timeout, coq_bin=args.coqc, preamble=preamble,
                     all_problems=problems, model=args.llm_model)

        reason = solver.unavailable_reason()
        if reason:
            logging.error("Skipping solver %s: %s", solver.name, reason)
            skipped.append(solver.name)
            continue

        logging.info("\n--- Running solver: %s ---", solver.name)
        report = run_solver(solver, problems)
        all_reports.append(report)

        json_path = write_json(report, args.output_dir)
        csv_path  = write_csv(report, args.output_dir)
        print_summary(report)
        logging.info("Wrote %s and %s", json_path, csv_path)

    # --- Cross-solver comparison ---
    if len(all_reports) > 1:
        comp_path = write_comparison_csv(all_reports, args.output_dir)
        logging.info("Wrote side-by-side comparison to %s", comp_path)

    if skipped:
        logging.error("Solvers not run: %s", ", ".join(skipped))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
