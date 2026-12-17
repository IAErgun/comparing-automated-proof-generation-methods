# Benchmarking automated proof strategies for integer arithmetic in Coq

This is the evaluation harness from my senior honors thesis, *Evaluating
Automated Proof Strategies for Integer Arithmetic in the Rocq Prover*
(Department of Computer Science, Union College, 2026), advised by Arjun
Viswanathan.

It runs four kinds of proof automation on the same lemmas from the Coq standard
library and records which lemmas each one can prove:

| Strategy | Solver | How it attempts a goal |
|---|---|---|
| SMT solving | `smt_tactic` | SMTCoq's `smt` tactic sends the goal to an SMT solver (veriT, then CVC4) and checks the certificate it returns inside Coq. |
| SMT solving with abduction | `abduce` | When `smt` fails, SMTCoq's `abduce` tactic asks cvc5 for a hypothesis that would make the goal provable. The pipeline tries to prove that hypothesis, asserts it, and finishes with `smt`. |
| Hammer | `hammer` | CoqHammer translates the goal and a selection of library lemmas to first-order logic, calls external provers, and reconstructs the proof in Coq. |
| Language model | `llm_tactic` | A Claude model is given the statement and asked for a complete proof. A rejected proof is sent back with Coq's error message, for up to three attempts. |

Whatever a solver proposes, a lemma counts as proved only if `coqc` accepts the
finished proof, so a wrong answer from a solver is a failure and not a false
success. For `llm_tactic` this relies on the model's reply being a proof
script (see [Limitations](#limitations)).

## Results

Lemmas proved, from one run of each solver with a 30-second limit per `coqc`
call (May 2026):

| Solver | Zorder (93 lemmas) | Zdiv (57 lemmas) | Znat (153 lemmas) |
|---|---|---|---|
| `hammer` | 84 (90.3%) | 50 (87.7%) | 151 (98.7%) |
| `smt_tactic` | 33 (35.5%) | 0 | 0 |
| `abduce` | 36 (38.7%) | 0 | 1 (0.7%) |
| `llm_tactic` | 5 (5.4%) | 1 (1.8%) | 16 (10.5%) |

Zorder is the order theory of the integers, Zdiv is integer division and
modulo, and Znat is the conversions between `nat`, `N`, `positive` and `Z`.

- **CoqHammer proves most of all three sets.** Its translation to first-order
  logic is not tied to one arithmetic fragment.
- **`smt` proves a third of Zorder and nothing else.** It handles linear
  arithmetic over `Z`, which leaves out the division and modulo in Zdiv. The
  Znat lemmas are about `nat`, `N` and `positive`. SMTCoq provides conversion
  tactics that map these types into `Z`, and the pipeline does not apply them.
- **Abduction adds three Zorder lemmas to what `smt` proves.** In each, cvc5
  proposes `~ (Z.succ m <= m)`, `lia` proves it, and `smt` then closes the
  goal. It adds one lemma in Znat and none in Zdiv.
- **The language model proves 22 lemmas in total,** 21 of which CoqHammer also
  proves.

Three things to know when reading the table:

- The Zdiv set is the 57 of the 99 lemmas in `Zdiv.v` that the parser extracts
  (see [Limitations](#limitations)). Four of the 57 use a notation that is
  local to a `Section`, so they fail for every solver.
- For `llm_tactic`, 11 of the 303 lemmas ended in an API rate-limit error and
  count as not proved. The solver's Coq preamble also omits `Lia` although the
  prompt lists it, so any proof that called `lia` was rejected. The model is
  not deterministic and this is a single run.
- CoqHammer's results depend on the installed provers and on timing. A rerun
  of the Zorder set in November 2026 proved 87 lemmas instead of 84, while
  `smt_tactic` and `abduce` gave the same outcome on every lemma.

## Requirements

- Linux or macOS. The pipeline uses POSIX process groups to kill the external
  provers on timeout.
- Python 3.10 or later. No third-party packages are needed, except `anthropic`
  for `llm_tactic`.
- Coq 8.20.1 with SMTCoq 2.3+8.20 and CoqHammer 1.3.2+8.20 (the opam packages
  `coq-smtcoq` and `coq-hammer`).
- The external provers on the `PATH`. SMTCoq needs veriT and CVC4 for `smt`
  and cvc5 for `abduce`. CoqHammer needs E and Vampire, and also uses CVC4 and
  Z3 when it finds them.
- `ANTHROPIC_API_KEY` in the environment, for `llm_tactic` only.

The pipeline uses the `coqc` given by `--coqc`, else the `COQC` environment
variable, else the one on the `PATH`. Before running a solver it compiles that
solver's imports once. If they do not load, the solver is skipped with an error
instead of recording every lemma as a failure.

## Usage

```sh
# Three solvers on the Zorder benchmark
python3 pipeline.py benchmarks/ZorderLpar23.v --solvers smt_tactic abduce hammer

# CoqHammer on Zdiv, straight from the installed standard library
python3 pipeline.py "$(coqc -where)/theories/ZArith/Zdiv.v" \
    --solvers hammer --output-dir results/zdiv

# Tables of outcomes, timings and failure causes
python3 summarize.py results/zdiv
```

Without `--solvers`, every registered solver runs, including `llm_tactic`,
which makes paid API calls.

| Option | Default | Meaning |
|---|---|---|
| `--solvers NAME ...` | all | Solvers to run, in order. |
| `--output-dir DIR` | `./results` | Where results are written. |
| `--timeout SECONDS` | 30 | Limit for each `coqc` call. A solver that makes several calls per lemma can take longer than this on one lemma. |
| `--coqc PATH` | `$COQC`, else `coqc` | The `coqc` binary to use. |
| `--llm-model ID` | `claude-haiku-4-5-20251001` | Model used by `llm_tactic`. |
| `--log-level LEVEL` | `INFO` | `DEBUG`, `INFO`, `WARNING` or `ERROR`. |

Result files are named after the solver, so use a separate `--output-dir` for
each problem file.

Three more solvers are registered and were not part of the thesis evaluation:

- `coqc` replays the proofs written in the problem file. It is a check on the
  harness, and only works for files without `Section` or `Module` structure.
- `zarith_tactic` tries a fixed list of standard arithmetic tactics on each
  goal.
- `abduce_nia` is a variant of `abduce` with a longer list of tactics, aimed at
  division and conversion lemmas.

## Problem files

| File | Lemmas | Contents |
|---|---|---|
| `benchmarks/ZorderLpar23.v` | 93 | Coq's `ZArith/Zorder.v` as annotated for the evaluation in Barbosa et al. [1]. This is the Zorder benchmark in the table above. |
| `benchmarks/zorder-original.txt` | 131 | An older version of the same library, with its original proofs. |
| `benchmarks/zorder-no-proofs.txt` | 131 | The same lemmas as statements only. |
| `benchmarks/stdlib-no-proofs.txt` | 310 | Statements from Zorder, Zdiv and Znat in one file. |

The Zdiv and Znat results above come from the unmodified `Zdiv.v` and `Znat.v`
of Coq 8.20.1. They ship with Coq, in `$(coqc -where)/theories/ZArith/`.

The pipeline accepts two formats:

- Coq source, where each `Theorem`, `Lemma`, `Proposition`, `Corollary`,
  `Fact` or `Remark` is followed by a proof ending in `Qed.`, `Defined.` or
  `Admitted.`
- Statements only, one declaration per sentence. Lines starting with `#` are
  treated as headings and ignored.

The four thesis solvers use only the statement of each lemma, with their own
imports. The text before the first lemma of a file is used by the `coqc` solver
alone.

## Output

For each solver the pipeline writes:

- `<solver>_results.json`: the outcome counts and, for each lemma, the outcome,
  the time taken and a note such as the error message or the tactic that
  worked.
- `<solver>_results.csv`: the per-lemma rows as CSV.

With more than one solver it also writes `comparison.csv`, with one row per
lemma and one column per solver.

An outcome is `success`, `failure`, `timeout` or `error`. `error` means the
attempt could not be made, for example because an API call failed.

## Adding a solver

Subclass `Solver`, implement `solve`, and add the class to `SOLVER_REGISTRY` in
`pipeline.py`:

```python
class LiaSolver(Solver):
    """Tries to close each goal with the `lia` tactic."""
    name = "lia"
    preamble = "Require Import ZArith Lia.\nLocal Open Scope Z_scope.\n"

    def solve(self, problem):
        src = f"{self.preamble}\n{problem.statement}\nProof. lia. Qed.\n"
        return self.verdict(*self.compile(src))
```

`compile` runs `coqc` on a source string with the configured timeout, and
`verdict` turns its result into an outcome. Timing, output files and the
summary are handled by the harness.

## Limitations

- **The parser is a pair of regular expressions, not a Coq parser, and it
  skips some lemmas without warning.** It misses a lemma whose name is followed
  directly by a colon (`Lemma foo: ...`), a lemma whose name contains a prime,
  and the lemma after one that is proved by a term (`Proof t.`) and so has no
  `Qed.` It extracts all 93 lemmas of the Zorder benchmark, 57 of the 99 in
  `Zdiv.v` and 153 of the 154 in `Znat.v`.
- **`Section` and `Module` structure is not reproduced.** Each statement is
  compiled on its own, so notations and variables local to a section are
  missing. Lemma names are not qualified by module, so a name such as `inj_add`
  appears several times in the Znat output. Rows are in file order.
- **`llm_tactic` does not inspect the model's reply.** The reply is placed
  between `Proof.` and `Qed.` as it is. `coqc` rejects a wrong proof script,
  but it would also accept a reply that declares an axiom, or one that gives up
  the lemma and proves a different goal. The 22 recorded successes all begin
  with ordinary tactics. The full replies were not saved.
- **`llm_tactic` does not retry after a rate-limit error** beyond the retries
  built into the API client. The lemma is recorded as `error`.

## Licence

The code in this repository is released under the MIT License (see `LICENSE`).

The files in `benchmarks/` are not my work and are not covered by it. They are
taken from the Coq standard library, which is copyright INRIA, CNRS and
contributors and distributed under the GNU Lesser General Public License,
version 2.1. A copy is in `benchmarks/LICENSE`. `ZorderLpar23.v` also carries
the annotations made for the evaluation in [1].

## References

1. H. Barbosa, C. Keller, A. Reynolds, A. Viswanathan, C. Tinelli and
   C. Barrett. An Interactive SMT Tactic in Coq using Abductive Reasoning.
   LPAR 2023.
2. B. Ekici, A. Mebsout, C. Tinelli, C. Keller, G. Katz, A. Reynolds and
   C. Barrett. SMTCoq: A Plug-In for Integrating SMT Solvers into Coq.
   CAV 2017.
3. Ł. Czajka and C. Kaliszyk. Hammer for Coq: Automation for Dependent Type
   Theory. Journal of Automated Reasoning, 2018.
4. E. First, M. N. Rabe, T. Ringer and Y. Brun. Baldur: Whole-Proof Generation
   and Repair with Large Language Models. ESEC/FSE 2023.
