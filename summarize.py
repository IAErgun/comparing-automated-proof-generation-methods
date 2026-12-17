"""
Print benchmark result statistics to the terminal.

Reads the *_results.json files written by pipeline.py and prints, for each
problem set, a table of outcomes and timings per solver, followed by a
breakdown of why each solver's failures occurred.

Usage:
    python3 summarize.py                        # every result file in results/
    python3 summarize.py results/zdiv           # every result file in a directory
    python3 summarize.py results/hammer*.json   # specific files
"""

import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

OUTCOMES     = ["success", "failure", "timeout", "error"]
SOLVER_ORDER = ["smt_tactic", "abduce", "hammer", "llm_tactic", "coqc"]


def load(path: Path) -> dict:
    with open(path) as f:
        return json.load(f)


def result_files(args: list[str]) -> list[Path]:
    """Expand command-line arguments (files or directories) into result files."""
    if not args:
        return sorted(Path("results").glob("*_results.json"))
    files: list[Path] = []
    for arg in args:
        path = Path(arg)
        if path.is_dir():
            files.extend(sorted(path.glob("*_results.json")))
        else:
            files.append(path)
    return files


def failure_category(note: str) -> str:
    if "no suggestions" in note:
        return "no abduction candidates"
    if "Anomaly" in note:
        return "SMTCoq anomaly"
    if "ATPs failed" in note or "Hammer failed" in note:
        return "ATPs found no proof"
    if "not found" in note.lower() and "reference" in note.lower():
        return "undefined reference"
    if "TIMEOUT" in note or "timeout" in note.lower():
        return "timeout"
    return "other"


def print_dataset_table(dataset_name: str, solver_data: dict[str, dict]) -> None:
    """Print one table for a single problem set.

    solver_data: {solver_name: result_json_dict}
    """
    # ── header ──────────────────────────────────────────────────────────────
    totals   = [d["total"] for d in solver_data.values()]
    n_probs  = totals[0] if len(set(totals)) == 1 else f"{min(totals)}–{max(totals)}"
    solvers  = list(solver_data.keys())
    timestamps = [d.get("timestamp", "")[:19].replace("T", " ") for d in solver_data.values()]
    ts_str   = timestamps[0] if len(set(timestamps)) == 1 else ", ".join(dict.fromkeys(timestamps))

    # ── header box: width driven by content ─────────────────────────────────
    header_rows = [
        ("Problem set", dataset_name),
        ("Problems",    str(n_probs)),
        ("Solvers",     ", ".join(solvers)),
        ("Run at",      ts_str),
    ]
    inner_w = max(len(f"{k:<14}  {v}") + 4 for k, v in header_rows)
    W = inner_w + 2  # +2 for the two ║ chars
    W = max(W, 40)

    def hbox(label, value):
        content = f"  {label:<14}: {value}"
        print(f"║{content:<{W-2}}║")

    print("╔" + "═" * (W - 2) + "╗")
    for label, value in header_rows:
        hbox(label, value)
    print("╚" + "═" * (W - 2) + "╝")
    print()

    # ── column widths ────────────────────────────────────────────────────────
    row_label_w = 22
    col_w       = max(16, max(len(s) + 2 for s in solvers))

    def hline(left="├", mid="┼", right="┤", fill="─"):
        seg = fill * col_w
        print(left + fill * row_label_w + mid + (mid.join(seg for _ in solvers)) + right)

    def row(label, cells):
        label_cell = f"  {label:<{row_label_w - 2}}"
        data_cells = "│".join(f"{c:^{col_w}}" for c in cells)
        print(f"│{label_cell}│{data_cells}│")

    # header row
    hline("┌", "┬", "┐")
    row("", solvers)
    hline()

    # outcome rows
    for outcome in OUTCOMES:
        counts = []
        for s in solvers:
            d  = solver_data[s]
            n  = sum(1 for r in d["results"] if r["outcome"] == outcome)
            t  = d["total"]
            pct = 100 * n / t if t else 0
            counts.append(f"{n}  ({pct:.1f}%)")
        skip = all(c.startswith("0 ") for c in counts)
        if not skip:
            row(outcome, counts)

    hline()

    # timing rows
    def total_seconds(d):
        return sum(r["elapsed_seconds"] for r in d["results"])

    for label, fn in [
        ("avg time / problem",
         lambda d: f"{total_seconds(d) / max(len(d['results']), 1):.2f}s"),
        ("total wall time",
         lambda d: f"{total_seconds(d) / 60:.1f} min"),
    ]:
        cells = [fn(solver_data[s]) for s in solvers]
        row(label, cells)

    hline("└", "┴", "┘")
    print()

    # ── failure breakdown per solver ─────────────────────────────────────────
    any_breakdown = False
    for s in solvers:
        d = solver_data[s]
        fails = [r["notes"] for r in d["results"] if r["outcome"] == "failure"]
        if not fails:
            continue
        cats = Counter(failure_category(n) for n in fails)
        if len(cats) == 1 and "other" in cats:
            continue
        if not any_breakdown:
            print("  Failure breakdown:")
            any_breakdown = True
        print(f"    {s}:")
        for cat, cnt in cats.most_common():
            pct = 100 * cnt / len(fails)
            print(f"      {cat:<35} {cnt:>4}  ({pct:.1f}%)")
    if any_breakdown:
        print()


def main():
    all_data = []
    for p in result_files(sys.argv[1:]):
        try:
            d = load(p)
            d["_path"] = str(p)
            all_data.append(d)
        except Exception as e:
            print(f"Warning: could not load {p}: {e}", file=sys.stderr)

    if not all_data:
        print("No result files found.")
        sys.exit(1)

    # Group by problem set (the source file the results came from), then by
    # solver:  dataset_name -> solver_name -> result_dict
    by_dataset: dict[str, dict[str, dict]] = defaultdict(dict)

    for d in all_data:
        solver = d["solver"]
        sources = Counter(r.get("source_file", "") for r in d["results"])
        if len(sources) == 1:
            dataset = list(sources.keys())[0] or Path(d["_path"]).stem.replace("_results", "")
        else:
            # A result file covering several source files gets a table of its own
            dataset = "mixed: " + Path(d["_path"]).stem.replace("_results", "")
        by_dataset[dataset][solver] = d

    # Sort solvers within each dataset by preferred order
    def sort_solvers(sd: dict) -> dict:
        ordered = {s: sd[s] for s in SOLVER_ORDER if s in sd}
        ordered.update({s: sd[s] for s in sd if s not in ordered})
        return ordered

    for dataset, solver_data in by_dataset.items():
        print_dataset_table(dataset, sort_solvers(solver_data))


if __name__ == "__main__":
    main()
