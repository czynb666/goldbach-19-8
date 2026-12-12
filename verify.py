#!/usr/bin/env python3
"""Reproduce finite checks. Use --paper to rebuild the manuscript with pdfLaTeX."""
import argparse
import collections
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"


def sources():
    dependency = ROOT / "lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean"
    expected = "cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4"
    if hashlib.sha256(dependency.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Upstream dependency differs from pinned copy in {dependency}")
    tex = "\n".join(path.read_text(encoding="ascii") for path in PAPER.rglob("*.tex"))
    items = collections.Counter(re.findall(r"\\bibitem\{([^}]+)\}", tex))
    cited = {key.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
             for key in group.split(",")}
    duplicates = [k for k, v in items.items() if v != 1]
    if not items or duplicates or set(items) != cited:
        raise SystemExit(f"Duplicate {duplicates}, missing {cited-set(items)}, unused {set(items)-cited}")
    with (PAPER / "anc/references.tsv").open(encoding="utf-8", newline="") as table:
        rows = list(csv.DictReader(table, delimiter="\t"))
    if [r["citation_key"] for r in rows] != list(items):
        raise SystemExit("Bibliography and source index differ in content or order")
    if [int(r["number"]) for r in rows] != list(range(1, len(items) + 1)):
        raise SystemExit("Incorrect numbering in the source index")
    urls = {r["publication_or_record"].lower() for r in rows}
    if len(urls) != len(items) or not all(r["relevance"] and r["checked_source"] for r in rows):
        raise SystemExit("Duplicate publication links or missing source notes")
    print(f"Matched all {len(items)} bibliography entries to citations in the text.", flush=True)


def finite(directory, count):
    paths = sorted(directory.glob("*.py"))
    if len(paths) != count:
        raise SystemExit(f"Expected {count} checks in {directory}")
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    for path in paths:
        print("###", path.relative_to(ROOT), flush=True)
        subprocess.run([sys.executable, str(path)], check=True, cwd=ROOT, env=env)


def build():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "paper"
        shutil.copytree(PAPER, work, ignore=shutil.ignore_patterns("*.pdf", "*.aux", "*.log", "*.out"))
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797033600")
        for _ in range(3):
            proc = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                   "-interaction=nonstopmode", "-file-line-error", "main.tex"],
                                  cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            log = proc.stdout.decode(errors="replace")
            if proc.returncode:
                raise SystemExit(log[-2400:])
        errors = [s for s in log.splitlines()
                  if re.search("undefined|multiply defined|Overfull|Rerun to get", s, re.I)]
        if errors:
            raise SystemExit("\n".join(errors))
        destination = ROOT / "build" / "goldbach-19-8.pdf"
        destination.parent.mkdir(exist_ok=True)
        shutil.copyfile(work / "main.pdf", destination)
        print(next(s for s in log.splitlines() if "Output written" in s))
        print("Rebuilt PDF at", destination.relative_to(ROOT))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", action="store_true", help="also rebuild the paper")
    parser.add_argument("--stress", action="store_true", help="run the eleven additional stress tests")
    args = parser.parse_args()
    sources()
    finite(PAPER / "anc", 6)
    if args.stress:
        finite(ROOT / "verification/stress", 11)
    if args.paper:
        build()
