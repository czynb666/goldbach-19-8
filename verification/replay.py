#!/usr/bin/env python3
"""Replay a fixed list of Lean declarations with the tools on the Lean PATH.
Run from lean/ under lake env, after building Goldbach19. Outputs stay in .lake/.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

base = Path(".lake") / "replay"
base.mkdir(parents=True, exist_ok=True)
file = base / "proofs.ndjson"
targets = re.findall(r"^#print axioms (\S+)$", Path("checks/AuditCurrent.lean").read_text(), re.M)
if not targets or len(set(targets)) != len(targets):
    raise SystemExit("Empty or duplicate inspection targets")


def source_targets():
    """Cross-check this project's explicit theorem and lemma lines, not generated names."""
    declared = set()
    for src in [Path("Goldbach19.lean"), *sorted(Path("Goldbach19").glob("*.lean"))]:
        namespace = []
        for line in src.read_text().splitlines():
            start = re.fullmatch(r"namespace (\S+)", line)
            end = re.fullmatch(r"end (\S+)", line)
            theorem = re.match(r"^(?:lemma|theorem) (\S+)", line)
            if start:
                namespace.append(start[1])
            elif end:
                if not namespace or namespace.pop() != end[1]:
                    raise ValueError(f"Unexpected namespace ending in {src}")
            elif theorem:
                name = ".".join([*namespace, theorem[1]])
                if name in declared:
                    raise ValueError(f"Duplicate {name}")
                declared.add(name)
        if namespace:
            raise ValueError(f"Unclosed namespace in {src}")
    if declared != set(targets):
        raise ValueError(f"Source and target list disagree: {declared ^ set(targets)}")
    return declared


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as data:
        for b in iter(lambda: data.read(1024 * 1024), b""):
            sha.update(b)
    return sha.hexdigest()


def run(name, args, output=None):
    exe = shutil.which(args[0])
    if not exe:
        raise SystemExit("Missing program " + args[0])
    print(f"{name}   {len(targets)} targets   executable sha256 {digest(Path(exe))}", flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    p = subprocess.run([exe, *args[1:]], env=env, stdout=output)
    print(f"{name}   exit {p.returncode}", flush=True)
    p.check_returncode()


def inventory(path, negative=None):
    """Inspect the names and declaration records in leanexport v3.1.0 output."""
    names = {0: ()}
    axioms = set()
    found = set()
    requested = {tuple(t.split(".")) for t in targets}
    counts = Counter()
    kinds = {"def", "thm", "axiom", "opaque", "quot"}
    block = {b"inductive", b"in", b"meta"} | {k.encode() for k in kinds}
    records = 0
    changed = 0
    test_target = tuple("Goldbach19.ExtendedModel.exceptionalCount_of_three_moments".split("."))

    with path.open("rb") as f:
        for raw in f:
            if raw.split(b'"', 2)[1] not in block:
                if negative is not None:
                    negative.write(raw)
                continue
            row = json.loads(raw)
            if "meta" in row:
                meta = row["meta"]
                if meta["format"]["version"] != "3.1.0":
                    raise ValueError("Unexpected export version")
                print("Lean", meta["lean"]["version"], "export format", meta["format"]["version"])
            elif "in" in row:
                part = row.get("str", row.get("num"))
                names[row["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
            elif "inductive" in row:
                for k, elems in row["inductive"].items():
                    counts[k] += len(elems)
                counts["blocks"] += 1
                records += 1
            else:
                k, = row
                info = row[k]
                n = names[info["name"]]
                counts[k] += 1
                records += 1
                if k == "axiom":
                    axioms.add(".".join(n))
                if k in {"thm", "def", "opaque"} and "value" not in info:
                    raise ValueError(f"Missing value for {n}")
                if n in requested:
                    if k != "thm" or n in found:
                        raise ValueError(f"Unexpected declaration for {n}")
                    found.add(n)
                    if negative is not None and n == test_target:
                        # The type is a proposition and cannot prove itself.
                        # Change only the proof field in a disposable copy.
                        if info["value"] == info["type"]:
                            raise ValueError("Test requires a distinct value")
                        info["value"] = info["type"]
                        raw = (json.dumps(row, separators=(",", ":")) + "\n").encode()
                        changed += 1
            if negative is not None:
                negative.write(raw)
    if found != requested:
        raise ValueError(f"Missing theorems {requested - found}")
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"Unexpected axioms {sorted(axioms)}")
    if negative is not None and changed != 1:
        raise ValueError(f"Expected one altered proof, got {changed}")
    print("Requested theorem records found", len(found))
    print("Axioms", ", ".join(sorted(axioms)))
    print("Declaration records", records, "including", counts["quot"], "quotient records")
    print("Kinds", json.dumps(dict(counts), sort_keys=True))
    expanded = records - counts["blocks"] + sum(counts[k] for k in ("types", "ctors", "recs"))
    print("Declarations after expanding inductive blocks", expanded)


def replay(mode):
    source_targets()
    if mode == "export":
        tmp = file.with_suffix(".tmp")
        with tmp.open("wb") as f:
            run(mode, ["leanexport", "Goldbach19", "--", *targets], output=f)
        if tmp.stat().st_size == 0:
            raise SystemExit("Empty export")
        tmp.replace(file)
        print("File bytes", file.stat().st_size)
        print("Export sha256", digest(file))
        return
    if not file.is_file():
        raise SystemExit("Run export first")
    if mode == "inventory":
        inventory(file)
        return
    if mode == "negative":
        copy = base / "invalid.ndjson"
        with copy.open("wb") as dest:
            inventory(file, dest)
        print("Changed one proof in", copy, flush=True)
        target = "Goldbach19.ExtendedModel.exceptionalCount_of_three_moments"
        for program, opt in [("leanchecker-paranoid", "--from-export"), ("lean4lean", "--import")]:
            result = subprocess.run([program, opt, str(copy)], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(program, "negative control exit", result.returncode)
            messages = [line for line in result.stdout.splitlines()
                        if target in line and "declaration type mismatch" in line]
            if "PANIC" in result.stdout:
                print("The checker also emitted a PANIC diagnostic while printing the error.")
            if result.returncode != 1 or not messages:
                raise SystemExit("Rejection of the intended theorem was not established")
            print(messages[0])
        print("Both negative controls rejected the designated proof.")
        return
    if mode == "nanoda":
        cfg = base / "nanoda.json"
        cfg.write_text(json.dumps({
            "export_file_path": str(file),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "num_threads": 2,
            "nat_extension": True, "string_extension": True,
            "pp_to_stdout": True, "print_success_message": True,
        }, indent=2) + "\n")
        run(mode, ["nanoda_bin", str(cfg)])
    elif mode == "lean4lean":
        run(mode, ["lean4lean", "--import", str(file)])
    else:
        run(mode, [mode, "--from-export", str(file)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["negative", "export", "inventory", "leanchecker", "leanchecker-paranoid",
                                       "lean4lean", "nanoda", "all"], default="all", nargs="?")
    selected = parser.parse_args().mode
    if selected == "all":
        for name in ["export", "inventory", "leanchecker", "leanchecker-paranoid", "nanoda", "lean4lean"]:
            replay(name)
    else:
        replay(selected)
