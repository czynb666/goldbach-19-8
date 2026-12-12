#!/usr/bin/env python3
"""Replay the compiled dependencies of CombinedAudit.paper_bounds_of_grh.
Run from lean/ under lake env, after building Goldbach19. Outputs stay in .lake/.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = "CombinedAudit.paper_bounds_of_grh"
ROOT_NAME = tuple(ROOT.split("."))
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MANIFEST = Path(__file__).resolve().parent / "lean" / "grh-targets.txt"
ENV = dict(os.environ, LEAN_NUM_THREADS="2", CHAIN_AUDIT_ROOT=ROOT, STATEMENT_MODE="grh")
CHECKERS = {"leanchecker": "--from-export", "leanchecker-paranoid": "--from-export",
            "nanoda": None, "lean4lean": "--import"}
base = Path(".lake") / "replay"
file = base / "proofs.ndjson"


def chain(text, targets):
    """Keep export literals in order; match kernel names by typed components."""
    expected, edges, argv = {}, {}, []
    private = upstream = 0
    summary = None
    for line in text.splitlines():
        if line.startswith("CHAIN_OK\t"):
            if summary is not None:
                raise ValueError("Duplicate CHAIN_OK")
            summary = json.loads(line.split("\t", 1)[1])
        elif line.startswith(("CHAIN_THM\t", "CHAIN_DECL\t")):
            tag, literal, owner, payload = line.split("\t", 3)
            row = json.loads(payload)
            name = tuple(row["parts"])
            if (summary is not None or not name or name in expected or literal in edges
                    or not literal or literal.startswith("-") or owner not in row["modules"]
                    or any(not (type(p) is str or (type(p) is int and p >= 0)) for p in name)
                    or (tag == "CHAIN_THM") != (row["kind"] == "thm")
                    or row["private"] is not (name[0] == "_private")
                    or not set(row["axioms"]).issubset(AXIOMS)):
                raise ValueError(f"Invalid or duplicate chain declaration: {literal}")
            if literal == ROOT and (name != ROOT_NAME or sorted(row["axioms"]) != sorted(AXIOMS)):
                raise ValueError("Wrong root name or axioms")
            expected[name] = row["kind"]
            edges[literal] = set(row["type"] + row["value"] + row["related"])
            if tag == "CHAIN_THM":
                argv.append(literal)
                private += row["private"]
                upstream += owner.split(".")[0] == "Conjectures"
    if not summary or summary["root"] != ROOT or sorted(summary["axioms"]) != sorted(AXIOMS):
        raise ValueError("Missing CHAIN_OK or wrong root or logical axioms")
    if (argv != targets or ROOT not in argv or summary["targets"] != len(argv)
            or (len(argv), len(expected), private, upstream, summary["closure"]) != (1871, 2305, 456, 334, 76780)
            or summary["local"] != len(expected) or summary["privateTargets"] != private
            or summary["conjecturesTargets"] != upstream):
        raise ValueError("Compiled theorem order or counts disagree with the release inventory")
    seen, todo = set(), [ROOT]
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(edges[node] - seen)
    if seen != set(edges):
        raise ValueError("Unreachable declarations in chain")
    print("CHAIN_OK", json.dumps(summary, sort_keys=True), sep="\t", flush=True)
    return expected


def inspect(check):
    result = subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                             "--tstack=131072", f"checks/{check}.lean"], env=ENV,
                            stdout=subprocess.PIPE, encoding="utf-8")
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as data:
        for b in iter(lambda: data.read(1024 * 1024), b""):
            sha.update(b)
    return sha.hexdigest()


def run(name, args, output=subprocess.PIPE):
    exe = shutil.which(args[0])
    if not exe:
        raise SystemExit("Missing program " + args[0])
    print(name, "executable sha256", digest(Path(exe)), flush=True)
    p = subprocess.run([exe, *args[1:]], env=ENV, stdout=output,
                       stderr=subprocess.STDOUT if output == subprocess.PIPE else None)
    print(f"{name}   exit {p.returncode}", flush=True)
    return p


def inventory(path, expected, negative=None):
    """Inspect the names and declaration records in leanexport v3.1.0 output."""
    names = {0: ()}
    axioms = set()
    found = {}
    counts = Counter()
    kinds = {"def", "thm", "axiom", "opaque", "quot"}
    block = {b"inductive", b"in", b"meta"} | {k.encode() for k in kinds}
    records = 0
    changed = 0

    def register(n, kind):
        if n in found:
            raise ValueError(f"Duplicate declaration {n}")
        found[n] = kind

    with path.open("rb") as f:
        for i, raw in enumerate(f, 1):
            if i == 1 and not raw.startswith(b'{"meta":'):
                raise ValueError("Missing export metadata")
            if raw.split(b'"', 2)[1] not in block:
                if negative is not None:
                    negative.write(raw)
                continue
            row = json.loads(raw)
            if "meta" in row:
                meta = row["meta"]
                if i != 1 or meta["format"]["version"] != "3.1.0" or meta["lean"]["version"] != "4.36.0":
                    raise ValueError("Unexpected export version")
                print("Lean", meta["lean"]["version"], "export format", meta["format"]["version"])
            elif "in" in row:
                if row["in"] in names:
                    raise ValueError("Duplicate name index")
                part = row.get("str", row.get("num"))
                names[row["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
            elif "inductive" in row:
                for k, elems in row["inductive"].items():
                    counts[k] += len(elems)
                    for elem in elems:
                        register(names[elem["name"]], k)
                counts["blocks"] += 1
                records += 1
            else:
                k, = row
                info = row[k]
                n = names[info["name"]]
                register(n, k)
                counts[k] += 1
                records += 1
                if k == "axiom":
                    axioms.add(n)
                if k in {"thm", "def", "opaque"} and "value" not in info:
                    raise ValueError(f"Missing value for {n}")
                if negative is not None and n == ROOT_NAME:
                    # The proposition itself cannot serve as its own proof.
                    if k != "thm" or info["value"] == info["type"]:
                        raise ValueError("Test requires a distinct theorem value")
                    info["value"] = info["type"]
                    raw = (json.dumps(row, separators=(",", ":")) + "\n").encode()
                    changed += 1
            if negative is not None:
                negative.write(raw)
    missing = [name for name, kind in expected.items() if found.get(name) != kind]
    if missing:
        raise ValueError(f"Missing or wrong declaration kind: {missing[:5]}")
    if axioms != {tuple(a.split(".")) for a in AXIOMS} or counts["quot"] != 4:
        raise ValueError(f"Unexpected axioms or quotient package: {axioms}, {counts['quot']}")
    if negative is not None and changed != 1:
        raise ValueError(f"Expected one altered proof, got {changed}")
    print("Matched by name and kind", len(expected), "including", Counter(expected.values())["thm"], "theorems")
    print("Axioms", ", ".join(AXIOMS))
    print("Declaration records", records, "including", counts["quot"], "quotient records")
    print("Kinds", json.dumps(dict(counts), sort_keys=True))
    expanded = records - counts["blocks"] + sum(counts[k] for k in ("types", "ctors", "recs"))
    print("Declarations after expanding inductive blocks", expanded)
    return records, expanded


def rejection(text):
    exact = f"(kernel) declaration type mismatch, '{ROOT}' has type"
    return next((line for line in text.splitlines() if line.rstrip().endswith(exact)), None)


def replay(mode):
    targets = MANIFEST.read_text(encoding="utf-8").splitlines()
    reports = [s for s in inspect("ChainAuditStatement").splitlines() if s.startswith("STATEMENT OK")]
    if reports != [f"STATEMENT OK mode=grh target={ROOT}"]:
        raise SystemExit("Missing GRH statement confirmation")
    print(reports[0], flush=True)
    expected = chain(inspect("ChainAudit"), targets)
    base.mkdir(parents=True, exist_ok=True)
    if mode in ("all", "export"):
        tmp = file.with_suffix(".tmp")
        with tmp.open("wb") as f:
            run("export", ["leanexport", "Goldbach19", "--", *targets], output=f).check_returncode()
        if tmp.stat().st_size == 0:
            raise SystemExit("Empty export")
        tmp.replace(file)
        print("File bytes", file.stat().st_size)
    if not file.is_file():
        raise SystemExit("Run export first")
    original = digest(file)
    print("Export sha256", original, flush=True)
    if mode == "export":
        return
    if mode == "negative":
        copy = base / "invalid.ndjson"
        with copy.open("wb") as dest:
            inventory(file, expected, dest)
        altered = digest(copy)
        print("Changed one proof:", ROOT, "invalid sha256", altered, flush=True)
        for program in ("leanchecker-paranoid", "lean4lean"):
            result = run(program + " negative control", [program, CHECKERS[program], str(copy)])
            text = result.stdout.decode("utf-8")
            message = rejection(text)
            if "PANIC" in text:
                print("The checker also emitted a PANIC diagnostic while printing the error.")
            if result.returncode != 1 or not message:
                raise SystemExit("Rejection of the intended theorem was not established")
            print(message)
            if digest(copy) != altered or digest(file) != original:
                raise SystemExit("Export changed during the negative control")
        print("Both negative controls rejected the designated proof.")
        return
    records, expanded = inventory(file, expected)
    if mode == "inventory":
        return
    if mode in ("all", "nanoda"):
        cfg = base / "nanoda.json"
        cfg.write_text(json.dumps({
            "export_file_path": str(file),
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True, "num_threads": 2,
            "nat_extension": True, "string_extension": True,
            "pp_to_stdout": True, "print_success_message": True,
        }, indent=2) + "\n")
    for name in CHECKERS if mode == "all" else [mode]:
        args = ["nanoda_bin", str(cfg)] if name == "nanoda" else [name, CHECKERS[name], str(file)]
        result = run(name, args)
        text = result.stdout.decode("utf-8")
        print(text)
        result.check_returncode()
        success = {"nanoda": f"Checked {expanded} declarations with no errors",
                   "lean4lean": f"checked {records - 3} declarations"}.get(
                       name, "Lean default kernel accepts the solution")
        if success not in text.splitlines() or digest(file) != original:
            raise SystemExit(f"Unconfirmed acceptance or modified export: {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["negative", "export", "inventory", *CHECKERS, "all"],
                        default="all", nargs="?")
    replay(parser.parse_args().mode)
