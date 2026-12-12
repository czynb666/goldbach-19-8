"""Check the archived files, or search them as text. Uses only the standard library."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import sys
import unicodedata

BASE = Path(__file__).resolve().parent


def records(name):
    with (BASE / name).open(encoding="utf-8") as f:
        for line in f:
            yield json.loads(line)


def require(ok, what):
    if not ok:
        raise ValueError(what)


def files():
    for f in BASE.rglob("*"):
        if "__pycache__" in f.parts:
            continue
        require(not f.is_symlink(), f)
        if f.is_file():
            yield f.relative_to(BASE).as_posix()


def check():
    current = set(files())
    sums = {}
    for line in (BASE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        require(name in current and name not in sums, name)
        require(hashlib.sha256((BASE / name).read_bytes()).hexdigest() == h, name)
        sums[name] = h
    require(set(sums) == current - {"SHA256SUMS"}, "Unexpected or missing files")
    indexed = set()
    kinds = collections.Counter()
    for item in records("catalog.jsonl"):
        name = item["path"]
        require(name.startswith("notes/") and name not in indexed, name)
        require(item["sha256"] == sums[name], name)
        require(item["size"] == (BASE / name).stat().st_size, name)
        indexed.add(name)
        kinds[item["kind"]] += 1
    require(indexed == {s for s in current if s.startswith("notes/")}, "Index coverage")
    ids, pairs, replies = set(), 0, 0
    for item in records("exchanges.jsonl"):
        key = item["id"]
        require(key not in ids, key)
        ids.add(key)
        child = item["child"]
        parent = "Lead" if "." not in child else child.split(".")[0]
        require(item["parent"] == parent, key)
        page = "exchanges/" + child + ".md"
        require(page in current, page)
        body = (BASE / page).read_text(encoding="utf-8")
        require("\n## " + key + "\n" in body, key)
        require(all(v and v in body for v in item["answers"]), key)
        source, task, note = item["task_source"], item["assignment"], item["task_file"]
        require(source in ("brief", "dispatch", "none"), key)
        require((source == "brief") == bool(note), key)
        require((source == "dispatch") == bool(task), key)
        require(not note or (note in indexed and note in body), key)
        require(not task or task in body, key)
        require(source != "none" or item["answers"], key)
        pairs += int(source != "none" and bool(item["answers"]))
        replies += len(item["answers"])
    print(f"Verified {len(sums)} file hashes and {len(indexed)} catalog entries.")
    print(dict(kinds))
    print(f"{len(ids)} entries, {pairs} with both sides, {replies} response excerpts.")


def normal(s):
    return unicodedata.normalize("NFKC", s).casefold()


def find(args):
    terms = [normal(q) for q in args.terms]
    count = 0
    for name in sorted(files()):
        if not name.startswith(("notes/", "guides/", "exchanges/")):
            continue
        if args.path and normal(args.path) not in normal(name):
            continue
        text = (BASE / name).read_text(encoding="utf-8")
        for i, line in enumerate(text.splitlines(), 1):
            record = normal(line)
            if all(t in record for t in terms):
                pos = max(0, record.index(terms[0]) - 40)
                print(f"{name}:{i}  {line[pos:pos+170]}")
                count += 1
                if count >= args.limit:
                    return
    if not count:
        print("No matching line.", file=sys.stderr)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    cmd = ap.add_subparsers(dest="cmd", required=True)
    cmd.add_parser("check")
    search = cmd.add_parser("find", help="All terms must occur on the same line.")
    search.add_argument("terms", nargs="+")
    search.add_argument("--path")
    search.add_argument("--limit", type=int, default=25)
    args = ap.parse_args()
    if args.cmd == "check":
        check()
    else:
        if args.limit < 1:
            ap.error("--limit must be positive")
        find(args)
