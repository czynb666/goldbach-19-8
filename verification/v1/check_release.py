"""Compare the three downloaded v1.0.0 files, using only the standard library."""
import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
STEM = "goldbach-19-8"


def check(folder):
    for entry in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, filename = entry.split()
        actual = sha256((folder / filename).read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit(f"Hash mismatch for {filename}")
        print(f"{filename}  SHA-256 matches")
    with ZipFile(folder / f"{STEM}-complete.zip") as repo, ZipFile(folder / f"{STEM}-source.zip") as src:
        for z in (repo, src):
            if z.testzip() or len(z.namelist()) != len(set(z.namelist())):
                raise SystemExit(f"Invalid archive {z.filename}")
        prefix = f"{STEM}/paper/"
        pdf = f"{STEM}.pdf"
        if repo.read(prefix + pdf) != (folder / pdf).read_bytes():
            raise SystemExit("Archived PDF differs from standalone PDF")
        paths = {n[len(prefix):]: n for n in repo.namelist()
                 if n.startswith(prefix) and not n.endswith("/") and n != prefix + pdf}
        paths.update({"anc/" + Path(n).name: n for n in repo.namelist()
                      if n.startswith(STEM + "/verification/") and n.endswith(".log")})
        if set(paths) != set(src.namelist()):
            raise SystemExit("Source archive has a different file inventory")
        for key, name in sorted(paths.items()):
            if repo.read(name) != src.read(key):
                raise SystemExit("Different contents for " + key)
        print(f"Standalone PDF and all {len(paths)} source members match the complete archive.")
        reports = set()
        for name in ("axioms", "integration"):
            log = repo.read(f"{STEM}/verification/lean/{name}.log").decode()
            reports.update(line for line in log.splitlines() if "depends on axioms:" in line)
        output = (HERE / "axioms.log").read_text().splitlines()
        if set(output) != reports or len(output) != len(reports):
            raise SystemExit("The independent Lean inspection differs from the release logs")
        print(f"All {len(output)} axiom reports match the separate Lean rebuild.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the PDF and two ZIPs")
    check(parser.parse_args().directory)
