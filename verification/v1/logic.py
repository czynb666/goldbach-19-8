"""Read the complete v1.0.0 archive and test its interfaces without running Lean.

Run with Python 3, specifying the path to the v1.0.0 complete ZIP.
All calculations except the independent complex exponential check are exact.
"""
import cmath
import hashlib
import re
import sys
import zipfile
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path


def static_audit():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the path to the v1.0.0 complete ZIP file")
    archive = Path(sys.argv[1])
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert digest == "4b9fd761ed9e4a44987e4175daba9d3c877e634d18f8bc95c9824b3c09bab080"
    with zipfile.ZipFile(archive) as z:
        files = {x.split("/", 1)[1]: z.read(x) for x in z.namelist() if not x.endswith("/")}
    print("ZIP", digest, "members", len(files))
    src = {k: v.decode() for k, v in files.items() if k.endswith((".lean", ".lean.in", ".log"))}
    base = "lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean"
    assert hashlib.sha256(files[base]).hexdigest() == (
        "cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4")
    assert src["lean/Goldbach19.lean"].endswith(src["lean/checks/combined.lean.in"])
    assert not any(re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|opaque)\b", v)
                   for k, v in src.items() if k.endswith((".lean", ".lean.in")))
    prefixes = {"GoldbachTransfer": "Goldbach19.", "GraphBounds": "Goldbach19.GraphBounds.",
                "EndpointPowers": "Goldbach19.EndpointPowers.Params.", "PathArithmetic": "PathArithmetic."}
    def public_names(file, prefix):
        return {prefix + n for n in re.findall(r"^(?:theorem|lemma) (\w+)", src[file], re.M)}

    def report(file):
        matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", src["verification/lean/" + file + ".log"])
        assert all(set(names.split(", ")) <= {"Classical.choice", "propext", "Quot.sound"} for _, names in matches)
        assert len({name for name, _ in matches}) == len(matches)
        return dict(matches)

    modules = set()
    for mod, prefix in prefixes.items():
        names = public_names("lean/Goldbach19/" + mod + ".lean", prefix)
        template = src["lean/checks/" + mod + ".lean.in"]
        for command in ("#check", "#print axioms"):
            assert names == set(re.findall("^" + command + r" (\S+)", template, re.M))
        modules.update(names)
        print(mod, len(names))
    ax, build, root = report("axioms"), report("build"), report("integration")
    assert modules == ax.keys()
    assert build.items() <= ax.items()
    assert public_names("lean/Goldbach19.lean", "CombinedAudit.") == root.keys()
    print("axioms", len(ax), "build reports", len(build), "integration", len(root))


def prime_divs(q):
    return [p for p in range(2, q + 1)
            if q % p == 0 and all(p % d for d in range(2, isqrt(p) + 1))]


def mu(q):
    ps = prime_divs(q)
    return (-1) ** len(ps) if prod(ps) == q else 0


def series():
    count = 0
    for q in range(1, 97):
        units = [a for a in range(q) if gcd(a, q) == 1]
        ps = prime_divs(q)
        for n in range(1, 37):
            cq = sum(d * mu(q // d) for d in range(1, q + 1) if gcd(q, n) % d == 0)
            for sign in (1, -1):
                direct = sum(cmath.exp(sign * 1j * cmath.tau * (a * n % q) / q) for a in units)
                assert abs(direct - cq) < 1e-10
            term = F(cq * mu(q) ** 2, len(units) ** 2)
            expected = prod(F(1, p - 1) if n % p == 0 else F(-1, (p - 1) ** 2) for p in ps)
            assert term == (expected if prod(ps) == q else 0)
            count += 1
    print("both signs and normalization, n=1..36 q=1..96", count)


def exception_tests():
    # Artificial choices exercise nonempty exception sets even at very small X.
    cases, odd, equal, fresh = 0, 0, 0, 0
    for bits in product((0, 1), repeat=11):
        primes = {p for p, keep in enumerate(bits, 2) if keep}
        sums = {a + b for a in primes for b in primes}
        lean = {n for n in range(27) if n >= 4 and n % 2 == 0 and
                not any(p in primes and n - p in primes for p in range(n + 1))}
        assert lean == set(range(4, 27, 2)) - sums
        equal += bool((sums - {a + b for a in primes for b in primes if a != b}) & set(range(4, 27, 2)))
        for X in range(1, 27):
            Y = X // 2
            new = {n for n in lean if Y < n <= X}
            assert new == {n for n in lean if Y < n <= 2 * Y}
            assert all(F(n, 2) - F(n, 4) >= F(X, 8) for n in new)
            fresh += bool(new)
            odd += bool(new) and X % 2
            cases += 1
    print("artificial prime sets and X", cases, "nonempty fresh", fresh,
          "with odd X", odd, "sets needing repeated summands", equal)
    assert 5 > 2 * (5 // 2)  # A parity-free exceptional predicate could lose 5.


def adversarial_row():
    # Leaves x_i,y_j and one middle z. Use two labelled paths via z for each x_i,y_j.
    # The same four labels of each choice are used at each pair of leaves.
    first, second = (67, 71, 73, 79), (83, 89, 97, 101)
    assert all(prime_divs(p) == [p] for p in first + second)
    def separated(p):
        return not ({p[0], p[2]} & {p[1], p[3]})

    def compatible(p, q):
        return all(a != b for a, b in zip(p, q))

    p = first
    q = p[2:] + p[:2]
    assert compatible(p, q) and gcd(p[0] * p[2], q[0] * q[2]) > 1
    assert all(separated(p) for p in (first, second))
    assert all(sum(compatible(p, q) for q in (first, second)) == 1 for p in (first, second))
    back = lambda edge: edge[::-1]
    # Each leaf has two out-edges directed toward z.
    per_leaf = []
    for edges in ((first[:2], second[:2]), (back(first[2:]), back(second[2:]))):
        per_leaf.append(sum(separated(back(e) + f) for e, f in product(edges, repeat=2)))
    r = 256
    vertices, edge_count, assigned = 2 * r + 1, 8 * r, 2 * r ** 2
    D, selected_cap, full_cap = 1, 2, sum(per_leaf) * r
    assert full_cap == 4 * r  # all other endpoints have at most four paths
    lhs = D * assigned ** 2
    rhs = lambda cap: vertices * cap ** 2 * edge_count ** 2
    assert rhs(selected_cap) < lhs <= rhs(full_cap)
    print("star test selected-only RHS < LHS <= full-row RHS",
          rhs(selected_cap), lhs, rhs(full_cap))


def excess():
    for h in (F(0), F(1, 100), F(1, 10**6), F(1, 10**25)):
        u = sigma = F(1, 20) - h
        a, b, g, nu = F(2, 5), F(8, 5), F(4, 5), F(6, 5)
        H, m = 2 * u + 2 * sigma, nu - 2 * u
        z = t = m + 2 * H
        vtx, edge, paths = m, m + 2 * a - H, m + 4 * a - 2 * H
        assert paths == 2 * vtx + 4 * a - z and F(6, 5) <= t <= z
        row_rhs = edge + (t - g) / 2 + 4 * a - t - (4 * a - z) / 2 + max(0, 2 * t - a - (b + 2 * a))
        assert paths - row_rhs == 16 * h
        assert nu - u - 2 + 4 * (F(3, 2) - F(1, 10)) == F(19, 4) + h
        print("excess", h, "failure of hR by", paths - row_rhs)


if __name__ == "__main__":
    static_audit()
    series()
    exception_tests()
    adversarial_row()
    excess()
