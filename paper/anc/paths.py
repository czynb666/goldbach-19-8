"""Exact affine checks and small integer audits of the path argument. Run from codex."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import re


def solve(rows):
    """Unique intersection of four affine hyperplanes, if it exists."""
    a = [list(map(F, row)) for row in rows]
    for i in range(4):
        pivot = next((k for k in range(i, 4) if a[k][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(4):
            if k != i:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    return tuple(row[-1] for row in a)


def corners(sign):
    # Coordinates are (u,w,sigma,d), with each row giving c.x <= rhs.
    constraints = [
        (-1, 0, 0, 0, 0), (0, -1, 0, 0, 0), (1, 1, 0, 0, F(1, 20)),
        (0, 0, -1, 0, 0), (-1, 0, 1, 0, 0),
        (0, 0, 0, 1, 0), (0, -4, 0, -3, 0),
        (0, sign, -2*sign, 2*sign, 0),
    ]
    result = set()
    for rows in combinations(constraints, 4):
        point = solve(rows)
        if point is not None and all(sum(x*y for x,y in zip(point,row)) <= row[-1]
                                     for row in constraints):
            result.add(point)
    return result


def margins(point, e=F(0), pi=F(0), xi=F(0)):
    u,w,sigma,d = point
    a,g,r,nu = F(2,5)+d, F(4,5)-w, 1-u, F(6,5)+w
    b = 2-a
    lam = max(F(0), 2*d+w-2*sigma)
    m = nu-2*u+e+2*pi+xi
    H = 2*(u-e)+2*sigma-3*pi-xi+lam
    z = m+2*H
    assert z == nu+2*u+4*sigma-3*e-4*pi-xi+2*lam
    second = H-g/2+2*z-3*a-b
    assert second == -F(4,5)+6*u+10*sigma-8*e-11*pi-3*xi+5*lam+5*w/2-2*d
    assert 0 <= lam <= w and H <= F(1,5)-3*w and z <= F(3,2)-3*w
    if lam:
        assert z-4*a <= -F(2,5)+2*u+3*w
    else:
        assert z-4*a <= -F(2,5)+6*u+19*w/3
    assert z-r <= F(11,20)
    assert 2*z-b-2*a <= F(3,5)-6*w-d <= F(3,5)
    assert 2*H+F(3,5)-g-a <= -F(1,5)-11*w/3
    assert 2*H-d-g <= -F(2,5)-11*w/3
    assert z-F(6,5)-a <= -F(1,30)
    assert H-g/2+F(3,20) <= -F(1,20)-5*w/2
    assert second <= -F(4,5)+16*u+61*w/6 <= 16*(u+w-F(1,20))
    return {
        "one specified label": H+sigma-a,
        "rank 3": z-b,
        "small number of paths": z-4*a,
        "nonunit endpoint": 2*H+F(3,5)-g-a,
        "small reduced height": 2*H-d-g,
        "prescribed prime": z-F(6,5)-a,
        "rank 1 in row sum": H-g/2+(z-F(6,5))/2,
        "rank 2 in row sum": second
    }


def check_arithmetic():
    left, right = corners(1), corners(-1)
    assert left and right
    print("Rational polytope vertices in the two lambda regions", len(left), len(right))
    results = {}
    for point in sorted(left | right):
        base = margins(point)
        for k in range(3):
            direction = [F(0)]*3
            direction[k] = F(1)
            shifted = margins(point,*direction)
            assert all(shifted[name] <= base[name] for name in base)
        results[point] = base
    for name in next(iter(results.values())):
        maximum = max(row[name] for row in results.values())
        print(f"maximum exponent for {name} = {maximum}")
        if name == "rank 2 in row sum":
            assert maximum == 0
            equality = [c for c, row in results.items() if row[name] == 0]
            assert equality == [(F(1,20),0,F(1,20),0)]
        else:
            assert maximum < 0


def check_rotations():
    # All overlaps up to renaming the four left labels and all new right labels.
    labels = (2,3,5,7,11,13,17,19)
    s,t,l,f = labels[:4]
    count = Counter()
    for a,b,c,d in permutations(labels,4):
        if gcd(s*l,a*c) > 1 or gcd(t*f,b*d) > 1:
            continue
        assert gcd(t*a,s*b) == gcd(l*d,f*c) == 1
        repeats = (t == a or s == b or l == d or f == c)
        count[repeats] += 1
    assert count[True] and count[False]
    print("Rotation tests without / with repeated prime in a rotated product",
          count[False], count[True])


def check_integer_paths():
    # Start with an exact equation U hx - V hy = q J, allowing nonunits.
    reduced = bad = negative = 0
    for s,t,l,f in permutations((2,3,5,7,11),4):
        U,V = s*l,t*f
        for q in range(1,41):
            for hx, hy in product(range(q), repeat=2):
                lhs = U*hx - V*hy
                if lhs % q or gcd(q,hx,hy) != 1:
                    continue
                J = lhs//q
                if gcd(q,hx) != 1 or gcd(q,hy) != 1:
                    assert V % gcd(q,hx) == U % gcd(q,hy) == 0
                    bad += 1
                    continue
                assert gcd(q,U*V) == 1
                reduced += 1
                for k in (-1,0,1):
                    j1 = (J*pow(l,-1,t)) % t + t*k
                    j2 = (J-l*j1)//t
                    assert J == l*j1+t*j2
                    assert (s*hx-q*j1) % t == (f*hy+q*j2) % l == 0
                    hz = (s*hx-q*j1)//t
                    assert hz == (f*hy+q*j2)//l
                    assert gcd(hz,q) == 1
                    negative += int(j1 < 0 or j2 < 0)
    print("Endpoint equations reduced / nonunit / cases with negative edge integers",
          reduced, bad, negative)
    assert reduced and bad and negative


def check_irregular_rows():
    labels = (5,7,11,13,17,19)
    totals = Counter()
    for q in (8,9,12,16,23,27,35):
        vertices = [i for i in range(q) if gcd(i,q) == 1]
        out = {x:set() for x in vertices}
        for x in vertices:
            for s,t in permutations(labels,2):
                if gcd(q,s*t) != 1:
                    continue
                z = (x*s*pow(t,-1,q)) % q
                if (x+z+s+t+x*z) % 5:
                    out[x].add((z,s,t))
                    out[z].add((x,t,s))
        degrees = {x:len(out[x]) for x in vertices}
        totals["irregular"] += int(len(set(degrees.values())) > 1)
        allpaths, selected = defaultdict(set), defaultdict(set)
        for x in vertices:
            for z,s,t in out[x]:
                for y,l,f in out[z]:
                    if gcd(s*l,t*f) != 1:
                        continue
                    p = (x,z,y,s,t,l,f)
                    allpaths[x,y].add(p)
                    if len({s,t,l,f}) == 4 and (x+y) % 3:
                        selected[x,y].add(p)
        cap = max(map(len,allpaths.values()))
        through = Counter()
        rotations = defaultdict(set)
        candidates = []
        for (x,y), paths in selected.items():
            def allowed(p, p2):
                _,_,_,s,t,l,f = p
                _,_,_,a,b,c,d = p2
                det = s*l*b*d-a*c*t*f
                assert det % q == 0
                common = gcd(s*l,a*c)*gcd(t*f,b*d)
                assert det % (q*common) == 0
                return common == 1
            partners = {p:[p2 for p2 in paths if allowed(p,p2)] for p in paths}
            if min(map(len,partners.values())) < 2:
                continue
            candidates.append(min(map(len,partners.values())))
            for p,others in partners.items():
                _,z,_,s,t,l,f = p
                through[z] += 1
                for _,v,_,a,b,c,d in others:
                    r1,r2 = (z,x,v,t,s,a,b),(z,y,v,l,f,d,c)
                    assert r1 in allpaths[z,v] and r2 in allpaths[z,v]
                    assert (r1,r2) not in rotations[z]
                    rotations[z].add((r1,r2))
                    totals["diagonal"] += int(z == v or x == y)
        if candidates:
            D = min(candidates)
            for z in vertices:
                assert through[z] <= degrees[z]**2
                assert D*through[z] <= len(rotations[z]) <= len(vertices)*cap**2
            E = sum(degrees.values())
            assert D*sum(through.values())**2 <= len(vertices)*cap**2*E**2
            totals["cases"] += 1
            totals["paths"] += sum(through.values())
            totals["paired"] += sum(map(len,rotations.values()))
    print("Finite rows and path rotations", dict(totals))
    assert totals["irregular"] >= 3 and totals["cases"] >= 3 and totals["diagonal"] > 0


def check_source():
    path = (Path(__file__).resolve().parents[1] / "src/paths.tex")
    src = path.read_text(encoding="ascii")
    assert ";" not in src and r"\tag" not in src
    labels = re.findall(r"\\label\{([^}]+)\}",src)
    assert len(labels) == len(set(labels))
    assert {"e-rows", "e-conclusion"} <= set(labels)
    assert all(label.startswith("e-") for label in labels)
    available = set(labels) | set(re.findall(r"\\label\{([^}]+)\}",
                                  (Path(__file__).resolve().parents[1] / "src/graph.tex").read_text()))
    grouping = path.with_name("grouping.tex").read_text(encoding="ascii")
    assert grouping.count(r"\label{b-group}") == 1
    assert r"\ref{b-group}" in src
    available.add("b-group")
    grid = path.with_name("grid.tex").read_text(encoding="ascii")
    assert grid.count(r"\label{a-observations}") == 1
    assert r"\ref{a-observations}" in src
    available.add("a-observations")
    assert set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}",src)) <= available
    stack = []
    for match in re.finditer(r"\\(begin|end)\{([^}]+)\}",src):
        how, name = match.groups()
        if how == "begin":
            stack.append(name)
        else:
            assert stack.pop() == name
    assert not stack
    assert src.count(r"\(") == src.count(r"\)")
    assert src.count(r"\[") == src.count(r"\]")
    depth = 0
    for mark in re.findall(r"(?<!\\)[{}]",src):
        depth += 1 if mark == "{" else -1
        assert depth >= 0
    assert depth == 0
    print("ASCII, braces, environments, references, labels checked", len(labels))


if __name__ == "__main__":
    check_arithmetic()
    check_rotations()
    check_integer_paths()
    check_irregular_rows()
    check_source()
    print("All local checks passed.")
