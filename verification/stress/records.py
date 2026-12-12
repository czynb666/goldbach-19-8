"""End-to-end finite test for record identity in sections 4 through 6.

Odd residues modulo q represent angles divided by q. They are cell
centres when B is an odd multiple of q/2. The incidence mask deliberately
introduces irregular degrees. No analytic lower bounds are assumed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import gcd

primes = (31, 37, 41, 43, 47, 53, 59, 61)


def dyad(n):
    return 1 << (n.bit_length() - 1)


def reverse(edge):
    x, z, s, t = edge
    return z, x, t, s


def products(path):
    (_, _, s, t), (_, _, l, f) = path
    return s*l, t*f


def nonunit_projection():
    # Isolate the CRT geometry, allowing first and second angles to have
    # different reduced denominators. All p2-1 lifts share one first angle.
    p1, p2 = primes[:2]
    reduced = 134
    q = reduced*p2
    hs = [1 + k*reduced for k in range(p2) if gcd(1 + k*reduced,q) == 1]
    x1 = {p2*h % q for h in hs}
    x2 = {p1*h % q for h in hs}
    assert len(x1) == 1 and len(x2) == len(hs) == p2-1
    y = {p1*i % q for i in x1}
    assert y == {p2*j % q for j in x2}
    ks = [(h*p1*p2 - min(y))//q for h in hs]
    assert len({K % p1 for K in ks}) == 1
    assert len({K % p2 for K in ks}) == p2-1
    assert all((q//p2)*i % q == 0 for i in x1)
    print(f"CRT test q={q}, p2={p2}, first angles={len(x1)}, lifts={len(hs)}")


def run(q):
    obs = [k for k in range(q) if gcd(k, q) == 1]
    assert q % 2 == 0 and all(gcd(q, p) == 1 for p in primes)
    keep = {(p, k) for k in obs for p in primes if (7*k+p*p) % (4+p%9)}
    classes = defaultdict(list)
    cells = defaultdict(list)
    for p, k in keep:
        cells[p*k % q].append((p, k))
        for s in primes:
            if s != p and (s, k) in keep:
                classes[p, s*k % q].append((k, s))
    vertices = defaultdict(set)
    for entries in cells.values():
        for (s, i), (t, j) in permutations(entries, 2):
            if s != t:
                vertices[s, t].add((i, j))

    # Build ordered records first, then select a v_st level.
    records = defaultdict(dict)
    levels = Counter()
    for (p, _), walks in classes.items():
        for (i, s), (j, t) in permutations(walks, 2):
            if s == t:
                continue
            key = (p*i % q, p*j % q, s, t)
            assert p not in records[key]  # multiplicity one for these exact centres
            records[key][p] = i, j
            levels[dyad(len(vertices[s,t]))] += 1
    level = max(levels, key=lambda v: (levels[v],v))
    graphs = defaultdict(set)
    for (_, _, s, t), data in records.items():
        if dyad(len(vertices[s,t])) == level:
            for (p, x), (r, z) in permutations(data.items(), 2):
                edge = x, z, p, r
                assert edge not in graphs[s, t]
                graphs[s, t].add(edge)
    fixed = max(graphs, key=lambda st: (Fraction(len(graphs[st]),len(vertices[st])), st))
    a, b = fixed
    V = vertices[fixed].copy()
    E = graphs[fixed]
    # Independently build edges just from the two contact equations.
    contacts = set()
    for x in V:
        for s, t in permutations(sorted(set(primes) - {a,b}), 2):
            z = tuple(s*k*pow(t, -1, q) % q for k in x)
            if z in V and all((s,i) in keep for i in x) and all((t,j) in keep for j in z):
                contacts.add((x,z,s,t))
    assert E == contacts
    threshold = Fraction(len(E),4*len(V))
    while True:
        degree = Counter(x for x, _, _, _ in E)
        bad = [x for x in V if degree[x] < threshold]
        if not bad:
            break
        v = min(bad)
        V.remove(v)
        E = {edge for edge in E if v not in edge[:2]}
    assert V and all(reverse(edge) in E for edge in E)
    h = {}
    for x in V:
        i,j = x
        y = a*i % q
        assert y == b*j % q
        ka, kb = (a*i-y)//q, (b*j-y)//q
        K = (ka + a*((kb-ka)*pow(a,-1,b) % b)) % (a*b)
        assert (y+q*K) % (a*b) == 0
        h[x] = (y+q*K)//(a*b)
        assert (b*h[x]%q, a*h[x]%q) == x and gcd(h[x],q) == 1

    out = defaultdict(list)
    J = {}
    for edge in E:
        x,z,s,t = edge
        out[x].append(edge)
        J[edge], rem = divmod(s*h[x] - t*h[z],q)
        assert rem == 0
    paths = defaultdict(list)
    triples = {}
    for first in E:
        x,z,s,t = first
        for second in out[z]:
            _,y,l,f = second
            if len({s,t,l,f}) != 4:
                continue
            U,Vprod = s*l,t*f
            comp = l*J[first]+t*J[second]
            assert U*h[x]-Vprod*h[y] == q*comp
            path = first,second
            paths[x,y].append(path)
            triples[path] = U,Vprod,comp

    mass = Counter()
    for block in paths.values():
        mass[dyad(len(block))] += len(block)
    D1 = max(mass,key=lambda v: (mass[v],v))
    assert D1 >= 2
    counts = Counter()
    for (x,y), block in paths.items():
        if dyad(len(block)) != D1:
            continue
        # At finite size some endpoint pairs have only a single product ratio.
        U0,V0,J0 = triples[block[0]]
        for path in block:
            U1,V1,J1 = triples[path]
            det = U0*V1-U1*V0
            if det:
                assert Fraction(J0*V1-J1*V0,det) == Fraction(h[x],q)
                assert Fraction(J0*U1-J1*U0,det) == Fraction(h[y],q)
                counts["planes"] += 1
                break
        for p1,p2 in permutations(block,2):
            U,Vp = products(p1)
            U2,V2 = products(p2)
            assert (U*V2-U2*Vp) % q == 0
            if gcd(U,U2) != 1 or gcd(Vp,V2) != 1:
                counts["excluded"] += 1
                continue
            a1,b1 = p1
            a2,b2 = p2
            for first,second in (p1,p2):
                s,t = first[2:]
                l,f = second[2:]
                mid = h[first[1]]
                assert s*h[x]-q*J[first] == t*mid
                assert f*h[y]+q*J[second] == l*mid
            rx,ry = (reverse(a1),a2), (b1,reverse(b2))
            assert (reverse(rx[0]),ry[0]) == p1 and (rx[1],reverse(ry[1])) == p2
            assert rx[0][0] == ry[0][0] and rx[1][1] == ry[1][1]
            for rot in (rx,ry):
                assert all(edge in E for edge in rot) and gcd(*products(rot)) == 1
                assert rot[0][1] == rot[1][0]
                if len(set(rot[0][2:] + rot[1][2:])) < 4:
                    counts["repeated product label"] += 1
            if not D1 <= len(paths.get((rx[0][0],rx[1][1]),())) < 2*D1:
                counts["outside selected endpoint dyad"] += 1
            counts["rotations"] += 1
            counts["equal original endpoints"] += int(x == y)
            counts["equal middle vertices"] += int(rx[0][0] == rx[1][1])
    print(f"q={q} fixed={fixed} V={len(V)} E={len(E)} D1={D1} assigned={mass[D1]}")
    print(dict(sorted(counts.items())))
    return counts


if __name__ == "__main__":
    nonunit_projection()
    total = sum((run(q) for q in (46,58,134,146)), Counter())
    print("Totals", dict(sorted(total.items())))
    for key in ("rotations", "planes", "excluded", "repeated product label",
                "outside selected endpoint dyad", "equal original endpoints", "equal middle vertices"):
        assert total[key] > 0, key
