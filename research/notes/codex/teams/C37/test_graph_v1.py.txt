"""Finite adversarial checks for graph.tex. Run with Python 3 and assertions on."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from random import Random


def check_records(rows, labels):
    # rows[x][p] = cell. Only the combinatorial restrictions are imposed here.
    assert all(len(set(row.values())) == len(row) for row in rows)
    vertices = defaultdict(list)
    walks = defaultdict(list)
    for x, row in enumerate(rows):
        for p, s in permutations(row, 2):
            walks[p, row[s]].append((x, s))
        for z, other in enumerate(rows):
            for s, t in product(row, other):
                if s != t and row[s] == other[t]:
                    vertices[s, t].append((x, z))

    # Group pairs of walks, then form all ordered rectangles with p != q.
    records = defaultdict(list)
    for (p, _), group in walks.items():
        for (x, s), (z, t) in product(group, repeat=2):
            if s != t:
                records[s, t, rows[x][p], rows[z][p]].append((p, (x, z)))
    edges = Counter()
    for (s, t, _, _), group in records.items():
        for (p, u), (q, v) in product(group, repeat=2):
            if p != q:
                edges[s, t, u, v, p, q] += 1

    # Reconstruct independently from the vertex sets. Do not discard loops
    # or records whose two cells agree at the input to this check.
    direct = Counter()
    for (s, t), pairs in vertices.items():
        assert len(pairs) == len(vertices[t, s])
        for u, v in product(pairs, repeat=2):
            left = (rows[u[0]].keys() & rows[u[1]].keys()) - {s, t}
            right = (rows[v[0]].keys() & rows[v[1]].keys()) - {s, t}
            for p, q in product(left, right):
                if p != q and all(rows[i][p] == rows[j][q] for i, j in zip(u, v)):
                    direct[s, t, u, v, p, q] += 1
    assert edges == direct
    for (s, t, u, v, p, q), count in edges.items():
        assert count == 1 and u != v and len({s, t, p, q}) == 4
        assert p in labels and q in labels
        assert edges[s, t, v, u, q, p] == 1
    return vertices, records, edges


def combinatorics():
    labels = (41, 43, 47, 53)
    s, t, p, q = labels
    toy = [{s: 0, p: 2}, {t: 0, p: 2}, {s: 1, q: 2}, {t: 1, q: 2}]
    vertices, records, edges = check_records(toy, labels)
    level = lambda a, b: len(vertices[a, b]).bit_length() - 1
    assert len(vertices[s, t]) == 2 and len(vertices[p, q]) == 4
    assert len(edges) == 8
    assert all(level(a, b) != level(c, d) for a, b, _, _, c, d in edges)
    assert all(y == z for a, b, y, z in records if level(a, b) == 1)
    print("Toy: 8 ordered rectangles, 0 with both pairs in the same dyad")

    # All multisets of four observations, each using two of four labels
    # injectively on two cells, then irregular arrays with more labels.
    candidates = [{a: 0, b: 1} for a, b in permutations(labels, 2)]
    counts = Counter()
    for rows in combinations_with_replacement(candidates, 4):
        counts["arrays"] += 1
        counts["rectangles"] += len(check_records(rows, labels)[2])
    labels += (59, 61)
    rng = Random(198)
    for _ in range(256):
        rows = []
        for _ in range(8):
            degree = rng.randint(0, 5)
            rows.append(dict(zip(rng.sample(labels, degree), rng.sample(range(5), degree))))
        counts["arrays"] += 1
        counts["rectangles"] += len(check_records(rows, labels)[2])
    print("Other arrays:", dict(counts))


def projections():
    # Exact cell centres (2i+1)/(2B), all CRT residues, zero projection error.
    p, t, B, W = 11, 13, 1009, 400
    P = p*t
    modulus = 2*B*P
    counts = Counter()
    for i in (0, B//2, B-1):
        for q in range(1, W+1):
            choices = Counter()
            for K in range(P):
                num = 2*i+1+2*B*K
                rem = (q*num + modulus//2) % modulus - modulus//2
                if abs(rem) > 2*W:
                    continue
                h = (q*(2*i+1) + B)//(2*B)
                assert (h+q*K) % P == 0
                choices[K % p] += 1
                if q % t == 0:
                    # (q/t) theta_1 = q alpha on the circle.
                    assert ((q//t)*num*t - rem) % modulus == 0
                counts[q % p == 0, q % t == 0] += 1
            if choices:
                assert max(choices.values()) == (1 if q % t else t)
    assert len(counts) == 4
    print("CRT hits by divisibility (p1|q, p2|q):", dict(counts))


def exponents():
    # Exponent units of 1/1200. Include the excluded u+w = 1/20 face.
    unit = 1200
    grid = lambda top: range(0, top + 1, 6)
    minima = [unit]*4
    total = 0
    for u in grid(unit//20):
        for w in grid(unit//20-u):
            nu = 6*unit//5 + w
            for sigma in grid(u):
                bottom = -4*w//3
                for d in {bottom, 0, max(bottom, min(0, sigma-w//2))}:
                    a = 2*unit//5+d
                    lam = max(0, 2*d+w-2*sigma)
                    for pi in grid(sigma):
                        for e in grid(u-pi):
                            n, r = nu-2*sigma-e, u-e
                            I = nu-u+a-sigma
                            walk = 2*I-(nu-u)
                            pair = 2*walk-(a-pi)-n
                            verts = 2*I-n
                            assert pair == n+3*a-2*r+pi
                            assert verts == nu-2*u+e+2*a
                            for xi in {0, a-pi}:
                                support = n+2*a-pi-xi+lam
                                rect = 2*pair-support
                                H = 2*r+2*sigma-3*pi-xi+lam
                                assert rect-verts == 2*a-H
                                margins = [I-(nu-u), pair-walk-sigma,
                                           pair-support-sigma, rect-verts-a-sigma]
                                minima = list(map(min, minima, margins))
                                total += 1
    assert minima == [unit//3, 3*unit//10, unit//4, 3*unit//20]
    print("Exponent probes:", total, "minima:", *(Fraction(m, unit) for m in minima))


if __name__ == "__main__":
    combinatorics()
    projections()
    exponents()
