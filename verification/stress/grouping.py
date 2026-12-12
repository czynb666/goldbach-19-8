"""Independent exact arithmetic tests for sections 3 and 4.1 of v1.0.0.

Run with python3 -B grouping.py. Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod


def factors(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            return [p] + factors(n // p)
    return [] if n == 1 else [n]


def convolution(a, b):
    out = [0] * len(b)
    for i, x in enumerate(a):
        if i and x:
            for j in range(1, (len(b) - 1) // i + 1):
                out[i * j] += x * b[j]
    return out


def heath_brown(bound=256):
    # Each log(prime) is a separate formal symbol.
    fac = [[]] + [factors(i) for i in range(1, bound + 1)]
    one = [0] + [1] * bound
    cases = 0
    for cutoff in (1, 2, 3, 4, 6):
        mu = [0] + [(-1) ** len(fs) if len(fs) == len(set(fs)) else 0
                    for fs in fac[1:cutoff + 1]]
        mu_one = convolution(mu, one)
        for prime in range(2, bound + 1):
            if fac[prime] != [prime]:
                continue
            term = convolution(mu, [fs.count(prime) for fs in fac])
            answer = [0] * (bound + 1)
            for j in range(1, 41):
                coeff = (-1) ** (j - 1) * comb(40, j)
                answer = [x + coeff * y for x, y in zip(answer, term)]
                term = convolution(mu_one, term)
            assert answer == [int(set(fs) == {prime}) for fs in fac]
            cases += bound
    print("HB formal prime-log coefficients checked", cases)


def dyad(x):
    return 1 << (x.bit_length() - 1)


def stopped_prime(bound=4096):
    # Compare every candidate triple with the sorted prefix directly.
    fac = [[]] + [factors(i) for i in range(1, bound + 1)]
    options = [[] for _ in fac]
    for p in range(2, bound + 1):
        if fac[p] == [p]:
            for j in range(1, bound // p + 1):
                for k in range(1, bound // (p * j) + 1):
                    options[j * p * k].append((j, p, k))
    stats = Counter()
    for t, offset in product((2, 3, 4, 5, 8, 11, 16, 25, 31), (-1, 0, 1)):
        Q = t**7 + offset
        cap = t - int(offset <= 0)  # ceil(Q^(1/7)) - 1
        assert cap**7 < Q <= (cap + 1)**7
        for m in range(1, bound + 1):
            expected = []
            prefix = 1
            for p in fac[m]:
                if (prefix * p)**7 >= Q:
                    expected = [(prefix, p, m // (prefix * p))]
                    break
                prefix *= p
            matches = []
            for j, p, k in options[m]:
                # Perron comparator uses 2*A1 < 2*A2 + 1.
                if j <= cap and not 2 * j * p < 2 * cap + 1:
                    if j > 1 and not 2 * fac[j][-1] < 2 * p + 1:
                        continue
                    if k > 1 and not 2 * p < 2 * fac[k][0] + 1:
                        continue
                    matches.append((j, p, k))
                    W = dyad(m)
                    for R in (W // 2, W, 2 * W):
                        if R:
                            in_box = (not 2 * j * p * k < 2 * (R - 1) + 1 and
                                      2 * j * p * k < 2 * (2 * R - 1) + 1)
                            assert in_box == (W == R)
                    new = prod(dyad(x) for x in (j, p, k))
                    assert W < 8 * new and new < 2 * W
                    stats["unit prefix"] += (j == 1)
                    stats["unit suffix"] += (k == 1)
                    stats["prefix tie"] += bool(j > 1 and fac[j][-1] == p)
                    stats["suffix tie"] += bool(k > 1 and fac[k][0] == p)
                    stats["exact threshold"] += ((j * p)**7 == Q)
            assert expected == matches, (Q, m, matches, expected)
            stats["cases"] += 1
    print("prefix selection", dict(stats))


def vertices(inequalities):
    """Vertices of the bounded region with rows b + a.x >= 0."""
    n = len(inequalities[0]) - 1
    for subset in combinations(inequalities, n):
        rows = [list(map(F, r)) for r in subset]
        for i in range(n):
            pivot = next((j for j in range(i, n) if rows[j][i + 1]), None)
            if pivot is None:
                break
            rows[i], rows[pivot] = rows[pivot], rows[i]
            rows[i] = [a / rows[i][i + 1] for a in rows[i]]
            for j in range(n):
                if i != j:
                    rows[j] = [a - rows[j][i + 1] * b
                               for a, b in zip(rows[j], rows[i])]
        else:
            x = tuple(-row[0] for row in rows)
            if all(row[0] + sum(a * b for a, b in zip(row[1:], x)) >= 0
                   for row in inequalities):
                yield x


def rank_exponents():
    # c=c0, t=2v, H=Q^p, K=Q^k. Relax the strict inequalities.
    common = [(0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (F(1, 4), -1, -1, 0, 0),
              (0, 0, 0, 1, 0), (1, 1, -1, -1, 0), (0, 0, 0, 0, 1),
              (1, -2, 1, -2, 1), (0, 0, 0, 2, -1)]
    forbidden = [(-F(1, 2), 1, 0, 1, 0)]
    for subset in ([], forbidden):
        vs = set(vertices(common + subset))
        assert vs
        maxima = []
        for c, t, p, k in vs:
            z = 2 - c - p
            vv = 3 - t
            assert z >= F(1, 2)
            assert 2*p + z - vv == p - (1 + c - t) <= 0
            assert p - z - k <= -1 - c + t
            u1, u2 = 1 - (z + k) / 2, 1 + p - z - k
            assert u1 <= F(5, 16) and u2 <= F(1, 4)
            # Substitute both terms of the counts (3.6) before simplification.
            terms = [2*z + k - vv + t + u + term + 4 - 2*t
                     for u in (u1, u2) for term in (2*u, t + u)]
            assert terms[0] <= 5 - (p + c)/2
            assert terms[1] <= 5 - p - c + t
            assert max(terms[2:]) <= 4 + 2*t - 2*c
            if subset:
                assert max(terms) <= F(19, 4)
            maxima.append((u1, u2, *terms))
        print("closed range", "L<=p<=U" if subset else "0<=p<=U",
              "vertices", len(vs), "max U1,U2, four E terms",
              *(max(col) for col in zip(*maxima)))


def partitions(total, count, floor, cap):
    if count == 1:
        if floor <= total <= cap:
            yield (total,)
        return
    for a in range(max(floor, total - (count - 1) * cap), min(total // count, cap) + 1):
        for tail in partitions(total - a, count - 1, a, cap):
            yield (a,) + tail


def split_group(D=240):
    # All exponents in units of 1/D. Every split x+(h-x) induces six groups.
    assert D % 120 == 0
    sets, splits, smallest, largest, endpoint = 0, 0, D, 0, 0
    for c in range(D // 4):
        T, L = 2 * D - c, D // 2 - c
        for t in range(D // 4 - c):
            U = D + c - t
            for h in range(max(0, T - 4 * (L-1)), T // 5 + 1):
                for other in partitions(T - h, 4, max(h, U - h), L - 1):
                    sets += 1
                    assert 5*t >= D + 7*c
                    # Bit s present iff some subset of the four other groups sums to s.
                    mask = 1
                    for a in other:
                        mask |= mask << a
                    gap = (1 << U) - (1 << L)
                    assert not (mask | mask << h) & gap
                    endpoint += (h + other[0] == U)
                    for x in range(h + 1):
                        if (mask << x | mask << (h - x)) & gap:
                            continue
                        splits += 1
                        if 4 * x <= D:
                            assert 8 * x < D
                            largest = max(largest, x)
                        else:
                            assert 3 * x >= 4 * U - T > D
                            assert 5 * x <= T
                            assert 35 * x > 9 * D
                            smallest = min(smallest, x)
    assert sets and splits and endpoint
    print("group lattice 1/" + str(D), "five-tuples", sets, "touching U", endpoint,
          "admissible splits", splits, "extremal small/large", F(largest, D), F(smallest, D))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w - z*v, z*u - x*w, x*v - y*u)


def lattice_checks():
    # Rational angles with composite denominators. Work in integer coordinates.
    angles = [(a, q) for q in (12, 16, 18, 20, 25, 27, 30, 35)
              for a in range(q//2 + 1) if gcd(a, q) == 1]
    ranks = Counter()
    for H, Z in ((2, 53), (3, 61), (5, 83), (8, 67)):
        for (a, q), (b, r) in product(angles, repeat=2):
            d = lcm(q, r)
            A, B = a * (d // q), b * (d // r)
            pts = []
            for s, t in product(range(-H, H + 1), repeat=2):
                m = s * A - t * B
                h = (2*m + d) // (2*d)
                if abs(m - h*d) * Z <= d:
                    pts.append((s, t, h))
            if not any(s > 0 and t > 0 for s, t, h in pts):
                continue
            K = len(pts)
            assert any(pts[0])
            normal = next((cross(pts[0], w) for w in pts if any(cross(pts[0], w))), ())
            if not normal:
                rank = 1
            elif all(sum(x*y for x, y in zip(normal, w)) == 0 for w in pts):
                rank = 2
            else:
                rank = 3
            ranks[rank] += 1
            if rank == 3:
                assert K * Z <= 512 * H**2
                continue
            # K counts points exactly here, giving slightly sharper tests.
            if rank == 1:
                assert Z*K > 16
                bound = isqrt((16*H**2*Z) // K)
            else:
                assert 36*H < Z*K
                bound = (36*H**2) // K
            for z in range(1, bound + 1):
                err = max(min((z*x) % d, (-z*x) % d) for x in (A, B))
                if rank == 1 and err**2 * Z*K <= 16*d**2:
                    break
                if rank == 2 and err * Z*K <= 36*H*d:
                    break
            else:
                raise AssertionError((H, Z, a, q, b, r, K, rank))
    assert ranks[1] and ranks[2] and ranks[3]
    print("positive collision boxes by rank", dict(sorted(ranks.items())))


if __name__ == "__main__":
    heath_brown()
    stopped_prime()
    rank_exponents()
    split_group()
    lattice_checks()
