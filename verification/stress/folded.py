"""Exact checks for the residue and counting steps in FoldedGrid.

Use integer coordinates on a circle of length D. Every denominator q
and sample count Y divides D. No GRH or assumed estimate for S is tested.
"""
from collections import Counter
from math import gcd, lcm


def distance(n, D):
    r = n % D
    return min(r, D - r)


def fibers(q, stats):
    units = [j for j in range(q) if gcd(j, q) == 1]
    for a in range(q):
        d = gcd(q, a)
        k, c = q // d, a // d
        assert gcd(k, c) == 1 and a * k == c * q
        projected = Counter(x % k for x in units)
        assert set(projected) == {x for x in range(k) if gcd(k, x) == 1}
        assert len(set(projected.values())) == 1
        # Compare the arguments of all phases modulo one, before averaging.
        assert all((x * a) % q == d * (((x % k) * c) % k) for x in units)
        stats["classes"] += 1
        stats["unreduced"] += d > 1
        stats["conductor-one"] += k == 1


def geometry(Y, q, stats):
    D = lcm(2 * q, 6 * Y, 70)
    for shift in [0, 1, D // (2*q), -D // 7, D - D // (2*Y)]:
        points = [(shift + j * (D // Y)) % D for j in range(Y)]
        for x in points:
            r = distance(q*x, D)
            distances = [distance(x - a*(D//q), D) for a in range(q)]
            assert q * min(distances) == r
            assert distances.count(min(distances)) == (2 if q > 1 and r*2 == D else 1)
            stats["ties"] += q > 1 and r*2 == D
            stats["points"] += 1
            # Include both adjacent integer thresholds and values beyond 1/2.
            for H in {0, D//2, D, r, r+1, max(0, r-1)}:
                hits = sum(q*z <= H for z in distances)
                assert (r <= H) == (hits > 0)
                stats["multiple"] += hits > 1
                stats["radii"] += 1
        # A proper subset of one translate, with the same points at every residue.
        subset = points[::3]
        for H in [0, D//2, D]:
            folded = sum(distance(q*x, D) <= H for x in subset)
            incidences = sum(q*distance(x-a*(D//q), D) <= H
                             for a in range(q) for x in subset)
            assert folded <= incidences
            stats["subsets"] += 1


def powers(stats):
    # X=2^(8k), delta=1/k. Then all powers in "forced" are integers.
    for k in range(1, 13):
        D, L = 2**(12*k+2), 2**(3*k+4)
        T = 2**(27*k+8)
        assert L*D*D == T and L*D == 2**(15*k+6)
        for v2 in [D//4, D//2, D-1, D]:
            for P in [L-1, L, L+1, 2*L, 4*L+1]:
                for m in {L-1, L, L+1, P*D//v2, T//v2**2, T//v2**2+1}:
                    if m*v2 > P*D:
                        continue
                    if m*v2**2 > T:
                        assert m > L and P > L and P*v2 > L*D
                        stats["excess"] += 1
                    elif m*v2**2 == T:
                        stats["equality"] += 1


if __name__ == "__main__":
    counts = Counter()
    for q in range(1, 65):
        fibers(q, counts)
    for Y in [4, 8, 12, 16, 20, 24, 32, 48]:
        for q in range(1, Y+1):
            geometry(Y, q, counts)
    powers(counts)
    assert counts["equality"] and counts["excess"] and counts["multiple"] and counts["ties"]
    print("Residue classes and translated samples", sorted(counts.items()))
