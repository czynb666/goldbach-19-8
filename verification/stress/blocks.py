"""Exact tests of the finite sampling argument with synthetic heights."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


def label(x, Q):
    candidates = []
    for q in range(1, Q + 1):
        for a in range(q):
            if gcd(q, a) == 1:
                beta = (x - F(a, q)) % 1
                if beta > F(1, 2):
                    beta -= 1
                candidates.append((q * abs(beta), beta, q))
    cost, _, q = min(candidates)
    assert 1 <= q <= Q and cost <= F(1, Q + 1)
    return q


def block_estimate(rows, m):
    # A maximizing nonempty window can move each lower limit to a data
    # value. The included observations survive both changes.
    heights = {h for h, q in rows}
    denoms = {q for h, q in rows}
    B = F(0)
    for v in heights:
        level = [q for h, q in rows if v <= h < 2*v]
        for p in denoms:
            B = max(B, sum(p <= q < 2*p for q in level) * v**4)
    cap = B * m.bit_length()
    for v in heights:
        assert sum(v <= h < 2*v for h, q in rows) * v**4 <= cap
        assert sum(v <= h for h, q in rows) * v**4 <= 2*cap
    total = sum(h**4 for h, q in rows)
    harmonic = sum(F(1, j) for j in range(1, len(rows) + 1))
    assert total <= 2 * cap * harmonic
    return total


def check():
    pairs = hits = ties = tests = 0
    levels = (0, 1, 2, 3, 4, 7, F(799, 100), 8, F(801, 100), 12, 16, 32, 64)
    # delta = 1/8, so the pointwise threshold to the fourth power is X^3.
    for X in (1, 2, 3, 4, 8, 9, 16, 25):
        m = 4*X
        n = 7*m
        values = [F(levels[(k*k + 3*k + X) % len(levels)]) for k in range(n)]
        q = [label(F(k, n), isqrt(m)) for k in range(n)]
        expected = sum(h**4 for h in values if h**4 > X**3)
        ties += sum(h**4 == X**3 for h in values)
        actual = F(0)
        # Each translation is included exactly once up to cyclic permutation.
        for a in range(7):
            ids = [(a + 7*(j-1)) % n for j in range(m)]
            assert len(set(ids)) == m and (ids[0] - ids[-1]) % n == 7
            for u, w in combinations(ids, 2):
                gap = abs(u-w)
                assert min(n-gap, gap) * m >= n
                pairs += 1
            rows = [(values[k], q[k]) for k in ids if values[k]**4 > X**3]
            hits += len(rows)
            actual += block_estimate(rows, m)
            tests += 1
        assert actual == expected
        # Averaging over the whole finite group repeats each coset m times.
        assert m * actual == sum(sum(values[(a + 7*j) % n]**4 for j in range(m)
                                     if values[(a + 7*j) % n]**4 > X**3)
                                 for a in range(n))
    assert ties > 0 and hits > 0
    assert block_estimate([], 4) == 0
    print(tests, "grid translates,", pairs, "circular separations,", hits,
          "retained heights,", ties, "threshold equalities excluded")


def check_dominance_threshold():
    """X = 4097 gives a high minor point failing model dominance at 1/30."""
    X = 4097
    Y = 4*X
    assert isqrt(Y) >= 30 and label(F(1, 30), isqrt(Y)) == 30
    assert 16**3 <= X < 17**3 and X**2 > 30**3
    for q in range(1, 17):
        # q times the distance to any centre with denominator q
        # is at least the distance from q/30 to an integer.
        assert min(q, 30-q) >= 1
    assert 30 == 2*3*5 and sum(gcd(a, 30) == 1 for a in range(30)) == 8
    assert X**65 < 512**96 and 16*512 < Y//2

    # Enclose cos(12 degrees) and sin(12 degrees) by subtracting
    # 60 degrees from 72 degrees, then bound all powers up to 29.
    L = 10**8
    a, b, c = 223606797, 173205080, 380422606
    assert a*a < 5*L*L < (a+1)**2 and b*b < 3*L*L < (b+1)**2
    assert c*c < 10*L*L + 2*a*L < 10*L*L + 2*(a+1)*L < (c+2)**2
    D, re, im = 10**6, 978148, 207912
    for approx, lower, upper in [
            (re, (a-L)*L + b*c, (a+1-L)*L + (b+1)*(c+2)),
            (im, c*L - (b+1)*(a+1-L), (c+2)*L - b*(a-L))]:
        assert (approx-1)*8*L*L < D*lower < D*upper < (approx+1)*8*L*L
    assert 29*F(2, D)*(1+F(2, D))**28 < F(1, 10000)
    assert Y < 2**15 and F(1, 256) + F(15, 10000) < F(1, 160)

    powers = []
    u, v = 1, 0
    for r in range(30):
        powers.append((u * D**(29-r), v * D**(29-r)))
        u, v = re*u - im*v, im*u + re*v
    scaled = [0]*Y
    for p in range(2, Y):
        if all(p % d for d in range(2, isqrt(p)+1)):
            m = p
            while m < Y:
                scaled[m] = (p**256).bit_length()-1
                m *= p

    # Check S_n(1/30)/(n log 2) to within 1/160 in each coordinate.
    real = imag = count = 0
    for n in range(1, Y):
        u, v = powers[n % 30]
        real += scaled[n]*u
        imag += scaled[n]*v
        if 2*n >= Y:
            denom = 256*n*D**29
            assert -denom < 5*real and 20*real < -3*denom
            assert 60*abs(imag) < denom
            count += 1
    # Integrating 1/t on [1,2] gives 1/2 < log 2 < 1.
    assert (F(3, 20)-F(1, 160))/2 > F(1, 16)
    assert F(1, 5)+F(1, 60)+F(2, 160) < F(1, 4)
    assert count == 2*X
    print(count, "Mangoldt prefixes at X = 4097, model dominance fails at 1/30")


if __name__ == "__main__":
    check()
    check_dominance_threshold()
