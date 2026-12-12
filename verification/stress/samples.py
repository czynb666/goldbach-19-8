"""Exact exponent and incidence checks for the second half of v1 samples.tex."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import ceil, gcd


def corners():
    # Enlarge the domain by dropping c_0 and closing u+w<1/20.
    # Each subsequent interval has affine endpoints.
    t = F(1, 20)
    for u, w in [(0, 0), (t, 0), (0, t)]:
        for a in (F(2, 5) - 4 * F(w, 3), F(2, 5)):
            for r in (1 - u, 1):
                for sigma in (0, u - 1 + r):
                    for pi in (0, sigma):
                        for e in (0, u - pi):
                            yield u, w, a, r, sigma, pi, e


def exponent_check():
    minima = {}
    for u, w, a, r, sigma, pi, e in set(corners()):
        v = (F(1, 5) + w) / 2
        nu, h, b = 1 + 2 * v, F(3, 2) - v, 2 - a
        N, W = nu - u, 1 - r  # logarithms to base Q
        target = 2 * (N + h)
        E1 = N + a + 2 * v + W + 2 * b
        E2 = 2 * W + r + 4 * v + W + 2 * r + b
        delta = a - 2 * v - 2 * u
        assert target - E1 == delta + u + r - 1 >= delta
        assert target - E2 == delta
        level = h - a + sigma
        I = N + h - level
        assert I + 2 * level <= W + 2 * r + b
        assert 2 * (b - level) == nu - 2 * sigma
        assert N + a - I == sigma
        n, r0 = nu - 2 * sigma - e, u - e
        assert I == n + a + sigma - r0
        assert I - (a - pi) == n + sigma - r0 + pi <= N
        assert I - n == a + sigma - r0 <= a - pi + sigma
        gaps = dict(E1=target-E1, E2=target-E2, determinant=r-2*a,
                    small_sieve=b-2*(r-a), large_sieve=2*r-b,
                    drift=b-W, tiny=h-a, diagonal=b-N, walks=I-N)
        for k, gap in gaps.items():
            minima[k] = min(minima.get(k, gap), gap)
    assert minima['E1'] == minima['E2'] == F(1, 12)
    assert min(minima.values()) > 0
    print('Distinct endpoint tuples', len(set(corners())))
    print('Closed-domain minima', {k: str(v) for k, v in minima.items()})


def incidence_check():
    # Arithmetic stress case, with no assertion about sizes of prime sums.
    P, Q, M = 8192, 32768, 32
    Y = Q**2 + Q + 7
    B, W = F(Y, M), F(Q, P)
    D = ceil(B)
    primes = (37, 41, 43, 47, 53, 59, 61)
    assert 4*M*M < P and D != B
    numerators = defaultdict(set)
    s = 7 * 37
    for p in primes:
        q = s * p
        # Many nonunits collapse to 1/s, including q divisible by 37^2.
        numerators[q].update(c for c in range(1, q, s) if gcd(c, q) == 1)
        # Force every invertible label to hit j=1 and j=-1.
        for t in primes:
            if q % t:
                numerators[q].update((z * pow(t, -1, q)) % q for z in (-1, 1))
    # Separate rationals that can yield the same cell even after both deletions.
    for q in range(16000, 16064):
        if q % 37:
            numerators[q].add(pow(37, -1, q))
    obs, bad, units = [], Counter(), defaultdict(lambda: defaultdict(list))
    for q, cs in numerators.items():
        assert P <= q < 2*P and 2*q*Q < Y
        for c in cs:
            assert gcd(c, q) == 1
            for shift in (-1, 0, 1):
                theta = F(c, q) + F(shift, Y)
                obs.append(theta)
                cells = set()
                for p in primes:
                    z = F((p*c) % q, q)
                    x = (p * theta) % 1
                    assert abs(p*F(shift, Y)) <= 4*W/B
                    y = int(x*D)
                    assert y not in cells
                    cells.add(y)
                    if q % p == 0:
                        assert z.denominator == q // p
                        bad[z] += 1
                    else:
                        assert z.denominator == q
                        units[z][c, p].append((x, y))
    obs.sort()
    assert all(b-a >= F(1, Y) for a, b in zip(obs, obs[1:] + [obs[0]+1]))
    assert sum(bad.values()) <= 2*len(obs)
    assert max(bad.values()) <= len(primes)*max(3*len(cs) for cs in numerators.values())
    assert bad[F(1, s)] == 3*(sum(primes)-len(primes)+1)
    seen, repeated, mult = set(), 0, Counter()
    for z, group in units.items():
        if len(group) > 1:
            repeated += len(group)**2
            for (c,p), (d,t) in permutations(group, 2):
                key = z.denominator, c, d
                assert c != d and p != t and key not in seen
                seen.add(key)
        else:
            (_, p), samples = next(iter(group.items()))
            for (x, y), (xx, _) in permutations(samples, 2):
                assert min(abs(x-xx), 1-abs(x-xx)) >= 1/B
            mult.update((y, p) for x, y in samples)
    assert 0 < repeated <= 2*len(seen)
    assert len(seen) <= sum(len(cs)*(len(cs)-1) for cs in numerators.values())
    assert max(mult.values()) > 1
    # With the determinant hypothesis removed, q=20 and c,c'=1,3 fail.
    assert all((p-3*t) % 20 == 0 for p, t in ((11, 17), (13, 11)))
    print('Observations, nonunits, nonunits hitting 1/259', len(obs),
          sum(bad.values()), bad[F(1, s)])
    print('Ordered collisions, repeated square sum, surviving pairs, peak multiplicity',
          len(seen), repeated, sum(mult.values()), max(mult.values()))


if __name__ == '__main__':
    exponent_check()
    incidence_check()
