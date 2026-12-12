"""Exact finite stress tests for the two interfaces in sections 2 and 7 of v1.0.0."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, prod


def least_distance(z, m):
    return min(z % m, (-z) % m)


def dyad_below(a):
    return 1 << (a.bit_length() - 1)


def grid_tests():
    # Y has twice-value y2.  Include both Farey orders just at the square
    # and just before the next square.  Use both choices at every endpoint.
    ends = tails = hits = wrapped = nonunits = 0
    least_lambda = F(1)
    tight = None
    for Q in range(2, 33):
        centers = sorted(F(a, q) for q in range(1, Q + 1)
                         for a in range(q) if gcd(a, q) == 1)
        pairs = [(x.numerator, x.denominator) for x in centers]
        twice_ys = [2*Q*Q, 2*(Q+1)**2 - 1]
        for (a, q), (b, s) in zip(pairs, pairs[1:] + [(1, 1)]):
            z, t = a+b, q+s
            assert b*q - a*s == 1 and Q+1 <= t <= 2*Q
            for assigned, den in ((a, q), (b % s, s)):
                ends += 1
                assert least_distance(z*den - assigned*t, den*t) == 1
                for y2 in twice_ys:
                    assert y2 <= 2*t*t  # 1/(den*t) <= 1/(den*sqrt(Y))
                    # The height can stop at t since h=t gives cost t.
                    twice_t_H = min(2*t*h + y2*least_distance(h*z, t)
                                    for h in range(1, t+1))
                    assert twice_t_H >= t*den
                counts = Counter()
                for c, k in pairs:
                    if (c, k) == (assigned, den):
                        continue
                    tails += 1
                    u = least_distance(z*k - c*t, k*t)
                    # lambda = Q*u/t. The doubled dyad 2W starts at 1.
                    assert 2*Q*u >= t
                    if Q*u*least_lambda.denominator < t*least_lambda.numerator:
                        least_lambda = F(Q*u, t)
                        tight = (Q, z, t, c, k)
                    counts[dyad_below(k), dyad_below((2*Q*u)//t)] += 1
                for (R, twice_W), count in counts.items():
                    assert (count-1)*Q <= 8*twice_W*R
        for y2 in twice_ys:
            # A fully packed circle, including equality at the separation cutoff.
            # J <= Y/8 - 1 makes every test radius admissible, even j=1.
            J = y2//16 - 1
            if J < 1:
                continue
            assert J**10 <= Q**17
            for j in range(1, J+1):
                groups = defaultdict(list)
                for i in range(y2//2):
                    m = (4*j*i + y2)//(2*y2)
                    z = 2*j*i - m*y2
                    if abs(z) > 2*J:
                        continue
                    # beta = z/(j*y2), half-interval radius = 1/y2.
                    assert abs(z)+j <= 2*J+2*j and 8*(2*J+2*j) <= j*y2
                    hits += 1
                    wrapped += m == j
                    nonunits += gcd(m, j) > 1
                    groups[m % j].append(z)
                for disps in groups.values():
                    disps.sort()
                    assert all(b-a >= 2*j for a, b in zip(disps, disps[1:]))
    print(f'{ends} endpoint assignments, {tails} other centers, '
          f'min lambda = {least_lambda} at (Q, theta_num, theta_den, c, q)={tight}')
    print(f'{hits} folded hits, including {wrapped} wraps and {nonunits} nonunits')


def arithmetic_tests():
    primes = (2, 3, 5, 7, 11)
    radical = prod(primes)
    divisors = [[] for _ in range(radical+1)]
    for d in range(1, radical+1):
        for h in range(d, radical+1, d):
            divisors[h].append(d)
    mu, phi = [0, 1], [0, 1]
    for h in range(2, radical+1):
        mu.append(-sum(mu[d] for d in divisors[h][:-1]))
        phi.append(h-sum(phi[d] for d in divisors[h][:-1]))

    def ram(h, b):
        return sum(d*mu[h//d] for d in divisors[gcd(h, b)])

    L = 180
    invsum = [F(0)]
    reductions = 0
    for h in range(1, L+1):
        invsum.append(invsum[-1]+F(1, phi[h]**2))
        for b in range(h):
            k = h//gcd(h, b)
            assert ram(h, b)*phi[k] == mu[k]*phi[h]
            reductions += 1

    odd = even = nonempty_large_d = 0
    worst = F(0)
    for Q in range(2, 33):
        for n in range(Q*Q//4+1, Q*Q//2+1):
            lhs = F(0)
            large_d = False
            for q in range(Q+1, L+1):
                if not mu[q]:
                    continue
                d = gcd(q, n)
                k = q//d
                term = F(abs(ram(q, n)), phi[q]**2)
                assert term == F(1, phi[d]*phi[k]**2)
                lhs += term
                large_d |= d > Q and k == 1
            rhs = sum((invsum[L//d]-invsum[Q//d])/phi[d] for d in divisors[n])
            assert lhs <= rhs and rhs > 0
            worst = max(worst, lhs/rhs)
            nonempty_large_d += large_d
            # Full Euler product over this prime set, not a q<=L truncation.
            exact = sum(F(ram(q, n), phi[q]**2) for q in divisors[radical])
            if n % 2:
                odd += 1
                assert exact == 0
            else:
                even += 1
                base = 2*prod(1-F(1, (p-1)**2) for p in primes[1:])
                correction = prod(F(p-1, p-2) for p in primes[1:] if n % p == 0)
                assert exact == base*correction and exact >= base >= 1
    print(f'{reductions} reductions, {odd} odd and {even} even (Q,n) cases, '
          f'{nonempty_large_d} tails containing k=1,d>Q, max finite lhs/rhs < {(10**6 * worst)//1+1}/10^6')


if __name__ == '__main__':
    grid_tests()
    arithmetic_tests()
