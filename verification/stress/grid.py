"""Finite checks of paper/src/grid.tex, lines 53-93 and 157-166, v1.0.0.

Use python3 grid.py. Integrate the finite Fourier series using the
sine kernel, with ordinary double precision. No numerical input on zeros.
"""

from cmath import exp as cexp
from itertools import product
from math import exp, fsum, gcd, isclose, log, prod, sin, sqrt, tau


def cutoff(x):
    """A smooth step from one at zero to zero at one."""
    if x <= 0:
        return 1.0
    if x >= 1:
        return 0.0
    a = exp(-1 / (1 - x))
    return a / (a + exp(-1 / x))


def psi(x):
    return cutoff(2 * x - 1)


def omega(x):
    return cutoff(2 * x - 2.5)


def mangoldt(n):
    if n == 1:
        return 0.0
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0:
        n //= p
    return log(p) if n == 1 else 0.0


def characters(h):
    """CRT using explicit local generators for the test moduli."""
    m = h
    bases = []
    for q, g, order in ((8, None, 4), (4, 3, 2), (2, 1, 1),
                        (9, 2, 6), (3, 2, 2), (5, 2, 4), (7, 3, 6)):
        if m % q:
            continue
        m //= q
        if q == 8:
            tables = [{(-1)**i * 5**j % 8: (-1)**(a*i + b*j)
                       for i, j in product(range(2), repeat=2)}
                      for a, b in product(range(2), repeat=2)]
        else:
            tables = [{pow(g, k, q): cexp(1j*tau*j*k/order)
                       for k in range(order)} for j in range(order)]
        bases.append([(q, table) for table in tables])
    assert m == 1
    for factors in product(*bases):
        yield [prod(t.get(r % q, 0) for q, t in factors) for r in range(h)]


def integrated_pair(coefficients, Y, deltas):
    """Integrate |f|^2 and |f'/Y|^2. Coefficients begin at n=1."""
    weights = [psi(n / Y) for n in range(1, len(coefficients) + 1)]
    f = [w * c for w, c in zip(weights, coefficients)]
    g = [1j * tau * n * z / Y for n, z in enumerate(f, 1)]
    result = []
    for seq in (f, g):
        corr = [fsum((x.conjugate() * y).real for x, y in zip(seq, seq[d:]))
                for d in range(len(seq))]
        result.append([2 * delta * corr[0] + fsum(
            4 * sin(tau * d * delta) * corr[d] / (tau * d)
            for d in range(1, len(seq))) for delta in deltas])
    return [x for row in result for x in row]


def check(Y, h):
    ns = range(1, int(Y) + 1)
    lam = [mangoldt(n) for n in ns]
    units = [a for a in range(h) if gcd(a, h) == 1]
    phi = len(units)
    roots = [cexp(1j*tau*r/h) for r in range(h)]
    dyads = [1 << k for k in range(int(2*Y).bit_length())]
    for n in ns:
        telescoped = fsum((omega(n/K) - omega(2*n/K)) * psi(n/Y) for K in dyads)
        assert isclose(telescoped, psi(n/Y), abs_tol=2e-15)
    deltas = sorted({1/Y, 1/8, 1/sqrt(8*Y)} |
                    {1/K for K in dyads if 8 <= K <= Y})
    size = len(deltas) * 2
    direct = [0.0] * size
    split = [0.0] * size
    for b in range(h):
        model = sum(roots[b*a % h] for a in units) / phi
        vals = integrated_pair([l*roots[b*n % h] - model
                                for n, l in zip(ns, lam)], Y, deltas)
        direct = [a + b0 for a, b0 in zip(direct, vals)]
    for a in {n % h for n, l in zip(ns, lam) if l and gcd(n, h) > 1}:
        vals = integrated_pair([l if n % h == a else 0.0
                                for n, l in zip(ns, lam)], Y, deltas)
        split = [x + h*y for x, y in zip(split, vals)]
    all_chars = list(characters(h))
    assert len(all_chars) == phi
    principal_count = 0
    peak = 0.0
    for chi in all_chars:
        principal = int(all(abs(chi[a] - 1) < 1e-12 for a in units))
        principal_count += principal
        vals = integrated_pair([l*chi[n % h] - principal
                                for n, l in zip(ns, lam)], Y, deltas)
        split = [x + (h/phi)*y for x, y in zip(split, vals)]
        peak = max(peak, max(x/(Y*d*log(3*Y)**2)
                             for x, d in zip(vals, deltas*2)))
    assert principal_count == 1
    err = max(abs(x-y)/max(1.0, abs(x)) for x, y in zip(direct, split))
    assert err < 5e-12
    grid = max((a+b)/(h*Y*d*log(3*Y)**2) for a, b, d in
               zip(direct, direct[len(deltas):], deltas))
    return len(deltas), phi, err, peak, grid


if __name__ == "__main__":
    cases = [(8, (1, 2, 8)), (15.999999, (1, 3, 12, 15)),
             (32, (8, 9, 15, 20, 24, 30)), (65.125, (1, 40, 60)),
             (127.999999, (105, 120)), (210, (210,))]
    runs = [check(Y, h) for Y, moduli in cases for h in moduli]
    print("Y,h pairs", len(runs), "grid tests", sum(r[0] for r in runs),
          "character tests per weight", sum(r[0]*r[1] for r in runs))
    print("max scaled Parseval difference %.3g, max character ratio %.6g,"
          " max grid ratio %.6g" % tuple(max(r[i] for r in runs)
                                          for i in (2, 3, 4)))
