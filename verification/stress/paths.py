"""Exact checks for the path section of 19/8 v1.0.0. Standard library only.

These are local stress tests, not examples satisfying the asymptotic
analytic hypotheses. Run with python3 paths.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import gcd


def exponents():
    # Enlarge the admissible domain. All tests below have nonnegative
    # coefficients on H and z. Hence we may set e0, pi0 and xi to zero,
    # and lower r to 1-u. Each resulting function is convex because the
    # positive part in lambda has nonnegative coefficient.
    q = F(1, 20)
    vertices = ((0, 0, 0, 0), (q, 0, 0, 0), (q, 0, q, 0),
                (0, q, 0, 0), (0, q, 0, -F(1, 15)))
    bounds = defaultdict(list)
    for u, w, sigma, d in vertices:
        a = F(2, 5) + d
        b = 2 - a
        r = 1 - u
        g = F(4, 5) - w
        lam = max(0, 2*d+w-2*sigma)
        H = 2*u + 2*sigma + lam
        m = F(6, 5) + w - 2*u
        z = m + 2*H
        first = H - g/2 + (z-F(6, 5))/2
        second = H - g/2 + 2*z - 3*a - b
        for name, loss in (
            ("first edge repeat", H+sigma-a),
            ("-log_Q D1 upper", z-4*a),
            ("rank three", z-b),
            ("options z-r", z-r),
            ("options 2z-b-2a", 2*z-b-2*a),
            ("nonunit endpoint", 2*H+F(3, 5)-g-a),
            ("small endpoint", 2*H-d-g),
            ("partner L/(M D1)", z-F(6, 5)-a),
            ("first row term", first),
            ("second row term", second),
            ("second + 16 gap", second + 16*(q-u-w)),
        ):
            bounds[name].append(loss)
    print("Convex upper bounds on the closed domain")
    for name, values in bounds.items():
        maximum = max(values)
        indices = [i for i, value in enumerate(values) if value == maximum]
        print(f"  {name:24} {str(maximum):>7}  at {indices}")
    assert [max(v) for v in bounds.values()] == [
        -F(3, 20), -F(1, 12), -F(1, 10), F(11, 20), F(3, 5),
        -F(1, 5), -F(2, 5), -F(1, 10), -F(1, 20), 0, 0]
    assert [i for i, v in enumerate(bounds["second row term"]) if v == 0] == [2]


PRIMES = (17, 19, 23, 29, 31)
MODULI = (1, 4, 8, 9, 12, 25, 27, 36, 49, 72, 121)
WORDS = tuple(permutations(PRIMES, 4))


def units(q):
    return [h for h in range(q) if gcd(h, q) == 1]


def middle():
    tests = Counter()
    for q in MODULI + (17, 17*17, 8*17, 17*19, 17*23, 19*23, 19*19):
        for s, t, l, f in WORDS:
            U, V = s*l, t*f
            for c in units(q):
                # All unit multiples of the primitive solution (V,U).
                x, y, z = V*c % q, U*c % q, s*f*c % q
                a, r1 = divmod(s*x-t*z, q)
                b, r2 = divmod(l*z-f*y, q)
                assert r1 == r2 == 0 and gcd(q, x, y) == 1
                assert U*x - V*y == q*(l*a+t*b)
                assert s*x-q*a == t*z and f*y+q*b == l*z
                assert gcd(q, y) == gcd(q, U) and gcd(q, x) == gcd(q, V)
                tests["triples"] += 1
                if gcd(q, y) > 1 or gcd(q, x) > 1:
                    tests["deleted"] += 1
                    tests["both endpoints nonunits"] += (gcd(q, x) > 1 and gcd(q, y) > 1)
                else:
                    assert gcd(q, U*V*z) == 1
                    tests["retained"] += 1
                    tests["opposite signs"] += (a*b < 0)
    assert all(tests.values())
    print("Exact endpoint and middle numerators", dict(tests))


def displacements():
    # The first edge has rounding integer -5, the second +7. Test both
    # zero displacement and W much larger than the common denominator.
    q = 72
    for scale in (0, 1, 10**8):
        A = 10**6 * (1 + scale)**2
        delta = [551*scale, 493*scale, 391*scale]
        h = [47, 61, 31]
        x, z, y = [(k+F(d, A))/q for k, d in zip(h, delta)]
        assert 17*x-19*z == -5 and 23*z-29*y == 7
        assert 391*x-551*y == 18
        assert (17*h[0]+5*q)//19 == (29*h[2]+7*q)//23 == h[1]
        assert q+max(delta) <= 2*(q+min(delta))
    print("Displacements passed at scales 0, 1, 10^8")


def rotations():
    totals = Counter()
    for q in MODULI:
        # The full row has vertices h with lift h/q. Include all distinct
        # ordered prime pairs as labels, allowing loops and parallel edges.
        paths = defaultdict(list)
        for x in units(q):
            for s, t, l, f in WORDS:
                z = s*x*pow(t, -1, q) % q
                y = l*z*pow(f, -1, q) % q
                paths[x, y].append((z, s, t, l, f))
        buckets = Counter()
        for ps in paths.values():
            buckets[1 << (len(ps).bit_length()-1)] += len(ps)
        D = max(buckets, key=buckets.get)
        images = set()
        for (x, y), ps in paths.items():
            if not D <= len(ps) < 2*D:
                continue
            totals["assigned paths"] += len(ps)
            for z, s, t, l, f in ps:
                U, V = s*l, t*f
                for w, S, T, L, Fp in ps:
                    Up, Vp = S*L, T*Fp
                    K = U*Vp - Up*V
                    assert K % q == 0
                    shared = gcd(U, Up)*gcd(V, Vp)
                    if shared > 1:
                        assert K % (q*shared) == 0
                        totals["excluded pairs"] += 1
                        continue
                    first = (z, x, w, t, s, S, T)
                    second = (z, y, w, l, f, Fp, L)
                    for i, j, k, a, b, c, d in (first, second):
                        assert (a*i-b*j) % q == (c*j-d*k) % q == 0
                        assert gcd(a*c, b*d) == 1
                    image = first, second
                    assert image not in images
                    images.add(image)
                    totals["pairs"] += 1
                    totals["coincident endpoints"] += (x == y)
                    totals["coincident middles"] += (w == z)
                    totals["square product"] += (t == S or s == T or l == Fp or f == L)
                    totals["loops"] += (x in (z, w) or y in (z, w))
                    totals["proper subset of endpoint pairs"] += (len(buckets) > 1)
    assert all(totals.values())
    print("Ordered path pair rotations", dict(totals))


if __name__ == "__main__":
    exponents()
    middle()
    displacements()
    rotations()
