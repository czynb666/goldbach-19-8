"""Integer stress tests for the v1.0.0 lattice and lifting arguments."""

from collections import Counter, defaultdict
from itertools import permutations, product
from math import gcd, isqrt


def dist(a, m):
    """m times the distance from a/m to an integer."""
    return min(a % m, (-a) % m)


def cross(a, b):
    x, y, z = a
    X, Y, Z = b
    return y * Z - z * Y, z * X - x * Z, x * Y - y * X


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def rank_stress():
    # Exact angles a/m, b/m. Only boxes with a positive collision.
    # N below is the actual cardinality, including zero, not a dyadic endpoint.
    tally = Counter()
    for m in (6, 8, 9, 12, 15, 25, 30, 36):
        for a, b in product(range(m), repeat=2):
            for H, Z in ((2, 6), (3, 11), (4, 19), (7, 9), (7, 35), (5, 81)):
                box = []
                for s, t in product(range(-H, H+1), repeat=2):
                    value = a * s - b * t
                    h = (2 * value + m) // (2 * m)
                    if abs(value - h*m) * Z <= m:
                        box.append((s, t, h))
                base = next((v for v in box if min(v[:2]) > 0), None)
                if base is None:
                    continue
                N = len(box)
                n = next((w for v in box if any(w := cross(base, v))), None)
                if n is None:
                    tally["rank 1"] += 1
                    # Explicit squared length bound 14 H^2/(ZN) for the dual.
                    assert Z * N > 14
                    found = False
                    for z in range(1, isqrt(14 * H**2 * Z // N) + 1):
                        e = dist(z*a, m)**2 + dist(z*b, m)**2
                        if (H**2 * e * Z**2 + z**2 * m**2)*N <= 14*H**2 * Z*m**2:
                            found = True
                            break
                    assert found, (a, b, m, H, Z, N)
                elif any(dot(n, v) for v in box):
                    tally["rank 3"] += 1
                    assert N * Z <= 512 * H**2
                else:
                    tally["rank 2"] += 1
                    # Primitive normal in the (s,t,h) coordinates.
                    hx, neg_hy, neg_q = (w // gcd(*n) for w in n)
                    q = -neg_q
                    err = (abs(q*a-m*hx), abs(q*b+m*neg_hy))
                    assert N * abs(q) <= 36 * H**2
                    assert N * max(err) * Z <= 36 * H*m
                    assert q or N*Z <= 36*H
                    if 0 in err:
                        tally["rank 2 with a vanishing minor"] += 1
                    if q == 0:
                        tally["rank 2 with q=0"] += 1
                    if q and N*Z > 36*H:
                        tally["rank 2 in nonzero-q regime"] += 1
    print("Collision boxes", dict(tally))


def crt_stress():
    # alpha=(y+K)/P with y equal to the cell centre. The scale for
    # theta_1 is 4 B p_1 and the scale for alpha is 4 B P.
    p1, p2, B, W = 5, 7, 1009, 331
    P = p1*p2
    tally = Counter()
    for k in (0, 1, 2, 3, 10, 47, 100, 250, 504, 765, 1007, 1008):
        y = 4*k + 2
        for q in range(1, W+1):
            fibres = Counter()
            for K in range(P):
                if dist(q * (y + 4*B*K), 4*B*P) > 4*W:
                    continue
                h = (q*y + 2*B)//(4*B)
                assert abs(q*y - 4*B*h) <= 4*W
                assert (h + q*K) % P == 0
                n1 = K % p1
                fibres[n1] += 1
                for delta in (-2, -1, 0, 1):  # includes the lower cell endpoint
                    theta = y + 4*B*n1 + delta
                    assert dist(q*theta, 4*B*p1) <= 6*W
                    if q % p2 == 0:
                        assert dist((q//p2)*theta, 4*B*p1)*p2 <= 6*W
            for size in fibres.values():
                assert size == gcd(q, p2)
                tally[gcd(q, P), size] += 1
    assert set(tally) == {(1, 1), (p1, 1), (p2, p2), (P, p2)}
    print("CRT nonempty fibres by (gcd(q,P), size)", dict(tally))


def row_stress():
    tally = Counter()
    for q in list(range(1, 181)) + [245, 385, 11**2*13, 11*13**2]:
        rows = defaultdict(list)
        for s, t, ell, f in permutations((11, 13, 17, 19)):
            U, V = s*ell, t*f
            g = gcd(V, q)
            for hx in range(q):
                if U*hx % g:
                    continue
                # Enumerate *all* solutions of V hy = U hx modulo q,
                # including the cases where V is a zero divisor.
                step = q // g
                y0 = (U*hx//g) * pow(V//g, -1, step) % step
                for hy in range(y0, q, step):
                    if gcd(q, hx, hy) != 1:
                        continue
                    gx, gy = gcd(q, hx), gcd(q, hy)
                    assert V % gx == U % gy == 0
                    if gx*gy > 1:
                        tally["discard both" if min(gx, gy) > 1 else "discard one"] += 1
                        continue
                    assert gcd(q, U*V) == 1
                    J = (U*hx - V*hy)//q
                    # Use a signed Bezout splitting, not the proposed numerator.
                    j1 = (J * pow(ell, -1, t)) % t - 2*t
                    j2 = (J - ell*j1)//t
                    assert ell*j1 + t*j2 == J
                    hz, rem = divmod(s*hx - q*j1, t)
                    assert not rem and ell*hz == f*hy + q*j2 and gcd(q, hz) == 1
                    rows[hx, hy].append((U, V))
                    tally["unit endpoints"] += 1
        for paths in rows.values():
            for (U, V), (u, v) in product(paths, repeat=2):
                K = U*v - u*V
                assert K % q == 0
                assert K % (q*gcd(U, u)) == K % (q*gcd(V, v)) == 0
                if K:
                    tally["nonzero K"] += 1
    # Deliberately skip endpoint reduction. Both exact plane equations
    # hold, but the extra divisibility by a shared prime fails.
    q, hx, hy = 143, 13, 11
    U, V, u, v = 11*17, 13*19, 11*19, 13*17
    K = U*v - u*V
    assert gcd(q, hx, hy) == 1 and (U*hx-V*hy) % q == (u*hx-v*hy) % q == 0
    assert K % q == 0 and K % (11*q) != 0
    print("Row equations", dict(tally))
    print("Without endpoint reduction, q =", q, "and K/q =", K//q)


if __name__ == "__main__":
    rank_stress()
    crt_stress()
    row_stress()
