"""Small deterministic checks of the integer interpretation in paths.tex."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd

counters = Counter()
primes = (11, 13, 17, 19)
labels = [(s, t, l, f) for s, t, l, f in product(primes, repeat=4)
          if gcd(s * l, t * f) == 1]


def centered(a, q):
    return (a + q // 2) % q - q // 2


def check_bucket(pairs, U, V, d, B=100):
    image = set()
    maximum = 0
    for a, b in pairs:
        det = U * b - V * a
        assert B <= U and B <= a < 4 * B and gcd(U, V) == 1
        assert det % d == 0
        key = (a // B, det // d)
        assert key not in image
        image.add(key)
        maximum = max(maximum, abs(key[1]))
    assert len(pairs) <= 3 * (2 * maximum + 1)
    counters['finite product counts'] += 1


# Generate paths by the plane congruence. Solve j,k there first, then
# construct z independently from each edge. Keep signed representatives.
for q in range(1, 22):
    rows = defaultdict(list)
    for x, y in product(range(-(q // 2), q - q // 2), repeat=2):
        if gcd(q, x, y) != 1:
            continue
        for s, t, l, f in labels:
            U, V = s * l, t * f
            diff = U * x - V * y
            if diff % q:
                continue
            assert V % gcd(q, x) == U % gcd(q, y) == 0
            if gcd(q, x * y) != 1:
                counters['unreduced cases'] += 1
                continue
            assert gcd(q, U * V) == 1
            J = diff // q
            j = centered(pow(l, -1, t) * J, t)
            k = (J - l * j) // t
            assert l * j + t * k == J
            z = (s * x - q * j) // t
            assert s * x - t * z == q * j and l * z - f * y == q * k
            assert gcd(q, z) == 1
            rows[x, y].append((s, t, l, f, z, j, k))
            counters['reduced paths'] += 1
            if z < 0:
                counters['negative middle'] += 1
    for (x, y), paths in rows.items():
        pairs = {(s * l, t * f) for s, t, l, f, *_ in paths}
        for U, V in pairs:
            check_bucket(pairs, U, V, q)
            for p in primes:
                for i in (0, 1):
                    if (U, V)[i] % p == 0:
                        check_bucket({w for w in pairs if w[i] % p == 0}, U, V, q * p)
        for first, second in product(paths, repeat=2):
            s, t, l, f, z, j, k = first
            a, b, c, d, w, m, n = second
            U, V, R, S = s * l, t * f, a * c, b * d
            det = U * S - V * R
            assert det % q == 0
            if gcd(U, R) > 1 or gcd(V, S) > 1:
                for p in primes:
                    if gcd(U, R) % p == 0 or gcd(V, S) % p == 0:
                        assert det % (q * p) == 0
                counters['shared-side exclusions'] += 1
                continue
            assert gcd(t * a, s * b) == gcd(l * d, f * c) == 1
            assert t * a * z - s * b * w == q * (s * m - a * j)
            assert l * d * z - f * c * w == q * (d * k - f * n)
            counters['rotations'] += 1
            if t == a or s == b or l == d or f == c:
                counters['rotations with a square'] += 1
            if z == w:
                counters['coincident middle numerators'] += 1

# With U=B=1 and V=0 the general finite-set bound is attained.
for N in range(8):
    pairs = set(product(range(1, 4), range(-N, N + 1)))
    check_bucket(pairs, 1, 0, 1, 1)
    assert len(pairs) == 3 * (2 * N + 1)
    counters['sharp finite counts'] += 1

assert len(counters) == 9 and all(counters.values())
for key, value in sorted(counters.items()):
    print(f'{value:8d}  {key}')
