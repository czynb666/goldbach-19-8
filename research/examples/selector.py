"""Exact interval check of the two-edge example in guides/03.md."""
from math import gcd, isqrt

S = 10**30


def num(n):
    return (n * S, n * S)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[1], -a[0])


def div(a, n):
    return (a[0] // n, -((-a[1]) // n))


def mul(a, b):
    values = [x * y for x in a for y in b]
    return div((min(values), max(values)), S)


def sqrt(a):
    return (isqrt(S * a[0]), isqrt(S * a[1]) + 1)


def cadd(a, b):
    return (add(a[0], b[0]), add(a[1], b[1]))


def cmul(a, b):
    re = add(mul(a[0], b[0]), neg(mul(a[1], b[1])))
    im = add(mul(a[1], b[0]), mul(a[0], b[1]))
    return (re, im)


def abs2(a):
    return add(mul(a[0], a[0]), mul(a[1], a[1]))


def mobius(n):
    sign = 1
    for p in range(2, n + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
    return sign


def run():
    r = sqrt(num(5))
    h = div(sqrt(num(2)), 2)
    roots = {
        5: (div(add(r, num(-1)), 4), div(sqrt(add(num(10), mul(num(2), r))), 4)),
        6: (div(num(1), 2), div(sqrt(num(3)), 2)),
        8: (h, h),
    }
    vectors = {}
    for d, base in roots.items():
        residues = [sum(mobius(n) for n in range(32, 64) if n % d == a) for a in range(d)]
        powers = [(num(1), num(0))]
        for _ in range(1, d):
            powers.append(cmul(powers[-1], base))
        for b in range(1, d):
            if gcd(b, d) != 1:
                continue
            v = []
            for m in (1, 2):
                val = (num(0), num(0))
                for i, weight in enumerate(residues):
                    val = cadd(val, cmul((num(weight), num(0)), powers[(i * m * b) % d]))
                v.append(val)
            vectors[d, b] = v

    def score(a, key):
        val = (num(0), num(0))
        for x, y in zip(vectors[5, a], vectors[key]):
            val = cadd(val, cmul((x[0], neg(x[1])), y))
        return abs2(val)

    partners = [p for p in vectors if p[0] != 5]
    table = []
    for a in range(1, 5):
        row = []
        for k in partners:
            lo, hi = score(a, k)
            floor = lo // S
            if not floor * S < lo <= hi < (floor + 1) * S:
                raise ArithmeticError("Interval did not resolve a strict floor")
            row.append(floor)
        table.append(row)
        print(a, row)
    if table[:2] != [[832, 1218, 90, 432, 301, 315], [117, 82, 135, 627, 638, 114]]:
        raise ArithmeticError("Guide and computed table disagree")
    shared = max(max(row[:2]) + max(row[2:]) for row in table) + 2
    separate = max(max(row[:2]) for row in table) + max(max(row[2:]) for row in table)
    if (shared, separate) != (1652, 1856):
        raise ArithmeticError("Wrong bounds")
    print(f"Shared choice < {shared}. Separate choices > {separate}.")


if __name__ == "__main__":
    run()
