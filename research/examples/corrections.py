"""Two exact finite checks for the corrections in guides/07.md."""
from itertools import product
from math import isqrt


def mu(n):
    value = 1
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            value *= -1
    return -value if n > 1 else value


def check_support():
    a = [mu(n) for n in range(8, 16)]
    c = [sum(x * y for x, y in zip(a[d:], a)) for d in range(1, 8)]
    assert c == [-1, 0, -2, 0, 1, 0, 0]
    print("Nonzero shifts 1 through 7:", c)


# Pairs represent x + y sqrt(3). Complex numbers are pairs of these pairs.
def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def outer(u, v):
    x, y = u
    z, w = v
    return add(mul(x, z), mul(y, w)), add(mul(y, z), neg(mul(x, w)))


def sample(q, a, sign):
    # Twice the real and imaginary parts of 1 + i e(2a/q).
    # For q = 2 the common factor e(3a/q) contributes (-1)^a.
    if q == 2:
        s = 2 * (-1) ** a
        return (s, 0), (s, 0)
    k = 2 * a * sign % 3
    return (2, (0, -1, 1)[k]), ((2, -1, -1)[k], 0)


def norm(sign):
    total = (0, 0)
    for a, b in product(range(2, 7), repeat=2):
        x, y = ((0, 0), (0, 0))
        for q in (2, 3):
            u, v = outer(sample(q, a, sign), sample(q, b, sign))
            x, y = add(x, u), add(y, v)
        total = add(total, add(mul(x, x), mul(y, y)))
    assert all(t % 16 == 0 for t in total)
    return tuple(t // 16 for t in total)


if __name__ == "__main__":
    check_support()
    assert norm(1) == (211, -16)
    assert norm(-1) == (211, 16)
    print("Squared norms, as coefficients of 1 and sqrt(3):", norm(1), norm(-1))
