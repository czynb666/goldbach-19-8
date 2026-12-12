"""Exact finite tests of the selector and packing in the current Lean project."""
from fractions import Fraction as F
from math import gcd, isqrt


def labels(order):
    return sorted((F(a, q), q) for q in range(1, order + 1)
                  for a in range(q) if gcd(a, q) == 1)


def offsets(rows, point):
    result = []
    for center, q in rows:
        b = (point - center) % 1
        if b > F(1, 2):
            b -= 1
        result.append((q * abs(b), b, center, q))
    return result


def packing():
    checks = omitted = seam = tie = 0
    for order in range(2, 17):
        rows = labels(order)
        for k, (a, q) in enumerate(rows):
            if k + 1 < len(rows):
                b, r = rows[k + 1]
            else:
                b, r = F(1), 1
            assert q * r * (b - a) == 1
            mid = F(a.numerator + b.numerator, q + r)
            for point, expected in ((a, a), ((a + mid)/2, a), (mid, b % 1),
                                    ((mid + b)/2, b % 1)):
                entries = offsets(rows, point)
                pick = min(entries)
                assert pick[2] == expected
                assert pick[0] <= F(1, order + 1)
                checks += 1
                seam += int(b == 1)
                if point == mid:
                    assert sum(item[0] == pick[0] for item in entries) == 2
                    assert pick[1] < 0
                    tie += 1
                sides = {True: [], False: []}
                for item in entries:
                    if item == pick:
                        continue
                    cost, beta, _, den = item
                    assert cost >= F(1, 2 * order)
                    length = F(1, 4 * order * den)
                    d = abs(beta)
                    assert F(1, 2 * order**2) <= d <= d + length <= 1
                    # The rational step before applying the logarithm.
                    assert (length / d)**2 <= 2 * length / (d + length)
                    sides[beta > 0].append((d, d + length))
                    omitted += 1
                for side in sides.values():
                    side.sort()
                    assert all(u[1] <= v[0] for u, v in zip(side, side[1:]))
    print(f"Checked {checks} observations with {tie} ties, {seam} at the seam")
    print(f"Checked {omitted} intervals at omitted centres")


def short():
    # Compare q, q|beta| against the fractional powers by cubing.
    positives = negatives = edges = 0
    for x in (4097, 17**3, 8000):
        order = isqrt(4*x)
        rows = labels(order)
        assert (2*order)**3 < x**2
        for point in (F(0), F(1, 2), F(1, 3), F(1, 137), F(123, 997),
                      F(1, 400), -F(1, 400), F(1, 20) + F(1, 8000)):
            entries = offsets(rows, point)
            found = [item for item in entries if item[3]**3 <= x and item[0]**3 * x**2 <= 1]
            if found:
                assert found == [min(entries)]
                positives += 1
                edges += int(found[0][0]**3 * x**2 == 1)
            else:
                negatives += 1
    assert positives and negatives and edges >= 3
    assert 2 * F(65, 96) + 1 + F(1, 48) == F(19, 8)
    print(f"Short arcs present at {positives} points, absent at {negatives}, exact cost ties {edges}")


if __name__ == "__main__":
    packing()
    short()
