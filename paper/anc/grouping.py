"""Rational, independent arithmetic check for the two collision ranks.

v, c, p, k are the limiting exponents used for v, c_0, H, K.
We test all vertices of the closed parameter regions, including the
boundaries. Each exponent and each tested difference is affine.
"""
from fractions import Fraction as F
from itertools import combinations


def intersection(rows):
    # A row (a, b, c, d, e) means a*v+b*c_0+c*p+d*k <= e.
    m = [[F(x) for x in row] for row in rows]
    for i in range(4):
        pivot = next((j for j in range(i, 4) if m[j][i]), None)
        if pivot is None:
            return
        m[i], m[pivot] = m[pivot], m[i]
        m[i] = [x / m[i][i] for x in m[i]]
        for j in range(4):
            if j != i:
                m[j] = [x - m[j][i] * y for x, y in zip(m[j], m[i])]
    return tuple(row[-1] for row in m)


def vertices(constraints):
    for idx in combinations(constraints, 4):
        pt = intersection(idx)
        if pt and all(sum(x*y for x, y in zip(pt, row[:4])) <= row[4]
                      for row in constraints):
            yield pt


def exponents(v, c, p, k):
    h = F(3, 2) - v
    z = 2 - c - p
    assert z >= F(1, 2)
    assert (2*p-z)-k <= p-1-c+2*v <= 0
    assert k >= max(0, 2*h-2*z)
    rank_one = 1-(z+k)/2
    rank_two = 1+p-z-k
    assert rank_one <= F(1, 4) + v/2 <= F(5, 16)
    assert rank_two <= 2*v-c <= F(1, 4)

    def row_terms(u):
        common = 2*z+k-2*h+2*v+u
        return common+2*u, common+2*v+u

    x, y = row_terms(rank_one)
    assert x == 1-(p+c)/2+4*v-k/2
    assert y == 1-p-c+6*v
    s, t = row_terms(rank_two)
    assert s <= 8*v-3*c
    assert t <= 8*v-2*c
    return (rank_one, rank_two, *(a+4-4*v for a in (x, y, s, t)))


def main():
    limits = [
        (-1, 0, 0, 0, 0), (0, -1, 0, 0, 0),   # v,c >= 0
        (2, 1, 0, 0, F(1, 4)),                # c + 2v <= 1/4
        (0, 0, -1, 0, 0), (2, -1, 1, 0, 1),    # 0 <= p <= 1+c-2v
        (0, 0, 0, -1, 0), (0, 0, -2, 1, 0),    # 0 <= k <= 2p
        (-2, 2, 2, -1, 1),                    # k >= 2h-2z
    ]
    for gap in (False, True):
        if gap:
            limits.append((0, -1, -1, 0, -F(1, 2)))
        points = set(vertices(limits))
        assert points
        maxima = list(map(max, zip(*(exponents(*pt) for pt in points))))
        print('Restricted to p+c >= 1/2', gap, 'vertices', len(points))
        print('U maxima', *(str(x) for x in maxima[:2]))
        print('Fourth maxima', *(str(x) for x in maxima[2:]))
        if gap:
            assert max(maxima[2:]) <= F(19, 4)


if __name__ == '__main__':
    main()
