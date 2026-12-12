"""Independent finite checks for graph.tex. Run with python3, no TeX or Lean."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import re


def check_exponents():
    # Endpoints of successive affine intervals on a relaxation with 0 <= lam <= w.
    margins = []
    for u, w in [(F(0), F(0)), (F(1, 20), F(0)), (F(0), F(1, 20))]:
        for d, sigma, lam in product([0, -4*w/3], [0, u], [0, w]):
            nu = F(6, 5) + w
            a = F(2, 5) + d
            b = 2 - a
            for pi in [0, sigma]:
                for e, xi in product([0, u-pi], [0, a-pi]):
                    n = nu - 2*sigma - e
                    r0 = u - e
                    ns = nu - 2*u + e
                    I = nu - u + a - sigma
                    Is, Iy = I-a+pi, I-n
                    assert Is + Iy == ns+a+pi and I + Iy == ns+2*a
                    L1 = 2*I - (nu-u)
                    groups = a-pi+n
                    L2 = 2*L1 - groups
                    assert L2 == n+3*a-2*r0+pi
                    deg = a-pi-xi
                    zero = a-pi+deg+2*n-(b-a)
                    main = deg+b+n-(b-a)
                    assert zero-main == 2*d+w-2*sigma-e-pi
                    E = main+lam
                    rectangles = 2*L2-E
                    H = 2*r0+2*sigma-3*pi-xi+lam
                    assert E == n+2*a-pi-xi+lam
                    assert rectangles == n+4*a-4*r0+3*pi+xi-lam
                    assert rectangles-(I+Iy) == 2*a-H
                    assert ns+2*pi+xi+2*H == nu+2*u+4*sigma-3*e-4*pi-xi+2*lam
                    margins.append((a-sigma, L1-groups-sigma, L2-E-sigma, a-H-sigma,
                                    b-F(3, 2)))
    minima = tuple(map(min, zip(*margins)))
    assert minima == (F(1, 3), F(3, 10), F(1, 4), F(3, 20), F(1, 10))
    print('Minimum gaps for I/N, second labels, diagonal, one label, B/W',
          *minima)


def check_exchange():
    # Synthetic incidence map with repeated fibres, loops and missing entries.
    primes = (11, 13, 17, 19, 23)
    observations = range(10)
    cell = {(i, p): (i*p + p//3) % 3 for i in observations for p in primes
            if (i+p) % 7}
    walks = defaultdict(list)
    for (i, p), y in cell.items():
        for s in primes:
            if p != s and (i, s) in cell:
                walks[p, cell[i, s]].append((i, s, y))
    records = defaultdict(list)
    for (p, _), group in walks.items():
        for (i, s, y), (k, t, z) in product(group, repeat=2):
            if s != t:
                records[s, t, y, z].append((p, (i, k)))
    edges = [(s, t, x, z, p, q)
             for (s, t, _, _), group in records.items()
             for (p, x), (q, z) in product(group, repeat=2) if p != q]
    direct = set()
    for s, t in permutations(primes, 2):
        vertices = [(i, k) for (i, l), y in cell.items() if l == s
                    for k in observations if cell.get((k, t)) == y]
        for p, q in permutations(set(primes) - {s, t}, 2):
            for x, z in product(vertices, repeat=2):
                if all((i, p) in cell and cell[i, p] == cell.get((k, q))
                       for i, k in zip(x, z)):
                    direct.add((s, t, x, z, p, q))
    assert len(set(edges)) == len(edges) and set(edges) == direct
    assert all((s, t, z, x, q, p) in direct for s, t, x, z, p, q in edges)
    loops = sum(x == z for _, _, x, z, _, _ in edges)
    assert loops and any(y == z and len(group) > 1 for (_, _, y, z), group in records.items())
    print('Ordered edges reconstructed exactly', len(edges), 'including loops', loops)


def check_lifts():
    # All original angles i/Y. Store alpha as its numerator over 2A.
    M, B, p1, p2, s, t = 11, 317, 11, 13, 17, 19
    Y, P, A = M*B, p1*p2, B*p1*p2
    W = P

    def dist(n, d):
        return min(n % d, -n % d)

    def cell(i, p):
        return (p*i % Y)//M

    inv = pow(p1, -1, p2)
    fibres = defaultdict(list)
    for k in range(Y):
        fibres[cell(k, p2)].append(k)
    vertices = []
    targets = defaultdict(list)
    for i in range(Y):
        y = cell(i, p1)
        for k in fibres[y]:
            h1, h2 = p1*i//Y, p2*k//Y
            K = h1 + p1*((h2-h1)*inv % p2)
            alpha = 2*y + 1 + 2*B*K
            assert 0 <= alpha < 2*A
            for j, p in [(i, p1), (k, p2)]:
                assert 2*B*p*dist(2*A*j-(P//p)*alpha*Y, 2*A*Y) <= 2*A*Y
            vertices.append((i, k, alpha))
            targets[cell(i, t), cell(k, t)].append(alpha)
    edges = 0
    for i, k, alpha in vertices:
        for beta in targets[cell(i, s), cell(k, s)]:
            assert dist(s*alpha-t*beta, 2*A) <= 2*p1+s+t
            edges += 1
    assert edges
    hits = [0, 0, 0]
    for q in range(1, W+1):
        branches = {}
        for i, k, alpha in vertices:
            if dist(q*alpha, 2*A) > 2*W:
                continue
            if q % p2:
                assert branches.setdefault(i, alpha) == alpha
                hits[0] += 1
            else:
                assert 2*p2*dist((q//p2)*i, Y) <= 3*W
                hits[1 if q % P else 2] += 1
    assert min(hits) > 0
    print('CRT vertices and edges', len(vertices), edges)
    print('Counts tested for p2 not dividing q, p2 alone, both primes', *hits)


def check_source():
    root = Path(__file__).resolve().parents[1] / 'src'
    body = (root / 'graph.tex').read_text(encoding='ascii')
    assert ';' not in body and r'\tag{' not in body
    assert body.count(r'\(') == body.count(r'\)')
    assert body.count(r'\[') == body.count(r'\]')
    stack = []
    for kind, name in re.findall(r'\\(begin|end)\{(\w+)\}', body):
        if kind == 'begin':
            stack.append(name)
        else:
            assert stack.pop() == name
    assert not stack
    braces = 0
    for char in re.findall(r'(?<!\\)[{}]', body):
        braces += 1 if char == '{' else -1
        assert braces >= 0
    assert braces == 0
    labels = re.findall(r'\\label\{([^}]+)\}', body)
    assert all(label.startswith('d-') for label in labels)
    assert len(labels) == len(set(labels))
    assert {'d-lifts', 'd-counts'} <= set(labels)
    refs = set(re.findall(r'\\eqref\{([^}]+)\}', body))
    all_sources = '\n'.join(path.read_text() for path in root.glob('*.tex'))
    for ref in refs:
        assert all_sources.count(r'\label{' + ref + '}') == 1, ref
    print('ASCII, brace, environment and reference checks passed', len(labels), 'labels')


if __name__ == '__main__':
    check_exponents()
    check_exchange()
    check_lifts()
    check_source()
