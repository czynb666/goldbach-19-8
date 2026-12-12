"""Finite checks of the prime-label interpretation and the fixed-middle count."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd

primes = (2, 3, 5, 7)


def primitive(labels):
    s, t, l, f = labels
    return gcd(s * l, t * f) == 1


def compatible(a, b):
    return all(i != j for i, j in zip(a, b))


def rotate(a, b):
    s, t, l, f = a
    u, v, j, k = b
    return (t, s, u, v), (l, f, k, j)


def check_labels():
    inputs = []
    for labels in product(primes, repeat=4):
        s, t, l, f = labels
        assert primitive(labels) == (s != t and l != f and s != f and l != t)
        if primitive(labels):
            inputs.append(labels)
    count = repeated = 0
    for a, b in product(inputs, repeat=2):
        if not compatible(a, b):
            continue
        u, v = rotate(a, b)
        assert primitive(u) and primitive(v)
        assert (u[1], u[0], v[0], v[1]) == a
        assert (u[2], u[3], v[3], v[2]) == b
        count += 1
        repeated += min(len(set(u)), len(set(v))) < 4
    print(f"All {len(inputs)} primitive quadruples, {count} compatible ordered pairs, "
          f"{repeated} pairs with repeated labels after rotation.")


def check_rows():
    # Each generator includes its reversal. The loops and parallel edges
    # exercise coincidences of vertices and distinct ordered labels.
    base = [(0, 1, 2, 3), (1, 2, 5, 7), (0, 3, 3, 2), (3, 2, 7, 5),
            (0, 1, 3, 2), (1, 2, 7, 5), (0, 0, 2, 5), (1, 1, 3, 7),
            (2, 3, 2, 7), (0, 2, 3, 5), (2, 2, 5, 3), (0, 1, 7, 5)]
    vertices = range(4)
    checked = irregular = rotations = loops = 0
    for mask in range(1 << len(base)):
        out = defaultdict(set)
        for bit, (x, y, a, b) in enumerate(base):
            if mask >> bit & 1:
                out[x].add((y, a, b))
                out[y].add((x, b, a))
        all_paths = defaultdict(set)
        selected = defaultdict(set)
        for x in vertices:
            for z, s, t in out[x]:
                for y, l, f in out[z]:
                    labels = s, t, l, f
                    if primitive(labels):
                        all_paths[x, y].add((z, labels))
                    if len(set(labels)) == 4:
                        selected[x, y].add((z, labels))
        L = max(map(len, all_paths.values()), default=0)
        pcount = Counter()
        images = defaultdict(set)
        for (x, y), paths in selected.items():
            bad = max(sum(not compatible(a, b) for _, b in paths) for _, a in paths)
            if len(paths) < 2 or bad > 1:
                continue
            checked += 1
            loops += x == y
            for z, a in paths:
                pcount[z] += 1
                for w, b in paths:
                    if not compatible(a, b):
                        continue
                    u, v = rotate(a, b)
                    assert (x, u) in all_paths[z, w] and (y, v) in all_paths[z, w]
                    image = w, x, y, u, v
                    assert image not in images[z]
                    images[z].add(image)
                    rotations += 1
        # D = B = 1 applies to every surviving endpoint pair in this test.
        for z in vertices:
            assert pcount[z] <= len(images[z]) <= len(vertices) * L**2
            assert pcount[z] <= len(out[z])**2
        degree = [len(out[z]) for z in vertices]
        irregular += bool(pcount) and len(set(degree)) > 1
        assert sum(pcount.values())**2 <= len(vertices) * L**2 * sum(degree)**2
    print(f"All {1 << len(base)} subrows of the fixture, {irregular} irregular rows "
          f"with assigned paths, {checked} endpoint classes ({loops} diagonal), "
          f"{rotations} ordered rotations.")


if __name__ == '__main__':
    check_labels()
    check_rows()
