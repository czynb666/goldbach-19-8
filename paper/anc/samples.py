"""Recheck affine inequalities and finite examples used in the sample section."""

from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import re


def exponent_checks():
    # In coordinates (c, u-c, w-7c/5) the closed base region is a simplex.
    # Each subsequent interval has affine endpoints in the previous variables.
    vertices = [
        (0, 0, 0),
        (F(1, 48), F(1, 48), F(7, 240)),
        (0, F(1, 20), 0),
        (0, 0, F(1, 20)),
    ]
    values = []
    for c, u, w in vertices:
        c, u, w = map(F, (c, u, w))
        t = F(1, 5) + w
        nu, n, height = 1 + t, 1 + t - u, (3 - t) / 2
        U = 1 + c - t
        for d in ((5*c - 4*w)/3, -c/5):
            a = F(2, 5) + d
            b = 2 - a
            assert (4*U - (2-c))/3 <= a <= (2-c)/5
            for r in (1-u, 1):
                target = 2*(n + height)
                gap1 = target - (n + a + t + (1-r) + 2*b)
                gap2 = target - (2*(1-r) + r + 2*t + (1+r+b))
                assert gap1 == a-t-u-(1-r)
                assert gap2 == a-t-2*u
                assert gap1 >= gap2 >= F(1, 12)
                values.append((r-2*a, b-2*(r-a), 2*r-b, gap1, gap2, b-n))
                for sigma in (0, u+r-1):
                    count = n+a-sigma
                    level = height-a+sigma
                    assert count+level == n+height
                    assert count+2*level-(1+r+b) == sigma-u+1-r
                    assert 2*b-2*level == nu-2*sigma
    minima = list(map(min, zip(*values)))
    assert min(minima) > 0
    print("Closed-region minima for r-2a, b-2(r-a), 2r-b, gap1, gap2, b-n")
    print(*minima)


def discrete_checks(bound=4096):
    smallest = [0] * (bound + 1)
    largest = [0] * (bound + 1)
    primes = []
    for p in range(2, bound + 1):
        if not smallest[p]:
            primes.append(p)
            for n in range(p, bound + 1, p):
                smallest[n] = smallest[n] or p
                largest[n] = p
    examples = 0
    for threshold in (2, 3, 5, 8, 9, 13, 17, 64):
        count = [0] * (bound + 1)
        for j in range(1, threshold):
            for p in primes:
                if j*p > bound:
                    break
                if j*p < threshold or largest[j] > p:
                    continue
                for k in range(1, bound//(j*p) + 1):
                    if k == 1 or p <= smallest[k]:
                        count[j*p*k] += 1
        assert count[threshold:] == [1] * (bound + 1 - threshold)
        examples += sum(count)
    moduli = 0
    for M in (2, 4, 8, 16):
        for q in range(4*M*M + 1, 4*M*M + 201):
            units = [p for p in primes if M <= p < 2*M and q % p]
            ratios = {p * pow(s, -1, q) % q for p, s in permutations(units, 2)}
            assert len(ratios) == len(units) * (len(units) - 1)
            moduli += 1
    print(examples, "ordered prefix examples and", moduli, "modulus tests passed")


def source_checks():
    src = Path(__file__).resolve().parents[1] / "src"
    sample = (src / "samples.tex").read_text(encoding="ascii")
    assert ";" not in sample and r"\tag" not in sample
    stack = []
    for token in re.findall(r"\\(?:begin|end)\{[^}]*\}|\\[\\()[\]{}]|[{}]", sample):
        if token in (r"\{", r"\}", r"\\"):
            continue
        if token.startswith(r"\begin"):
            stack.append(token.replace("begin", "end"))
        elif token in ("{", r"\(", r"\["):
            stack.append({"{": "}", r"\(": r"\)", r"\[": r"\]"}[token])
        else:
            expected = stack.pop()
            assert expected == token, (expected, token)
    assert not stack
    labels = re.findall(r"\\label\{([^}]+)\}", sample)
    assert "c-samples" in labels and all(s.startswith("c-") for s in labels)
    all_tex = "\n".join(p.read_text() for p in src.glob("*.tex"))
    all_labels = re.findall(r"\\label\{([^}]+)\}", all_tex)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", sample)
    for label in refs + labels:
        assert all_labels.count(label) == 1, label
    assert r"\eqref{c-samples}" in (src / "graph.tex").read_text()
    print("ASCII, delimiters, section labels and references passed")


if __name__ == "__main__":
    exponent_checks()
    discrete_checks()
    source_checks()
