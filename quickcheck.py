"""Recover two witnesses from the paper. Standard library, exact arithmetic.

The enumeration proves attainability for these inputs. For the exclusion
of every smaller input see Theorem 2 and the separate covering trees.
"""
from fractions import Fraction
from itertools import accumulate, product
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise ValueError(message)


def read_demands():
    tex = (Path(__file__).resolve().parent / "paper/paper.tex").read_text("utf8")
    block = tex.split(r"\textbf{24 vertices.} The two lists are", 1)[1]
    block = block.split(r"\end{aligned}", 1)[0]
    pairs = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+)\)", block)]
    links = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", block)]
    # K. Däubel, AlphaEvolve problem 61, issue 12, comment 6147523981.
    require(pairs == [(4, 4), (5, 11), (12, 2), (8, 8), (2, 12), (11, 5)] * 2,
            "twelve split pairs in sixteenths")
    require(len(links) == 9, "auxiliary demands")
    return pairs, links


def sequence(pairs):
    scores = []
    for steps in product(*[(-a, b) for a, b in pairs]):
        total = sum(steps)
        scores.append(max(abs(2*s - total) for s in accumulate(steps, initial=0)))
    best = min(scores)
    require((len(scores), best, scores.count(best)) == (4096, 18, 32), "sequence")
    print(f"12 pairs: {len(scores):,} choices, score {Fraction(best,16)}, "
          f"{scores.count(best)} minimizers")


def network(pairs, links):
    # The last two entries store twice the amounts on the two arcs.
    m = len(pairs)
    n = 2*m
    demands = [(i, m, (a+b)//2, a, b) for i, (a, b) in enumerate(pairs)]
    demands += [(i, k, w, 2*w, 0) for i, k, w in links]
    endpoints = set()
    fractional = [0]*n
    total = 0
    for i, k, w, a, b in demands:
        require(0 <= i < n and 0 < k < n and a+b == 2*w and w > 0, "demand")
        endpoints.add(tuple(sorted((i, (i+k) % n))))
        total += w*min(k, n-k)
        for j in range(n):
            fractional[j] += a if (j-i) % n < k else b
    require(len(endpoints) == len(demands) == 21, "distinct endpoints")
    largest = max(d[2] for d in demands)
    # Average load is at least the sum of shortest-path costs divided by n.
    lower = Fraction(total, n)
    require(set(fractional) == {2*lower}, "fractional optimum")

    def load_vectors(group):
        rows = [(0,)*n]
        for i, k, w, _, _ in group:
            arc = tuple(w if (j-i) % n < k else 0 for j in range(n))
            other = tuple(w-x for x in arc)
            rows = [tuple(map(int.__add__, row, option))
                    for row in rows for option in (arc, other)]
        return rows

    # Both arcs are tested for every demand, including the nine auxiliaries.
    left, right = load_vectors(demands[:m]), load_vectors(demands[m:])
    best = sum(d[2] for d in demands) + 1
    count = 0
    for x in left:
        for y in right:
            peak = max(map(int.__add__, x, y))
            if peak < best:
                best, count = peak, 1
            elif peak == best:
                count += 1
    gap = (best-lower)/largest
    require(len(left)*len(right) == 2**21, "all routings")
    require((largest, lower, best, count, gap) == (8, 50, 59, 50, Fraction(9, 8)),
            "network optima")
    print(f"24 vertices: {len(left)*len(right):,} routings, D = {largest}, "
          f"L* = {lower}, L = {best}, gap = {gap}, {count} minimizers")


if __name__ == "__main__":
    pairs, links = read_demands()
    sequence(pairs)
    network(pairs, links)
