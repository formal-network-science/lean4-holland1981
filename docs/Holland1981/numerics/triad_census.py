"""The triad census of Sampson's data (Figure 5) and Table 8, with the names of Figure 4 found from the
numbers of mutual, asymmetric and null dyads and the directions of the asymmetric ones."""
from collections import Counter
from itertools import combinations, permutations

from data import SAMPSON as X

NAMES = {
    "003": [], "012": [(0, 1)], "102": [(0, 1), (1, 0)], "021D": [(0, 1), (0, 2)],
    "021U": [(1, 0), (2, 0)], "021C": [(0, 1), (1, 2)], "111D": [(0, 1), (1, 0), (2, 0)],
    "111U": [(0, 1), (1, 0), (0, 2)], "030T": [(0, 1), (1, 2), (0, 2)],
    "030C": [(0, 1), (1, 2), (2, 0)], "201": [(0, 1), (1, 0), (0, 2), (2, 0)],
    "120D": [(0, 1), (0, 2), (1, 2), (2, 1)], "120U": [(1, 0), (2, 0), (1, 2), (2, 1)],
    "120C": [(0, 1), (2, 0), (1, 2), (2, 1)], "210": [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2)],
    "300": [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]}


def canonical(edges):
    return min(tuple(sorted((s[a], s[b]) for a, b in edges)) for s in permutations(range(3)))


if __name__ == "__main__":
    name = {canonical(e): k for k, e in NAMES.items()}
    assert len(name) == 16
    census = Counter()
    for t in combinations(range(len(X)), 3):
        census[name[canonical([(a, b) for a, b in permutations(range(3), 2) if X[t[a], t[b]]])]] += 1
    for k in NAMES:
        print(f"{k:5s}{census[k]:5d}")
    print("total", sum(census.values()))
