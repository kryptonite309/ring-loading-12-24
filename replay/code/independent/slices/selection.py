"""Select two deterministic jobs per length from the complete frontier."""
from hashlib import sha256
from heapq import nsmallest


def sample(n, lines):
    seed = f"ring-slice-v1 {n} ".encode("ascii")
    chosen = nsmallest(2, lines, key=lambda line: (sha256(seed+line).digest(),line))
    if len(chosen)!=2 or chosen[0]==chosen[1]:
        raise ValueError("expected two different jobs")
    return [row.split()[0].decode("ascii") for row in chosen]
