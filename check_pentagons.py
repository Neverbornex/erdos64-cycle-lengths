"""Finite checks for the pentagon-factor draft, Python 3.10+ standard library.

The arithmetic check covers finite prefixes only. The second test constructs
ordinary simple graphs, without using any table of permitted turn sums.
"""
from itertools import product


def power(k):
    return k >= 4 and k & (k - 1) == 0


def arithmetic():
    # Each cost includes the link exiting a pentagon.
    costs = {"o": (1,), "a": (2, 5), "b": (3, 4)}
    missed = set()
    tested = 0
    for offset in range(3):
        word = ""
        sums = {0}
        for i in range(96):
            x = "baa"[(offset + i) % 3]
            word += x
            sums = {s + v for s in sums for v in costs[x]}
            for closing, values in costs.items():
                tested += 1
                if not any(power(s + v) for s in sums for v in values):
                    missed.add((word, closing))
    assert missed == {("a","o"), ("aa","a"), ("ab","o"), ("ba","o"),
                      ("aaba","a"), ("abaa","a")}
    print("Arithmetic cases:", tested, "distinct exceptions:", sorted(missed))


def has_dyadic(n, links):
    # Local vertex v on H_i is numbered 5*i+v. Enumerate vertex-simple cycles
    # in the physical graph, breaking start symmetry at the smallest vertex.
    adjacency = [set() for _ in range(5*n)]

    def edge(a,b):
        assert a != b and b not in adjacency[a]
        adjacency[a].add(b)
        adjacency[b].add(a)

    for i in range(n):
        for v in range(5):
            edge(5*i + v, 5*i + (v + 1) % 5)
    for i,a,j,b in links:
        edge(5*i + a,5*j + b)

    def dfs(first, v, seen):
        if power(len(seen)) and first in adjacency[v]:
            return True
        return any(dfs(first,u,seen | {u}) for u in adjacency[v]
                   if u > first and u not in seen)

    return any(dfs(v,v,{v}) for v in range(5*n))


def routing():
    # After the long-return lemma it suffices to retain at most four earlier
    # pentagons. Rotate/reflect each pentagon independently, taking arrival 0
    # and path departure +1 or +2. At the earliest one only departure matters.
    # An offending exit could have other edges. We keep just one per exit.
    tested, survivors, repairs = 0, [], 0
    for phase,i,j,a,b in product(range(3),range(1,5),range(1,5),range(5),range(5)):
        def step(h):
            return (2,1,1)[(phase-h) % 3]
        n = max(i,j)+1
        chain = [(h,step(h),h-1,0) for h in range(1,n)]
        links = chain + [(0,step(0),i,a), (0,5-step(0),j,b)]
        tested += 1
        if has_dyadic(n,links):
            continue
        survivors.append((phase,i,j,a,b))
        # Both offending edges go to the port of H_2 used to leave for H_1.
        # Priority requires a second edge from that port into H_1. Its target
        # differs from the arrival (simplicity) and departure (clean port).
        assert i == j == 2 and a == b == step(2) and step(0) == 2
        for second in set(range(5)) - {0,step(1)}:
            assert has_dyadic(n,links + [(2,a,1,second)])
            repairs += 1
    assert tested == 1200 and len(survivors) == 1 and repairs == 3
    print("Physical graphs:", tested, "before priority, survivors:", survivors)
    print("Completions with extra edge:", repairs, "survivors: 0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    arithmetic()
    routing()
