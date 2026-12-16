"""Independent finite checks using pairs of Eisenstein integers.
This is separate from the Lean proof. No external modules."""
from itertools import product
from collections import deque

one = (1, 0)
zero = (0, 0)
ident = (one, zero)
roots = (one, (0, 1), (-1, -1))

def add(a,b): return (a[0]+b[0], a[1]+b[1])
def scale(k,a): return (k*a[0], k*a[1])
def conj(a): return (a[0]-a[1], -a[1])
def times(a,b):
    x,y = a
    u,v = b
    return (x*u-y*v, x*v+y*u-y*v)
def norm(x):
    a,b = x
    n = add(times(a,conj(a)),times(b,conj(b)))
    assert n[1] == 0
    return n[0]
def res(x,m): return tuple((a%m,b%m) for a,b in x)

def turn(x,i,rev):
    a,b = x
    r = scale(-1 if rev else 1, roots[i])
    return add(a,scale(-1,times(b,conj(r)))), add(times(a,r), b)

def find_cycle(graph):
    q = deque([ident])
    path = {ident:[ident]}
    while q:
        u = q.popleft()
        for v in graph[u]:
            if v not in path:
                path[v] = path[u]+[v]
                q.append(v)
            elif len(path[u]) < 2 or v != path[u][-2]:
                a,b = path[u],path[v]
                k = 0
                while k < min(len(a),len(b)) and a[k] == b[k]:
                    k += 1
                cycle = a[k-1:]+b[k:][::-1]
                if len(cycle) >= 3: return cycle

def check(m):
    vertices = set()
    for a,b,c,d in product(range(m),repeat=4):
        x = ((a,b),(c,d))
        if norm(x)%m in (1,2):
            vertices.add(x)
    ss = [s for s in range(m) if s%5 in (1,2)]
    seen = set()
    graph = {}
    for x in vertices:
        n = norm(x)%m
        for s in ss:
            key = res([scale(s,z) for z in x],m)
            assert norm(key)%5 in ((1,4) if n==1 else (2,3))
            assert key not in seen
            seen.add(key)
        factor = (m+1)//2 if n==2 else 1
        ns = [res([scale(factor,z) for z in turn(x,i,n==2)],m) for i in range(3)]
        assert len(set(ns)) == 3 and x not in ns
        assert all(y in vertices and norm(y)%m == 3-n for y in ns)
        graph[x] = ns
    assert all(graph[y][i]==x for x in graph for i,y in enumerate(graph[x]))
    assert len(seen) == len(vertices)*len(ss) and 2*len(vertices) <= 5*m**3
    cycle = find_cycle(graph)
    assert len(cycle) == len(set(cycle)) and len(cycle)%2==0
    for seq in (cycle,cycle[::-1]):
        for k in range(len(seq)):
            walk = seq[k:]+seq[:k]
            labels = [graph[x].index(y) for x,y in zip(walk,walk[1:]+walk[:1])]
            assert all(i!=j for i,j in zip(labels,labels[1:]+labels[:1]))
            w = ident
            for x,i in zip(walk,labels):
                w = turn(w,i,norm(x)%m==2)
            assert norm(w) == 2**len(seq)
            assert res(w,m) == ((pow(2,len(seq)//2,m),0),zero)
    # Opposite scalars collide. Omitting the reverse half leaves the vertex set.
    neg = res([scale(-1,z) for z in ident],m)
    assert neg != ident and neg in vertices
    assert res([scale(m-1,z) for z in neg],m)==ident
    bad = res(turn(turn(ident,0,False),0,True),m)
    assert bad == ((2,0),zero) and bad not in vertices
    print(f"M={m} sides={sum(norm(x)%m==1 for x in vertices)}+{sum(norm(x)%m==2 for x in vertices)} "
          f"order_check={2*len(vertices)}<={5*m**3} images={len(seen)} "
          f"sample_cycle={len(cycle)} scalar={pow(2,len(cycle)//2,m)}")
    print("PASS all vertices, labels, images, sample cycle rotations and negative controls")
if __name__ == "__main__":
    if not __debug__: raise SystemExit("Do not disable assertions")
    for m in (5,25):
        check(m)
