"""Checks for the post-review sections. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

def sizes():
    rho=F(23,20)
    assert rho**63>2**12
    assert 70*(rho**(1008-6)-1)>11*2160*2**192
    assert 36*rho**5<100 and 97*rho**5<200 and 100*rho**5<400
    assert F(5,4)**5<4
    v=[[0]*6 for _ in range(6)]
    for d in range(1009):
        x,y,z=v[-3],v[-4],v[-6]
        u=[min(7+2*x[min(i+1,2)],
               7+x[min(i+1,5)]+(y[min(i-2,2)] if i>=2 else 0),
               15+y[4]+z[4]) for i in range(6)]
        assert u==sorted(u) and u[4]==u[5]
        assert 4*u[0]>=u[4] and 2*u[1]>=u[4]
        v.append(u)
    for P,cap in [(64,9300),(128,12101040),(256,10*3**33),(512,10*3**63),(1024,2160*2**192)]:
        k=63*P//64+6
        T=min(7+v[k-4][5]+2*v[k-5][2],15+v[k-4][4]+2*v[k-6][4])
        assert 10*T>=11*cap
    print('Root slack and relative-growth inputs PASS')

def poly(n,c,d):
    b=[1]+[0]*d
    for _ in range(n):
        b=[sum(v*b[i-j] for j,v in enumerate(c) if j<=i) for i in range(d+1)]
    return b[d]

def paths(es,s,t):
    g={}
    for a,b in es:
        g.setdefault(a,set()).add(b)
        g.setdefault(b,set()).add(a)
    count=Counter()
    todo=[(s,{s})]
    while todo:
        u,seen=todo.pop()
        if u==t: count[len(seen)]+=1
        else: todo.extend((x,seen|{x}) for x in g[u]-seen)
    return count

def local():
    H=[tuple(map(int,e)) for e in '13 34 42 51 26 35 50 06 64'.split()]
    Z=H+[(a+7,b+7) for a,b in H]+[(1,8),(2,14),(9,14)]
    for es,ports,order,amin,smaller in [([(0,1),(1,2),(2,0)],[0,1,2],3,[2,2],[1,1]),
            (H,[0,1,2],7,[3,4],[2,2]),(Z,[14,7,0],15,[4,6],[3,4])]:
        for s,t in combinations(ports,2):
            j=int(ports[0] not in (s,t))
            c=paths(es,s,t)
            assert sorted(c)==list(range(amin[j],order+1))
            assert min(c)<=2*smaller[j] and c[min(c)]==1
            if order==7 and not j:
                a=[c[k] for k in sorted(c)]
                assert a==[1,1,1,2,1]
                assert poly(17,a,13)==124065184 and poly(16,a,16)==581746503
    for t in range(1,257):
        r=16*t+1
        assert 32*t<3*r<64*t==4*r-4<4*r-3<7*r<128*t
    print('Switch coefficients and boundary intervals PASS')

def matching():
    # Free choices of a local pair or a pair across one parent edge.
    # Up to eight parents with multiplicities 1 or 2 on a path.
    tests=0
    for n in range(1,9):
        for counts in product((1,2),repeat=n):
            def best(i):
                if i>=n:return 0
                return max((counts[i]==2)+best(i+1),
                           1+best(i+2) if i+1<n else 0)
            predicted=sum(len(run)%2 for run in ''.join(map(str,counts)).split('2'))
            assert sum(counts)-2*best(0)==predicted
            tests+=1
    print('Parent paths checked',tests)

def exceptional():
    found=set()
    for a,b,c in product(range(12),repeat=3):
        t=a+b+c
        for l in range(1,12,2):
            q=t+l+1
            p=q+a+3*b+7*c
            if q>=2*l+2 and p>=4 and p&(p-1)==0 and a+3*b+9*c<=3:
                found.add((p,q,l,a,b,c))
    assert found=={(8,5,1,3,0,0)}
    print('Small surviving ring profile',sorted(found))

if __name__=='__main__':
    sizes()
    local()
    matching()
    exceptional()
    print('Additional checks PASS')
