"""Exact rational check of the Lean statements, coded from their printed definitions. Run: python3 -I -B check_claws.py"""
from fractions import Fraction as F
from itertools import combinations
import random
random.seed(28)
def run(n,E,x,ws):
    A=[set() for _ in range(n)]
    for a,b in E: A[a].add(b);A[b].add(a)
    subs=lambda s:[frozenset(c) for k in range(len(s)+1) for c in combinations(sorted(s),k)]
    ind=lambda T:all(b not in A[a] for a in T for b in T)
    def pr(T):
        p=F(1)
        for t in T:p*=x[t]
        return p
    I=[T for T in subs(range(n)) if ind(T)]; Z=sum(map(pr,I))
    H=[1+x[v]+sum(x[u] for u in A[v]) for v in range(n)]
    lw=lambda S,k:sum((pr(T) for T in subs(S) if ind(T) and len(T)>=k),F(0))
    L=[H[v]**2+lw(A[v],2)+sum(x[u]*H[u]*(1-1/lw(A[v]-A[u]-{u},0)) for u in A[v]) for v in range(n)]
    jv={(u,v):sum(pr(T) for T in I if not T&(A[u]|A[v]|{u,v}))/Z for u in range(n) for v in A[u]}
    def comp(v,ok):
        S={v};st=[v]
        while st:
            for b in A[st.pop()]:
                if b in ok and b not in S:S.add(b);st.append(b)
        return S
    claw={v for v in range(n) if any(ind(T) for T in combinations(sorted(A[v]),3))}
    D=[L[v] if comp(v,set(range(n)))&claw else H[v]**2 for v in range(n)]
    sup={v for v in range(n) if x[v]>0}
    full=lambda C:all(b in A[a] for a in C for b in C if a!=b)
    out=[0,0]
    for w in ws:
        f=[sum((w[v] for v in T),F(0)) for T in I]
        m=sum(pr(T)*y for T,y in zip(I,f))/Z
        V=sum(pr(T)*(y-m)**2 for T,y in zip(I,f))/Z
        r1=sum(x[v]*w[v]**2/L[v] for v in range(n))+sum(x[u]*x[v]*j*j*(w[u]-w[v])**2 for (u,v),j in jv.items())*F(1,2)
        r2=sum((x[v]*w[v]**2/D[v] for v in range(n)),F(0))
        e1=all(full(comp(v,sup)) for v in sup if w[v]!=0)
        e2=e1 and all(len({w[u] for u in comp(v,sup)})==1 for v in sup)
        assert V>=r1 and (V==r1)==e1
        assert V>=r2 and (V==r2)==e2
        out[0]+=e1;out[1]+=e2
    return out
cases=0;eq=[0,0]
def go(n,E):
    global cases
    for x in ([F(random.choice([0,1,1,2,8,F(1,3)])) for _ in range(n)],[F(random.choice([1,3,20])) for _ in range(n)]):
        ws=[[F(random.choice([-2,-1,0,0,1,1,3])) for _ in range(n)] for _ in range(3)]+[[F(1)]*n]
        o=run(n,E,x,ws);cases+=len(ws);eq[0]+=o[0];eq[1]+=o[1]
for n in range(1,5):
    P=list(combinations(range(n),2))
    for m in range(1<<len(P)): go(n,[e for i,e in enumerate(P) if m>>i&1])
for n,k in ((5,300),(6,150),(7,30)):
    for _ in range(k):
        q=random.random();go(n,[e for e in combinations(range(n),2) if random.random()<q])
print("passed",cases,"cases; equality in",eq)
