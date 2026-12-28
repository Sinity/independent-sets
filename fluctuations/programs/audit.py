"""Exact finite checks of Section 5, including the two entropy payments.

Uses rational rates with h rounded up, ell enclosed from both sides.
Run with python3 -I -B audit.py.
"""
from fractions import Fraction as Q
from functools import lru_cache
from random import Random
from collections import Counter

count = Counter()


@lru_cache(None)
def log_bounds(q):
    """For q>=1 use 2 atanh((q-1)/(q+1)) after range reduction."""
    def small(x):
        t = (x-1)/(x+1)
        assert 0 <= t <= Q(1,3)
        # Round the argument outwards before powering.
        den = 10**22
        k = t*den//1
        def series(r):
            return 2*sum(r**i/i for i in range(1,42,2))
        r = Q(k+1,den)
        return series(Q(k,den)), series(r)+2*r**43/(1-r*r)
    assert q >= 1
    e = 0
    while q > 2:
        e += 1
        q /= 2
    low, high = small(q)
    if e:
        ll, hh = log_bounds(Q(2))
        low += e*ll
        high += e*hh
    den = 10**18
    return Q(low*den//1,den), Q(-((-high*den)//1),den)


def verify(U,W,N,x):
    V = U+W
    law = {frozenset(): Q(1)}
    for j in V:
        extra = {S | {j}: p*x[j] for S,p in law.items() if not S & N[j]}
        law.update(extra)
    total = sum(law.values())
    law = {S:w/total for S,w in law.items()}
    T = [Counter() for _ in V]
    for j in V:
        for S,p in law.items():
            T[j][S & N[j]] += p
    p = [sum((w for S,w in law.items() if i in S),Q(0)) for i in V]
    a = [p[i]/x[i] for i in V]
    h = [1+log_bounds(1/r)[1] for r in a]
    B = [sum((x[k]*max(0,a[i]-a[k]) for k in N[i]),Q(0)) for i in V]
    C = [2/(1+r)**3 for r in B]
    F = [1-(1+r)**-2 for r in B]
    d = [a[i]*(F[i]-B[i]*C[i])/h[i] for i in V]
    count['laws'] += 1
    if any(any(a[k]>a[i] for k in N[i]) and any(a[k]<a[i] for k in N[i]) for i in V):
        count['mixed order'] += 1
    for side,opposite in ((U,W),(W,U)):
        entropy = demand = used = Q(0)
        for j in side:
            P,y,A = T[j],x[j],a[j]
            K = 1+y+sum(x[i]*min(1,a[i]/A) for i in N[j])
            H = 1+y+sum(x[i] for i in N[j])
            rho = sum(w for S,w in P.items() if len(S)<=1)
            assert K+B[j]/A == H and rho/A <= K
            q = max(A,1/K)
            need = 2*y*q*(q-A)
            assert y*(A*A/rho-(2-rho)/H**2) >= p[j]*a[j]*F[j]-need
            demand += need
            low,high = log_bounds(1+y)
            baseline = sum(w*min((d[i] for i in S),default=0) for S,w in P.items())
            entropy += high*baseline
            if need == 0:
                continue
            count['positive demands'] += 1
            r = {i:P[frozenset({i})]/p[i] for i in N[j]}
            e0 = (1-A*K)/(K-1-y)
            c = 1/K**2+2*e0/K*(1-(1+y)*A)/(1+(1+y)*e0)**2
            intercept = e0*(c-1/K**2)
            tangent = main = supplement = Q(0)
            for S,w in P.items():
                if len(S)<2:
                    continue
                omega = {i:1/(1-r[i]) for i in S}
                E = 1-sum(omega[i]*(min(A/a[i],1)-r[i]) for i in S)
                if E<=0:
                    continue
                i,k = sorted(S,key=lambda i:(d[i],i))[:2]
                z,Z = 1/a[i],1/a[k]
                u,v = 1-A*z,1-A*Z
                assert min(u,v)>0
                Y = sum(omega[l]/a[l] for l in S)
                term = 2*y*max(0,c*E-intercept*Y)
                tangent += w*term
                M = max((1+y+z/u+Z/v)/(1+A*(z/u+Z/v)),4*K/7)
                assert term <= 2*y*E/M**2
                eta = 7/(32*(1+y))
                G = 3*(y-low)/(8*M)
                L1,L2 = (1-eta)*low-G,y/(8*M)
                assert L1>0
                lin = sum(omega[l]*a[l]*C[l]*y*(a[l]-A) for l in (i,k))
                pay = omega[i]*d[i]*L1+omega[k]*d[k]*L2
                assert 2*y*E/M**2 < lin+pay
                used += w*(lin+pay)
                basic = low*((1-eta)*(omega[i]*d[i]+(omega[k]-1)*d[k])+eta*d[k]/K)
                plus = (d[k]-d[i])*(y-low)/K
                assert basic+plus >= pay
                main += w*basic
                supplement += w*plus
                count['positive multiple sets'] += 1
                count['second charge distinct'] += int(plus>0)
            assert main <= low*baseline
            assert tangent >= need
            entropy += supplement
        assert entropy <= sum(p[i]*h[i]*d[i] for i in opposite)
        assert demand <= used <= sum(p[i]*a[i]*F[i] for i in opposite)
        if demand:
            assert demand < used


def run():
    rng = Random(20261228)
    for s,t in [(1,3),(2,3),(3,3),(4,5),(5,5)]:
        n = s+t
        U,W = list(range(s)),list(range(s,n))
        for j in range((1<<(s*t)) if n<=6 else 64):
            mask = j if n<=6 else rng.getrandbits(s*t)
            N = [set() for _ in range(n)]
            for i in U:
                for k in W:
                    if mask >> (i*t+k-s) & 1:
                        N[i].add(k)
                        N[k].add(i)
            verify(U,W,N,[Q(rng.randrange(1,8))*Q(10)**rng.randint(-3,4) for _ in range(n)])
    print(dict(count))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use ordinary Python without -O")
    run()
