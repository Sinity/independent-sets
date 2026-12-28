"""Exact interval certificate for the box in Appendix A.
Run with python3 -IB. All numbers used for decisions are integers.
"""
from functools import lru_cache

S = 1 << 60


def ceil_ratio(x, y):
    assert y > 0
    return -((-x)//y)


@lru_cache(None)
def exp_bounds(x):
    """S exp(x/S), by the exponential series at x/(64 S) and squaring."""
    assert 0 <= x <= 40*S
    # Tail after degree 18 <= twice the degree 19 term.
    a, b = 1, 1
    for i in range(1, 19):
        b *= i*64*S
        a = i*64*S*a + x**i
    lo = S*a//b
    hi = ceil_ratio(S*(a*19*64*S+2*x**19), b*19*64*S)
    for _ in range(6):
        lo, hi = lo*lo//S, ceil_ratio(hi*hi, S)
    return lo, hi


@lru_cache(None)
def base(l, L, t, T, k, d):
    """Lower z, upper z, lower b, upper b, upper C-b."""
    z = exp_bounds(l)[0]
    zz = exp_bounds(L)[1]
    b = exp_bounds(t)[0]
    bb = exp_bounds(T)[1]
    # psi=t/(1-exp(-t)) increases, p=t/(exp(t)-1) decreases
    psi = S if t == 0 else t*exp_bounds(t)[1]//(exp_bounds(t)[1]-S)
    p = S if T == 0 else T*S//(bb-S)
    den = (32*b-7*S)*psi//(32*b) - ceil_ratio(3*(S-p)*min(z, bb), 8*z)
    assert den > 0
    gap = ceil_ratio(bb*max(0, k*(S+L)-d*den), d*den)
    return z, zz, b, bb, gap


def prove(k=3, d=4, max_l=24, max_t=20):
    stack = [(0, max_l*S, 0, max_t*S, 0, 40*S, 0, S)]
    count, width = 0, S
    while stack:
        l,L,t,T,m,N,u,U = stack.pop()
        count += 1
        z,zz,b,bb,gap = base(l,L,t,T,k,d)
        if gap <= 0:
            continue
        Z = exp_bounds(m)[0]
        ZZ = exp_bounds(N)[1]
        # a=(1-u)/z. Need a*Z <= 1 and a*b <= 1.
        s = S-U
        if s*max(Z,b) > S*zz:
            continue
        v = S - s*Z//zz
        # D = z + b*u + u^2 * lambda
        # lambda = (1-ab)*Z/(1-a^2 z Z).
        denom = S*S*zz-s*s*Z
        if denom <= 0:
            continue  # would require a*Z=az=1
        lam = (S*z-(S-u)*bb)*Z*S*zz//(denom*z)
        lam = max(0, lam)
        M = max(z+b*u//S+lam*u*u//(S*S), b, Z)
        # Upper bound on z + u*C - M <= u*(C-b) - u^2*lambda.
        if gap*S <= lam*u:
            continue
        if 2*lam*u >= S*gap:
            R = ceil_ratio(u*(S*gap-u*lam), S*S)
        elif 2*lam*U <= S*gap:
            R = ceil_ratio(U*(S*gap-U*lam), S*S)
        else:
            R = ceil_ratio(gap*gap, 4*lam)
        # 4 (Z/M) (Z/M + 8 v (1+log Z)) R/M <= 1.
        ratio = min(S, ceil_ratio(ZZ*S,M))
        if 4*ratio*(ratio*S+8*v*(S+N))*R < S**3*M:
            continue
        ds = (L-l, T-t, N-m, 5*(U-u))
        j = ds.index(max(ds))*2
        a = [l,L,t,T,m,N,u,U]
        width = min(width, ds[j//2])
        assert a[j]+1 < a[j+1], a
        mid = (a[j]+a[j+1])//2
        stack.append((*a[:j],mid,*a[j+1:]))
        stack.append((*a[:j+1],mid,*a[j+2:]))
    print("Pair bound certified. Boxes visited", count, "min split scale", width, "/", S)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use ordinary Python without -O")
    prove()
    prove(4, 5, 26, 22)  # a second parameter set that the paper does not use
