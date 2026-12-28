"""Independent compact check for (14) with multiplicative grid, no exp calls.

Grid z=(1+1/64)^i etc.; use rational bounds on log(1+1/64).
The u coordinate uses 128 equal divisions. Fixed-point operations
enclose the arithmetic. No dependency on pair.py.
"""
from functools import lru_cache

S = 10**20
g = 64
n = 128
# log(1+1/g) in [2/(2g+1),1/g]
top = 40*g+20
lo, hi = [S], [S]
for _ in range(top):
    lo.append(lo[-1]+lo[-1]//g)
    hi.append(hi[-1]+(hi[-1]+g-1)//g)
log_lo = [S*2*i//(2*g+1) for i in range(top+1)]
log_hi = [S*i//g for i in range(top+1)]


def upper(a,b):
    assert b > 0
    return (a+b-1)//b


@lru_cache(None)
def excess(l,L,t,T):
    # J = psi - (7/32)p - (3/8)(1-p) min(1,b/z)
    psi = S if t == 0 else log_lo[t]*hi[t]//(hi[t]-S)
    pmin = S if T == 0 else S*log_lo[T]//(hi[T]-S)
    pmax = S if t == 0 else min(S,upper(S*log_hi[t],lo[t]-S))
    J = psi-upper(7*pmax,32)-upper(3*(S-pmin)*min(lo[l],hi[T]),8*lo[l])
    assert J > 0
    return max(0,upper(hi[T]*(3*(S+log_hi[L])-4*J),4*J))


def replay():
    box = (0,1548,0,1290,0,2580,0,n)
    for k,target in enumerate((24,20,40)):
        assert log_lo[box[2*k+1]] >= S*target
    todo = [box]
    seen = 0
    while todo:
        x = todo.pop()
        seen += 1
        l,L,t,T,m,N,u,U = x
        gap = excess(l,L,t,T)
        if gap == 0:
            continue
        z, b, Z = lo[l], lo[t], lo[m]
        a0, a1 = (n-U)*S*S//(n*hi[L]), upper((n-u)*S*S,n*z)
        if a0*max(b,Z) >= S*S:
            continue
        v = S-a0*Z//S
        lam = Z*max(0,S*S-a1*hi[T])*n//(n*S*S-(n-U)*a0*Z)
        M = max(z+b*u//n+lam*u*u//(n*n),b,Z)
        rem = U*(gap*n-u*lam)
        if rem <= 0:
            continue
        if 4*hi[N]*(hi[N]*S*S+8*v*(S+log_hi[N])*M)*rem < S*S*M**3*n*n:
            continue
        widths = [L-l,T-t,N-m,3*(U-u)]
        idx = max((i for i in range(4) if x[2*i+1]-x[2*i]>1),
                  key=widths.__getitem__, default=None)
        assert idx is not None, x
        k = idx*2
        mid = (x[k]+x[k+1])//2
        todo.extend([x[:k]+(mid,)+x[k+1:], x[:k+1]+(mid,)+x[k+2:]])
    print("Independent multiplicative-grid check passed",seen,"boxes")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use ordinary Python without -O")
    replay()
