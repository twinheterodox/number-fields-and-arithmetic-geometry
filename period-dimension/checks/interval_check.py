"""Independent checks for the period-dimension audit. Python 3 standard library.
All enclosures use exact integers/Fractions. Decimal is for display only.
No project files, packages, web requests or supplied check programs are needed.
"""
from math import factorial as fact, comb
from fractions import Fraction as F
from decimal import Decimal as D, getcontext

S = 10**145                        # inclusive fixed-point endpoints
M = 43                             # keep tau(1) through tau(M)
N = 276                            # keep degrees 0 to N-1 in the elliptic series
getcontext().prec = 26

def ceil(a, b):
    return -((-a)//b)

def bounds(f):
    return f.numerator*S//f.denominator, ceil(f.numerator*S, f.denominator)

def fmt(x):
    return str(D(x.numerator)/D(x.denominator))

def check_overlap(a, b, tol):
    assert max(a[0], b[0]) <= min(a[1], b[1])
    lo, hi = min(a[0], b[0]), max(a[1], b[1])
    assert lo > 0 and hi-lo < tol*lo
    return (hi-lo)/lo

def constants():
    # Machin's formula, alternating series remainder
    def atan_inv(x):
        n = 120
        z = sum(F((-1)**r, (2*r+1)*x**(2*r+1)) for r in range(n))
        return z, z+F(1,(2*n+1)*x**(2*n+1))
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    pi = bounds(16*a-4*d)[0], bounds(16*b-4*c)[1]
    # log(2) = 2 atanh(1/3). The ratio of successive terms is < 1/9.
    n = 170
    h = sum(F(2,(2*r+1)*3**(2*r+1)) for r in range(n))
    log2 = bounds(h)[0], bounds(h+F(9,4*(2*n+1)*3**(2*n+1)))[1]
    assert 3*S < pi[0] <= pi[1] < 7*S//2
    # Positive Taylor series for exp(2*pi). After term 220 the sum of
    # omitted terms is less than one more copy of that term.
    lo = hi = a = b = S
    for i in range(1,221):
        a = (a*2*pi[0])//(i*S)
        b = ceil(b*2*pi[1], i*S)
        lo += a
        hi += b
    q = S*S//(hi+b), ceil(S*S,lo)
    assert 0 < q[0] <= q[1] < S//500
    return pi, log2, q

pi, log2, q = constants()
P = [F(x,S) for x in pi]

def fourier():
    # q Delta'(q) = E_2(q) Delta(q).
    sig = [0]*(M+1)
    for h in range(1,M+1):
        for j in range(h,M+1,h):
            sig[j] += h
    tau = [0,1]
    for n in range(2,M+1):
        val = -24*sum(sig[n-k]*tau[k] for k in range(1,n))
        assert val%(n-1)==0
        tau.append(val//(n-1))
    assert tau[1:6] == [1,-24,252,-1472,4830]
    # J_a(n) = int_1^infinity e^(-2*pi*n*y) y^a dy
    # Integration by parts gives J_a=(q^n+a J_(a-1))/(2*pi*n).
    low, high = [0]*11,[0]*11
    qlo = qhi = S
    for n in range(1,M+1):
        qlo = qlo*q[0]//S
        qhi = ceil(qhi*q[1], S)
        l = h = 0
        for a in range(11):
            l = S*(qlo+a*l)//(2*pi[1]*n)
            h = ceil(S*(qhi+a*h), 2*pi[0]*n)
            u,v = l*tau[n],h*tau[n]
            low[a] += min(u,v)
            high[a] += max(u,v)
    # On |z|=1/2 the product defining Delta is bounded by exp(24)<2^35.
    # By Cauchy |tau(n)| <= 2^(35+n). J_a(n) <= q^n/(2*pi*n-a)
    # by log y <= y-1. Bound the two tails together at n > M.
    assert 35*log2[0] > 24*S and 6*(M+1)-10 > 1
    err = F(2**36,250**(M+1))*F(250,249)
    # Split at y=1 and use Delta(i/y)=y^12 Delta(iy).
    return [(F(low[a]+low[10-a],S)-err,F(high[a]+high[10-a],S)+err)
            for a in range(11)]

# K(t) and K(1-t) on 0<t<=1/2, in the parameter convention.
# With L=log(1/(2t)), a_n=binom(2n,n)^2/16^n and D_n=H_(2n)-H_n,
# K(t)=(pi/2) sum a_n t^n, K(1-t)=sum (a_n/2)(L+5 log 2-4 D_n)t^n.
# DLMF 19.5.1, 19.12.1 and 19.12.3. All terms are nonnegative.
# Arrays store polynomials in t, lists of arrays store polynomials in L.
def elliptic(upper):
    def rd(a,b):
        return ceil(a,b) if upper else a//b

    def mul(a,b):
        c = [0]*N
        for i,x in enumerate(a):
            for j,y in enumerate(b[:N-i]):
                c[i+j] += x*y
        return [rd(h,S) for h in c]
    A,B,C = [],[],[]
    h = F(0)
    for n in range(N):
        if n:
            h += F(1,2*n-1)-F(1,2*n)
        z = F(comb(2*n,n)**2,2*16**n)
        A.append(bounds(z*P[upper])[upper])
        B.append(bounds(z*(F(5*log2[upper],S)-4*h))[upper])
        C.append(bounds(z)[upper])
    assert min(A+B+C)>0
    unit = [S]+[0]*(N-1)
    powers = [unit]
    for r in range(10):
        powers.append(mul(powers[-1],A))
    def half_moment(n,j):
        # int_0^(1/2) t^(n+1) (1-t) L^j dt
        k = n+2
        return F(fact(j),2**k)*(F(1,k**(j+1))-F(1,2*(k+1)**(j+1)))
    moments = [[bounds(half_moment(n,j))[upper] for n in range(N)]
               for j in range(11)]
    half, logs = [], [unit]
    for r in range(11):
        val = 0
        for j,v in enumerate(logs):
            val += sum(x*y for x,y in zip(mul(powers[10-r],v), moments[j]))
        half.append(F(val,S*S))
        if r == 10:
            break
        new = [mul(v,B) for v in logs]+[[0]*N]
        for j,v in enumerate(logs):
            new[j+1] = [x+y for x,y in zip(new[j+1],mul(v,C))]
        logs = new
    # Bound the coefficient of t^n in a tenfold product by
    # binom(n+9,9) (L+4)^10. Put t=exp(-L)/2. Use
    # (L+4)^10 <= 4^10 exp(5L/2) and sum a geometric majorant.
    assert 5*log2[1]<4*S
    rho = F(N+10,2*(N+1))
    tail = 2 * F(comb(N+9,9)*4**10,2**(N+2))/(N+2-F(5,2))/(1-rho)
    return [half[r]+half[10-r]+(tail if upper else 0) for r in range(11)]

def manin(c):
    # Exact coefficients for the two period polynomial relations in Brown 6.2.
    out = [0]*11
    for n,x in enumerate(c):
        assert x + (-1)**(10-n)*c[10-n] == 0
        out[n] += x
        for j in range(11-n):
            out[j] += x*(-1)**j*comb(10-n,j)
        for j in range(n+1):
            out[10-n+j] += x*(-1)**(n-j)*comb(n,j)
    assert out == [0]*11

even = [F(-36,691),0,1,0,-3,0,3,0,-1,0,F(36,691)]
odd = [0,4,0,-25,0,42,0,-25,0,4,0]
manin(even)
manin(odd)
assert 2**12//(256*4) == 4 and 2**10 == 256*4
print('Both exact Manin relations hold in each parity.')
Lm = fourier()
I = list(zip(elliptic(False),elliptic(True)))
tol = F(1,10**65)
scales = [None,None]
maxrel = F(0)
print('Integer interval bounds, S=10^145, M=43, N=276')
print('s   L(Delta,s)                      I_s                           relative width')
for r,(L,J) in enumerate(zip(Lm,I)):
    s = r+1
    parity = r%2
    c = (odd if parity else even)[r]
    coeff = F((-1)**((10-r)//2)*comb(10,r),1)/c
    assert coeff>0
    w = [x*coeff for x in L]
    if scales[parity] is None:
        scales[parity] = w
    check_overlap(scales[parity],w,tol)
    scales[parity] = [max(w[0],scales[parity][0]), min(w[1],scales[parity][1])]
    assert L == Lm[10-r] and J == I[10-r]
    lv = [L[i]*(2*P[i])**s/fact(r) for i in (0,1)]
    test1 = [4*J[i]/P[1-i]**11 for i in (0,1)]
    test2 = [J[i]*2**(s+2)/(fact(r)*P[1-i]**(11-s)) for i in (0,1)]
    err = max(check_overlap(L,test1,tol), check_overlap(lv,test2,tol))
    maxrel = max(maxrel,err)
    assert 256*test1[0] > L[1]
    if s==11:
        check_overlap(lv,[8192*x/fact(10) for x in J],tol)
    print(f'{s:2}  {fmt(lv[0]):<31} {fmt(J[0]):<29} {float(err):.2e}')
print('omega+ and omega- (each has a common interval for every index of its parity)')
for w in scales:
    print(fmt(w[0]),'  width <', f'{2*float(w[1]-w[0]):.3e}')
print('Rational ratios among normalized values, computed from (6.3) of Brown')
def ratio_factor(s):
    r = s-1
    p = (odd if r%2 else even)[r]
    return F(2**s * (-1)**((10-r)//2), comb(10,r)*fact(r)) * p
for s in range(1,12):
    t = 10+(s%2)
    ratio = ratio_factor(s) / ratio_factor(t)
    assert ratio > 0
    print(f'pi^{t-s} L({s}) / L({t}) = {ratio}')
    U = [Lm[s-1][i]*2**s/fact(s-1) for i in (0,1)]
    V = [Lm[t-1][i]*2**t/fact(t-1)*ratio for i in (0,1)]
    check_overlap(U,V,tol)

# Exact polynomial identities after clearing denominators. The pullback
# equality below is of degree at most 48 in u and linear in v.
for u in range(51):
    x = 1-u**10
    for v in (0,1):
        den = (2-u**10)*(1-v*x*x)
        assert (10*u**9)**2 * den == 100*u**8 * (1-x*x)*(1-v*x*x)
        assert 1-v*x*x == 1-v+v*u**10*(2-u**10)
# Oval differential identity after multiplying both sides by 5y/dx
for x in range(5):
    y2 = x-x**3
    assert 5*y2 == 2*x+2*y2+x*(1-3*x*x)
print('The compact substitution and the cubic differential pass after clearing denominators.')
print('Maximum relative full span across both computations < 1e-65.')
print('The coefficient 4 in (2) passes. Multiplying this by 256 fails at every s.')
print('No numerical test addresses the orbit theorem or algebraic independence.')
