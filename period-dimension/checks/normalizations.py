"""Numerical regression tests for the critical values of Ramanujan's form. Requires mpmath."""
from mpmath import mp

mp.dps = 55
# Use independent representations for the Mellin integral and the volume.
# Split y at 1 and reflect its lower half by modularity. For y>=1 compute
# Delta from the first 40 Euler factors. Omitted terms decay exponentially.
def delta(y):
    q = mp.exp(-2*mp.pi*y)
    return q * mp.fprod(1 - q**j for j in range(1,41))**24

def mellin(s):
    return mp.quad(lambda y: delta(y)*(y**(s-1)+y**(11-s)), [1,2,4,9,30])

# Reflect the second half by t -> 1-t. Do not subtract tiny t from 1
# for the complementary elliptic integral.
def integrand(t,s):
    if t == 0:
        return mp.mpf(0)
    a = mp.ellipk(t)
    b = mp.pi/(2*mp.agm(1,mp.sqrt(t)))
    return t*(1-t)*(a**(11-s)*b**(s-1)+b**(11-s)*a**(s-1))

# Test the change of variables used in the compact region independently.
# In the second factor use (1-v) + v*u^10*(2-u^10) to avoid cancellation.
def height(v, u):
    a = 2-u**10
    return 10*u**4 / mp.sqrt(a * ((1-v)+v*u**10*a))

for v in [mp.mpf(0), mp.mpf("0.25"), mp.mpf("0.5"), 1-mp.mpf("1e-12")]:
    integral = mp.quad(lambda u: height(v, u), [0, mp.mpf("0.05"), mp.mpf("0.3"), 1])
    assert abs(integral/mp.ellipk(v)-1) < mp.mpf("1e-38")
print("Compact substitution checked at four parameters.")

lm = {}
for s in range(1,12):
    lm[s] = mellin(s)
    v = mp.quad(lambda t: integrand(t,s),[0,mp.mpf("0.01"),mp.mpf("0.5")])
    err = abs(4*v/mp.pi**11/lm[s] - 1)
    assert err < mp.mpf("1e-38"), (s, err)
    L = lm[s]*(2*mp.pi)**s/mp.factorial(s-1)
    assert abs(v/(mp.factorial(s-1)*mp.pi**(11-s)*L/2**(s+2))-1)<mp.mpf("1e-38")
    if s == 11:
        assert abs((8192*v/mp.factorial(10))/L-1) < mp.mpf("1e-38")
    print(f"s={s:2d}  L={mp.nstr(L,23):26s}  I={mp.nstr(v,23):26s}  rel.err={mp.nstr(err,4)}")

# Recover both rational polynomials independently from Mellin values.
even = [-mp.mpf(36)/691,1,-3,3,-1,mp.mpf(36)/691]
odd = [4,-25,42,-25,4]
for parity, coeff in [(0,even),(1,odd)]:
    vals = [mp.j**(10-k)*mp.binomial(10,k)*lm[k+1]/c
            for k,c in zip(range(parity,11,2),coeff)]
    assert max(abs(x/vals[-1]-1) for x in vals)<mp.mpf("1e-38")
    print(f"polynomial parity {parity} checked, scale = {mp.nstr(vals[-1],22)}")
print("PASS. Numerical consistency only. These tests do not certify a transcendence claim.")
