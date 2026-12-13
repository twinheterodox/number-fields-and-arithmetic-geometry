"""Exact finite checks only. Run with Python 3 and SymPy."""
from math import comb, gcd
from fractions import Fraction as Q
import sympy as s
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE so that the assertions are checked.")

# Jet transport. Set X=z+u and expand t=gamma(X)-gamma(z).
# t = u/[j(j+cu)], j=cz+d. In t coordinates a monomial u^n
# with slashed factor (j+cu)^(-r) becomes j^(2n-r)t^n(1-cjt)^(r-n).
# At n=r+1 compare the top term only (Bol). For the remaining
# jets check the coefficients of the pulled-back polynomial individually.
njet=nbol=0
for r in range(19):
    for c,j in [(1,Q(2,3)),(-3,Q(7,5)),(0,Q(1)),(5,Q(-2,7))]:
        for n in range(r+1):
            for i in range(n,r+1):
                lhs=sum(comb(r-n,b)*(-c*j)**b*j**(2*n-r)*j**(-n-b)*
                        comb(r-n-b,i-n-b)*c**(i-n-b)*j**(r-i) for b in range(i-n+1))
                assert lhs==int(i==n)
                njet+=1
        # Independent formal substitution for the (r+1)-jet.  Start
        # with (cz+d+cu)^r (gamma(z+u)-gamma(z))^n. The only
        # contributor to the u^(r+1) coefficient must be n=r+1.
        def coeff_mul(a,b):
            return [sum(a[i]*b[h-i] for i in range(h+1)) for h in range(r+2)]
        change=[Q(0)]+[(-c)**(i-1)/j**(i+1) for i in range(1,r+2)]
        basis=[comb(r,i)*j**(r-i)*c**i for i in range(r+1)]+[Q(0)]
        for n in range(r+2):
            assert basis[-1] == (j**(-r-2) if n==r+1 else 0)
            nbol+=1
            basis=coeff_mul(basis,change)
    for i in range(r+1):
        assert sum(comb(r,j)*comb(j,i)*(-1)**(j-i) for j in range(i,r+1))==int(i==r)
        if i<r: assert (i+1)*Q(1,s.factorial(i+1))==Q(1,s.factorial(i))
print(njet,"jet coefficient checks through degree 18,",nbol,"Bol coefficients and two derivative identities passed")

# Compute the slope from an unconstrained comparison matrix before and
# after applying a shear in the (w,Cw) basis.
x,y,z,t,u=s.symbols('x y z t u',nonzero=True)
P=s.Matrix([[x,z],[y,t]])
C=s.diag(1,-1)
w=P[:,0]
R=w.row_join(C*w)
g=R*s.Matrix([[1,u],[0,1]])*R.inv()
def line(M):
    a,b=(M.inv()*C*M)[:,0]
    return s.cancel(a/b),s.cancel(1/b)
beta,c=line(P)
new,cp=line(g*P)
assert s.cancel(g.det()-1)==0 and s.cancel(cp-c)==0 and s.cancel(new-beta+c*u)==0
assert s.cancel(2*beta+z/x+t/y)==0
# Recover the second column from the first, the slope and the determinant.
# Change both bases, allowing a new algebraic complement on the right.
# Do not assume that C is diagonal in the new Betti coordinates.
for A in [s.eye(2),s.Matrix([[1,2],[3,5]]),s.Matrix([[3,2],[-1,1]])]:
    conjugate=A*C*A.inv()
    for B in [s.eye(2),s.Matrix([[1,3],[0,-2]])]:
        M=A*P*B
        first=M[:,0]
        second=M[:,1]
        wc=conjugate*first
        det=first.row_join(wc).det()
        assert s.cancel(det-A.det()*R.det())==0
        pair=M.inv()*wc
        slope=s.cancel(pair[0]/pair[1])
        assert s.cancel(slope-(B[1,1]*beta-B[0,1]))==0
        predicted=M.det()*wc/det-slope*first
        assert all(s.cancel(a)==0 for a in predicted-second)
        # If the second column moves by the holomorphic column, its
        # determinant is fixed and the new slope compensates exactly.
        moved=second+u*first
        assert s.cancel(first.row_join(moved).det()-M.det())==0
        assert all(s.cancel(a)==0 for a in moved+(slope-u)*first-M.det()*wc/det)
print("Symbolic slope, shear and column recovery passed in six pairs of bases")

# Check additive translations for every character of the indicated cyclic
# groups, including imprimitive and non-real ones. Use exact polynomial
# arithmetic in Q[Z]/Phi_l(Z), l=lcm(m,phi(m)).
count=0
Z=s.Symbol("Z")
for m in [3,4,5,7,9,10]:
    root=s.primitive_root(m)
    h=int(s.totient(m))
    ell=int(s.ilcm(m,h))
    D=s.cyclotomic_poly(ell,Z,polys=True)
    logs={pow(root,j,m):j for j in range(h)}
    for k in range(h):
        def value(n):
            if n%m not in logs: return 0
            return Z**((logs[n%m]*k*(ell//h))%ell)
        def phase(i): return Z**((i*(ell//m))%ell)
        def red(A): return s.Poly(A,Z).rem(D).as_expr()
        # b[j] is m times the translation coefficient.
        b=[red(sum(value(i)*phase(-i*j) for i in range(m))) for j in range(m)]
        for n in range(-m,2*m):
            assert not red(sum(b[j]*phase(j*n) for j in range(m))-m*value(n))
        for d,j in product(logs,range(m)):
            aa=pow(d,-1,m*m)
            jp=d*d*j%m
            # Use a determinant-one matrix at a common level m^2 L.
            L=11
            aaa=pow(d,-1,m*m*L)
            cc=m*m*L
            bb=(aaa*d-1)//cc
            assert (d*j-aa*jp)%m==0
            ell_a=aaa+Q(j*cc,m)
            ell_d=d-Q(cc*jp,m)
            ell_b=bb+Q(j*d,m)-ell_a*Q(jp,m)
            assert all(t.denominator==1 for t in (ell_a,ell_d,ell_b))
            assert ell_a*ell_d-ell_b*cc==1 and (ell_d-d)%L==0
            assert not red(b[jp]*value(d)**2-b[j])
            count+=1
        for a in range(m):
            for n in range(m):
                assert not red(sum(phase((a+n)*j) for j in range(m))-m*int((a+n)%m==0))
print(count,"twisting identities for real and non-real characters, and the opposite residue projection")

# Delta is computed directly from the Euler product. Simultaneously
# check the example and the arithmetic reconstruction used for density.
N=480
tau=[0,1]+[0]*(N-1)
for n in range(1,N):
    for i in range(N,n,-1):
        tau[i]+=sum((-1)**j*comb(24,j)*tau[i-n*j] for j in range(1,min(24,(i-1)//n)+1))
assert tau[1:6]==[1,-24,252,-1472,4830]
chi=lambda n: [0,1,-1][n%3]
for n in range(1,N+1):
    depleted=tau[n]-(tau[3]*tau[n//3] if n%3==0 else 0)+(3**11*tau[n//9] if n%9==0 else 0)
    assert depleted==int(n%3!=0)*tau[n]
    assert depleted-chi(n)*tau[n]==2*int(n%3==2)*tau[n]
    assert depleted+chi(n)*tau[n]==2*int(n%3==1)*tau[n]
terms=[(1,1,False),(1,-1,True),(2,3,False),(4,-7,True)]
def testform(n):
    return sum(c*tau[n//d]*(chi(n//d) if twisted else 1)
               for d,c,twisted in terms if n%d==0)
assert testform(1)==0 and testform(2)==-45 and testform(3)==252 and testform(4)==-79
# Include several old copies and a twist. n0 and m must be coprime.
cnt=0
for n0 in range(1,N+1):
    for m in range(1,N//n0+1,6):
        if gcd(m,n0)==1:
            assert testform(n0*m)==testform(n0)*tau[m]
            cnt+=1
print("Delta example through",N,"and",cnt,"multiplicative propagation checks passed")
print("These checks do not prove transcendence or verify the external theorems.")
