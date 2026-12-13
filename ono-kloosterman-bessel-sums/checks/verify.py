"""Finite checks for Ono's Kloosterman-Bessel sums. Python 3, SymPy and mpmath."""
from fractions import Fraction as F
from math import comb, gcd
from collections import Counter
from itertools import product
import sympy as s
import mpmath as mp

def units(q):
    return [x for x in range(q) if gcd(x,q)==1]

def verify_moduli():
    cases=0
    for n,j in product(range(1,29),range(1,33)):
        lifts=Counter((x%j,pow(x,-1,n*j)%j) for x in units(n*j))
        assert len(lifts)==len(units(j))
        assert len(set(lifts.values()))==1
        assert all(y==pow(x,-1,j) for x,y in lifts)
        assert len(units(n*j))<=j*len(units(n))
        cases+=1
    pairs=0
    for c in range(4,401,4):
        for x in units(c):
            z=(x+c//2)%c
            assert x!=z and (pow(z,-1,c)-pow(x,-1,c))%c==c//2
            pairs+=1
    for j in range(1,1001):
        assert F(j,len(units(j)))<=s.divisor_count(j)
    for e in range(500):
        assert (e+1)**2<=comb(e+3,3)
    assert F(6**6,6*24)==4*81
    print('Unit reductions:',cases,'inverse translations:',pairs,'divisor bounds:',1000,500)

def verify_planes():
    p,t,b,d=s.symbols('p t b d', nonzero=True)
    def S(p,t): return s.Matrix([[p/t,t-p**2/t],[1/t,-p/t]])
    assert (S(p,t)**2-s.eye(2)).applyfunc(s.cancel)==s.zeros(2)
    R=s.Matrix([[1,b],[0,d]])
    for sign in (-1,1):
        lhs=R*S(p,t)
        rhs=sign*S((p+b)/d,sign*t/d)*R
        assert (lhs-rhs).applyfunc(s.cancel)==s.zeros(2)
    for e in range(1,7):
        D=e+2
        G=s.Matrix(D,D,lambda i,j: min(i,j)+1)
        B=s.diag(*[i**2-1 for i in range(D)])
        T=s.diag(*[(-1)**i*(i+1) for i in range(D)])
        Q=s.Matrix(D,D,lambda i,j:(i+1)**j)
        lam=-T*G.inv()*Q
        assert -G*T.inv()*lam==Q
        assert -lam*Q.inv()*G==T
        nu=-T.inv()*lam
        alpha=-B*T.inv()*lam
        assert alpha*nu.inv()==B
        assert nu==G.inv()*Q
    print('Involution and twist identities: symbolic, both signs. Recovery in dimensions 3 to 8.')
    # Verify the integral conjugation and translation reindexing in the twist operation.
    count=changed=0
    for L,m,y in product(range(1,8),range(2,17),range(1,4)):
        c=L*m*m*y
        for residue in units(m):
            # Lift every unit mod m to a unit mod c, including nonidentity permutations.
            a=next(x for x in range(residue,c,m) if gcd(x,c)==1)
            d=pow(a,-1,c)
            b=(a*d-1)//c
            assert a*d-b*c==1
            perm=[(j*d*d)%m for j in range(m)]
            assert sorted(perm)==list(range(m))
            for j,jp in enumerate(perm):
                changed+=int(jp!=j)
                top=a+F(j*c,m)
                assert (b+F(j*d,m)-top*F(jp,m)).denominator==1
                assert top.denominator==1 and F(c*jp,m).denominator==1
                assert gcd(j,m)==gcd(jp,m)
                count+=1
    assert changed>0
    print('Translation reindexings:',count,'including',changed,'changed indices.')
    # For a quadratic character, multiplication by a unit square permutes the
    # terms of its Fourier filter. Compare the coefficients at each root of unity.
    filters=0
    for disc in (-3,-4,5,-7,8,-8,-11,12,13,-15,17):
        m=abs(disc)
        chi=[int(s.kronecker_symbol(disc,i)) for i in range(m)]
        def weights(j):
            values=[0]*m
            for a,w in enumerate(chi):
                values[(-a*j)%m]+=w
            return values
        for d,j in product(units(m),range(m)):
            assert weights(j)==weights((d*d*j)%m)
            filters+=1
    print('Quadratic Fourier filter permutations:',filters)

def verify_first_row():
    # In each block the first Fourier column hits only one of the old copies.
    # The integral Gram blocks need not be diagonal.
    tests=0
    for sizes in product(range(1,5),repeat=3):
        blocks=[]
        q=[]
        for size in sizes:
            M=s.eye(size)
            for i in range(1,size):
                M[i,i-1]=2
            M=M*M.T
            blocks.append(M)
            q += [1]+[0]*(size-1)
        G=s.diag(*blocks)
        nu=G.inv()*s.Matrix(q)
        T=[2,-5,9]
        B=[-7,0,3]
        der=lambda ns:s.diag(*[v for v,l in zip(ns,sizes) for _ in range(l)])
        z=-der(T)*nu
        v=der(B)*nu
        offset=0
        for i,l in enumerate(sizes):
            ix=next(j for j in range(offset,offset+l) if nu[j])
            assert -z[ix]/nu[ix]==T[i] and v[ix]/nu[ix]==B[i]
            offset+=l
        tests+=1
    print('Single-row recovery with three oldform blocks:',tests,'patterns.')
    # On Delta(z), Delta(2z) normalized by the level-one norm, the index
    # is 3, Fricke interchanges the copies up to 64, and the trace is 2^-11 T_2.
    off=s.Rational(-24,2**11)
    gram=s.Matrix([[3,off],[off,s.Rational(3,64**2)]])
    column=gram.inv()*s.Matrix([1,0])
    assert column==s.Matrix([s.Rational(16,45),s.Rational(256,45)])
    print('Level-two inverse Gram column for Delta:',list(column))

def verify_paths():
    # Test evaluation at X=(gamma delta)^(-1) infinity, including a nonconstant local system.
    count=0
    for r in range(0,25,2):
        for c,d in [(0,1),(1,3),(-2,5),(7,-4)]:
            a,b={(0,1):(1,0),(1,3):(1,2),(-2,5):(1,-2),(7,-4):(-2,1)}[c,d]
            assert a*d-b*c==1
            f=[F((i+1)**2*(-1)**i) for i in range(r+1)]
            h=[F(i**2+7) for i in range(r+1)]
            def at(poly,x):return sum(v*x**i for i,v in enumerate(poly))
            # Directly substitute the two linear forms in a homogeneous polynomial.
            pts={}
            for j in range(1,r+2):
                x=F(1,11*j)
                y=(a*x+b)/(c*x+d)
                R=sum(v*(a*x+b)**i*(c*x+d)**(r-i) for i,v in enumerate(f))+at(h,x)
                pts[x]=R-(c*x+d)**r*at(f,y)
            # Interpolate independently at another point by the Lagrange formula.
            value=0
            for x,v in pts.items():
                for y in pts:
                    if y!=x: v*=(-3-y)/(x-y)
                value+=v
            assert value==at(h,F(-3))
            assert (1j**(r+1))*1j*((-1j)**r)==-1
            count+=1
    print('Endpoint interpolation:',count,'cases through degree 24.')

def verify_example():
    # E_14 / Delta^2, removing the leading q^(-2).
    p=[1,0,0,0]
    for j in (1,2,3):
        p=[sum(p[n-j*l]*comb(47+l,l) for l in range(1+n//j)) for n in range(4)]
    E=[1]+[-24*sum(r**13 for r in range(1,n+1) if n%r==0) for n in range(1,4)]
    coeff=[sum(E[i]*p[n-i] for i in range(n+1)) for n in range(4)]
    assert coeff==[1,24,-196560,-47709536]
    print('E14 / Delta^2, q^-2 to q:', coeff)
    # Recover Brown's Delta-prime from its prescribed principal part and
    # vanishing constant and linear coefficients. Lists below start at q^-1.
    def mul(a,b):
        return [sum(a[j]*b[n-j] for j in range(n+1)) for n in range(4)]
    e4=[1]+[240*sum(d**3 for d in range(1,n+1) if n%d==0) for n in range(1,4)]
    cube=mul(mul(e4,e4),e4)
    inv=[1,0,0,0]
    for j in (1,2,3):
        inv=mul(inv,[comb(23+i//j,i//j) if i%j==0 else 0 for i in range(4)])
    jexp=mul(cube,inv)
    assert jexp[:3]==[1,744,196884] and jexp[2]//2==98442
    h=mul(cube,jexp)
    h=[a-h[1]*b for a,b in zip(h,[0]+cube[:3])]
    prime=[a-h[2]*b for a,b in zip(h,[0,0,1,-24])]
    assert prime==[1,0,0,47709536] and prime[3]==-coeff[3]
    print('Brown Delta-prime, q^-1 to q^2:',prime)
    assert s.simplify(2*2**s.Rational(11,2)/16-4*s.sqrt(2))==0
    assert F(24*2,16)==3 and F(prime[3],16)==2981846
    mp.mp.dps=55
    C=144
    def bessel(m,n):
        x=4*mp.pi*mp.sqrt(m*n)
        val=mp.mpf('0')
        for c in range(1,C+1):
            K=mp.fsum(mp.cos(2*mp.pi*((-m*a+n*pow(a,-1,c))%c)/c)
                      for a in range(c) if gcd(a,c)==1)
            val+=K*mp.besseli(11,x/c)/c
        # Absolute omitted series using monotonicity of I_11(x)/x^11.
        tail=mp.besseli(11,x/C)*C/10
        return val,tail
    a,b=bessel(1,1)
    c,d=bessel(1,2)
    swapped,unused=bessel(2,1)
    assert abs(c-swapped)<mp.mpf("1e-42")
    residual=abs(mp.pi*(3*a+4*mp.sqrt(2)*c)-2981846)
    estimate=mp.pi*(3*b+4*mp.sqrt(2)*d)
    assert -coeff[-1]==2981846*16 and residual<estimate<mp.mpf('1e-15')
    print('Direct Kloosterman summation to',C,'at weight 12, level 1:')
    print('I(1,1), I(1,2) ~',mp.nstr(a,17),mp.nstr(c,17))
    print('Absolute residual after multiplying by pi:',mp.nstr(residual,6))
    print('Estimated truncation bound (ordinary multiprecision, not intervals):',mp.nstr(estimate,6))

if __name__=='__main__':
    verify_moduli()
    verify_planes()
    verify_first_row()
    verify_paths()
    verify_example()
