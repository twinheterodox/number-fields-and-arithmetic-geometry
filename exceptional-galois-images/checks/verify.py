"""Exact checks for the arguments, not computations of specialized Galois images."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod

def frame_block(r, n):
    # Over a splitting field, shifts and binary phases model the conjugation
    # action of the extraspecial group modulo its scalar center. Scalar
    # choices in the shift operators cancel from conjugation.
    d = 2**(r//2)
    for i,j in product(range(d),repeat=2):
        column = Counter()
        for a,b in product(range(d), repeat=2):
            column[i^a,j^a] += (-1)**((b & (i^j)).bit_count())
        assert all(column[u,v] == d*int(i==j and u==v)
                   for u,v in product(range(d),repeat=2))
    print("Odd rank",n*d*d,"projects to",n,"using",d*d,"matrix units.")

def root_data(name):
    # Create root systems in Euclidean coordinates and decompose the
    # positive roots in the simple basis using exact row operations.
    if name == "G2":
        # Short roots e_i-e_j, long roots 3e_i-(1,1,1).
        base = [(-1,1,0), (2,-1,-1)]
        coords = range(3)
        roots = [tuple(int(i==j)-int(i==k) for i in coords)
                 for j,k in product(coords,repeat=2) if j!=k]
        roots += [tuple(a*(3*int(i==j)-1) for i in coords)
                  for j,a in product(coords,[-1,1])]
    else:
        # Double the conventional E8 coordinates to keep them integral.
        base = [(1,-1,-1,-1,-1,-1,-1,1),(2,2,0,0,0,0,0,0)]
        base += [(0,)*i+(-2,2)+(0,)*(6-i) for i in range(6)]
        roots = [x for x in product([-1,1],repeat=8) if prod(x)==1]
        for i,j in combinations(range(8),2):
            for a,b in product([-2,2],repeat=2):
                v = [0]*8
                v[i],v[j]=a,b
                roots.append(tuple(v))
    r=len(base)
    assert len(set(roots)) == (12 if r==2 else 240)
    def expand(x):
        mat=[[Fraction(row[i]) for row in base+[x]]
             for i in range(len(x))]
        for j in range(r):
            k=next(i for i in range(j,len(mat)) if mat[i][j])
            mat[j],mat[k]=mat[k],mat[j]
            mat[j]=[a/mat[j][j] for a in mat[j]]
            for i in range(len(mat)):
                if i!=j:
                    mat[i]=[u-mat[i][j]*v for u,v in zip(mat[i],mat[j])]
        assert not any(row[-1] for row in mat[r:])
        a=[mat[i][-1] for i in range(r)]
        assert all(x.denominator==1 for x in a)
        return tuple(map(int,a))
    coeffs={expand(x) for x in roots}
    assert all(tuple(-v for v in a) in coeffs for a in coeffs)
    assert all(min(a)>=0 or max(a)<=0 for a in coeffs)
    pos=[a for a in coeffs if min(a)>=0]
    assert len(pos)*2+r==(14 if r==2 else 248)
    heights=[]
    for mask in range(1,2**r):
        # The marked nodes are the simple roots outside the Levi.
        rad=[a for a in pos if any(mask>>i & 1 and a[i] for i in range(r))]
        # The top wedge over this set has weight equal to their sum.
        wt=tuple(map(sum,zip(*rad)))
        assert min(wt)>=0 and any(wt)
        heights.append(sum(wt))
    print(name, len(pos),"positive roots,",len(heights),
          "proper standard parabolics, determinant heights",min(heights),"to",max(heights))
    if name == "G2":
        torus_example(coeffs)

def torus_example(roots):
    # Work with simple-root coordinates from root_data, short root first.
    assert len({pow(2,k,101) for k in range(100)}) == 100
    def exponent(a,b):
        return a+18*b
    values = {pow(2,exponent(*v),101) for v in roots}
    assert len(values) == 12 and 1 not in values
    radical = [v for v in roots if v[0] > 0]
    assert sorted(exponent(*v) for v in radical) == [1,19,20,21,39]
    det = tuple(map(sum,zip(*radical)))
    assert det == (10,5) and exponent(*det) == 100

    # Multiply (1 + t X^a Y^b) over all adjoint weights, including the
    # two toral zeros. The coefficient of t^5 gives the weight counts.
    wedge = [Counter() for _ in range(6)]
    wedge[0][0,0] = 1
    for a,b in sorted(roots) + [(0,0)]*2:
        for i in range(5,0,-1):
            for (x,y), count in wedge[i-1].items():
                wedge[i][x+a,y+b] += count
    fixed = {w:n for w,n in wedge[5].items() if exponent(*w)%100 == 0}
    assert sum(wedge[5].values()) == 2002  # binomial(14,5)
    assert fixed == {(0,0):82, det:1, (-10,-5):1}
    # The determinant and its negative evaluate to 1 for every power B.
    print("G2 over F_101: 12 distinct root values avoiding 1, degree 5:",
          fixed[0,0],"zero weights,",sum(fixed.values()),"eigenvalues equal to 1 before powering.")

@lru_cache(None)
def factor(n):
    f={}
    i=2
    while i*i<=n:
        while n%i==0:
            f[i]=f.get(i,0)+1
            n//=i
        i+=1
    if n>1:f[n]=1
    return f

# Test a necessary arithmetic coincidence condition with no information at
# repeated factors or at one arbitrarily erased prime. The finite exceptional
# primes are small on purpose. We check the actual R-dependent bound without
# assuming an asymptotic cutoff or R <= H^(1/100).
def point(t):
    labels={}
    bad=1
    for i,v in enumerate(t):
        for p,e in factor(abs(v)).items():
            assert p not in labels
            if p<=3 or e>=2:
                bad*=p**e
                labels[p]=-1
            else:
                labels[p]=i+1
    return t,labels,bad

def candidates(u,v):
    _,a,_=u
    _,b,_=v
    primes=a.keys()|b.keys()
    missing=[p for p in primes if a.get(p,0)!=b.get(p,0)
             and -1 not in (a.get(p,0),b.get(p,0))]
    if len(missing)==1:return missing
    if missing:return []
    return [1]+[p for p in primes if p>3]

def remove(z,p):
    n,d=abs(z.numerator),z.denominator
    if p>1:
        while n%p==0:n//=p
        while d%p==0:d//=p
    return n,d

def ratios():
    integers=[point((x,x-1)) for x in range(2,601)]
    seen=0
    for a,b in combinations(integers,2):
        x,y=a[0][0],b[0][0]
        for p in candidates(a,b):
            C=Fraction(x*(y-1),y*(x-1))
            r,s=remove(C,p)
            H=(a[2]*b[2])**2
            assert max(r,s,C.denominator)<=H
            assert y-1<=b[2]*x*(x-1)
            assert Fraction(1,H)<=C-1<Fraction(1,x-1)
            seen+=1
    print("Integer pairs:",len(integers)*(len(integers)-1)//2,
          "admissible erasures including none:",seen)
    assert seen>0
    rationals=[point((a,b,a-b)) for a in range(-26,27) for b in range(1,27)
               if a not in (0,b) and gcd(a,b)==1]
    seen=mixed=0
    for x,y in combinations(rationals,2):
        for p in candidates(x,y):
            u,v,w=(Fraction(i,j) for i,j in zip(x[0],y[0]))
            assert u!=w
            assert (v-w)/(u-w)==Fraction(*y[0][:2])
            assert (u/v)*(v-w)/(u-w)==Fraction(*x[0][:2])
            assert max(max(remove(z,p)) for z in (u,v,w)) <= (x[2]*y[2])**2
            seen+=1
            for i,j in ((x,y),(y,x)):
                if i[0][1]==1 and i[0][0]>1 and j[0][1]>1:
                    assert i[0][0]-1<=i[2]*abs(prod(j[0]))
                    mixed+=1
    print("Rational pairs:",len(rationals)*(len(rationals)-1)//2,
          "admissible erasures including none:",seen,"mixed:",mixed)
    assert seen>mixed>0

def digits():
    # The cyclotomic exponent is multiplied by the ramification index.
    n=0
    for ell in [53,71,89,101,137]:
        for e in [2,3,4,6]:
            for b in range(ell-1):
                t=(e*(b+3))%(ell-1)
                if t<=6*e:
                    for h in [1,2,3]:
                        val=t*((ell**h-1)//(ell-1))
                        assert all(val//ell**i%ell==t for i in range(h))
                    assert abs(t-3*e)<=3*e
                    assert (b*e-(t-3*e))%(ell-1)==0
                    n+=1
    print("Tame exponent cases, twist 3:",n)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    frame_block(2,7)
    frame_block(8,248)
    root_data("G2")
    root_data("E8")
    digits()
    ratios()
