"""Exact multiplicity, root and field calculations. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("The verification requires enabled assertions.")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def det(rows):
    """Fraction-free elimination with row swaps."""
    a = [list(row) for row in rows]
    sign, last = 1, 1
    for i in range(len(a) - 1):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            sign *= -1
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                u = a[i][i]*a[j][k] - a[j][i]*a[i][k]
                a[j][k], rem = divmod(u, last)
                assert rem == 0
        last = a[i][i]
    return sign * a[-1][-1]


nine = range(9)
blocks = [tuple(pow(2, i+9*j, 37) for j in range(4)) for i in nine]
assert len(set().union(*blocks)) == 36


def coset(p):
    return next(i for i in nine if p % 37 in blocks[i])


def degree(p):
    return 1 if p == 37 else 9 // gcd(9, coset(p))


def class_check():
    bound = Fraction(factorial(9) * 37**4, 9**9)
    assert int(bound) == 1755
    targets = {p**degree(p): p for p in range(2, 1756)
               if prime(p) and p**degree(p) <= bound}
    assert len(targets) == 31
    print("Minkowski bound", bound, "prime norms", len(targets))
    table = {}
    for i, j in product(nine, repeat=2):
        counts = Counter((x+y) % 37 for x in blocks[i] for y in blocks[j])
        assert all(len({counts[t] for t in b}) == 1 for b in blocks)
        table[i,j] = [counts[b[0]]-counts[0] for b in blocks]

    def norm(v):
        a = [[sum(v[i]*table[i,j][k] for i in nine) for k in nine] for j in nine]
        return abs(det(a))

    # The nine periods sum to -1.
    found = {512: (-2,)*9}
    for v in product((1,0,-1), repeat=9):
        if v[0] != 1 or any(v < v[i:]+v[:i] for i in nine):
            continue
        h = norm(v)
        if h in targets:
            found.setdefault(h, v)
        if found.keys() == targets.keys():
            break
    assert found.keys() == targets.keys()
    print("p   norm   coefficients on periods 0 through 8")
    for n, p in targets.items():
        assert norm(found[n]) == n
        print(p, n, *found[n])


def unit_rank(d,p,z,omega):
    assert prime(p) and (p-1) % (37*d) == 0
    assert pow(z,37,p) == pow(omega,d,p) == 1
    assert z != 1 and omega != 1 and prime(d)
    logs = {pow(omega,j,p):j for j in range(d)}
    a = []
    for j in range(8):
        root = pow(z, 2**j, p)
        b = [prod(1-pow(root,t,p) for t in block) % p for block in blocks]
        row = [logs[pow(x*pow(b[0],-1,p),(p-1)//d,p)] for x in b[1:]]
        a.append(row)
    r = det(a) % d
    print("Unit tests (d,p,z,omega)",d,p,z,omega,"determinant modulo d",r)
    assert r != 0


def residue(q,ell,required,block):
    assert prime(q) and prime(ell) and coset(q) == block and degree(q) == 9
    assert (q%3,q%19) == (2,4) and q % ell not in (0,1) and pow(q,3,ell)==1
    assert (q**9-1) % required == 0
    # Multiply modulo X^37-1, then use 1+X+...+X^36=0.
    one = [1]+[0]*35
    def mul(x,y):
        c = [0]*37
        for i,u in enumerate(x):
            if u:
                for j,v in enumerate(y):
                    c[(i+j)%37] += u*v
        return [(a-c[36]) % q for a in c[:36]]

    def power(x,e):
        r = one
        while e:
            if e & 1:
                r = mul(r,x)
            x = mul(x,x)
            e //= 2
        return r

    bs = []
    for orbit in blocks:
        b = one
        for t in orbit:
            x = [0]*37
            x[0],x[t] = 1,-1
            b = mul(b, [(a-x[36]) % q for a in x[:36]])
        bs.append(b)
    for j,b in enumerate(bs):
        assert power(b,q) == bs[(j+block)%9]
        assert power(b,(q**9-1)//required) == one
    print("q",q,"B index",block,"all nine elements b_i are powers of degree",required)
    if (q,ell)==(4583,691):
        # B_1 = 2 B_0. Check the unit ratio by multiplying back in the
        # cyclotomic quotient, then test the 691st power symbol.
        e = one
        for t in blocks[0]:
            f = one.copy()
            if t == 36:  # X^36 = -1 - X - ... - X^35
                f = [0]+[-1]*35
            else:
                f[t] += 1
            e = mul(e,f)
        assert mul(e,bs[0]) == bs[1]
        assert power(e,q**9-1) == one
        y = power(e,(q**9-1)//ell)
        assert power(y,ell) == one and y != one
        roots = [y,power(y,q),power(y,q*q)]
        assert power(roots[-1],q) == y and len(set(map(tuple,roots))) == 3
        def add(*elements):
            return [sum(row)%q for row in zip(*elements)]
        trace = add(*roots)
        middle = add(*(mul(u,v) for u,v in combinations(roots,2)))
        assert trace == [2141]+[0]*35 and middle == [2330]+[0]*35
        assert mul(mul(*roots[:2]),roots[2]) == one
        print("  b_1/b_0 is not a 691st power. Order of symbol",ell,"cubic trace",trace[0])
        print("  minimal polynomial X^3 - 2141 X^2 + 2330 X - 1")
    for length in (3,9):
        c = [sum(pow(q,-j,ell) for j in range(i,9,length)) % ell for i in range(length)]
        assert all(c) and all((c[i-1]-q*c[i]) % ell == 0 for i in range(length))
        print("  auxiliary weights at orbit length",length,c)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


# All roots are stored at three times their actual coordinates.
def diff(i,j):
    return tuple(3*(int(k==i)-int(k==j)) for k in nine)


def triple(indices):
    return tuple(3*int(k in indices)-1 for k in nine)


def neg(x):
    return tuple(-a for a in x)


def pair(x,y):
    a,r = divmod(dot(x,y),9)
    assert r==0
    return a


def reflect(x,y):
    a = pair(x,y)
    return tuple(b-a*c for b,c in zip(x,y))


A = {diff(i,j) for i,j in permutations(nine,2)}
U = {triple(t) for t in combinations(nine,3)}
R = A | U | {neg(x) for x in U}
simple = [triple((i,i+3,i+6)) for i in range(3)]
small = set(simple) | {neg(x) for x in simple}
big = {x for x in R if all(pair(x,y)==0 for y in simple)}
assert len(R)==240 and len(A)==len(big)==72 and len(small)==6
assert all(pair(x,x)==2 for x in R)
assert all(reflect(x,y) in R for x,y in product(R,repeat=2))


def evaluate(x,weights,d):
    assert sum(weights) % d == 0
    # Lift the exponents to sum exactly zero. This matters at order 9.
    a = list(weights)
    a[0] -= sum(a)
    v,r = divmod(dot(x,a),3)
    assert r==0
    return v%d


def root_tests(q,ell):
    assert ell>7 and ell!=19
    for d,expected in ((19,small),(ell,big),(19*ell,set())):
        w = [pow(q,i,d) for i in nine]
        val = {x:evaluate(x,w,d) for x in R}
        assert {x for x in val if val[x]==0}==expected
        if d == ell:
            scale = pow(1-q,-1,d)
            for x,r in val.items():
                label = pow(r*scale,6,d)
                target = 0 if x in big else -27 % d if x in small else 1
                assert label == target
            freq = Counter(val.values())
            assert all(freq[val[x]]==1 for x in small)
            assert sorted(freq.values())==[1]*6+[27]*6+[72]
            assert sorted(Counter(w).values()) == [3]*3
            print("ell",ell,"six singleton values",sorted(val[x] for x in small))
    print("  roots trivial at orders",19,ell,19*ell,"respectively",6,72,0)


def markings():
    def lab(x):
        return evaluate(x,[1]*9,9), evaluate(x,list(nine),3)
    assert {x for x in R if not lab(x)[0]}==A
    assert {x for x in R if not lab(x)[1]}==big|small
    assert all(lab(x)==lab(x[1:]+x[:1]) for x in R)
    assert {lab(x) for x in R}==set(product((0,3,6),range(3)))
    # Basis e_i-e_8. Columns of the cyclic permutation action subtracted from I.
    assert det([[int(i==j)-int(i==(j-1)%9)+int(i==7)
                 for j in range(8)] for i in range(8)]) == 9
    D=list(product(range(3),repeat=2))
    for a,b in product(D,repeat=2):
        freq=Counter((dot(a,x)-dot(b,x))%3 for x in D)
        assert freq[1]==freq[2] and freq[0]-freq[1]==9*int(a==b)
    print("240 roots, 57600 reflections and 81 Fourier identities verified")


def order_nine():
    r = {x:evaluate(x,list(nine),9) for x in R}
    fixed = {x for x in R if r[x]==0}
    assert {x for x in R if r[x]%3==0}==big|small
    parts=[]
    todo=set(fixed)
    while todo:
        piece={todo.pop()}
        while more:={x for x in todo if any(pair(x,y) for y in piece)}:
            piece.update(more)
            todo-=more
        parts.append(len(piece))
    assert sorted(parts)==[2,6,6,6]
    X=[x for x in R if r[x]==3]
    pairs={(x,y) for x,y in product(X,repeat=2) if pair(x,y)==-1}
    assert len(pairs)==216
    todo=[(diff(3,0),diff(6,3))]
    orbit=set(todo)
    while todo:
        x,y=todo.pop()
        for z in fixed:
            p=(reflect(x,z),reflect(y,z))
            if p not in orbit:
                todo.append(p)
                orbit.add(p)
    assert pairs==orbit
    print("Order 9 fixed-root components",sorted(parts),"ordered pairs in one orbit",len(orbit))


def lengths():
    v=(3,6,12,24,48,96,192,384,-765)
    t=triple((0,1,2))
    # v is unscaled. The root t/3 has squared norm two.
    b=tuple(x-dot(v,t)*y//9 for x,y in zip(v,t))
    assert b==(-11,-8,-2,31,55,103,199,391,-758)
    assert all(sum(x)==0 and all(dot(x,r) for r in R) for x in (v,b))
    def length(x,S):
        return Fraction(sum(abs(dot(x,r)) for r in S),6)
    assert length(v,R)==length(b,R)
    assert (length(v,A),length(b,A))==(10758,11010)
    print("Triple reflection",b,"E8 length",length(v,R),"A8 lengths",length(v,A),length(b,A))


def counts():
    c37=2*6**3
    cs=prod((2,5,6,8,9,12))
    assert c37==432 and cs==51840
    assert c37==144*3 and cs==240*factorial(3)**3
    assert len({pow(u,3,37) for u in range(1,37)})==12
    C=c37*cs
    value=Fraction(144*3*240*216,3*3)
    assert C==22394880 and value==2488320 and 9*value/C==1
    print("C",C,"one sector",C//3,"stabilized value",value,"Fourier modulus",9*value/C)


def row_totals():
    """Classify all integer triples of Fourier norm one up to translation."""
    # With |S_a| = 1 the sum of squared pair differences is 2.
    # No difference can therefore exceed one in absolute value.
    triples = []
    for r in product((0,1), repeat=3):
        if min(r) != 0:
            continue
        x,y = r[0]-r[2], r[1]-r[2]
        norm = x*x - x*y + y*y  # norm of x + y*zeta
        assert 2*norm == sum((a-b)**2 for a,b in combinations(r,2))
        if norm == 1:
            triples.append(r)
            assert sum(r) % 3 != 0
    assert set(triples) == set(permutations((0,0,1))) | set(permutations((0,1,1)))
    print("Row totals of norm one after subtracting the minimum", triples)


if __name__=="__main__":
    class_check()
    unit_rank(13,13469,2637,8131)
    unit_rank(19,15467,13419,1217)
    markings()
    for entry in ((647429,13,247,8),(4583,691,19,5)):
        residue(*entry)
        root_tests(*entry[:2])
    order_nine()
    lengths()
    counts()
    row_totals()
