"""Check the finite odd Shintani formula on every norm class for GL3(8)/GL3(2).
No floating point, representation-theory packages or downloaded character tables.
"""

from collections import Counter
from itertools import product


def times(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return c


m = [[times(a, b) for b in range(8)] for a in range(8)]
powers = [1]
for j in range(6):
    powers.append(m[powers[-1]][2])
assert sorted(powers) == list(range(1, 8))
lg = {a: j for j, a in enumerate(powers)}
inv = {v: powers[-lg[v] % 7] for v in lg}


def dot(a, b):
    return m[a[0]][b[0]] ^ m[a[1]][b[1]] ^ m[a[2]][b[2]]


def prod(a, b):
    cols = list(zip(*b))
    return tuple(tuple(dot(r, c) for c in cols) for r in a)


def frob(a):
    return tuple(tuple(m[x][x] for x in row) for row in a)


def trans(a):
    return tuple(zip(*a))


def cross(v, w):
    return tuple(m[v[i - 2]][w[i - 1]] ^ m[v[i - 1]][w[i - 2]] for i in range(3))


def det(a):
    return dot(cross(a[0], a[1]), a[2])


def inverse(a):
    b = list(trans(a))
    t = inv[det(a)]
    return tuple(tuple(m[t][z] for z in cross(b[i - 2], b[i - 1])) for i in range(3))


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def norm(a):
    return prod(prod(a, frob(a)), frob(frob(a)))


def order(a):
    r = I
    for i in range(1, 50):
        r = prod(a, r)
        if r == I:
            return i
    return None


def flag_list():
    # A projective vector and a projective covector perpendicular to it.
    reps = [x for x in product(range(8), repeat=3) if next((t for t in x if t), 0) == 1]
    for x, r in product(reps, repeat=2):
        if dot(x, r):
            continue
        z = next(t for t in I if dot(t, r))
        y = next(t for t in reps if t != x and not dot(t, r))
        a = trans([x, y, z])
        b = inverse(a)
        assert prod(a, b) == I
        yield b, frob(a)


flags = list(flag_list())
assert len(flags) == 657


def twisted(delta):
    weights = Counter()
    # w(e_j)=e_{j-1}.  The bottom entry of column 0 and top entry
    # of the reduced column 1 are the pivots c,a of diag(a,b,c) w.
    for y, x in flags:
        z = prod(y, prod(delta, x))
        c = z[2][0]
        if not c:
            continue
        l = m[z[2][1]][inv[c]]
        if z[1][1] != m[l][z[1][0]]:
            continue
        a = z[0][1] ^ m[l][z[0][0]]
        b = m[det(z)][inv[m[a][c]]]
        weights[(lg[a] + 2 * lg[b] + 4 * lg[c]) % 7] += 1
    # Return in basis 1,zeta,...,zeta^5, using Phi_7.
    row = [weights[i] - weights[6] for i in range(6)]
    assert all(x % 8 == 0 for x in row)
    return tuple(x // 8 for x in row)


def expected(a):
    o = order(a)
    if o in (1, 2, 3, 4):
        return ({1: 3, 2: -1, 3: 0, 4: 1}[o], 0, 0, 0, 0, 0)
    assert o == 7

    def shifted(t):
        return tuple(
            tuple(z ^ (t if i == j else 0) for j, z in enumerate(row))
            for i, row in enumerate(a)
        )

    roots = [int(not det(shifted(x))) for x in powers]
    assert sum(roots) == 3
    return tuple(x - roots[-1] for x in roots[:-1])


g = ((0, 0, 1), (1, 0, 1), (0, 1, 0))
h = next(
    u
    for a, b, c, d in product(range(8), repeat=4)
    for u in [((a, b, 0), (c, d, 0), (0, 0, 1))]
    if det(u) and order(norm(u)) == 3
)
cases = (
    I,
    ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
    h,
    ((1, 1, 0), (0, 1, 1), (0, 0, 1)),
    g,
    inverse(g),
)
tests = set()
for u in cases:
    n = norm(u)
    assert twisted(u) == expected(n)
    tests.add((order(n), expected(n)))
    print("norm order", order(n), "trace", twisted(u))
assert len(tests) == 6
# Two lifts with different frames for each norm class.
for u in cases:
    for b, x in flags[4:6]:
        t = prod(b, prod(u, x))
        assert twisted(t) == expected(norm(t))
print("657 flags, 6 norm classes, 18 trace evaluations matched")
