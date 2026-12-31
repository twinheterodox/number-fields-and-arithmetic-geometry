"""Exact multiplicity, root and field calculations. Python 3.10+."""

import runpy
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt
from pathlib import Path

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
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                u = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                a[j][k], rem = divmod(u, last)
                assert rem == 0
        last = a[i][i]
    return sign * a[-1][-1]


nine = range(9)
blocks = [tuple(pow(2, i + 9 * j, 37) for j in range(4)) for i in nine]
assert len(set().union(*blocks)) == 36


def coset(p):
    return next(i for i in nine if p % 37 in blocks[i])


def degree(p):
    return 1 if p == 37 else 9 // gcd(9, coset(p))


def class_check():
    bound = Fraction(factorial(9) * 37**4, 9**9)
    assert int(bound) == 1755
    targets = {
        p ** degree(p): p for p in range(2, 1756) if prime(p) and p ** degree(p) <= bound
    }
    assert len(targets) == 31
    print("Minkowski bound", bound, "prime norms", len(targets))
    table = {}
    for i, j in product(nine, repeat=2):
        counts = Counter((x + y) % 37 for x in blocks[i] for y in blocks[j])
        assert all(len({counts[t] for t in b}) == 1 for b in blocks)
        table[i, j] = [counts[b[0]] - counts[0] for b in blocks]

    def norm(v):
        a = [[sum(v[i] * table[i, j][k] for i in nine) for k in nine] for j in nine]
        return abs(det(a))

    # The nine periods sum to -1.
    found = {512: (-2,) * 9}
    for v in product((1, 0, -1), repeat=9):
        if v[0] != 1 or any(v < v[i:] + v[:i] for i in nine):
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


def marked_unit(q):
    assert prime(q) and (q % 37, q % 133, q % 3) == (7, 23, 2) and degree(q) == 9
    # Multiply modulo X^37-1, then use 1+X+...+X^36=0.
    one = [1] + [0] * 35

    def mul(x, y):
        c = [0] * 37
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    c[(i + j) % 37] += u * v
        return [(a - c[36]) % q for a in c[:36]]

    def power(x, e):
        r = one
        while e:
            if e & 1:
                r = mul(r, x)
            x = mul(x, x)
            e //= 2
        return r

    u = one
    for t in blocks[0]:
        f = [0] * 37
        f[0], f[t] = 1, 1
        u = mul(u, f)
    assert power(u, q) != u and power(u, q**9 - 1) == one
    for ell in [7, 19]:
        c = power(u, (q**9 - 1) // ell)
        assert c != one and power(c, ell) == one
        print(q, ell, "power residue, first four coefficients:", *c[:4])


class_check()
for p in [821, 30347, 89399]:
    marked_unit(p)
for coefficients in [(1, -1), (1, 1, -2)]:
    assert all(gcd(c, 133) == 1 for c in coefficients) and sum(coefficients) == 0


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


# All roots are stored at three times their actual coordinates.
def diff(i, j):
    return tuple(3 * (int(k == i) - int(k == j)) for k in nine)


def triple(indices):
    return tuple(3 * int(k in indices) - 1 for k in nine)


def neg(x):
    return tuple(-a for a in x)


def pair(x, y):
    a, r = divmod(dot(x, y), 9)
    assert r == 0
    return a


def reflect(x, y):
    a = pair(x, y)
    return tuple(b - a * c for b, c in zip(x, y))


A = {diff(i, j) for i, j in permutations(nine, 2)}
U = {triple(t) for t in combinations(nine, 3)}
R = A | U | {neg(x) for x in U}
simple = [triple((i, i + 3, i + 6)) for i in range(3)]
small = set(simple) | {neg(x) for x in simple}
big = {x for x in R if all(pair(x, y) == 0 for y in simple)}
assert len(R) == 240 and len(A) == len(big) == 72 and len(small) == 6
assert all(pair(x, x) == 2 for x in R)
assert all(reflect(x, y) in R for x, y in product(R, repeat=2))


def evaluate(x, weights, d):
    assert sum(weights) % d == 0
    # Lift the exponents to sum exactly zero. This matters at order 9.
    a = list(weights)
    a[0] -= sum(a)
    v, r = divmod(dot(x, a), 3)
    assert r == 0
    return v % d


def components(roots):
    remaining = set(roots)
    lengths = []
    while remaining:
        connected = {remaining.pop()}
        while new := ({x for x in remaining if any(dot(x, y) for y in connected)}):
            connected.update(new)
            remaining -= new
        lengths.append(len(connected))
    return sorted(lengths)


def vals(x):
    return (-x[0] % 3, dot(x, nine) // 3 % 3)


D = list(product(range(3), repeat=2))
for i, j in D[1:]:
    central = {x for x in R if (i * vals(x)[0] + j * vals(x)[1]) % 3 == 0}
    assert components(central) == ([72] if i else [6, 72])
    if (i, j) == (1, 0):
        assert central == A
    if (i, j) == (0, 1):
        assert central == small | big
    print("frequency", i, j, "components", components(central))
z37 = {x for x in R if evaluate(x, list(nine), 9) == 0}
assert components(z37) == [2, 6, 6, 6] and 2 * 6**3 == 432
print("37 centralizer components", components(z37), "Weyl order", 432)


def rotor(x):
    return reflect(reflect(x, simple[1]), simple[0])


orbit = set()
points = set(A)
for j in range(3):
    orbit.add(frozenset(points))
    points = {rotor(x) for x in points}
assert points == A and len(orbit) == 3
for j in range(3):
    assert frozenset(x for x in R if (vals(x)[0] + j * vals(x)[1]) % 3 == 0) in orbit

for n, h in [(133, 23), (247, 42)]:
    ell = n // 19
    assert gcd(n, 18) == gcd(n, h - 1) == 1 and gcd(n, 30) == 1
    assert h % 19 == 4 and pow(h, 9, 19) == 1 and pow(h, 3, 19) != 1
    assert pow(h, 3, ell) == 1 and h % ell != 1
    w = [pow(h, i, n) for i in nine]
    assert len(set(w)) == 9 and sum(w) % n == 0
    assert {x for x in R if not evaluate(x, w, 19)} == small
    expected = [8, 14, 80, 248]
    for j, e in zip((1, ell, 19, n), expected):
        d = n // j
        dist = Counter({0: 8})
        dist.update(evaluate(x, w, d) for x in R)
        assert sum(dist.values()) == 248 and dist[0] == e
        hist = Counter(dist[i] for i in range(1, d))
        print("n, j, pole order, nonzero weight histogram", n, j, e, sorted(hist.items()))
        if d == 19:
            assert hist == {13: 18}
        if d == 7:
            assert hist == {28: 6}
        if d == 13:
            assert hist == {1: 6, 27: 6}
        # Each b-th root of a component on a cyclic subgroup comes
        # from a unique residue lift modulo the larger cyclic order.
        for a in (1, ell, 19, n):
            if j % a == 0:
                assert Counter(i % d for i in range(n // a)) == {v: j // a for v in range(d)}

# Generate positive roots separately by reflection in the numbered simple system.
nodes = range(1, 9)
edge = {(1, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)}


def cartan(i, j):
    return 2 * (i == j) - int(tuple(sorted((i, j))) in edge)


def simple_root(i):
    return tuple(int(i == j) for j in nodes)


roots = {simple_root(i) for i in nodes}
todo = list(roots)
while todo:
    x = todo.pop()
    for i in nodes:
        delta = sum(x[j - 1] * cartan(i, j) for j in nodes)
        y = tuple(x[j - 1] - delta * (i == j) for j in nodes)
        if y not in roots:
            roots.add(y)
            todo.append(y)
positive = [x for x in roots if min(x) >= 0]
assert len(roots) == 240 and len(positive) == 120
assert max(positive, key=sum) == (2, 3, 4, 6, 5, 4, 3, 2)
print("Highest root", max(positive, key=sum))
# Compute the primitive central vector by a cofactor column.
rows = []
for first, last, i in [(2, h, 1) for h in range(5, 9)] + [(1, h, h + 1) for h in range(5, 8)]:
    J = sorted(set(range(first, last + 1)) | {i})
    y = [
        (-1) ** (J.index(j) + J.index(i))
        * det([[cartan(k, l) for l in J if l != j] for k in J if k != i])
        for j in J
    ]
    y = [v // gcd(*y) for v in y]
    assert all(sum(cartan(j, k) * v for k, v in zip(J, y)) == 0 for j in J if j != i)
    r = y[J.index(i)]
    d = sum(x[i - 1] == 1 and all(not x[k - 1] for k in nodes if k not in J) for x in positive)
    assert 0 < 2 * r < d
    rows.append((r, d))
    print("nodes", first, last, "add", i, "r,d", r, d)
assert rows == [(2, 8), (4, 16), (2, 32), (4, 64), (4, 16), (3, 27), (2, 56)]

# Finite Fourier inversion. The four pairs of opposite nonzero modes can
# independently have coefficient 0 or 1 before imposing integrality.
lines = [(0, 1), (1, 0), (1, 1), (1, 2)]
allowed = []
for bits in product(range(2), repeat=4):
    for total in range(9):
        if all(
            (total + sum(b * (2 if dot(d, h) % 3 == 0 else -1) for b, h in zip(bits, lines)))
            % 9
            == 0
            for d in D
        ):
            allowed.append((bits, total))
assert allowed == [((0, 0, 0, 0), 0), ((1, 1, 1, 1), 1)]
print("possible spectra and total modulo nine", allowed)
for k in [1, 2, 3]:
    for s in [0, 1, 2]:
        tab = Counter()
        for ds in product(D, repeat=k):
            d = tuple(sum(v) % 3 for v in zip(*ds))
            tab[d] += s + int(d == (0, 0))
        assert sum(tab.values()) == 9 ** (k - 1) * (1 + 9 * s)
        assert all(tab[d] == 9 ** (k - 1) * (s + int(d == (0, 0))) for d in D)
        print("formal example k, s, total", k, s, sum(tab.values()))


for name in ["vertices.py", "flags.py"]:
    runpy.run_path(str(Path(__file__).with_name(name)), run_name="__main__")
print("All finite checks passed.")
