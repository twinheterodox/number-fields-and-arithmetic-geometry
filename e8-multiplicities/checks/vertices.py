"""Finite arithmetic for the degree-nine local proof. Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cycle(x):
    return x[1:] + x[:1]


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def neg(x):
    return tuple(-v for v in x)


def frac(x):
    return x % 1


idx = range(9)
R = {tuple(F(int(i == a) - int(i == b)) for i in idx) for a, b in permutations(idx, 2)}
for I in combinations(idx, 3):
    r = tuple(F(int(i in I)) - F(1, 3) for i in idx)
    R.update((r, neg(r)))
assert len(R) == 240 and set(map(cycle, R)) == R


def coords(x):
    a = -3 * x[0]
    b = dot(x, idx)
    assert a.denominator == b.denominator == 1
    return int(a) % 3, int(b) % 3


def solve(d):
    v = [F(0)]
    for i in range(8):
        v.append(v[-1] + d[i])
    v = tuple(a - sum(v) / 9 for a in v)
    assert sub(cycle(v), v) == tuple(d)
    return v


reps = {}
for x in sorted(R):
    reps[coords(x)] = x
reps[0, 0] = (F(0),) * 9
assert len(reps) == 9
P = {x for x in R if x > neg(x)}
assert len(P) == 120
# Check all prime-to-nine orientations of the complement.
for power in [1, 2, 4, 5, 7, 8]:

    def w(x, power=power):
        return x[power:] + x[:power]

    inv = P - {w(x) for x in P}
    assert len(inv) % 2 == 0
    positions = Counter()
    for k, d in sorted(reps.items()):
        # solve wv-v=d in cyclic order
        js = [i * power % 9 for i in idx]
        u = solve([d[j] for j in js])
        v = tuple(u[js.index(i)] for i in idx)
        assert sub(w(v), v) == tuple(d)
        values = {x: frac(dot(x, v)) for x in R}
        assert all(r in (0, F(1, 3), F(2, 3)) for r in values.values())
        assert all(values[x] == values[w(x)] for x in R)
        ranks = Counter(values.values())
        li = sum(not values[x] for x in inv)
        loss = sum(values[x] for x in inv)
        assert 2 * loss == len(inv) - li and li % 2 == 0
        assert ranks[0] == (240 if k == (0, 0) else 78 if not k[1] else 72)
        dv = sum(dot(x, v) for x in inv)
        shift = tuple(d[(i - power) % 9] for i in idx)
        assert dv == sum(dot(x, shift) for x in P) / 2
        positions[ranks[0]] += 1
        if power == 1:
            print(
                "d",
                k,
                "vertex roots",
                ranks[0],
                "length",
                len(inv),
                "integral length",
                li,
                "fractional loss",
                loss,
            )
    assert positions == {240: 1, 78: 2, 72: 6}
    print("w power", power, "length", len(inv), "all 9 phases checked")
# The dual of the degree-nine twisted averaging operation.
for x in reps:
    z = Counter(dot(x, d) % 3 for d in reps)
    assert z[1] == z[2] and z[0] - z[1] == 9 * int(x == (0, 0))
# Verify the E8 vertex orders via simple roots from the positive system.
composite = {tuple(a + b for a, b in zip(x, y)) for x, y in product(P, P)}
simple = P - composite
assert len(simple) == 8


def height(x):
    return sum(dot(x, y) for y in P) / 2


largest = max(P, key=height)
assert height(largest) == 29
r = largest
marks = Counter()
while r in P:
    a = next(a for a in simple if dot(a, r) > 0)
    marks[a] += 1
    r = sub(r, a)
assert not any(r)
assert sorted(marks.values()) == [2, 2, 3, 3, 4, 4, 5, 6]
print("E8 marks", sorted(marks.values()))
for n in (133, 247):
    for m in set(marks.values()):
        assert gcd(m, n) == 1 and pow(n, -1, m) * n % m == 1
    print("degree", n, "powering bijective at every vertex")
