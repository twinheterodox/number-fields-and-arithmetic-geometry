"""Finite examples for When a rational integrand costs one more variable."""

import runpy
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def local_data():
    points = [
        (x, y) for x in range(5) for y in range(5) if (y * y - x * (1 - x) * (3 - x)) % 5 == 0
    ]
    assert points == [(0, 0), (1, 0), (3, 0)]
    trace = 6 - (len(points) + 1)
    assert trace == 2 and trace**2 - 4 * 5 == -16
    assert {z * z % 8 for z in range(1, 8, 2)} == {1}
    print("At 5:", points, "and infinity. Trace 2. Discriminant -16.")

    def check(primes, values):
        assert len(primes) == len(values)
        for i, a in enumerate(values):
            assert a > 1 and a % 5 == 3
            j = F(256 * (a * a - a + 1) ** 3, a * a * (a - 1) ** 2)
            delta = 16 * a * a * (a - 1) ** 2
            assert delta % 5
            for k, p in enumerate(primes):
                assert a % p == (0 if i == k else 2)
                assert (j.denominator % p == 0) == (k == i)
                assert (delta % p == 0) == (k == i)

    check([3], [3])
    check([3, 7], [93, 98])
    primes = [
        p for p in range(3, 125, 2) if p != 5 and all(p % j for j in range(2, isqrt(p) + 1))
    ]
    assert len(primes) >= 24
    for m in range(1, 25):
        ps = primes[:m]
        modulus = 5 * prod(ps)
        bases = []
        for p in ps + [5]:
            a = modulus // p
            bases.append(a * pow(a, -1, p))
        values = [(2 + bases[-1] - 2 * bases[i]) % modulus for i in range(m)]
        check(ps, values)
    print("Two displayed examples and all 300 CRT parameters through m = 24 passed.")


def times(p, q):
    z = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                z[i + j] += x * y
    return z


def direct(a, n):
    """Enclose sqrt(a) times the integral of the bounded function."""

    # Compute sum_{r<n} binom(2r,r) (P/d)^r. The polynomial coefficients
    # share the denominator d^(n-1). Horner's rule uses only integers.
    def series(p, d):
        t = [comb(2 * n - 2, n - 1)]
        for r in range(n - 2, -1, -1):
            t = times(t, p)
            t[0] += comb(2 * r, r) * d ** (n - 1 - r)
        return t

    # 1 - A = 2u-2u^2 and 1 - B/a = 2u-(2a-1)u^2/a.
    # Each loss is in [0,3/5] for a >= 3.
    assert a >= 3 and 5 * a <= 3 * (2 * a - 1)
    left = series([0, 2, -2], 4)
    right = series([0, 2 * a, 1 - 2 * a], 4 * a)
    poly = times(left, right)
    lo = sum(F(2 * x, i + 1) for i, x in enumerate(poly)) / (16 * a) ** (n - 1)
    # Each normalized binomial coefficient is at most 1. Sum the two
    # geometric tail strips, including the outside factor 2.
    return lo, lo + 25 * F(3, 5) ** n


def pi_bounds():
    def atan(x):
        r = sum(F((-1) ** s, (2 * s + 1) * x ** (2 * s + 1)) for s in range(64))
        return r, r + F(1, 129 * x**129)

    l, u = atan(5)
    p, q = atan(239)
    lo, hi = 16 * l - 4 * q, 16 * u - 4 * p
    assert 3 < lo < hi < 4
    return lo, hi


def transformed(a, n):
    """Use the x-integral and the beta moments of the arcsine law."""
    lo, hi = pi_bounds()
    b = sum(F(comb(2 * s, s) ** 2, (16 * a) ** s) for s in range(n))
    return lo * b, hi * (b + F(a, (a - 1) * a**n))


def rational_double(n):
    """Integrate 4/Q over the square without evaluating either inner integral."""
    # D = (u^2 + (1-u)^2)(2u^2 + 3(1-u)^2), Q = (1-v)^2 + D v^2.
    # Integrate powers of D with a common denominator for all u-moments.
    d = times([1, -2, 2], [3, -6, 5])
    common = lcm(*range(1, 4 * n + 1))
    weights = [common // j for j in range(1, 4 * n + 1)]
    powers = [1]
    moments = []
    for j in range(n):
        moments.append(sum(a * b for a, b in zip(powers, weights)))
        powers = times(powers, d)

    # The v-integral in each binomial term is a beta moment. All arithmetic
    # is exact, including the alternating sum of powers of Q.
    fac = [factorial(j) for j in range(2 * n + 1)]
    coeff = [fac[2 * i] // fac[i] for i in range(n)]
    total = F(0)
    for k in range(n):
        terms = sum(coeff[j] * coeff[k - j] * moments[j] for j in range(k + 1))
        q_moment = F(terms * fac[k], common * fac[2 * k + 1])
        total += comb(n, k + 1) * q_moment / (-3) ** k
    lo = F(4, 3) * total
    # 3/5 <= D <= 3, so 3/8 <= Q <= 3 and 0 <= 1-Q/3 <= 7/8.
    hi = lo + F(32, 3) * F(7, 8) ** n
    a, b = direct(3, 144)
    p, q = pi_bounds()
    # Compare with pi times the original area. Squaring removes sqrt(3).
    assert 0 < lo <= hi and 0 < a <= b
    assert 3 * lo**2 <= (q * b) ** 2 and (p * a) ** 2 <= 3 * hi**2
    assert hi - lo < F(1, 10**21)
    scale = 10**20
    y = int(lo * scale)
    assert y == int(hi * scale)
    print(f"Rational double integral and pi * Omega_3 agree: {y // scale}.{y % scale:020}")


def substitution(a):
    # A rational-function identity after squaring and clearing all
    # denominators. The degree in u is at most 12.
    for u in range(14):
        A = u * u + (1 - u) ** 2
        B = (a - 1) * u * u + a * (1 - u) ** 2
        x = F(u * u, A)
        dx = F(2 * u * A - u * u * (4 * u - 2), A * A)
        assert A * B * dx**2 == 4 * x * (1 - x) * (a - x)
    lo, hi = direct(a, 144)
    l, h = transformed(a, 144)
    assert 0 < max(lo, l) <= min(hi, h)
    span = max(hi, h) - min(lo, l)
    assert span < F(1, 10**29)
    scale = 10**20
    out = [isqrt(int(v * v * scale**2 / a)) for v in [min(lo, l), max(hi, h)]]
    assert out[0] == out[1]
    print(
        f"Omega_{a}, first 20 decimal places (truncated): "
        f"{out[0] // scale}.{out[0] % scale:020}"
    )


local_data()
for a in (3, 93, 98):
    substitution(a)
print("The two scaled enclosures together span less than 10^-29 in all three cases.")
rational_double(384)
print("Ramanujan critical values")
runpy.run_path(str(Path(__file__).with_name("critical.py")), run_name="__main__")
