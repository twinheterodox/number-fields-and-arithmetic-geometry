"""Recount the band example directly, without the level 32 form or a trace table."""
from math import isqrt
from flint import arb, ctx

ctx.prec = 192


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n)+1))


def points(p):
    # Counts all affine solutions and adds the point at infinity.
    counts = bytearray(p)
    counts[0] = 1
    for y in range(1, (p+1)//2):
        counts[y*y % p] = 2
    return 1 + sum(counts[(x*x*x-x) % p] for x in range(p))


def cert(x, rounded):
    if not abs(x - arb(rounded)) < arb(1)/2000000:
        raise ArithmeticError("Missing six-place certification")
    return rounded


def band(p, direction, exp_ratio, exp_value):
    v = arb(97)/2000
    center = arb(10).exp()*arb(p)**direction
    lo, hi = (int((center*(s*v).exp()).floor().unique_fmpz()) for s in (-1, 1))
    if lo < 2 or not lo < hi:
        raise ArithmeticError("Expected only good primes in the band")
    a, b, n = 1, 1, 0
    for ell in range(lo+1, hi+1):
        if is_prime(ell):
            a *= points(ell)
            b *= ell
            n += 1
    product = arb(a)/b
    value = -10*p*product.log()/arb(p).log()
    rounded = int((value + arb(1)/2).floor().unique_fmpz())
    if not abs(value-rounded) < arb(1)/2:
        raise ArithmeticError("Rounding undecided")
    print(f"p={p}  sign={direction:+d}  ({lo},{hi}]  primes={n}  "
          f"product={cert(product,exp_ratio)}  scaled={cert(value,exp_value)}  "
          f"rounded={rounded}")
    return rounded == p+1-points(p)


if __name__ == "__main__":
    results = [
        band(5, -1, "1.051212", "-1.551586"),
        band(5, +1, "1.078373", "-2.344084"),
        band(3, +1, "1.056801", "-1.508631"),
    ]
    if results != [True, True, False]:
        raise ArithmeticError("Unexpected result for an illustrative window")
    print(f"direct counts at the small primes  p=5: {points(5)}  p=3: {points(3)}")
