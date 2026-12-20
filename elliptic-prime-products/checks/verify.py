"""Certified numerical example for Simultaneous crossings of elliptic prime products.

Requires python-flint. Run from the paper directory with python3 checks/verify.py.
An optional --data FILE writes coordinates for the illustrative plot.
"""
from argparse import ArgumentParser
from math import isqrt
from array import array
from flint import arb, ctx

ctx.prec = 240
LEFT, RIGHT = 1654157, 1670597
DIGITS = 12


def require(test):
    if not test:
        raise ArithmeticError("An interval or consistency check failed.")


def display(v):
    """Check that the whole ball rounds to the same decimal."""
    a = v * 10**DIGITS
    m = int((a + arb(1)/2).floor().unique_fmpz())
    require(abs(a - m) < arb(1)/2)
    sign = "-" if m < 0 else ""
    m = abs(m)
    return f"{sign}{m // 10**DIGITS}.{m % 10**DIGITS:0{DIGITS}d}"


def primes(b):
    flags = bytearray([1]) * (b + 1)
    for i in range(2, b + 1):
        if flags[i]:
            yield i
            if i*i <= b:
                flags[i*i::i] = bytes((b-i*i)//i + 1)


def base_form(b):
    # Multiply sum (-1)^((u-1)/2) u q^(u*u) by sum (-1)^v q^(4v*v).
    coeff = array('i', [0]) * (b + 1)
    for u in range(1, isqrt(b)+1, 2):
        c = u if u % 4 == 1 else -u
        coeff[u*u] += c
        for v in range(1, isqrt(b-u*u)//2+1):
            coeff[u*u + 4*v*v] += (-2 if v % 2 else 2) * c
    return coeff


def coefficient(d, n, coeff):
    if d == 1:
        return coeff[n]
    # Quadratic character of conductor 5. The model has additive reduction at 5.
    return (0, 1, -1, -1, 1)[n % 5] * coeff[n]


def small_checks(d, coeff):
    """Use direct point counting instead of theta identities, through n = 997."""
    many = 0
    a = [1] * 998
    for p in primes(997):
        if 2*d % p == 0:
            for k in range(p, len(a), p):
                a[k] = 0
            continue
        squares = [0] * p
        for y in range(p):
            squares[y*y % p] += 1
        tr = p - sum(squares[(x**3-d*d*x) % p] for x in range(p))
        many += 1
        j, prev, cur = p, 1, tr
        while j < len(a):
            for k in range(j, len(a), j):
                if k % (p*j):
                    a[k] *= cur
            prev, cur = cur, tr*cur-p*prev
            j *= p
    for n in range(1, len(a)):
        require(a[n] == coefficient(d, n, coeff))
    print(f"d={d}  direct good-prime counts {many}  coefficients checked {len(a)-1}")


def constant(d, coeff):
    # Conductors are external inputs. Check the sign by splitting the Mellin
    # integral at different points. In all sums |a_n/n| <= 2.
    c = 2*arb.pi()/arb(32*d*d).sqrt()
    last = 480
    def radius(f):
        return 2*(-f*(last+1)).exp() / (1 - (-f).exp())
    def half(b):
        f = b*c
        v = sum(coefficient(d, n, coeff)*(-f*n).exp()/n for n in range(1, last+1))
        return v + arb(0, radius(f))
    middle, far, near = half(1), half(2), half(arb(1)/2)
    allowed = [s for s in [1, -1] if 0 in ((1+s)*middle - far - s*near)]
    require(len(allowed) == 1)
    if allowed[0] == 1:
        order, lead = 0, 2*middle
    else:
        order = 1
        require(c*(last+1) >= 1)
        lead = 2*sum(coefficient(d, n, coeff)*(c*n).expint(1)/n for n in range(1, last+1))
        lead += arb(0, 2*radius(c))
    require(lead > 0 and order == (0 if d == 1 else 1))
    C = arb(2).sqrt()*(arb.const_euler()*order).exp()/lead
    print(f"d={d}  sign {allowed[0]:+d}  r={order}  L*={display(lead)}  C={display(C)}")
    return order, C


def check(data):
    coeff = base_form(RIGHT)
    curves = [1, 5]
    main = []
    for d in curves:
        small_checks(d, coeff)
        main.append(constant(d, coeff))
    require(100*RIGHT < 101*LEFT)
    # Exact integers for numerator/denominator within each block.
    P = [arb(1), arb(1)]
    num, den = [1, 1], [1, 1]
    rows = []
    first_above = [None, None]
    def flush():
        for j in range(2):
            P[j] *= arb(num[j])/den[j]
            num[j] = den[j] = 1
    def record(x):
        flush()
        R = [P[j]/(C*arb(x).log()**order) for j, (order, C) in enumerate(main)]
        for j, ratio in enumerate(R):
            if first_above[j] is None:
                if ratio > 1:
                    first_above[j] = x
                else:
                    require(ratio < 1)
        if x in (LEFT, RIGHT):
            for j, d in enumerate(curves):
                print(f"x={x}  d={d}  P={display(P[j])}  ratio={display(R[j])}")
                require(R[j] < arb('0.981') if x == LEFT else R[j] > arb('1.018'))
        rows.append(f"{x} {display(R[0])} {display(R[1])}\n")
    seen = 0
    for p in primes(RIGHT):
        if p > LEFT and not rows:
            record(LEFT)
        for j, d in enumerate(curves):
            if (2*d) % p:
                num[j] *= p+1-coefficient(d, p, coeff)
                den[j] *= p
        seen += 1
        if p >= LEFT:
            record(p)
        elif seen % 128 == 0:
            flush()
    if int(rows[-1].split()[0]) < RIGHT:
        record(RIGHT)
    print(f"primes processed {seen}  plot samples {len(rows)}")
    require(first_above == [1656841, 1663873])
    print(f"first primes above prediction in plot  d=1: {first_above[0]}  d=5: {first_above[1]}")
    if data:
        with open(data, "w", encoding="ascii") as stream:
            stream.writelines(rows)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--data")
    check(parser.parse_args().data)
