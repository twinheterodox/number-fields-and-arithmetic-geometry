"""Check marked jets using polynomial Mumford flows. Requires SymPy."""

from functools import cache
from math import comb
from sympy import Add, Mul, Poly, Symbol, diff, symbols


X = Symbol("X")
states = symbols("u0 u1 u2 v0 v1 v2 w0 w1 w2 w3")
u = X**3 + sum(states[i] * X**i for i in range(3))
v = sum(states[3+i] * X**i for i in range(3))
w = X**4 + sum(states[6+i] * X**i for i in range(4))


@cache
def vector_field(direction):
    """Mumford flow for the invariant vector dual to x^(direction-1) dx/y."""
    weight = {1: X**2 + states[2]*X + states[1], 2: X + states[2]}[direction]
    monic = Poly(u, X)
    quotient_v, remainder_v = divmod(Poly(weight*v, X), monic)
    quotient_w, remainder_w = divmod(Poly(weight*w, X), monic)
    dw = quotient_w*Poly(v, X) - quotient_v*Poly(w, X)
    return tuple([-remainder_v.nth(i) for i in range(3)]
                 + [remainder_w.nth(i)/2 for i in range(3)]
                 + [dw.nth(i) for i in range(4)])


def derivative(expr, direction):
    return sum(diff(expr, s)*ds for s, ds in zip(states, vector_field(direction)))


def initial_divisor(p, precision, offset):
    """Three finite, nonbranch points with distinct integral x coordinates."""
    modulus = p**precision
    points = []
    for x in range(p):
        f = x**7 - 1
        y = next((r for r in range(1, p) if (r*r-f) % p == 0), None)
        if y is None:
            continue
        accurate = 1
        while accurate < precision:
            accurate = min(2*accurate, precision)
            level = p**accurate
            y = (y-(y*y-f)*pow(2*y, -1, level)) % level
        points.append((x, y))
    points = points[offset:offset+3]
    assert len(points) == 3
    initial_u = Poly(1, X)
    for x, _ in points:
        initial_u *= Poly(X-x, X)
    initial_v = Poly(0, X)
    for x, y in points:
        basis = initial_u.exquo(Poly(X-x, X))
        initial_v += basis * (y*pow(int(basis.eval(x)), -1, modulus) % modulus)
    initial_w, remainder = divmod(Poly(X**7-1, X)-initial_v**2, initial_u)
    assert all(int(c) % modulus == 0 for c in remainder.all_coeffs())
    return [int(poly.nth(i)) % modulus for poly, count in
            ((initial_u, 3), (initial_v, 3), (initial_w, 4)) for i in range(count)]


class PolynomialFlow:
    """Evaluate repeated derivatives modulo m by the ordinary Leibniz rule."""

    def __init__(self, direction, outputs, initial, modulus):
        self.modulus = modulus
        self.jets = [[value] for value in initial]
        self.ids = dict(zip(states, range(len(states))))
        self.operations = []
        self.rhs = [self.encode(expr) for expr in vector_field(direction)]
        self.outputs = [self.encode(expr) for expr in outputs]

    def node(self, operation, data):
        index = len(self.jets)
        self.jets.append([])
        self.operations.append((index, operation, data))
        return index

    def encode(self, expr):
        if expr in self.ids:
            return self.ids[expr]
        if expr.is_Rational:
            result = self.node("constant", int(expr.p)*pow(int(expr.q), -1, self.modulus))
        elif expr.func == Add:
            result = self.node("sum", tuple(self.encode(e) for e in expr.args))
        elif expr.func == Mul:
            coefficient, rest = expr.as_coeff_Mul()
            if coefficient != 1:
                scale = int(coefficient.p)*pow(int(coefficient.q), -1, self.modulus)
                result = self.node("scale", (scale, self.encode(rest)))
            else:
                first, *others = expr.args
                result = self.node("product", (self.encode(first), self.encode(Mul(*others))))
        elif expr.is_Pow and expr.exp.is_Integer and expr.exp > 0:
            half = int(expr.exp)//2
            result = self.node("product", (self.encode(expr.base**half),
                                           self.encode(expr.base**(int(expr.exp)-half))))
        else:
            raise ValueError(f"Unexpected polynomial expression {expr}")
        self.ids[expr] = result
        return result

    def run(self, order):
        modulus, jets = self.modulus, self.jets
        weights = [1]
        for n in range(order+1):
            terms = [(i, value) for i, value in enumerate(weights) if value]
            for index, op, data in self.operations:
                if op == "product":
                    left, right = (jets[i] for i in data)
                    value = sum(weight*left[i]*right[n-i] for i, weight in terms)
                elif op == "sum":
                    value = sum(jets[i][n] for i in data)
                elif op == "scale":
                    scale, i = data
                    value = scale*jets[i][n]
                else:
                    value = data if n == 0 else 0
                jets[index].append(value % modulus)
            if n < order:
                for i, rhs in enumerate(self.rhs):
                    jets[i].append(jets[rhs][n])
                weights = [1] + [(a+b) % modulus for a, b in zip(weights, weights[1:])] + [1]
        return [jets[i] for i in self.outputs]


def cartier(i, j, p):
    m = (p-1)//2
    exponent, rem = divmod(p*j-i, 7)
    if rem or not 0 <= exponent <= m:
        return 0
    return (-1)**(m-exponent)*comb(m, exponent) % p


def normalized(value, p, exponent):
    scale = p**exponent
    assert value % scale == 0
    return (value//scale) % p


def check(p, offset=0, long=False, axis="a"):
    a, b = (1, 2) if p % 7 == 2 else (2, 1)
    H, B = cartier(b, a, p), cartier(4, b, p)
    q = p**3
    # For the primitive Z, D_i Z = -u_(i-1). In the mixed case j=p-2,
    # write P^(pj)Q² Z as P^(pj-1) applied to Q²(PZ).
    if axis == "a":
        field = a
        g = -states[a-1]
        mixed = derivative(derivative(g, b), b).expand()
        targets = [
            ("pure", g, p*p-1, -pow(H, p, p)*B % p),
            ("mixed", mixed, p*(p-2)-1, -pow(H, p-2, p)*B % p),
        ]
        exponent = p
    else:
        field = b
        targets = [("pure", -states[b-1], p-1, -B % p)]
        exponent = p*p
    precision = exponent+1 if long else 2
    initial = initial_divisor(p, precision, offset)
    forms = [expr for _, expr, _, _ in targets] + list(states)
    flow = PolynomialFlow(field, forms, initial, p**precision)
    stop = max(order for _, _, order, _ in targets) + (q-1 if long else 1)
    result = flow.run(stop)
    report = [f"p={p}", f"divisor={offset}", f"axis={field}"]
    for (name, _, order, expected), jet in zip(targets, result):
        assert jet[order] % p == expected and expected
        assert jet[order+1] % p == 0
        report.append(f"base {name} unit={expected}")
    if long:
        controls = []
        for jet in result[len(targets):]:
            reduced = normalized(jet[q], p, exponent)
            if jet[1] % p:
                controls.append(reduced*pow(jet[1], -1, p) % p)
            else:
                assert reduced == 0
        assert controls and all(c == controls[0] != 0 for c in controls)
        scalar = controls[0]
        report.append(f"q-power unit={scalar}")
        for (name, _, order, expected), jet in zip(targets, result):
            shifted = normalized(jet[order+q-1], p, exponent)
            assert shifted == scalar*expected % p
            report.append(f"shifted {name} unit={shifted}")
    print(", ".join(report), flush=True)


def check_eleven_multiplier():
    """Recover the first digit of the full-period multiplier from the short computation."""
    p = 11
    modulus = p**12
    initial = initial_divisor(p, 12, 0)
    u0 = [states[0]]
    p_u0 = PolynomialFlow(2, u0, initial, modulus).run(1)[0][1] % p
    q121_u0 = PolynomialFlow(1, u0, initial, modulus).run(121)[0][121]
    leading = normalized(q121_u0, p, 11)
    assert (p_u0, leading) == (2, 3)
    v = leading * pow(p_u0, -1, p) % p
    multiplier = cartier(1, 2, p) * v % p
    assert (v, multiplier) == (7, 4)
    print(f"p=11, Pu0={p_u0}, normalized Q^121 u0={leading}, multiplier={multiplier}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--long", choices=("a", "b", "both"),
                        help="also check a shift by 11³−1 at both divisors on the selected axes")
    args = parser.parse_args()
    check_eleven_multiplier()
    for prime in (11, 23):
        for offset in (0, 1):
            for axis in ("a", "b"):
                run_long = prime == 11 and args.long in (axis, "both")
                check(prime, offset, long=run_long, axis=axis)
