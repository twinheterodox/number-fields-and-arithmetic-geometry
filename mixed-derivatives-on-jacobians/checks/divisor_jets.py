"""Compute mixed invariant derivatives on Sym^3(y²=x⁷−1) by the chain rule.

The evaluator uses the Abel–Jacobi vector fields over Z/p² and no Cartier
or Frobenius shortcut. The predictions are used only after evaluation.
"""

from math import comb, factorial


class TruncatedPolynomials:
    """Coefficients in (Z/m)[s]/s^width, packed for exact convolution."""

    def __init__(self, modulus, width, max_order):
        self.m = modulus
        self.width = width
        # A Leibniz sum has at most (max_order+1)*width terms per slot.
        # Binomial coefficients are reduced modulo m before multiplication.
        self.bits = ((max_order + 1) * width * modulus**3 + 1).bit_length()
        self.mask = (1 << self.bits) - 1

    def pack(self, values):
        out = 0
        for c in reversed(values):
            out = (out << self.bits) | (c % self.m)
        return out

    def reduce(self, raw):
        if self.width == 1:
            return raw % self.m
        terms = []
        for _ in range(self.width):
            terms.append((raw & self.mask) % self.m)
            raw >>= self.bits
        return self.pack(terms)

    def coefficient(self, value, exponent):
        return (value >> (self.bits * exponent)) & self.mask


def evaluate_flow(direction, observed, initial, order, ring, form=4):
    """Return ordinary iterated derivatives of each variable and the observable."""
    m = ring.m
    # Entries 0..8 are the x_i, y_i and the three reciprocal differences.
    instructions = []
    series = [[v] for v in initial]

    def node(op, left, right):
        instructions.append((op, left, right))
        series.append([])
        return len(series) - 1

    def add(a, b):
        return node('add', a, b)

    def mul(a, b):
        return node('mul', a, b)

    def scale(k, a):
        return node('scale', a, k % m)

    def sub(a, b):
        return add(a, scale(-1, b))

    x = [0, 1, 2]
    y = [3, 4, 5]
    pairs = [(0, 1), (0, 2), (1, 2)]
    reciprocal = dict(zip(pairs, [6, 7, 8]))
    for i, j in pairs:
        reciprocal[j, i] = scale(-1, reciprocal[i, j])
    dx, dy = [], []
    for i in range(3):
        j, k = [a for a in range(3) if a != i]
        cofactor = mul(x[j], x[k]) if direction == 1 else scale(-1, add(x[j], x[k]))
        weight = mul(cofactor, mul(reciprocal[i, j], reciprocal[i, k]))
        dx.append(mul(y[i], weight))
        cube = mul(mul(x[i], x[i]), x[i])
        dy.append(scale(7 * pow(2, -1, m), mul(mul(cube, cube), weight)))
    dr = [scale(-1, mul(mul(reciprocal[i, j], reciprocal[i, j]), sub(dx[i], dx[j])))
          for i, j in pairs]
    rhs = dx + dy + dr
    e1 = add(add(x[0], x[1]), x[2])
    e2 = add(add(mul(x[0], x[1]), mul(x[1], x[2])), mul(x[0], x[2]))
    e3 = mul(mul(x[0], x[1]), x[2])
    # Coefficients of X^(form-1) modulo the divisor polynomial.
    if form == 4:
        function = e3 if observed == 1 else scale(-1, e2)
    elif form == 5:
        function = mul(e1, e3) if observed == 1 else sub(e3, mul(e1, e2))
    else:
        raise ValueError(form)

    binomials = [1]
    for n in range(order + 1):
        weights = [(i, weight) for i, weight in enumerate(binomials) if weight]
        for index, (op, left, right) in enumerate(instructions, start=9):
            lhs = series[left]
            if op == 'add':
                raw = lhs[n] + series[right][n]
            elif op == 'scale':
                raw = lhs[n] * right
            else:
                other = series[right]
                raw = sum(weight * lhs[i] * other[n-i] for i, weight in weights)
            series[index].append(ring.reduce(raw))
        if n < order:
            for i, derivative in enumerate(rhs):
                series[i].append(series[derivative][n])
            binomials = [1] + [(a + b) % m for a, b in zip(binomials, binomials[1:])] + [1]
    return series[:9], series[function]


def mixed_values(p, points, a, b, observed, orders, precision=2, form=4):
    m = p**precision
    xs = [x for x, y in points]
    ys = [y for x, y in points]
    assert all((y*y - x**7 + 1) % m == 0 for x, y in points)
    initial = xs + ys + [pow(xs[i]-xs[j], -1, m) for i, j in ((0, 1), (0, 2), (1, 2))]
    max_a = max(r for r, s in orders)
    max_b = max(s for r, s in orders)
    assert max_b < p
    # For the inner direction ordinary Taylor coefficients to degree <p
    # are obtained by division by a unit factorial. The outer direction
    # keeps actual derivatives, so its order may exceed p.
    inner, _ = evaluate_flow(b, observed, initial, max_b, TruncatedPolynomials(m, 1, max_b))
    ring = TruncatedPolynomials(m, max_b + 1, max_a)
    start = [ring.pack([v * pow(factorial(s), -1, m) for s, v in enumerate(variable)])
             for variable in inner]
    _, output = evaluate_flow(a, observed, start, max_a, ring, form)
    return [ring.coefficient(output[r], s) * factorial(s) % m for r, s in orders]


def divisor(p, offset=0, precision=2):
    points = []
    for x in range(p):
        y = next((v for v in range(1, p) if (v*v - x**7 + 1) % p == 0), None)
        if y is not None:
            exponent = 1
            while exponent < precision:
                exponent = min(2*exponent, precision)
                modulus = p**exponent
                y = (y - (y*y - x**7 + 1) * pow(2*y, -1, modulus)) % modulus
            points.append((x, y))
    return points[offset:offset+3]


def cartier_coefficient(i, j, p):
    m = (p-1)//2
    k, remainder = divmod(p*j-i, 7)
    if remainder or not 0 <= k <= m:
        return 0
    return (-1)**(m-k) * comb(m, k) % p


def check(p, offset, indices):
    a, b = (1, 2) if p % 7 == 2 else (2, 1)
    points = divisor(p, offset)
    assert len(points) == 3
    h = cartier_coefficient(b, a, p)
    coeff = cartier_coefficient(4, b, p)
    orders = [(p*j, p-1-j) for j in indices]
    actual = mixed_values(p, points, a, b, b, orders)
    assert all(c % p == -coeff*pow(h, j, p) % p for c, j in zip(actual, indices))
    print(f'p={p}  T={points}  (a,b)=({a},{b})  H={h}  B={coeff}')
    print('  (j, derivative mod p², leading residue mod p):',
          [(j, c, c % p) for j, c in zip(indices, actual)])


def check_top(p):
    a, b = (1, 2) if p % 7 == 2 else (2, 1)
    H, B = cartier_coefficient(b, a, p), cartier_coefficient(4, b, p)
    points = divisor(p)
    # Sample the entire range of weights, including the pure endpoint,
    # then move one derivative beyond it. Characteristic-p arithmetic suffices.
    indices = [0, 1, p//2, p-1]
    frontier = [(p*j+p-1, p-1-j) for j in indices]
    outside = [(r+1, s) for r, s in frontier]
    actual = mixed_values(p, points, a, b, a, frontier + outside, precision=1)
    assert actual[:len(indices)] == [(-B * pow(H, j+1, p)) % p for j in indices]
    assert all(v == 0 for v in actual[len(indices):])
    # A different second-kind class, with zero eta_4 component.
    control = mixed_values(p, points, a, b, b, [(p, p-2)], form=5)
    assert control[0] % p == 0
    print(f'  p={p}, g frontier residues {actual[:len(indices)]}, '
          f'first vanishing orders {actual[len(indices):]}, eta_5 control {control[0]} mod p²')


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long-example', action='store_true',
                        help='also evaluate the (1341,9) derivative modulo 11^12')
    args = parser.parse_args()
    check(11, 0, list(range(11)))
    check(11, 1, [1, 2, 3])
    check(23, 0, [0, 1, 2, 3])
    check(23, 1, [1, 2])
    check_top(11)
    check_top(23)
    if args.long_example:
        points = divisor(11, precision=12)
        base, shifted = mixed_values(11, points, 2, 1, 1, [(11, 9), (1341, 9)], precision=12)
        assert base % 11 == 5 and shifted % 11**11 == 0
        assert shifted // 11**11 % 11 == 4 * base % 11  # u_P=4 from the separate Mumford check
        print('  p=11, D2^1341 D1^9(e3) / 11^11 =', shifted // 11**11 % 11, 'mod 11')
