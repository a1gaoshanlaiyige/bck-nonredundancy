"""Check the ten factors in the Ingleton ratio. Python 3.8+, no dependencies.

The full group is checked by local UT_3 multiplication. For the smaller
group we solve the subgroup membership equations over F_p for every shift.
These are finite instance checks, not a verification of the general theorem.
"""
from itertools import product
from math import prod
from fractions import Fraction

LABELS = ('12', '13', '14', '23', '24', '1', '2', '34', '123', '124')
TERMS = [tuple(int(s) - 1 for s in label) for label in LABELS]


def full(p, n):
    """Regular cyclic shifts on n cells. Enumerate only a single cell at a time."""
    def mul(g, h):
        a, b, c = g
        x, y, z = h
        return (a+x) % p, (b+y) % p, (c+z+a*y) % p

    def sandwich(g, axis, h):
        return {mul(mul(g, w), h) for w in axis}

    X = {(a, 0, 0) for a in range(p)}
    Y = {(0, a, 0) for a in range(p)}
    totals = [0] * len(TERMS)
    for k in range(n):
        counts = [1] * len(TERMS)
        for i in range(n):
            left, right = int(i == 0), -int(i == k)
            sets = [X, Y, sandwich((0, left, 0), X, (0, right, 0)),
                    sandwich((left, 0, 0), Y, (right, 0, 0))]
            for j, term in enumerate(TERMS):
                counts[j] *= len(set.intersection(*(sets[h] for h in term)))
        totals = [x+y for x, y in zip(totals, counts)]
    return totals


def affine_count(rows, dim, p):
    """Number of solutions, by elimination on augmented rows over F_p."""
    pivots = {}
    for row in rows:
        r = [v % p for v in row]
        while True:
            j = next((i for i, x in enumerate(r[:-1]) if x), None)
            if j is None:
                if r[-1]:
                    return 0
                break
            if j not in pivots:
                inv = pow(r[j], -1, p)
                pivots[j] = [x * inv % p for x in r]
                break
            r = [(x-r[j]*y) % p for x, y in zip(r, pivots[j])]
    return p ** (dim - len(pivots))


def compressed(p, m):
    """Unknowns are two length-n axes and m+1 moments of the last coordinate."""
    shifts = list(product(range(p), repeat=m))
    n = len(shifts)
    dim = 2*n + m + 1

    def eq(coeffs, rhs=0):
        row = [0] * (dim+1)
        for j, c in coeffs:
            row[j] += c
        row[-1] = rhs
        return row

    def axis(start, values):
        return [eq([(start+j, 1)], v) for j, v in enumerate(values)]

    def moments(var, vector, sign):
        # L(c) + sign * var * (1, vector) = 0
        return [eq([(2*n+j, 1), (var, sign*v)])
                for j, v in enumerate((1,) + vector)]

    base = [eq([(start+i, 1) for i in range(n)]) for start in [0, n]]
    zero = [0] * n
    central_zero = axis(2*n, [0] * (m+1))
    totals = [0] * len(TERMS)
    for k, t in enumerate(shifts):
        d = [int(i == 0) - int(i == k) for i in range(n)]
        constraints = [
            axis(n, zero) + central_zero,
            axis(0, zero) + central_zero,
            axis(n, d) + moments(k, t, 1),
            axis(0, d) + moments(n, shifts[0], -1),
        ]
        for j, term in enumerate(TERMS):
            rows = base + [row for h in term for row in constraints[h]]
            totals[j] += affine_count(rows, dim, p)
    return totals


def report(name, p, m, small):
    n = p ** m
    values = compressed(p, m) if small else full(p, n)
    d = n - int(small)
    expected = [m, d-1, m, m, d-1, m+d, m+d, 0, 0, 0]
    num, den = prod(values[:5]), prod(values[5:])
    assert values == [p**k for k in expected], (name, values)
    ratio = Fraction(num, den)
    assert ratio == Fraction(n, p*p)
    print(f'{name}, p={p}, n={n}: exponents {expected}')
    print(f'  products {p}^{sum(expected[:5])} / {p}^{sum(expected[5:])}, R = {ratio}')


if __name__ == '__main__':
    print('Order of factors:', ' '.join(LABELS))
    for prime, m in [(3, 2), (3, 3), (2, 3), (5, 3)]:
        report('full', prime, m, False)
    for prime, m in [(3, 3), (2, 3), (2, 4)]:
        report('compressed', prime, m, True)

