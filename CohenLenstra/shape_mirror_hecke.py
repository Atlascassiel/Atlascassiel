"""Project quadratic divisor sums onto Cohen's Eisenstein series at the prime 3."""
from fractions import Fraction
from functools import cache
from math import comb


@cache
def bernoulli(n):
    if n == 0:
        return Fraction(1)
    return -sum(comb(n + 1, j) * bernoulli(j) for j in range(n)) / (n + 1)


def product(left, right):
    return [sum(left[i] * right[n - i] for i in range(n + 1)) for n in range(len(left))]


@cache
def cusp_hecke_polynomial(weight):
    """Low-to-high coefficients of det(Z - T_3) on the level-one cusp space."""
    if weight % 4:
        raise ValueError("the supported weights are multiples of four")
    dimension = weight // 12
    degree = 3 * dimension
    identity = [1] + [0] * degree
    e4 = [1] + [240 * sum(d**3 for d in range(1, n + 1) if n % d == 0)
                for n in range(1, degree + 1)]
    delta = [0] + identity[:-1]
    for n in range(1, degree + 1):
        factor = identity.copy()
        for j in range(1, min(24, degree // n) + 1):
            factor[j * n] = (-1)**j * comb(24, j)
        delta = product(delta, factor)
    basis = []
    for j in range(1, dimension + 1):
        series = identity
        for _ in range(j):
            series = product(series, delta)
        for _ in range(weight // 4 - 3 * j):
            series = product(series, e4)
        basis.append(series)
    columns = []
    for form in basis:
        coordinates = []
        for n in range(1, dimension + 1):
            coefficient = form[3 * n]
            if n % 3 == 0:
                coefficient += 3**(weight - 1) * form[n // 3]
            coefficient -= sum(x * b[n] for x, b in zip(coordinates, basis))
            coordinates.append(coefficient)
        columns.append(coordinates)
    # Newton's identities for the characteristic polynomial.
    matrix = [list(row) for row in zip(*columns)]
    power = [[int(i == j) for j in range(dimension)] for i in range(dimension)]
    traces, coefficients = [0], [1]
    for n in range(1, dimension + 1):
        power = [[sum(power[i][k] * matrix[k][j] for k in range(dimension))
                  for j in range(dimension)] for i in range(dimension)]
        traces.append(sum(power[i][i] for i in range(dimension)))
        value, remainder = divmod(-sum(coefficients[n - j] * traces[j] for j in range(1, n + 1)), n)
        if remainder:
            raise ArithmeticError("nonintegral characteristic polynomial")
        coefficients.append(value)
    return tuple(reversed(coefficients))


def evaluate(poly, value):
    total = 0
    for coeff in reversed(poly):
        total = total * value + coeff
    return total


def half_mirror(exponent, moments):
    """One half of the 3-Euler-corrected L(-exponent, chi_d) with d=13 mod 24."""
    if exponent == 1:
        return Fraction(2 * moments[0], 5)
    if exponent < 3 or exponent % 2 == 0:
        raise ValueError("expected a positive odd exponent")
    k = exponent + 1
    poly = cusp_hecke_polynomial(2 * k)
    if len(moments) != len(poly):
        raise ValueError("one divisor sum is required for each Hecke index")
    eigenvalue = 1 + 3**(2 * k - 1)
    denom = evaluate(poly, eigenvalue)
    if denom % 3 == 0:
        raise ArithmeticError("the Eisenstein projection has a nonunit denominator")
    vector = list(moments)
    total = 0
    for coeff in poly:
        total += coeff * vector[0]
        vector = [vector[j + 1] + (3**(k-1) * vector[0] if j == 0 else
                                   3**(2*k-1) * vector[j-1]) for j in range(len(vector) - 1)]
    return (1 - 3**exponent) * bernoulli(2*k) / (bernoulli(k) * denom) * total


def three_valuation(n):
    if n == 0:
        return float("inf")
    order = 0
    while n % 3 == 0:
        n //= 3
        order += 1
    return order


def interpolation_digit(nodes, values, precision):
    # Error denominators at the chosen nodes bound the number of input digits lost.
    result, loss = valued_difference(nodes, values)
    if loss >= precision:
        raise ArithmeticError("more input precision is required")
    if result.denominator % 3 == 0:
        raise ArithmeticError("nonintegral divided difference")
    return result.numerator * pow(result.denominator, -1, 3) % 3


def lambda_digits(s, read, precision=14, stop_on_unit=True):
    """Return digits until the first unit, or until an input moment is unavailable."""
    nodes, values = [Fraction(0)], [Fraction(s)]
    digits = [s % 3]
    for exponent in range(1, 32, 2):
        if stop_on_unit and digits[-1]:
            break
        degree = 0 if exponent == 1 else len(cusp_hecke_polynomial(2 * (exponent + 1))) - 1
        moments = [read(exponent, 9**j) for j in range(degree + 1)]
        if any(x is None for x in moments):
            break
        nodes.append(Fraction(1, 4**exponent) - 1)
        values.append(half_mirror(exponent, moments))
        digits.append(interpolation_digit(nodes, values, precision))
    return digits

def valued_difference(nodes, values):
    result = Fraction(0)
    loss = 0
    for j, (node, value) in enumerate(zip(nodes, values)):
        denominator = Fraction(1)
        for i, other in enumerate(nodes):
            if i != j:
                denominator *= node - other
        loss = max(loss, three_valuation(denominator.numerator) - three_valuation(denominator.denominator))
        result += value / denominator
    return result, loss


def tower_increment(layer, s, read, precision=14):
    """Return the certified p-exponent gained in one ramified cyclotomic layer."""
    m = 3**(layer - 1)
    degree = 2 * m
    phi = [int(j == 0) + comb(2*m, j) + (comb(m, j) if j <= m else 0)
           for j in range(degree)]
    zero = [Fraction(0)] * degree
    accumulator = zero.copy()
    basis = [Fraction(1)] + zero[1:]
    nodes, values = [Fraction(0)], [Fraction(s)]
    safe = None
    for order in range(17):
        coefficient, loss = valued_difference(nodes, values)
        if coefficient.denominator % 3 == 0:
            raise ArithmeticError("nonintegral Newton coefficient")
        bound = order + degree * (precision - loss)
        safe = bound if safe is None else min(safe, bound)
        accumulator = [x + coefficient * b for x, b in zip(accumulator, basis)]
        valuations = [degree * (three_valuation(x.numerator) - three_valuation(x.denominator)) + j
                      for j, x in enumerate(accumulator) if x]
        actual = min(valuations, default=float("inf"))
        if actual < min(safe, order + 1):
            return int(actual)
        node = nodes[-1]
        leading = basis[-1]
        basis = [(basis[j-1] if j > 0 else 0) - node * basis[j] - leading * phi[j]
                 for j in range(degree)]
        exponent = 2 * order + 1
        k = exponent + 1
        count = 1 if exponent == 1 else len(cusp_hecke_polynomial(2*k))
        moments = [read(exponent, 9**j) for j in range(count)]
        if any(x is None for x in moments):
            break
        nodes.append(Fraction(1, 4**exponent) - 1)
        values.append(half_mirror(exponent, moments))
    return None
