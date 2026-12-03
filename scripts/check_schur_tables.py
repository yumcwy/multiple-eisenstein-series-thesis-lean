"""Recompute the two finite Schur tables in Chapter 3 using exact arithmetic.

Run `python3 -m pip install python-flint==0.6.0` in a virtual environment, then
`python3 scripts/check_schur_tables.py`. No manuscript or downloaded data is needed.
"""
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod

from flint import fmpq, fmpq_mat, fmpz_mat, fmpz_poly


@cache
def partitions(weight, largest):
    if weight == 0:
        return [()]
    return [(k,) + tail for k in range(1, min(largest, weight) + 1)
            for tail in partitions(weight - k, k)]


@cache
def bernoulli(n):
    if n == 0:
        return fmpq(1)
    return -sum(comb(n + 1, k) * bernoulli(k) for k in range(n)) / (n + 1)


def beta(m):
    return -bernoulli(2 * m) / (2 * factorial(2 * m))


@cache
def central(n, j, inverse):
    if n == 0:
        return int(j == 0)
    if j <= 0 or j > n:
        return 0
    scale = -(n - 1) ** 2 if inverse else j ** 2
    return central(n - 1, j - 1, inverse) + scale * central(n - 1, j, inverse)


@cache
def generator_image(m, inverse):
    terms = {k: fmpq(central(m, k, inverse) * factorial(2 * k - 1), factorial(2 * m - 1))
             for k in range(1, m + 1)}
    terms[0] = -sum(v * beta(k) for k, v in terms.items()) if inverse else beta(m)
    return terms


@cache
def powersum_image(parts, inverse):
    if not parts:
        return {(): fmpq(1)}
    result = defaultdict(fmpq)
    for k, c in generator_image(parts[0], inverse).items():
        for tail, v in powersum_image(parts[1:], inverse).items():
            key = tuple(sorted((k,) + tail, reverse=True)) if k else tail
            result[key] += c * v
    return result


def check_support(max_size=14):
    shapes = [p for n in range(max_size + 1) for p in partitions(n, n)]
    index = {p: i for i, p in enumerate(shapes)}
    size = len(shapes)

    @cache
    def character_column(parts):
        """Schur coefficients of p_parts, by adding a part to an alternant exponent."""
        if not parts:
            return {(): 1}
        k = parts[0]
        result = Counter()
        for lam, multiplicity in character_column(parts[1:]).items():
            exponents = [(lam[i] if i < len(lam) else 0) + max_size - 1 - i
                         for i in range(max_size)]
            for j, old in enumerate(exponents):
                new = old + k
                if new in exponents:
                    continue
                sign = (-1) ** sum(old < x < new for x in exponents)
                ordered = sorted(exponents[:j] + [new] + exponents[j+1:], reverse=True)
                target = tuple(x - max_size + 1 + i for i, x in enumerate(ordered)
                               if x - max_size + 1 + i)
                result[target] += multiplicity * sign
        return {p: v for p, v in result.items() if v}

    to_schur = fmpq_mat(size, size)
    to_power = fmpq_mat(size, size)
    for j, parts in enumerate(shapes):
        z = prod(k ** m * factorial(m) for k, m in Counter(parts).items())
        for lam, chi in character_column(parts).items():
            to_schur[index[lam], j] = chi
            to_power[j, index[lam]] = fmpq(chi, z)

    previous = None
    for inverse in (False, True):
        matrix = fmpq_mat(size, size)
        for j, parts in enumerate(shapes):
            for target, v in powersum_image(parts, inverse).items():
                matrix[index[target], j] = v
        result = to_schur * matrix * to_power
        count = 0
        for j, lam in enumerate(shapes):
            for i, mu in enumerate(shapes):
                contained = len(mu) <= len(lam) and all(a <= b for a, b in zip(mu, lam))
                if bool(result[i, j]) != contained:
                    raise AssertionError((inverse, lam, mu, result[i, j]))
                count += contained
        if previous is not None:
            identity = previous * result
            assert all(identity[i, j] == int(i == j) for i in range(size) for j in range(size))
        previous = result
        assert count == 25302
        name = 'inverse' if inverse else 'forward'
        print(f'{name}: {size} partitions, {count} nonzero entries, precisely on subdiagrams')


def smith_index(rows):
    """Index in the saturation of a full-row-rank integer matrix."""
    smith = fmpz_mat(rows).snf()
    return int(prod(smith[i, i] for i in range(smith.nrows())))


def coordinates(row, basis):
    """Coordinates in a row Hermite basis of a lattice containing row."""
    result = []
    for b in basis:
        pivot = next(j for j, v in enumerate(b) if v)
        quotient, remainder = divmod(row[pivot], b[pivot])
        assert remainder == 0
        result.append(quotient)
        row = [v - quotient * w for v, w in zip(row, b)]
    assert not any(row)
    return result


def check_lattices():
    precision, max_size = 72, 10
    one = fmpz_poly([1])
    columns = [one] + [fmpz_poly() for _ in range(max_size)]

    def mul(f, g):
        return fmpz_poly((f * g).coeffs()[:precision])

    # Coefficients of ∏(1 + t q^m/(1-q^m)^2), modulo (q^72,t^11).
    for m in range(1, precision):
        x = fmpz_poly([n // m if n % m == 0 else 0 for n in range(precision)])
        for j in range(max_size, 0, -1):
            columns[j] += mul(x, columns[j-1])

    @cache
    def product(shape):
        if not shape:
            return one
        return mul(columns[shape[0]], product(shape[1:]))

    # Integral products e_mu and Schur functions generate the same size-filtered lattice.
    bases = {0: [[1] + [0] * (precision - 1)]}
    for n in range(1, max_size + 1):
        rows = [[product(shape)[j] for j in range(precision)] for shape in partitions(n, n)]
        hermite = fmpz_mat(bases[n-1] + rows).hnf()
        bases[n] = [row for row in hermite.tolist() if any(row)]
    assert len(bases[max_size]) == 67
    print('rank at size 10, coefficients q^0 through q^71: 67')

    expected = [(1, 2), (3, 4), (3, 5), (9, 6), (81, 8), (729, 9), (6561, 10)]
    for k, pair in zip(range(2, 9), expected):
        index = smith_index(bases[k])
        # L_k ⊂ L_B and rank(L_k) is full in weight ≤ 2k. The smaller
        # lattice has the same saturation inside L_B as inside Z^72 iff
        # the two Smith indices coincide. Smaller B<k has insufficient rank.
        least = next(b for b in range(k, max_size+1)
                     if smith_index([coordinates(r, bases[b]) for r in bases[k]]) == index)
        assert (index, least) == pair
        print(f'weight {2*k}: index {index}, least shape bound {least}')


if __name__ == '__main__':
    check_support()
    check_lattices()
