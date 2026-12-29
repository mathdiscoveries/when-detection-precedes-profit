"""Compute the critical total gain with rational arithmetic."""

# Standard Library
from fractions import Fraction
from math import comb, factorial

# First Party
from ouropen_emit import Emitter


def main():
    out = Emitter()
    theta = Fraction(1, 2)
    cost = Fraction(3, 2 * 5)
    q = (1 + theta) / 2

    def agree(j):
        return q**j + (1 - q)**j

    def edge(j):
        return theta * (q**j - (1 - q)**j) / agree(j)

    k = 1
    while edge(k) <= cost:
        k += 1
    out.check('strict_crossing', edge(k - 1) <= cost < edge(k))
    p = k + 1
    moments = [1, 1]
    for r in range(2, p + 1):
        cross = sum(comb(r, j) * agree(j) * agree(r - j) *
                    moments[j] * moments[r - j] for j in range(1, r))
        moments.append(cross / (4 * (1 - agree(r))))
    gain = (edge(k) - cost) * agree(k) * moments[p] / factorial(p)
    out.emit_ratio('critical', gain.numerator, gain.denominator, sep='/',
                   note='Expected total gain at unit limiting load')
    out.save()


if __name__ == '__main__':
    main()
