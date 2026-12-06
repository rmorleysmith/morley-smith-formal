"""S55 step 7, continued: the zeros of E_{p-1} modulo p are the supersingular j-invariants.

EisensteinLine/Table.lean (Lean) puts the zeros of E_k on the j-line: 691 j = 432000 (k = 12),
j(3617 j - 3456000) = 0 (k = 16), (j - 1728)(43867 j - 9504000) = 0 (k = 18),
j(j - 1728)(77683 j - 35424000) = 0 (k = 22). This script reduces these at p = k + 1 and
compares with the set of j-invariants of curves y^2 = x^3 + ax + b over F_p with p + 1 points
(trace of Frobenius 0), found by counting points over all (a, b). It also re-checks every row
of the Eisenstein table to q^7 with exact rationals. Deligne's theorem (E_{p-1} = Hasse invariant
mod p; Serre 1972, Kaneko-Zagier 1998) predicts the agreement.
"""
from fractions import Fraction as F

N = 8
B = {4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30), 10: F(5, 66), 12: F(-691, 2730), 14: F(7, 6),
     16: F(-3617, 510), 18: F(43867, 798), 20: F(-174611, 330), 22: F(854513, 138),
     24: F(-236364091, 2730)}


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def E(k):
    return [F(1)] + [-F(2 * k) / B[k] * sigma(k - 1, n) for n in range(1, N)]


def mul(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(N)]


def pw(a, e):
    r = [F(1)] + [F(0)] * (N - 1)
    for _ in range(e):
        r = mul(r, a)
    return r


E4, E6 = E(4), E(6)


def m(a, b):
    return mul(pw(E4, a), pw(E6, b))


table = {8: (1, [(1, 2, 0)]), 10: (1, [(1, 1, 1)]), 12: (691, [(441, 3, 0), (250, 0, 2)]),
         14: (1, [(1, 2, 1)]), 16: (3617, [(1617, 4, 0), (2000, 1, 2)]),
         18: (43867, [(38367, 3, 1), (5500, 0, 3)]), 20: (174611, [(53361, 5, 0), (121250, 2, 2)]),
         22: (77683, [(57183, 4, 1), (20500, 1, 3)]),
         24: (236364091, [(49679091, 6, 0), (176400000, 3, 2), (10285000, 0, 4)])}
for k, (c, terms) in table.items():
    rhs = [F(0)] * N
    for coef, a, b in terms:
        rhs = [x + coef * y for x, y in zip(rhs, m(a, b))]
    assert [c * x for x in E(k)] == rhs, k


def supersingular(p):
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    js = set()
    for a in range(p):
        for b in range(p):
            d = (4 * a ** 3 + 27 * b * b) % p
            if d == 0:
                continue
            if 1 + sum(sq[(x ** 3 + a * x + b) % p] for x in range(p)) == p + 1:
                js.add(1728 * 4 * a ** 3 * pow(d, -1, p) % p)
    return sorted(js)


zeros = {13: [(691, 432000)], 17: [(1, 0), (3617, 3456000)], 19: [(1, 1728), (43867, 9504000)],
         23: [(1, 0), (1, 1728), (77683, 35424000)]}
for p, eqs in zeros.items():
    red = sorted({c * pow(a, -1, p) % p for a, c in eqs})
    assert red == supersingular(p), p
    print(f"p = {p}: zeros of E_{p - 1} mod p at j = {red} = supersingular j-invariants")
print("Eisenstein table rows k = 8..24 agree to q^7.")
