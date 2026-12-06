"""S54 strand R: Rademacher's Phi on SL(2, Z), exactly (fractions).

Phi(g) = b/d (c = 0),  (a + d)/c - 12 sgn(c) s(d, |c|) (c != 0), with Dedekind's sum s.
Checks on random products of S and T (lengths up to 12):
 (1) Phi is an integer;
 (2) the exact law Phi(AB) = Phi(A) + Phi(B) - 3 sgn(c_A c_B c_AB)   (Rademacher; [Lean] has it mod 12);
 (3) Phi is NOT a class function, but Psi(g) = Phi(g) - 3 sgn(c (a + d)) is: Psi(g h g^-1) = Psi(h)
     (Rademacher's Psi; Atiyah's invariant of the mapping torus of g, [memory]);
 (4) for hyperbolic g (|tr| > 2): Psi(g^n), n = 1..8, printed (linear in n: Psi is homogeneous there).
Run: python3 scripts/numerics/s54_rademacher_phi.py
"""
import random
from fractions import Fraction as F
from math import gcd


def saw(x):
    if x.denominator == 1:
        return F(0)
    return x - (x.numerator // x.denominator) - F(1, 2)


def ded(d, c):
    return sum(saw(F(r, c)) * saw(F(d * r, c)) for r in range(1, c))


def sgn(x):
    return (x > 0) - (x < 0)


def phi(g):
    (a, b), (c, d) = g
    if c == 0:
        return F(b, d)
    return F(a + d, c) - 12 * sgn(c) * ded(d, abs(c))


def psi(g):
    (a, b), (c, d) = g
    return phi(g) - 3 * sgn(c * (a + d))


def mul(g, h):
    (a, b), (c, d) = g
    (e, f), (k, l) = h
    return ((a * e + b * k, a * f + b * l), (c * e + d * k, c * f + d * l))


def inv(g):
    (a, b), (c, d) = g
    return ((d, -b), (-c, a))


S = ((0, -1), (1, 0))
T = ((1, 1), (0, 1))
Ti = inv(T)
random.seed(1)


def rand_g(n):
    g = ((1, 0), (0, 1))
    for _ in range(n):
        g = mul(g, random.choice([S, T, Ti, S, T]))
    return g


n_int = n_law = n_cls = n_phi_moves = 0
for _ in range(3000):
    A, B = rand_g(random.randint(1, 12)), rand_g(random.randint(1, 12))
    pA, pB, pAB = phi(A), phi(B), phi(mul(A, B))
    assert pA.denominator == 1 and pAB.denominator == 1
    n_int += 1
    cA, cB, cAB = A[1][0], B[1][0], mul(A, B)[1][0]
    assert pAB == pA + pB - 3 * sgn(cA * cB * cAB), (A, B, pA, pB, pAB)
    n_law += 1
    C = mul(mul(A, B), inv(A))
    assert psi(C) == psi(B)
    n_cls += 1
    n_phi_moves += phi(C) != pB
print(f"(1) Phi integral: {n_int} products;  (2) exact quasi-morphism law: {n_law};"
      f"  (3) Psi a class function: {n_cls} (Phi moved under conjugation in {n_phi_moves})")
for g in [((2, 1), (1, 1)), ((3, 1), (2, 1)), ((5, 2), (2, 1)), ((1, 1), (1, 2))]:
    p, gn = [], g
    for n in range(1, 9):
        p.append(psi(gn))
        gn = mul(gn, g)
    print(f"  hyperbolic {g}, tr {g[0][0] + g[1][1]}: Psi(g^n), n = 1..8:", [int(x) for x in p])
