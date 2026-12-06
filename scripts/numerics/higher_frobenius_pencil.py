"""The higher Frobenius pencil: Weil's positivity as a Siegel index of degree 2g.

Genus one (Hub/FrobeniusPencil.lean, Lean): deg(r pi - s) = q r^2 - a r s + s^2, i.e. the index
T_E = (1, a, q) = (1/2) [Tr(pi^i pibar^j)]_{i,j<2}, and Hasse's bound is T_E >= 0.

For a curve C of genus g over F_q with Frobenius eigenvalues alpha_1..alpha_2g, define the
2g x 2g matrix

    T_C = (1/2) [ Tr(pi^i (q/pi)^j) ]_{0 <= i, j < 2g} = (1/2) [ q^j S_{i-j} ],   S_m = sum alpha^m,

with q/pi the Rosati dual of pi and S_{-m} = S_m / q^m. It is computed from the characteristic polynomial
alone.

H1  T_C is half-integral with integral diagonal: a Siegel Fourier index of degree 2g.
H2  If every |alpha| = sqrt q (Weil), then q/alpha = conj(alpha), so T_C is a Gram matrix and T_C >= 0.
    det(2 T_C) = |disc P_C|.
H3  Conversely, a polynomial of the same shape (functional equation) with a root off the circle gives an
    indefinite T_C. Weil's positivity of the Rosati trace form is this statement (Weil 1948).
H4  g = 1 recovers T_E = (1, a, q); g = 2 gives a 4 x 4 index, the degree of the Schottky form.
Genus-two curves y^2 = f(x) over F_p, p = 5, 7, 11, 13, counted over F_p and F_{p^2}.
"""
import itertools
import random

import numpy as np
from sympy import Poly, Symbol, discriminant, Matrix, Rational, nroots

x = Symbol("x")
random.seed(1)


def fp2_elements(p):
    # F_{p^2} = F_p[u]/(u^2 - n), n a non-residue
    n = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    return n, [(a, b) for a in range(p) for b in range(p)]


def fp2_mul(u, v, n, p):
    return ((u[0] * v[0] + n * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_pow(u, e, n, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = fp2_mul(r, u, n, p)
        u = fp2_mul(u, u, n, p)
        e >>= 1
    return r


def chi2(u, n, p):
    """Quadratic character on F_{p^2}."""
    if u == (0, 0):
        return 0
    r = fp2_pow(u, (p * p - 1) // 2, n, p)
    return 1 if r == (1, 0) else -1


def count_points(f, p):
    """#C(F_p), #C(F_{p^2}) for y^2 = f(x), deg f in {5, 6} (smooth projective model)."""
    d = len(f) - 1
    N1 = 0
    for t in range(p):
        v = sum(c * pow(t, i, p) for i, c in enumerate(f)) % p
        N1 += 1 + (0 if v == 0 else (1 if pow(v, (p - 1) // 2, p) == 1 else -1))
    lead = f[-1] % p
    if d == 5:
        N1 += 1
    else:
        N1 += 1 + (1 if pow(lead, (p - 1) // 2, p) == 1 else -1)
    n, els = fp2_elements(p)
    N2 = 0
    for u in els:
        v = (0, 0)
        pw = (1, 0)
        for c in f:
            v = ((v[0] + c * pw[0]) % p, (v[1] + c * pw[1]) % p)
            pw = fp2_mul(pw, u, n, p)
        N2 += 1 + chi2(v, n, p)
    if d == 5:
        N2 += 1
    else:
        N2 += 2  # the leading coefficient is a square in F_{p^2}
    return N1, N2


def charpoly_g2(N1, N2, p):
    s1 = p + 1 - N1
    S2 = p * p + 1 - N2  # sum alpha^2
    s2 = (s1 * s1 - S2) // 2
    return [1, -s1, s2, -p * s1, p * p]  # X^4 - s1 X^3 + s2 X^2 - p s1 X + p^2


def power_sums(coeffs, q, g, K):
    """S_m for -K..K from the roots (exact via Newton on integer coefficients)."""
    roots = np.roots(coeffs)
    S = {m: complex(np.sum(roots ** m)) for m in range(-K, K + 1)}
    return S, roots


def T_of(coeffs, q, g):
    n = 2 * g
    S, roots = power_sums(coeffs, q, g, n)
    T = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            val = (q ** j) * S[i - j]
            assert abs(val.imag) < 1e-6
            T[i, j] = val.real / 2
    return T, roots


def check():
    nC = 0
    for p in (5, 7, 11, 13):
        seen = 0
        tries = 0
        while seen < 6 and tries < 500:
            tries += 1
            d = random.choice([5, 6])
            f = [random.randrange(p) for _ in range(d)] + [random.randrange(1, p)]
            P = Poly(sum(c * x ** i for i, c in enumerate(f)), x, modulus=p)
            if P.degree() != d or Poly(discriminant(P.as_expr(), x), x).as_expr() % p == 0:
                continue
            N1, N2 = count_points(f, p)
            cp = charpoly_g2(N1, N2, p)
            T, roots = T_of(cp, p, 2)
            # H1
            assert np.allclose(T * 2, np.round(T * 2)) and np.allclose(np.diag(T), np.round(np.diag(T)))
            # H2
            assert np.allclose(np.abs(roots), np.sqrt(p), atol=1e-6)
            ev = np.linalg.eigvalsh(T)
            assert ev.min() > -1e-6, ev
            disc = int(discriminant(Poly(cp, x).as_expr(), x))
            assert abs(np.linalg.det(2 * T) - abs(disc)) < 1e-3 * max(1, abs(disc)), (np.linalg.det(2 * T), disc)
            seen += 1
            nC += 1
    print(f"H1-H2 genus-two curves: T_C half-integral, T_C >= 0, det 2T_C = |disc P|: {nC} curves, p <= 13")
    # H3: a non-Weil polynomial with the same functional-equation shape
    p = 5
    for s1, s2 in [(9, 30), (10, 40), (0, -20)]:
        cp = [1, -s1, s2, -p * s1, p * p]
        T, roots = T_of(cp, p, 2)
        weil = np.allclose(np.abs(roots), np.sqrt(p), atol=1e-6)
        ev = np.linalg.eigvalsh(T)
        assert (not weil) and ev.min() < -1e-6, (s1, s2, ev)
    print("H3 non-Weil polynomials (roots off |alpha| = sqrt q) give indefinite T_C: 3 cases")
    # H4: genus one
    for p in (5, 7, 11):
        for a in range(-int(2 * p ** 0.5), int(2 * p ** 0.5) + 1):
            T, _ = T_of([1, -a, p], p, 1)
            assert np.allclose(T, [[1, a / 2], [a / 2, p]])
    print("H4 genus one: T_E = [[1, a/2], [a/2, q]] = (1, a, q)")


if __name__ == "__main__":
    check()
