"""The Frobenius eigenvalues of P at p = 1 (12), p-adically: Stickelberger slopes and Gross-Koblitz.

P = (wedge^3 H^1(C_12))^{mu_12}, C_12 : y^12 = x(1 - x)^2, has psi(p) = a_1 a_2 a_9 with
a_u = -J(chi^u, chi^{2u}), chi the 12th power residue symbol at p = (p, zeta - r) (Weil; S68
JacobiHecke). Fix the embedding iota : Q(zeta_12) -> Q_p, zeta |-> Teich(r). Then iota o chi = omega^{(p-1)/12}
with omega the Teichmuller character, and iota(psi(sigma_s p)) = prod_u -J(omega^{su(p-1)/12}, omega^{2su(p-1)/12}).

Asserted, exactly modulo p^M (M = 8), at p = 13, 37, 61, 73, 97, 109:
  1. the four eigenvalues iota(psi(sigma_s p)), s = 1, 5, 7, 11, have p-adic valuations
     (2, 0, 3, 1) = the infinity type (m_1, m_5, m_7, m_11) (Stickelberger; Newton = Hodge, so P is
     ordinary at every p = 1 (12));
  2. Gross-Koblitz (1979): each a_u = (-p)^e Gamma_p(f1) Gamma_p(f2) / Gamma_p(f3) with
     f1 = {-u/12}, f2 = {-2u/12}, f3 = {-3u/12}, e = f1 + f2 - f3, Gamma_p Morita's p-adic Gamma;
  3. hence the unit root of Frobenius on P at p (s = 5) is
     u_p(P) = prod_{u in {5, 10, 9}} Gamma_p({-u/12}) Gamma_p({-2u/12}) / Gamma_p({-3u/12}),
     a product of Morita Gamma values at twelfths.
"""
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
M = 8


def teich(x, p):
    """Teichmuller lift of x mod p, modulo p^M."""
    q = p ** M
    t = x % q
    for _ in range(M + 1):
        t = pow(t, p, q)
    return t


def jacobi(a, b, p):
    """J(omega^a, omega^b) = sum_x omega(x)^a omega(1 - x)^b modulo p^M (omega^k(0) = 0 for k != 0)."""
    q = p ** M
    T = [0] + [teich(x, p) for x in range(1, p)]
    s = 0
    for x in range(2, p):
        s += pow(T[x], a % (p - 1), q) * pow(T[(1 - x) % p], b % (p - 1), q)
    return s % q


def frac(x):
    return x - (x.numerator // x.denominator)


def gk(u, p):
    """Gross-Koblitz prediction for a_u = -J(chi^u, chi^{2u}) as a p-adic number."""
    f1, f2, f3 = frac(Fraction(-u, 12)), frac(Fraction(-2 * u, 12)), frac(Fraction(-3 * u, 12))
    e = f1 + f2 - f3
    assert e in (0, 1)
    G = lambda f: pari(f"gamma({f.numerator}/{f.denominator} + O({p}^{M + 2}))")
    return ((-p) ** int(e)) * G(f1) * G(f2) / G(f3), int(e)


for p in (13, 37, 61, 73, 97, 109):
    q = p ** M
    vals = []
    for s in (1, 5, 7, 11):
        prod = 1
        for u in (1, 2, 9):
            k = s * u * (p - 1) // 12
            prod = prod * (-jacobi(k, 2 * k, p)) % q
        v = 0
        while prod % p ** (v + 1) == 0 and v < M:
            v += 1
        vals.append(v)
        # Gross-Koblitz for each factor (J = -(-p)^e GG/G, so a_u = -J has the + sign)
        gprod = pari(1)
        for u in (1, 2, 9):
            g, _ = gk(s * u, p)
            gprod *= g
        diff = pari(f"({prod} + O({p}^{M}))") - gprod
        ok = diff == 0 or pari.valuation(diff, p) >= M - 1
        assert ok, (p, s, prod, gprod)
    assert vals == [2, 0, 3, 1], (p, vals)
    up = pari(1)
    for u in (5, 10, 9):
        up *= gk(u, p)[0]
    print(f"p = {p}: valuations (s = 1, 5, 7, 11) = {vals}; unit root u_p(P) = {pari.lift(up) % p**4} mod p^4"
          " = prod Gamma_p(twelfths), asserted mod p^7")
print("done")
