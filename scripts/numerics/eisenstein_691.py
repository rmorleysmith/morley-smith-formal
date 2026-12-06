r"""S47 stage 9(c): the 691 congruence 691 E_8^(4) = -405 J (mod 691), from Ramanujan's, through Kohnen's lift.

The degree-4 Siegel Eisenstein series of weight 8 and the Schottky form J span M_8(Gamma_4) (S46). Two derivations of
how they are tied modulo 691:
- the lattice side (S46, siegel_weil_mass.py): E_8^(4) = w1 Theta_{E8+E8} + w2 Theta_{D16+} with mass weights
  w1 = 286/691, w2 = 405/691, so 691 E_8^(4) = 691 Theta_{E8+E8} - 405 J;
- the lift side (here): Kohnen's Thm 21 (notes "A short course on Siegel modular forms", [source, P]) writes the
  coefficients of the Siegel Eisenstein series of weight k and degree 2n as
      a(T) = 2^n / (zeta(1 - k) prod_{j=1}^{n} zeta(1 - 2k + 2j)) * sum_{a | f_T} a^{k-n-1} phi(a; T) H(k - n, D_{T,0} (f_T/a)^2),
  with the same phi(a; T) as stage 9(b) and Cohen's function H(k - n, .) in place of Delta's plus-space form g.
  Here k = 8, n = 2: the factor is 4/(zeta(-7) zeta(-13) zeta(-11)), and zeta(-11) = 691/32760 is the 691.

H(r, N) (Cohen 1975, [source, S]): H(r, 0) = zeta(1 - 2r); for N > 0 with (-1)^r N = D f^2, D a fundamental
discriminant (1 allowed), H(r, N) = L(1 - r, chi_D) sum_{d | f} mu(d) chi_D(d) d^(r-1) sigma_{2r-1}(f/d), and 0 if
(-1)^r N = 2, 3 mod 4; L(1 - r, chi) = -B_{r,chi}/r with B_{r,chi} = F^(r-1) sum_{a=1}^{F} chi(a) B_r(a/F), F = |D|.

Asserts (exact rationals, standard library):
A. Cohen's H(6, N): H(6, 0) = zeta(-11) = 691/32760, H(6, 1) = zeta(-5) = -1/252, H(6, 4) = -2017/252, H(6, 5) =
   L(-5, chi_5) = -134/5; the Hecke relations H(6, p^2 m) + (m/p) p^5 H(6, m) + p^11 H(6, m/p^2) = (1 + p^11) H(6, m)
   for p = 2, 3, 5, 7 and p^2 m <= 400: the eigenvalues are those of E_12 (sigma_11(p) = 1 + p^11).
B. The plus space of weight 13/2: e = E_6(4z) theta(z) lies in it (exponents 4m + n^2 = 0, 1 mod 4), and
       H_{13/2} = (691/32760) e - (3/65) g      coefficientwise for N <= 400,
   g = q - 56 q^4 + ... (Delta's form, ikeda_ratios.py). dim M^+_{13/2} = dim M_12 = 2 (Kohnen 1980, [source, S]),
   e = 1 + 2q + ..., g = q + ..., so the coefficients at q^0, q^1 already force the identity.
C. Kohnen's Thm 21 in degree 2 (n = 1; phi(a; T) = a if a | content(T), else 0, Kohnen's remark after Thm 20):
   weight 4: E_4^(2) = Theta_{E8}^(2) at the Gram matrices A2 and A1+A1 (13440 = 240*56, 30240 = 240*126);
   weight 8: E_8^(2) at A2 and A1+A1 equals the common count in E8+E8 and D16+ (26880, 175680), and H(7, 4) =
   L(-6, chi_{-4}) = E_6/2 = -61/2 (Euler number). The factor 2^n fits; 2^(2n) would double every value.
D. Degree 4: Thm 21 with phi(a; T) from ikeda_ratios.py reproduces S46's six Eisenstein coefficients exactly
   (a_E(D4) = 2924812800/691, ...); the reading 2^(2n) would give 4 times each.
E. Modulo 691: H(6, N) = -c(N)/252 (mod 691) for N <= 400, because -3/65 = -1/252 (mod 691) (3*252 = 65 + 691)
   and 691 | H(6, 0). Read through the Hecke relations at m = 1 (A here; c(p^2) + p^5 = tau(p), ikeda_ratios.py B):
   -252 (H(6, p^2) + p^5 H(6, 1)) equals 1 + p^11 exactly and tau(p) mod 691, which is Ramanujan's
   tau(p) = 1 + p^11 (mod 691), derived so for p <= 19 and asserted directly for every prime p < 400.
F. **The mechanism.** Kohnen's map is linear in the half-integral weight form, and H_{13/2} = zeta(-11) e - (3/65) g:
   - the e-part: prefactor * zeta(-11) = 4/(zeta(-7) zeta(-13)) = -11520, free of 691, and
     **-11520 L_e(T) = Theta_{E8+E8}(T)** at all six T (L_f(T) = sum_{a | f_T} a^5 phi(a; T) f(D_T/a^2));
   - the g-part: prefactor * (-3/65) = 17418240/691 and J = -43008 L_g (stage 9(b): L_g = -120 x ratios), so it is
     -(405/691) J, with **405 = 17418240/43008**;
   - hence E_8^(4) = Theta_{E8+E8} - (405/691) J on positive T: the lift side and the lattice side give the same
     decomposition, and 405/691 = w2 = (1/|Aut D16+|)/mass(16) twice over. 691 E_8^(4) = -405 J (mod 691).

Record: docs/batches/S47-progress.md, "Stage 9(c)".
"""
import os
import sys
from fractions import Fraction as Fr
from math import comb, gcd, isqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ikeda_ratios import GRAMS, J_RATIO, det, kohnen_phi, plus_form, sigma, split_disc, tau_list  # noqa: E402
from schottky_birth import A1, A2, blocks, count, d16_roots, e8_roots, e8e8_roots, neighbour_table  # noqa: E402
from siegel_weil_mass import W_E8, bernoulli, mass  # noqa: E402

N = 400
B = bernoulli(16)


def zeta_neg(m):
    """zeta(1 - m) = -B_m/m for m >= 2."""
    return -B[m] / m


def bern_poly(r, x):
    return sum(comb(r, j) * B[j] * x ** (r - j) for j in range(r + 1))


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    out = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                out = -out
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            out = -out
        a %= n
    return out if n == 1 else 0


def kron(D, n):
    """The Kronecker symbol (D/n), n >= 1."""
    out = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        out *= 1 if D % 8 in (1, 7) else -1
    return out * (jacobi(D, n) if n > 1 else 1)


def mobius(n):
    out, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            out = -out
        p += 1
    return -out if m > 1 else out


def L_neg(r, D):
    """L(1 - r, chi_D) = -B_{r, chi_D}/r."""
    F = abs(D)
    Bchi = F ** (r - 1) * sum(kron(D, a) * bern_poly(r, Fr(a, F)) for a in range(1, F + 1))
    return -Bchi / r


def split_signed(M):
    """M = D f^2 with D fundamental (sign kept); M = 0, 1 mod 4."""
    s = 1 if M > 0 else -1
    for f in range(isqrt(abs(M)), 0, -1):
        if M % (f * f) == 0:
            D = M // (f * f)
            if D == 1 or (D % 4 == 1 and all(D % (q * q) for q in range(2, isqrt(abs(D)) + 1))):
                return D, f
            if D % 4 == 0 and (D // 4) % 4 in (2, 3) and all((D // 4) % (q * q) for q in range(2, isqrt(abs(D)) + 1)):
                return D, f
    raise ValueError((M, s))


_L = {}


def H(r, Nn):
    if Nn == 0:
        return zeta_neg(2 * r)
    M = (-1) ** r * Nn
    if M % 4 in (2, 3):
        return Fr(0)
    D, f = split_signed(M)
    if (r, D) not in _L:
        _L[(r, D)] = L_neg(r, D)
    s = sum(mobius(d) * kron(D, d) * d ** (r - 1) * sigma(f // d, 2 * r - 1) for d in range(1, f + 1) if f % d == 0)
    return _L[(r, D)] * s


def theta_E6(n):
    """e = E_6(4z) theta(z) up to q^n."""
    E6 = [0] * (n + 1)
    E6[0] = 1
    for m in range(1, n // 4 + 1):
        E6[4 * m] = -504 * sigma(m, 5)
    th = [0] * (n + 1)
    for k in range(-isqrt(n), isqrt(n) + 1):
        th[k * k] += 1
    return [sum(E6[i] * th[m - i] for i in range(m + 1)) for m in range(n + 1)]


def prefactor(k, n, power):
    den = zeta_neg(k)
    for j in range(1, n + 1):
        den *= zeta_neg(2 * k - 2 * j)
    return Fr(2 ** power) / den


def lift(G, coeff):
    """L_f(T) = sum_{a | f_T} a^5 phi(a; T) f(D_T/a^2) in degree 4, weight 8 (a^{k-n-1} = a^5)."""
    D = int(det(G))
    D0, f = split_disc(D)
    return sum(a ** 5 * kohnen_phi(G, a, f) * coeff[D // (a * a)] for a in range(1, f + 1) if f % a == 0)


def run():
    print("S47 stage 9(c): 691 E_8^(4) = -405 J (mod 691), from Ramanujan's congruence through Kohnen's lift\n")
    # A. Cohen's H(6, .)
    Hs = [H(6, m) for m in range(N + 1)]
    assert Hs[0] == Fr(691, 32760) == zeta_neg(12) and Hs[1] == Fr(-1, 252) == zeta_neg(6)
    assert Hs[4] == Fr(-2017, 252) and Hs[5] == Fr(-134, 5)
    assert all(Hs[m] == 0 for m in range(N + 1) if m % 4 in (2, 3))
    checked = 0
    for p in (2, 3, 5, 7):
        for m in range(1, N // (p * p) + 1):
            if m % 4 not in (0, 1):
                continue
            lhs = Hs[p * p * m] + kron(m, p) * p ** 5 * Hs[m] + (p ** 11 * Hs[m // (p * p)] if m % (p * p) == 0 else 0)
            assert lhs == (1 + p ** 11) * Hs[m], (p, m)
            checked += 1
    print("A. H(6, 0) = zeta(-11) = 691/32760, H(6, 1) = -1/252, H(6, 4) = -2017/252, H(6, 5) = -134/5; plus space;"
          " Hecke relations with 1 + p^11, p = 2, 3, 5, 7: %d checks" % checked)
    # B. the plus space of weight 13/2
    e = theta_E6(N)
    g = plus_form(N)
    assert all(e[m] == 0 for m in range(N + 1) if m % 4 in (2, 3)) and e[:6] == [1, 2, 0, 0, -502, -1008]
    alpha, beta = Fr(691, 32760), Fr(-3, 65)
    assert alpha == Hs[0] and beta == Hs[1] - 2 * alpha
    assert all(Hs[m] == alpha * e[m] + beta * g[m] for m in range(N + 1))
    print("B. H_{13/2} = (691/32760) E_6(4z) theta - (3/65) g, coefficientwise to q^%d" % N)
    # C. degree 2 (n = 1)
    R8 = neighbour_table(e8_roots())
    R1, R2 = neighbour_table(e8e8_roots()), neighbour_table(d16_roots())
    deg2 = {"A2": (A2, 3), "A1+A1": (blocks(A1, A1), 4)}
    want4 = {"A2": 240 * 56, "A1+A1": 240 * 126}
    for name, (G, Dabs) in deg2.items():
        c8 = count(R8, G)
        assert c8 == want4[name]
        assert prefactor(4, 1, 1) * H(3, Dabs) == c8 and prefactor(4, 1, 2) * H(3, Dabs) == 2 * c8
        r1, r2 = count(R1, G), count(R2, G)
        assert r1 == r2 == prefactor(8, 1, 1) * H(7, Dabs)
    assert H(7, 3) == Fr(-14, 3) and H(7, 4) == Fr(-61, 2) and H(3, 3) == Fr(-2, 9) and H(3, 4) == Fr(-1, 2)
    assert prefactor(4, 1, 1) == -60480 and prefactor(8, 1, 1) == -5760
    print("C. degree 2: E_4^(2) = Theta_E8 at A2, A1+A1 (13440, 30240); E_8^(2) = Theta_{E8+E8} = Theta_{D16+} there "
          "(26880, 175680); H(7, 4) = E_6/2 = -61/2; the factor is 2^n")
    # D. degree 4, against S46
    w1 = Fr(1, 2 * W_E8 ** 2) / mass(16)
    w2 = 1 - w1
    assert (w1, w2) == (Fr(286, 691), Fr(405, 691))
    P = prefactor(8, 2, 2)
    assert P == Fr(-377395200, 691)
    rows = {}
    for name, G in GRAMS.items():
        r1, r2 = count(R1, G), count(R2, G)
        aE, aJ = w1 * r1 + w2 * r2, r1 - r2
        D = int(det(G))
        D0, f = split_disc(D)
        thm21 = P * sum(a ** 5 * kohnen_phi(G, a, f) * Hs[D // (a * a)] for a in range(1, f + 1) if f % a == 0)
        assert thm21 == aE, (name, thm21, aE)
        assert 4 * thm21 != aE
        rows[name] = (r1, r2, aE, aJ)
    assert rows["D4"][2] == Fr(2924812800, 691)
    print("D. degree 4: Thm 21 = S46's a_E at all six T:", ", ".join(f"{k} {v[2]}" for k, v in rows.items()))
    # E. modulo 691
    p691 = 691
    for m in range(N + 1):
        x = Hs[m] + g[m] / 252
        assert x.denominator % p691 and x.numerator % p691 == 0, m
    assert (3 * 252 - 65) == 691
    tau = tau_list(N)
    primes = [p for p in range(2, N) if all(p % q for q in range(2, isqrt(p) + 1))]
    for p in (q for q in primes if q * q <= N):
        x = -252 * (Hs[p * p] + p ** 5 * Hs[1])
        assert x == 1 + p ** 11 and g[p * p] + p ** 5 == tau[p]
        y = x - tau[p]
        assert y.denominator % 691 and y.numerator % 691 == 0
    assert all((tau[p] - 1 - p ** 11) % 691 == 0 for p in primes)
    print("E. H(6, N) = -c(N)/252 (mod 691) for N <= %d (-3/65 = -1/252, 691 | H(6, 0)); so tau(p) = 1 + p^11 (mod 691)"
          " for the %d primes p < %d" % (N, len(primes), N))
    # F. the mechanism
    assert P * alpha == 4 / (zeta_neg(8) * zeta_neg(14)) == Fr(-11520)
    assert P * beta == Fr(17418240, 691) and 17418240 == 405 * 43008 and 5160960 == 43008 * 120
    for name, G in GRAMS.items():
        r1, r2, aE, aJ = rows[name]
        Le, Lg = lift(G, e), lift(G, g)
        assert Fr(Le).denominator == 1 and Fr(Lg).denominator == 1
        assert -11520 * Le == r1, (name, Le, r1)
        assert -43008 * Lg == aJ == 5160960 * J_RATIO[name]
        assert aE == P * (alpha * Le + beta * Lg) == r1 - Fr(405, 691) * aJ
        assert (691 * aE + 405 * aJ) % 691 == 0 and gcd(int(aJ), 691) == 1
    print("F. 691-free part: prefactor * zeta(-11) = 4/(zeta(-7) zeta(-13)) = -11520, and -11520 L_e(T) ="
          " Theta_{E8+E8}(T) at all six T (D4: -11520 * (-630) = 7257600)")
    print("   691 part: prefactor * (-3/65) = 17418240/691 = 405 * 43008/691, J = -43008 L_g, so"
          " E_8^(4) = Theta_{E8+E8} - (405/691) J; 405/691 = w2 (mass weight of D16+)")
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
