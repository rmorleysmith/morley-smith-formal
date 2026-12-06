"""Genus one: tau(p) as a moment of the curve count (docs/CENTRAL-OBJECT.md G10; Lean Hub/TauFromCurves.lean).

T1  Deuring: for p >= 5, the elliptic curves over F_p with trace t, each weighted by 1/#Aut, number
    H(4p - t^2)/2. Counted from y^2 = x^3 + ax + b, where each isomorphism class has (p - 1)/#Aut models.
T2  Eichler-Selberg at weight 12 (Lean: ramanujanTau_prime_classNumber_sum):
        sum_t H(4p - t^2) P_12(t, p) = -2 tau(p) - 2,
    with P_12(t, p) = (alpha^11 - alphabar^11)/(alpha - alphabar). So
        sum_E P_12(a_E, p)/#Aut(E) = -tau(p) - 1.
T3  Birch's moments: S_R(p) = sum_E a_E^(2R)/#Aut(E). Writing a^10 in the basis P_2, P_4, ..., P_12
    (Chebyshev-type expansion), the coefficient of P_12 is 1. The lower P_k contribute only Eisenstein
    terms (S_k = 0 for k < 12), so S_5(p) is a polynomial in p minus tau(p). The script prints S_R(p) for
    R <= 5 and checks S_5(p) + tau(p) against the polynomial obtained from p = 5, 7, ..., by interpolation.
    The odd moments vanish, since -1 is in Aut(E) and a_{E'} = -a_E for the quadratic twist.
T4  tau(p) term by term. Write 4p - t^2 = |D_t| f_t^2 with D_t fundamental. Then
        H(4p - t^2) = L(0, chi_{D_t}) * prod_{l | f_t} (sigma_1(l^c) - chi(l) sigma_1(l^(c-1))),
    with L(0, chi_D) = 2h(D)/w(D) and the product being the conductor tower of
    Hub/ConductorTower.lean. So
        tau(p) = -1/2 sum_t L(0, chi_{D_t}) * Cohen(f_t) * P_12(t, p) - 1.
    Every term is Eisenstein-type: an L-value times a Bell-series coefficient times a polynomial in t
    and p. tau(p) is what remains when they are added. The table is printed for p = 11.
"""
from fractions import Fraction

import cypari2

pari = cypari2.Pari()


def curve_count(p):
    """{t: sum over E/F_p with a_E = t of 1/#Aut(E)}, from short Weierstrass models."""
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    out = {}
    for a in range(p):
        for b in range(p):
            if (4 * a**3 + 27 * b * b) % p == 0:
                continue
            N = 1 + sum(sq[(x**3 + a * x + b) % p] for x in range(p))
            t = p + 1 - N
            out[t] = out.get(t, Fraction(0)) + Fraction(1, p - 1)
    return out


def P(k, t, p):
    u0, u1 = 0, 1
    for _ in range(k - 2):
        u0, u1 = u1, t * u1 - p * u0
    return u1


def main():
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    S = {}
    for p in primes:
        cnt = curve_count(p)
        for t, v in cnt.items():
            assert v == Fraction(str(pari.qfbhclassno(4 * p - t * t))) / 2, (p, t)
        tau = int(pari.ramanujantau(p))
        assert sum(v * P(12, t, p) for t, v in cnt.items()) == -tau - 1
        S[p] = [sum(v * t ** (2 * R) for t, v in cnt.items()) for R in range(6)]
        assert all(sum(v * t ** (2 * R + 1) for t, v in cnt.items()) == 0 for R in range(6))
    print(f"T1 Deuring: weighted count with trace t = H(4p - t^2)/2, p in {primes}")
    print("T2 sum_E P_12(a_E, p)/#Aut = -tau(p) - 1 at every p above; odd moments vanish")
    x = pari("x")
    for R in range(6):
        pts = [(p, S[p][R] + (int(pari.ramanujantau(p)) if R == 5 else 0)) for p in primes[:R + 2]]
        poly = pari.polinterpolate([q for q, _ in pts], [int(v) for _, v in pts], x)
        ok = all(pari.subst(poly, "x", p) == S[p][R] + (int(pari.ramanujantau(p)) if R == 5 else 0)
                 for p in primes)
        tag = " + tau(p)" if R == 5 else ""
        print(f"T3 S_{R}(p){tag} = {poly}: polynomial on all {len(primes)} primes: {ok}")
        assert ok
    for p in primes:
        term_by_term(p, show=(p == 11))
    print(f"T4 tau(p) = -1/2 sum_t L(0, chi_D_t) Cohen(f_t) P_12(t, p) - 1 at p in {primes}")


def cohen_factor(D, f):
    out = Fraction(1)
    fac = pari.factor(f)
    for i in range(int(pari.matsize(fac)[0])):
        ell, c = int(fac[i, 0]), int(fac[i, 1])
        chi = int(pari.kronecker(D, ell))
        out *= sum(ell**j for j in range(c + 1)) - chi * sum(ell**j for j in range(c))
    return out


def term_by_term(p, show=False):
    total = Fraction(0)
    rows = []
    for t in range(-int(2 * p**0.5), int(2 * p**0.5) + 1):
        N = 4 * p - t * t
        if N <= 0:
            continue
        D = int(pari.coredisc(-N))
        f = int(pari.sqrtint(N // -D))
        L0 = Fraction(2 * int(pari.qfbclassno(D)), {-3: 6, -4: 4}.get(D, 2))
        c = cohen_factor(D, f)
        assert L0 * c == Fraction(str(pari.qfbhclassno(N)))
        total += L0 * c * P(12, t, p)
        rows.append((t, D, f, L0, c, P(12, t, p)))
    tau = -total / 2 - 1
    assert tau == int(pari.ramanujantau(p))
    if show:
        print(f"T4 p = {p}: (t, D_t, f_t, L(0,chi), Cohen(f_t), P_12(t,p)); t >= 0 shown")
        for r in rows:
            if r[0] >= 0:
                print("     ", r)
        print(f"   -1/2 * sum - 1 = {tau} = tau({p})")


if __name__ == "__main__":
    main()
