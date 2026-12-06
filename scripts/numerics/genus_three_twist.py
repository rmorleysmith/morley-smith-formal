"""Genus three over F_3: the twist-even part of the count is Cohen's H over the cubic field K+.

Uses the counts of scripts/numerics/genus_three_count.py (T1-T2). For P(x) = x^6 - s1 x^5 + s2 x^4 - s3 x^3
+ q s2 x^2 - q^2 s1 x + q^3, put P^-(x) = P(-x), the quadratic twist (pi -> -pi). Write W_h and W_q for the
hyperelliptic and plane-quartic counts (weights 1/#Aut).

The twist is an involution, so it splits the count:
    M(P)  = W_h(P) + (W_q(P) + W_q(P^-))/2   (the even part: principally polarised threefolds),
    W-(P) = (W_q(P) - W_q(P^-))/2            (the odd part: Serre's obstruction).
The half comes from Aut(Jac C) = Aut(C) x {+-1} for a non-hyperelliptic C.

R1  Real Weil polynomial (Lean: weilOf, rh_weilOf_iff). P(x) = x^3 P+(x + q/x) with
    P+(y) = y^3 - s1 y^2 + (s2 - 3q) y + (2 q s1 - s3). Its roots are real with |beta| <= 2 sqrt q.
R2  Even part = Cohen over K+. The hyperelliptic count is twist-even, so W(P) = M(P) + W-(P): the even part
    of the whole count is M. For P irreducible and ordinary with w_K = 2,
        M(P) = mass(O_K) * sum_O [O_K+ : O+] u(O)/u(O+) - [s1 = s2 = 0] H(4q^3 - s3^2)/6
    (sum over relative quadratic orders between Z[pi, q/pi] and O_K; scripts/numerics/cm_orders.py).
    When Z[beta] = O_K+ the sum is Cohen's, and
        M(P) = (e/8) H_K+(beta^2 - 4q) - [s1 = s2 = 0] H(4q^3 - s3^2)/6,
    with H_K+(Delta) = L_K+(0, chi_K/K+) sum_{d | f} mu(d) chi(d) sigma_1(f/d). The mass of O_K is
    e h^-/(Q w) = (e/8) L_K+(0, chi). The last term removes the Weil restrictions of elliptic curves over
    F_27, which are polarised products and not Jacobians.
R3  Odd part. W-(P) = (1/2) sum over non-hyperelliptic (A, lambda) of eps/#Aut, eps = +1 if A is a Jacobian and
    -1 if its twist is, so |W-(P)| <= (W_q(P) + W_q(P^-))/2. The values are listed.
Class numbers by PARI (bnfinit, GRH-conditional).
"""
import os
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import genus_three_count as G3  # noqa: E402
from cm_orders import CM, pari  # noqa: E402

q = 3


def polys(s1, s2, s3):
    P = pari(f"x^6 - ({s1})*x^5 + ({s2})*x^4 - ({s3})*x^3 + ({q * s2})*x^2 - ({q * q * s1})*x + {q**3}")
    Pp = pari(f"y^3 - ({s1})*y^2 + ({s2 - 3 * q})*y + ({2 * q * s1 - s3})")
    return P, Pp


def cm_mass(s1, s2, s3):
    """e h^-/(Q w) for K = Q[x]/P, and the same from L_K+(0, chi) (both zeta functions vanish to order 2)."""
    P, Pp = polys(s1, s2, s3)
    K = pari.bnfinit(P, 1)
    Kp = pari.bnfinit(pari.subst(Pp, "y", "x"), 1)
    hK, hKp = int(K.bnf_get_no()), int(Kp.bnf_get_no())
    w = int(K.bnf_get_tu()[0])
    Q = round(4 * float(Kp.bnf_get_reg()) / float(K.bnf_get_reg()))
    dK, dKp = int(pari.nfdisc(P)), int(pari.nfdisc(pari.subst(Pp, "y", "x")))
    e = 2 if dK == dKp**2 else 1
    mass = Fraction(e * hK, hKp * Q * w)
    L = float(pari.lfun(pari.nfinit(P), 0, 2) / pari.lfun(pari.nfinit(pari.subst(Pp, "y", "x")), 0, 2))
    assert abs(float(mass) - e * L / 8) < 1e-8, (s1, s2, s3, mass, L)
    return mass, w, e, Q, dKp, int(pari.poldisc(Pp))


def relative_cohen(s1, s2, s3):
    """Cohen's sum over the relative conductor f of O_K+[pi], (beta^2 - 4q) = d_{K/K+} f^2."""
    P, Pp = polys(s1, s2, s3)
    nfp = pari.nfinit(Pp)
    relpol = pari(f"x^2 - y*x + {q}")
    rnf = pari.rnfinit(nfp, relpol)
    f2 = pari.idealdiv(nfp, pari.idealhnf(nfp, pari(f"y^2 - 4*{q}")), pari.rnfdisc(nfp, relpol)[0])
    fac = pari.idealfactor(nfp, f2)
    S = Fraction(1)
    for i in range(int(pari.matsize(fac)[0])):
        pr, ex = fac[i, 0], int(fac[i, 1])
        a = ex // 2
        N = int(pari.idealnorm(nfp, pr))
        above = pari.rnfidealprimedec(rnf, pr)
        chi = 1 if len(above) == 2 else (-1 if int(above[0][3]) == 2 * int(pr[3]) else 0)
        S *= 1 + sum(Fraction(N) ** j * (1 - Fraction(chi, N)) for j in range(1, a + 1))
    return S


def main():
    cache = os.environ.get("GENUS3_CACHE")
    Wh, Wq = G3.load_or_count()
    keys = set(Wh) | set(Wq)
    W = lambda d, P: d.get(P, Fraction(0))
    # R1
    for (s1, s2, s3) in keys:
        roots = pari.polroots(polys(s1, s2, s3)[1])
        assert all(abs(float(pari.imag(r))) < 1e-9 and abs(float(pari.real(r))) <= 2 * q**0.5 + 1e-9 for r in roots)
    print(f"R1 every P+ has real roots in [-2 sqrt 3, 2 sqrt 3]: {len(keys)} Frobenius polynomials")
    ok = ok_max = 0
    other = []
    odd = []
    for P in sorted(keys):
        s1, s2, s3 = P
        if s3 % q == 0 or s1 < 0 or (s1 == 0 and s3 < 0):
            continue  # ordinary only; one of each twist pair
        Pm = (-s1, s2, -s3)
        Px, Pp = polys(*P)
        if not pari.polisirreducible(Px):
            continue
        assert W(Wh, P) == W(Wh, Pm)  # hyperelliptic counts are twist-even
        M = W(Wh, P) + (W(Wq, P) + W(Wq, Pm)) / 2
        Wm = (W(Wq, P) - W(Wq, Pm)) / 2
        assert W(Wh, P) + W(Wq, P) == M + Wm and W(Wh, Pm) + W(Wq, Pm) == M - Wm
        mass, w, e, Qu, dKp, dP = cm_mass(*P)
        dec = Fraction(0)
        if s1 == 0 and s2 == 0:
            N = 4 * q**3 - s3 * s3
            dec = Fraction(str(pari.qfbhclassno(N))) / 6
        odd.append((P, W(Wq, P), W(Wq, Pm), (W(Wq, P) - W(Wq, Pm)) / 2, W(Wh, P)))
        if w == 2:
            osum = CM(Px, q).order_sum()
            if dP == dKp:
                assert osum == relative_cohen(*P), (P, osum)
                ok_max += 1
            pred = mass * osum - dec
            assert M == pred, (P, M, pred, mass, dec)
            ok += 1
        else:
            other.append((P, w, dP // dKp, M, mass, M / mass if mass else None))
    print(f"R2 even part M(P) = mass(O_K) * (sum over relative quadratic orders) - Weil restrictions, exact for "
          f"{ok} ordinary irreducible P (up to twist) with w_K = 2; {ok_max} of them have Z[beta] = O_K+, where the "
          f"sum is Cohen's (e/8) H_K+(beta^2 - 4q)")
    print(f"   not covered ({len(other)}): (P, w, [O_K+ : Z[beta]]^2, M, mass(O_K), M/mass)")
    for t in other:
        print("     ", t)
    nz = [t for t in odd if t[3] != 0]
    one_sided = 0
    for P, a, b, wm, wh in odd:
        Mq = (a + b) / 2  # = M - W_h, the non-hyperelliptic part of the even mass
        assert abs(wm) <= Mq
        one_sided += (abs(wm) == Mq)
    print(f"R3 |W-(P)| <= (W_q(P) + W_q(P^-))/2 for all {len(odd)} pairs; equality (every non-hyperelliptic class "
          f"descends on one side) for {one_sided}")
    print(f"R3 odd part W-(P) != 0 for {len(nz)} of {len(odd)} pairs; (P, W_q(P), W_q(P^-), W-, W_h):")
    for t in nz:
        print("     ", t)


if __name__ == "__main__":
    main()
