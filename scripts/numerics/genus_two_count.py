"""Genus-two curves over F_p counted by their Frobenius polynomial: Deuring's count over K+.

The higher Frobenius pencil (docs/CENTRAL-OBJECT.md G5, G7; Hub/RHPencil.lean) asks whether the curves
with a given Frobenius polynomial P are counted by a Siegel coefficient, as in genus one, where Deuring's
count is H(4p - a^2), Cohen's function at k = 2.

C1  Weighted count. W(P) = sum over curves C/F_p with P_C = P of 1/#Aut(C) = #{f : P_f = P} / #GL_2(F_p),
    with f running over the squarefree binary sextics (y^2 = f, deg f in {5, 6}). Check: sum_P W(P) = p^3.
C2  Relative genus one (Lean: rh_genus_two_iff). beta = pi + p/pi generates K+, and pi is a root of
    X^2 - beta X + p over K+: the genus-two pencil is the genus-one index (1, beta, p) over K+.
C3  Exact count. For P irreducible and ordinary with R = Z[pi, p/pi] maximal,
        W(P) = e h^-(K) / (Q w) - [s1 = 0] H(4p^2 - s2^2) / 4 = (e/4) L_{K+}(0, chi_{K/K+}) - [s1 = 0] ...,
    h^- = h(K)/h(K+), Q the unit index, w = #mu_K, e = 2 if K/K+ is unramified at all finite primes, else 1.
    The first term is the mass of the Shimura class group (principally polarised surfaces with CM by O_K);
    the second removes the Weil restrictions of elliptic curves over F_{p^2} (s1 = 0: K biquadratic).
    For biquadratic K, h^- = Q h(k1) h(k2)/2, a product of two genus-one class numbers.
    Genus one reads h(K)/w = L(0, chi_K)/2, so the factor is e/2^g with g = [K+ : Q].
C4  No Siegel reading at T_C. P = x^4 + s2 x^2 + p^2 and x^4 - s2 x^2 + p^2 (pi -> i pi) have
    GL_4(Z)-equivalent 2 T_C (PARI qfisom) and different W. Siegel coefficients are class functions of T,
    so no degree-4 Siegel modular form has W(P) as its coefficient at T_C.
Class numbers by PARI (bnfinit, GRH-conditional). About 6 s.
"""
import itertools
from collections import defaultdict
from fractions import Fraction

import cypari2
import numpy as np
import sympy as sp

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9, silent=True)


def generic_disc():
    c = sp.symbols("c0:7")
    x = sp.Symbol("x")
    f = sum(c[i] * x**i for i in range(7))
    D = sp.Poly(sp.discriminant(f, x), *c)
    return c, D


def count_p(p, D):
    """Return dict P -> number of squarefree f of degree 5 or 6 with Frobenius polynomial P."""
    # F_{p^2} = F_p[u]/(u^2 - n)
    n = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    els = [(a, b) for a in range(p) for b in range(p)]
    # powers x^i for x in F_{p^2}, i = 0..6
    powA = np.zeros((7, p * p), dtype=np.int64)
    powB = np.zeros((7, p * p), dtype=np.int64)
    for k, (a, b) in enumerate(els):
        ua, ub = 1, 0
        for i in range(7):
            powA[i, k], powB[i, k] = ua, ub
            ua, ub = (ua * a + n * ub * b) % p, (ua * b + ub * a) % p
    chi = np.array([0] + [1 if pow(v, (p - 1) // 2, p) == 1 else -1 for v in range(1, p)])
    fp_idx = [k for k, (a, b) in enumerate(els) if b == 0]
    terms = [(np.array(m, dtype=np.int64), int(coef) % p) for m, coef in D.terms()]
    out = defaultdict(int)
    total = 0
    rest = np.array(list(itertools.product(range(p), repeat=5)), dtype=np.int64)
    maxe = max(int(m.max()) for m, _ in terms) + 1
    rpow = [[pow_mod(rest[:, i], e, p) for e in range(maxe)] for i in range(5)]
    # group the discriminant's terms by their monomial in c0..c4
    groups = defaultdict(list)
    for m, coef in terms:
        if coef:
            groups[tuple(m[:5])].append((int(m[5]), int(m[6]), coef))
    mono = {k: np.prod([rpow[i][e] for i, e in enumerate(k)], axis=0) % p for k in groups}
    for c5, c6 in itertools.product(range(p), repeat=2):
        if c5 == 0 and c6 == 0:
            continue
        C = np.concatenate([rest, np.full((len(rest), 1), c5), np.full((len(rest), 1), c6)], axis=1)
        disc = np.zeros(len(C), dtype=np.int64)
        for k, lst in groups.items():
            sc = sum(coef * pow(c5, e5, p) * pow(c6, e6, p) for e5, e6, coef in lst) % p
            if sc:
                disc = (disc + sc * mono[k]) % p
        C = C[disc != 0]
        if len(C) == 0:
            continue
        valA = (C @ powA) % p
        valB = (C @ powB) % p
        norm = (valA * valA - n * valB * valB) % p
        ch2 = chi[norm]
        ch1 = chi[valA[:, fp_idx]]
        N1 = p + ch1.sum(axis=1)
        N2 = p * p + ch2.sum(axis=1)
        if c6:
            N1 = N1 + 1 + chi[c6]
            N2 = N2 + 2
        else:
            N1 = N1 + 1
            N2 = N2 + 1
        s1 = p + 1 - N1
        S2 = p * p + 1 - N2
        s2 = (s1 * s1 - S2) // 2
        for a1, a2 in zip(s1.tolist(), s2.tolist()):
            out[(a1, a2)] += 1
        total += len(C)
    return out, total


def pow_mod(v, e, p):
    r = np.ones_like(v)
    for _ in range(e):
        r = (r * v) % p
    return r


def gl2(p):
    return (p * p - 1) * (p * p - p)


def cm_data(p, s1, s2):
    """PARI data for K = Q[x]/P, P = x^4 - s1 x^3 + s2 x^2 - p s1 x + p^2."""
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
    if not pari.polisirreducible(P):
        return None
    K = pari.bnfinit(P, 1)
    hK = int(K.bnf_get_no())
    wK = int(K.bnf_get_tu()[0])
    regK = float(K.bnf_get_reg())
    # K+ = Q(beta), beta^2 - s1 beta + (s2 - 2p) = 0
    dplus = s1 * s1 - 4 * (s2 - 2 * p)
    Kp = pari.bnfinit(pari(f"y^2 - ({s1})*y + ({s2 - 2 * p})").polredbest().subst("y", "x"), 1)
    hKp = int(Kp.bnf_get_no())
    regKp = float(Kp.bnf_get_reg())
    Q = round(2 * regKp / regK)
    # index of Z[pi, p/pi] in O_K
    nf = pari.nfinit(P)
    pi = pari("Mod(x, %s)" % P)
    pib = pari(p) / pi
    cols = []
    for i in range(4):
        for j in range(4):
            cols.append(pari.nfalgtobasis(nf, (pi**i) * (pib**j)))
    M = pari.matconcat(cols)
    H = pari.mathnf(M)
    index = abs(int(pari.matdet(H)))
    # norm of the fundamental unit of K+
    fu = Kp.bnf_get_fu()[0]
    nfu = int(pari.norm(fu))
    return dict(hK=hK, hKp=hKp, wK=wK, Q=Q, index=index, dplus=dplus, Nfu=nfu,
                discP=int(pari.poldisc(P)), dK=int(pari.nfdisc(P)),
                dKp=int(pari.nfdisc(pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})"))))


def e_factor(data):
    """e = 2 when K/K+ is unramified at every finite prime (d_K = d_{K+}^2), else 1."""
    return 2 if data["dK"] == data["dKp"] ** 2 else 1


def L0(p, s1, s2):
    """L_{K+}(0, chi_{K/K+}) = zeta_K'(0) / zeta_{K+}'(0) (both have a simple zero at 0)."""
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
    Pp = pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")
    return float(pari.lfun(pari.nfinit(P), 0, 1) / pari.lfun(pari.nfinit(Pp), 0, 1))


def T2(p, s1, s2):
    """2 T_C = [Tr(pi^i pibar^j)], from the power sums S_m (S_{-m} = S_m / p^m)."""
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
    pi = pari(f"Mod(x, {P})")
    pib = pari(p) / pi
    return pari.matrix(4, 4, [int(pari.trace(pi**i * pib**j)) for i in range(4) for j in range(4)])


def main():
    c, D = generic_disc()
    n_exact = n_L = n_bq = 0
    clash_class = []
    for p in (3, 5, 7):
        cnt, total = count_p(p, D)
        assert total == gl2(p) * p**3, (p, total, gl2(p) * p**3)
        W = {P: Fraction(v, gl2(p)) for P, v in cnt.items()}
        assert sum(W.values()) == p**3
        print(f"\np = {p}: {len(W)} Frobenius polynomials, sum_P W(P) = p^3 = {p**3}  (C1)")
        print("  (s1, s2)   W(P)    h(K) h(K+) w Q e  idx  formula")
        rows = []
        for (s1, s2), w in sorted(W.items()):
            if s2 % p == 0:
                continue  # not ordinary
            data = cm_data(p, s1, s2)
            if data is None:
                continue  # reducible: isogenous to a product of elliptic curves
            rows.append(((s1, s2), w, data))
            if data["index"] != 1:
                continue
            e = e_factor(data)
            hminus = Fraction(data["hK"], data["hKp"])
            mass = e * hminus / (data["Q"] * data["wK"])
            split = Fraction(0)
            if s1 == 0:
                split = Fraction(int(pari.qfbhclassno(4 * p * p - s2 * s2)) if (4*p*p - s2*s2) % 4 in (0, 3)
                                 else 0) / 4
                # biquadratic K: h^- = Q h(k1) h(k2) / 2, k1 = Q(sqrt(-s2-2p)), k2 = Q(sqrt(s2^2-4p^2))
                h1 = int(pari.quadclassunit(pari.coredisc(-s2 - 2 * p))[0])
                h2 = int(pari.quadclassunit(pari.coredisc(s2 * s2 - 4 * p * p))[0])
                assert hminus == Fraction(data["Q"] * h1 * h2, 2), ((s1, s2), hminus, h1, h2)
                n_bq += 1
            assert w == mass - split, ((s1, s2), w, mass, split)
            n_exact += 1
            Lv = L0(p, s1, s2)
            assert abs(float(mass) - e * Lv / 4) < 1e-8, ((s1, s2), mass, Lv)
            n_L += 1
            print(f"  {str((s1, s2)):11s} {str(w):7s} {data['hK']:4d} {data['hKp']:4d} {data['wK']:2d} "
                  f"{data['Q']:1d} {e:1d} {data['index']:4d}  e h^-/(Qw) = (e/4) L(0) = {mass}"
                  + (f", minus split {split}" if split else ""))
        # C4: classes of 2 T_C. Twists (s1 -> -s1) are isometric by diag(1,-1,1,-1).
        by_det = defaultdict(list)
        for (P, w, data) in rows:
            by_det[abs(data["discP"])].append((P, w))
        for d, lst in by_det.items():
            for a in range(len(lst)):
                for b in range(a + 1, len(lst)):
                    (P1, w1), (P2, w2) = lst[a], lst[b]
                    if P1 == (-P2[0], P2[1]):
                        continue
                    if pari.qfisom(T2(p, *P1), T2(p, *P2)) != 0:
                        clash_class.append((p, P1, w1, P2, w2))
    print(f"\nC3 exact count at maximal R = Z[pi, p/pi]: W(P) = e h^-/(Q w) - [s1 = 0] H(4p^2 - s2^2)/4, "
          f"{n_exact} polynomials, p = 3, 5, 7")
    print(f"C3 the same mass is (e/4) L_K+(0, chi_K/K+) (PARI lfun): {n_L} polynomials")
    print(f"C3 biquadratic K (s1 = 0): h^- = Q h(k1) h(k2)/2, two genus-one class numbers: {n_bq} polynomials")
    print(f"C4 non-twist pairs with GL_4(Z)-equivalent 2T_C: {len(clash_class)}")
    assert any(t[2] != t[4] for t in clash_class)
    for t in clash_class[:10]:
        print("    p = %d: %s W = %s  ~  %s W = %s" % t)


if __name__ == "__main__":
    main()
