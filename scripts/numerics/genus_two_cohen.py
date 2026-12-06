"""Cohen's class number over K+ counts the genus-two curves with a given Frobenius polynomial.

Continues scripts/numerics/genus_two_count.py (docs/CENTRAL-OBJECT.md G7), which proved the count exact
when R = Z[pi, p/pi] is the maximal order O_K. Here R may be smaller.

Genus one (Deuring, Hurwitz, Cohen). Sum over E/F_p with trace a of 1/#Aut = H(4p - a^2)/2, where
    H(N) = L(0, chi_D) * sum_{d | f} mu(d) chi_D(d) sigma_1(f/d),   -N = D f^2,
is Cohen's H(1, N). The sum over d | f is the sum over the orders between Z[pi] and O_K.

Genus two. Put beta = pi + p/pi, K+ = Q(beta), Delta = beta^2 - 4p in O_{K+}, and write
(Delta) = d_{K/K+} f^2 with f the relative conductor of O_{K+}[pi]. Cohen's function over K+ is
    H_{K+}(Delta) = L_{K+}(0, chi_{K/K+}) * sum_{g | f} mu(g) chi(g) sigma_1(f/g)
over ideals of O_{K+}. The local factor at l^a || f is
    1 + sum_{j=1}^a N(l)^j (1 - chi(l)/N(l)),
which is Cohen's genus-one factor with p replaced by N(l).

K1  Case Z[beta] = O_{K+}. Then R = O_{K+}[pi], and the orders between R and O_K are O_{K+} + g O_K for
    g | f. The count is
        W(P) = (e/4) H_{K+}(beta^2 - 4p) - [s1 = 0] H(4p^2 - s2^2)/4,
    with e = 2 when K/K+ is unramified at every finite prime and 1 otherwise. The genus-one analogue is
    (1/2) H(4p - a^2). Every case at p = 3, 5, 7 is checked exactly.
K1' w_K > 2: (W + split)/mass(O_K) is a sum of a subset of the order weights (Howe's obstruction can
    empty the principally polarised classes of an order).
K2  Case Z[beta] != O_{K+}. Then R does not contain O_{K+}, and orders with non-maximal real part
    appear. Listed here against the K1 prediction; solved in scripts/numerics/genus_two_orders.py (O2).
Uses PARI (bnfinit, lfun, rnf). About 10 s.
"""
import itertools
import os
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from genus_two_count import count_p, generic_disc, gl2, pari  # noqa: E402


def cohen_local(N, chi, a):
    """1 + sum_{j=1}^a N^j (1 - chi/N): Cohen's local factor at a prime of norm N to the power a."""
    return 1 + sum(Fraction(N) ** j * (1 - Fraction(chi, N)) for j in range(1, a + 1))


def relative_data(p, s1, s2):
    nfp = pari.nfinit(pari(f"y^2 - ({s1})*y + ({s2 - 2 * p})"))
    relpol = pari(f"x^2 - y*x + {p}")
    rnf = pari.rnfinit(nfp, relpol)
    dK1 = int(pari.nfdisc(pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")))
    dZbeta = s1 * s1 - 4 * (s2 - 2 * p)
    Delta = pari("y^2 - 4*%d" % p)  # beta^2 - 4p, beta = y
    D_ideal = pari.idealhnf(nfp, Delta)
    reldisc = pari.rnfdisc(nfp, relpol)[0]
    f2 = pari.idealdiv(nfp, D_ideal, reldisc)
    fac = pari.idealfactor(nfp, f2)
    S = Fraction(1)
    weights = [Fraction(1)]
    nprimes = int(pari.matsize(fac)[0])
    for i in range(nprimes):
        pr = fac[i, 0]
        ex = int(fac[i, 1])
        assert ex % 2 == 0
        a = ex // 2
        N = int(pari.idealnorm(nfp, pr))
        above = pari.rnfidealprimedec(rnf, pr)
        if len(above) == 2:
            chi = 1
        else:
            fa = int(above[0][3])
            fpr = int(pr[3])
            chi = -1 if fa == 2 * fpr else 0
        S *= cohen_local(N, chi, a)
        loc = [Fraction(1)] + [Fraction(N) ** b * (1 - Fraction(chi, N)) for b in range(1, a + 1)]
        weights = [w0 * l for w0 in weights for l in loc]
    assert sum(weights) == S
    return dict(dKp=dK1, dZbeta=dZbeta, cohen=S, weights=weights)


def L0(p, s1, s2):
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
    Pp = pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")
    return Fraction(float(pari.lfun(pari.nfinit(P), 0, 1) / pari.lfun(pari.nfinit(Pp), 0, 1))).limit_denominator(10**4)


def e_factor(p, s1, s2):
    P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
    dK = int(pari.nfdisc(P))
    dKp = int(pari.nfdisc(pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")))
    return 2 if dK == dKp**2 else 1


def split_term(p, s1, s2):
    if s1 != 0:
        return Fraction(0)
    N = 4 * p * p - s2 * s2
    return Fraction(str(pari.qfbhclassno(N))) / 4 if N % 4 in (0, 3) else Fraction(0)


def main():
    _, D = generic_disc()
    k1 = k1_nonmax = 0
    k2 = []
    k1_howe = []
    for p in (3, 5, 7):
        cnt, _ = count_p(p, D)
        for (s1, s2), v in sorted(cnt.items()):
            W = Fraction(v, gl2(p))
            if s2 % p == 0:
                continue
            P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
            if not pari.polisirreducible(P):
                continue
            rd = relative_data(p, s1, s2)
            pred = Fraction(e_factor(p, s1, s2), 4) * L0(p, s1, s2) * rd["cohen"] - split_term(p, s1, s2)
            if rd["dZbeta"] == rd["dKp"]:
                m = Fraction(e_factor(p, s1, s2), 4) * L0(p, s1, s2)
                r = (W + split_term(p, s1, s2)) / m
                sums = {sum(c) for n in range(len(rd["weights"]) + 1)
                        for c in itertools.combinations(rd["weights"], n)}
                assert r in sums, (p, s1, s2, r, rd)
                w = int(pari.bnfinit(P).bnf_get_tu()[0])
                if w == 2:
                    assert W == pred, (p, s1, s2, W, pred, rd)
                    k1 += 1
                    if rd["cohen"] != 1:
                        k1_nonmax += 1
                else:
                    k1_howe.append((p, (s1, s2), w, [str(x) for x in rd["weights"]], r))
            else:
                k2.append((p, (s1, s2), W, pred, rd["dZbeta"] // rd["dKp"]))
    print(f"K1 Z[beta] = O_K+: W(P) = (e/4) H_K+(beta^2 - 4p) - split, exact for {k1} polynomials "
          f"({k1_nonmax} with a non-trivial relative conductor), p = 3, 5, 7")
    print(f"K1' w_K > 2: (W + split) / mass(O_K) is a sum of a subset of the order weights, {len(k1_howe)} cases:")
    for t in k1_howe:
        if t[3] != ["1"]:
            print("    p = %d %s w = %d, order weights %s, count / mass(O_K) = %s" % t)
    print(f"K2 Z[beta] != O_K+: {len(k2)} polynomials; W / prediction:")
    ratios = defaultdict(list)
    for p, P, W, pred, ind in k2:
        ratios[(ind, W / pred if pred else None)].append((p, P))
    for (ind, r), lst in sorted(ratios.items(), key=lambda t: (t[0][0], str(t[0][1]))):
        print(f"    [O_K+ : Z[beta]]^2 = {ind}, ratio {r}: {lst}")


if __name__ == "__main__":
    main()
