"""The order sum beside the local densities of Achter-Altug-Garcia-Gordon (docs/CENTRAL-OBJECT.md G10).

AAGG (Algebra & Number Theory 17 (2023), Theorem A) count principally polarised abelian varieties over F_q
with Frobenius polynomial P (ordinary, or q = p) as
    #I(P) = q^{g(g+1)/4} tau_T nu_infty prod_l nu_l,
where nu_l is a limit of GSp_2g(Z/l^n) conjugacy-class volumes and tau_T is the Tamagawa number of the CM
torus T. Their Lemma 6.2 gives nu_l = zeta_K,l(1)/zeta_K+,l(1) when l does not divide 2p disc P. Our count
(G7-G9) is
    #I(P) = mass(O_K) * sum_O w(O),   mass(O_K) = (e/2^g) L_K+(0, chi_K/K+),
with e = 2 exactly when K/K+ is unramified at every finite prime. The two agree prime by prime if
    tau_T = e,  and  nu_l = L_l(1, chi) * Sigma_l * [O_K+ : Z[beta]]_l / [O_K : Z[pi, q/pi]]_l,      (*)
where Sigma_l is the l-part of the order sum. Here L_l(1, chi) = zeta_K,l(1)/zeta_K+,l(1).

D1  The order sum is an Euler product: sum_O w(O) = prod_l Sigma_l. Sigma_l is the order sum computed with
    R replaced by R + l^v O_K, where l^v is the l-part of the exponent m of O_K/R; these are the orders that
    differ from O_K only at l. The counted data (genus two, p = 5, 7; genus three, q = 3) have prime-power
    index, so the product is also checked over every ordinary irreducible genus-two Weil polynomial with
    w_K = 2, p <= 17, whose exponent m <= 30 has two prime factors.
D2  Genus one is Gekeler's theorem (2003). nu_l is counted directly as
        lim #{gamma in M_2(Z/l^n) : tr = a, det = q} / (l^{2n}(1 - l^-2)),
    and it equals L_l(1, chi) * (sigma_1(l^c) - chi(l) sigma_1(l^{c-1})) / l^c with l^c || f,
    a^2 - 4q = d_K f^2. This is (*) with Sigma_l = Cohen's local factor (RelativePencil.cohen_local_orders)
    and tau_T = 1 = e.
D3  tau_T against e. Genus one has tau_T = 1 and e = 1, since d_K = 1 is impossible. AAGG's genus-four example
    (their 6.4.2) has tau_T = 2. Its field is Q(zeta_20), and Q(zeta_20)/Q(zeta_20)+ is unramified at every
    finite prime: d_K = 4000000 = 2000^2. So e = 2 there, with w_K = 20.
D4  In genus two, e = 1 whenever P is ordinary and irreducible with w_K = 2. A quadratic extension of a real
    quadratic K+ that is unramified at every finite prime lies in the genus field, so K = Q(sqrt a, sqrt b) is
    biquadratic, with a < 0. Its CM types come from Q(sqrt a). Take the generator tau of Gal(K/Q(sqrt a)).
    Then tau(pi)/pi is a root of unity, so it is +-1. If it is +1, pi lies in Q(sqrt a). If it is -1, then
    pi^2 = alpha lies in Q(sqrt a), and K = Q(sqrt a)(sqrt alpha) forces alpha = b gamma^2. Then |b| N(gamma)
    = p, so |b| = p and pi^2 = +-p up to a unit, which is not ordinary. This is checked by a search over
    p <= 43: every e = 2 case there has w_K in {4, 6, 12}. So e = 2 is not tested by our counts, and it first
    becomes possible in genus three.
"""
import math
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cm_orders import CM, pari  # noqa: E402


def local_sums(P, q):
    """(total order sum, {l: Sigma_l}) for the Weil polynomial P."""
    full = CM(P, q)
    tot = full.order_sum()
    out = {}
    if full.index == 1:
        return tot, out
    fac = pari.factor(full.m)
    for i in range(int(pari.matsize(fac)[0])):
        ell, v = int(fac[i, 0]), int(fac[i, 1])
        loc = CM(P, q)
        loc.R = pari.mathnf(pari.matconcat([full.R, ell**v * pari.matid(full.n)]))
        loc.index = abs(int(pari.matdet(loc.R)))
        loc.m = ell**v
        out[ell] = loc.order_sum()
    return tot, out


def genus_two_weil(pmax):
    """Ordinary irreducible genus-two Weil polynomials over F_p, p <= pmax, s1 >= 0, real part a field."""
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if p > pmax:
            break
        for s1 in range(0, int(4 * math.sqrt(p)) + 2):
            for s2 in range(-6 * p, 6 * p + 1):
                if s2 % p == 0:
                    continue
                Pp = pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")
                if pari.issquare(int(pari.poldisc(Pp))):
                    continue
                if any(abs(float(pari.imag(t))) > 1e-9 or abs(float(pari.real(t))) > 2 * math.sqrt(p) + 1e-9
                       for t in pari.polroots(Pp)):
                    continue
                P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p * s1})*x + {p * p}")
                if pari.polisirreducible(P):
                    yield p, s1, s2, P


def gekeler_nu(a, q, ell, n):
    """#{gamma in M_2(Z/l^n) : tr = a, det = q} / (l^{2n}(1 - l^-2))."""
    N = ell**n
    cnt = 0
    for x in range(N):
        r = (x * (a - x) - q) % N  # need y z = r
        for y in range(N):
            gy = math.gcd(y, N)
            if r % gy == 0:
                cnt += gy
    return Fraction(cnt, N * N) / (1 - Fraction(1, ell * ell))


def kron(D, ell):
    return int(pari.kronecker(D, ell))


def main():
    # D2: genus one, Gekeler
    checked = 0
    for (a, q) in [(1, 7), (2, 5), (3, 13), (4, 17), (0, 9), (6, 19), (2, 13), (5, 31), (1, 19), (4, 29)]:
        disc = a * a - 4 * q
        dK = int(pari.coredisc(disc))
        f = int(pari.sqrtint(disc // dK))
        for ell in (2, 3, 5):
            if q % ell == 0:
                continue
            c = int(pari.valuation(f, ell))
            chi = kron(dK, ell)
            L = 1 / (1 - Fraction(chi, ell))
            cohen = 1 + sum(Fraction(ell) ** j * (1 - Fraction(chi, ell)) for j in range(1, c + 1))
            pred = L * cohen / ell**c
            nu = gekeler_nu(a, q, ell, 2 * c + 2)
            assert nu == pred, (a, q, ell, c, nu, pred)
            if ell ** (2 * c + 3) <= 1000:  # the limit has stabilised
                assert gekeler_nu(a, q, ell, 2 * c + 3) == nu
            checked += 1
    print(f"D2 genus one: nu_l = L_l(1, chi) (sigma_1(l^c) - chi sigma_1(l^(c-1))) / l^c by direct count in "
          f"M_2(Z/l^n), {checked} cases (l = 2, 3, 5)")

    # D1: Euler product of the order sum
    import genus_two_cohen as G2
    _, D = G2.generic_disc()
    n2 = comp2 = 0
    e2 = {1: 0, 2: 0}
    for p in (5, 7):
        cnt, _ = G2.count_p(p, D)
        for (s1, s2), v in sorted(cnt.items()):
            if s2 % p == 0 or s1 < 0:
                continue
            P = pari(f"x^4 - ({s1})*x^3 + ({s2})*x^2 - ({p*s1})*x + {p*p}")
            if not pari.polisirreducible(P):
                continue
            K = pari.bnfinit(P)
            if int(K.bnf_get_tu()[0]) != 2:
                continue
            Pp = pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")
            e2[2 if int(pari.nfdisc(P)) == int(pari.nfdisc(Pp)) ** 2 else 1] += 1
            tot, loc = local_sums(P, p)
            prod = Fraction(1)
            for t in loc.values():
                prod *= t
            assert tot == prod, (p, s1, s2, tot, loc)
            n2 += 1
            comp2 += len(loc) >= 2
    import genus_three_count as G3
    Wh, Wq = G3.load_or_count()
    n3 = comp3 = 0
    e3 = {1: 0, 2: 0}
    q = 3
    for (s1, s2, s3) in sorted(set(Wh) | set(Wq)):
        if s3 % q == 0 or s1 < 0 or (s1 == 0 and s3 < 0):
            continue
        P = pari(f"x^6 - ({s1})*x^5 + ({s2})*x^4 - ({s3})*x^3 + ({q * s2})*x^2 - ({q * q * s1})*x + {q**3}")
        if not pari.polisirreducible(P) or int(pari.bnfinit(P).bnf_get_tu()[0]) != 2:
            continue
        Pp = pari(f"x^3 - ({s1})*x^2 + ({s2 - 3 * q})*x + ({2 * q * s1 - s3})")
        e3[2 if int(pari.nfdisc(P)) == int(pari.nfdisc(Pp)) ** 2 else 1] += 1
        tot, loc = local_sums(P, q)
        prod = Fraction(1)
        for t in loc.values():
            prod *= t
        assert tot == prod, ((s1, s2, s3), tot, loc)
        n3 += 1
        comp3 += len(loc) >= 2
    sweep = 0
    for p, s1, s2, P in genus_two_weil(17):
        if int(pari.bnfinit(P).bnf_get_tu()[0]) != 2:
            continue
        m = CM(P, p).m
        if m > 30 or int(pari.matsize(pari.factor(m))[0]) < 2:
            continue
        tot, loc = local_sums(P, p)
        prod = Fraction(1)
        for t in loc.values():
            prod *= t
        assert tot == prod and len(loc) >= 2, (p, s1, s2, tot, loc)
        sweep += 1
    print(f"D1 order sum = prod_l Sigma_l: counted data, genus two {n2} and genus three {n3} polynomials (all "
          f"prime-power index); sweep p <= 17 with two primes in m <= 30: {sweep} polynomials")
    # D3
    f20 = pari("x^8-6*x^7+13*x^6-10*x^5+x^4-30*x^3+117*x^2-162*x+81")
    assert pari.nfisisom(f20, pari.polcyclo(20)) != 0
    h = pari("x^4 - 5*x^2 + 5")  # minimal polynomial of 2 cos(2 pi/20)
    assert int(pari.nfdisc(pari.polcyclo(20))) == int(pari.nfdisc(h)) ** 2
    print("D3 AAGG 6.4.2: K = Q(zeta_20), d_K = d_K+^2, so e = 2 = tau_T; genus one: e = 1 = tau_T")
    print(f"   e over our counted data (w_K = 2): genus two {e2}, genus three {e3}")
    ws = set()
    for p, s1, s2, P in genus_two_weil(43):
        Pp = pari(f"x^2 - ({s1})*x + ({s2 - 2 * p})")
        if int(pari.nfdisc(P)) == int(pari.nfdisc(Pp)) ** 2:
            ws.add(int(pari.bnfinit(P).bnf_get_tu()[0]))
    assert 2 not in ws
    print(f"D4 genus two, p <= 43: every ordinary irreducible P with e = 2 has w_K in {sorted(ws)}, never 2")


if __name__ == "__main__":
    main()
