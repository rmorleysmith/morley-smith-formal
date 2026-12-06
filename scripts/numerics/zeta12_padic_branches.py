"""The p-adic side of the Do matching (CS-PADIC): the two Katz branches of T_lambda at l = p + 2, p = 13.

Setting (CS-DO-MATCHING section 3.1). T_lambda = (E256, g_3, f_2), weights (2, 3, 3). Along the Hida family
g_l = theta_{nu psiE-bar^{l-1} lambda} (weight l), Do's Prop. 6.6.6 factors (L_p^g)^2 as a product of two
anticyclotomic Katz p-adic L-functions over K0 = Q(zeta_12). At a classical point l they interpolate
  chi-branch  chi_l = (nu psiE-bar^{l-2})~ Phi2~             (weight l,     CM period power 2(l-2)),
  psi-branch  psi_l = (nu psiE-bar^{l}  lambda^2)~ Phi2~     (weight l + 2, CM period power 2l).
Each L(chi_l) is a Rankin-Selberg L(theta_phi x f_2) with dominant CM form theta_phi, phi = nu psiE-bar^n
on Q(i) (n = l - 2, resp. n = l with lambda^2), and Shimura's theorem divides by <theta_phi, theta_phi>,
i.e. by A(n) := L(phi^{1-c}, 1) (analytic normalisation), phi^{1-c} the unitary anticyclotomic character.

Asserted (PARI gchar L-values at 150 digits, lfuncheckfeq < -100 on every L-function used; a fit counts
when the rational has denominator < 10^40 and agrees to 10^-120):
  1. r(l) := L(chi_l, 1/2) / A(l - 2) and L(psi_l, 1/2) / A(l) are rational, for l = 7, 11, 15, 27;
  2. A(n + 2) / A(n) = rational * (varpi^2 / pi)^2 along n = 5, 7, ..., with varpi = Gamma(1/4)^2/(2 sqrt(2 pi));
     so A(n) = kappa * (varpi^2/pi)^n * H(n) with H rational, H(5) = 1, kappa one fixed constant;
     calibration without nu: L((psiE-bar/psiE)^5, 1) = varpi^10 / (120 pi^4) exactly;
  3. the normalised branch values N_chi(l) = r_chi(l) H(l - 2), N_psi(l) = r_psi(l) H(l): at l = 15 both
     are 13-adic units (N_chi(15) = 1/2835, N_psi(15) = 289/430080); the large primes of the
     Rankin-Selberg ratios cancel against those of H;
  4. Katz's Gamma factor Gamma_Sigma(l) (Do Thm 6.6.4 with k = 1; units at l = 15):
       chi: Gamma((l-3)/2) Gamma((l+1)/2),   psi: Gamma((l-1)/2) Gamma((l+3)/2).
     At l = 27 (= 15 + (p - 1)), N(27) has exactly one 13 in its denominator on each branch, cancelled by
     the 13 in Gamma_Sigma(27), so v13(N Gamma_Sigma) = 0 at l = 15 and 27; and the ratio
     (N Gamma_Sigma)(27) / (N Gamma_Sigma)(15) = 10 mod 13 on BOTH branches (one common period factor,
     as Katz's (Omega_p/Omega_infinity)^{24} predicts; 10 = 6^2, 6 = (3 - 2i) mod (3 + 2i));
  4b. the constant: A(5) pi^4 / varpi^10 = sqrt(2) / (405 * 3^(1/4)) (its 4th power fits 4/(3^17 5^4));
     the g-adjoint has conductor (12), so Do's Lemma 6.6.2(i) fails as stated (see CS-PADIC section 5);
  5. Euler factors at 13 (exact, in Q(zeta_24)): the valuations of chi_15, psi_15 at the four primes
     above 13 are {0, 2, 13, 15} and {0, 2, 15, 17}; none equals the central shift (8, resp. 9) or its
     neighbours, so no Euler factor at 13 is exceptional.
"""
import cmath
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
src = (HERE / "zeta12_do_matching.py").read_text()
src = src[:src.index("# ---- P, Q, M ----")].replace(
    "pari.set_real_precision(60)", 'pari.set_real_precision(150); pari("default(realbitprecision, 520)")')
exec(src)

LS = [int(a) for a in sys.argv[1:]] or [7, 11, 15, 27]
bi = pari("bnfinit(y^2 + 1, 1)")
nfI = pari("(b) -> b.nf")(bi)
BNR8 = pari.bnrinit(bi, 8, 1)
cyc8 = [int(x) for x in pari("(b) -> b.cyc")(BNR8)]


def lam_exp(a, b):
    """lambda(a + bi) = w^(lam_exp), lambda the ring class character of conductor 8 (CS-DO-MATCHING 3.1)."""
    x = [int(u) for u in pari.bnrisprincipal(BNR8, pari("%d + %d*y" % (a, b)), 0)]
    fr = sum(cv * xi / c for cv, xi, c in zip((1, 0), x, cyc8)) % 1
    k = round(fr * 4)
    assert abs(fr * 4 - k) < 1e-9
    return 6 * k


def lam8(a, b): return w ** lam_exp(a, b)


def fit_gchar(bnfx, primes, gen, psi, weight, kabs_list, moduli):
    """Identify psi (weight `weight`) as a PARI gchar; returns the L-function after an feq check."""
    for mod in moduli:
        good = [pr for pr in primes if math.gcd(int(pari.idealnorm(bnfx, pr)), mod) == 1]
        train, test = good[:60], good[60:]
        th = lambda pr: cmath.phase(psi(gen(pr)) / int(pari.idealnorm(bnfx, pr)) ** (weight / 2)) / (2 * math.pi)
        vals = [pari(repr(th(pr))) for pr in train]
        gc = pari.gcharinit(bnfx, mod)
        for kab in kabs_list:
            for sg in kab:
                try:
                    chi = pari.gcharidentify(gc, list(range(1, len(sg) + 1)) + train, [pari([s, 0]) for s in sg] + vals)
                except cypari2.PariError:
                    continue
                err = max(abs(complex(pari.gchareval(gc, chi, pr, 1)) - cmath.exp(2j * math.pi * th(pr))) for pr in test)
                if err < 1e-10:
                    L = pari.lfuncreate([gc, chi])
                    assert int(pari.lfuncheckfeq(L)) < -100
                    return L
    raise ValueError("no fit")


def signs2(a, b): return [(s1 * a, s2 * b) for s1 in (1, -1) for s2 in (1, -1)]


def L_branch(l, branch):
    n = l - 2 if branch == "chi" else l
    def f(c):
        a, b = normI(c)
        v = nu(a, b) * psiE(a, b).conjugate() ** n * Phi2(*normRho(c))
        return v * lam8(a, b) ** 2 if branch == "psi" else v
    wt = l if branch == "chi" else l + 2
    ka = (abs(wt - 2 - 2), wt) if branch == "chi" else (abs(2 - l), l + 2)
    L = fit_gchar(nf, prs, coords, f, wt, [signs2(*ka), signs2(*ka[::-1])], [144 if branch == "chi" else 1152])
    assert round(float(pari.real(pari.lfunrootres(L)[2]))) == 1
    return pari.real(pari("(L) -> lfun(L, 1/2)")(L))


prsI = [pr for p in pari("primes([5, 3000])") for pr in pari.idealprimedec(nfI, p) if int(pari.idealnorm(nfI, pr)) <= 3000]


def genI(pr):
    g = pari.bnfisprincipal(bi, pr, 1)[1]
    pol = pari.lift(pari.nfbasistoalg(nfI, g))
    return int(pari.polcoef(pol, 0)), int(pari.polcoef(pol, 1))


def A_adj(n, with_nu=True):
    """L(phi^{1-c}, 1), phi = nu psiE-bar^n on Q(i) (unitary, infinity type 2n)."""
    def phi(a, b): return (nu(a, b) if with_nu else 1) * psiE(a, b).conjugate() ** n
    L = fit_gchar(bi, prsI, genI, lambda ab: phi(*ab) / phi(ab[0], -ab[1]), 0, [[(2 * n,), (-2 * n,)]], [48])
    return pari.real(pari("(L) -> lfun(L, 1)")(L))


def rat(x):
    q = pari.bestappr(x, 10 ** 40)
    assert abs(x - q) < pari("10^-120"), x
    return q


varpi = pari("gamma(1/4)^2/(2*sqrt(2*Pi))")
step = varpi ** 2 / pari("Pi")
assert rat(A_adj(5, with_nu=False) / step ** 5 / pari("Pi")) == pari("1/120")
print("calibration: L((psiE-bar/psiE)^5, 1) = varpi^10/(120 pi^4)")

A = {}
for l in LS:
    for n in (l - 2, l):
        if n not in A:
            A[n] = A_adj(n)
ns = sorted(A)
H = {5: pari(1)}
assert ns[0] == 5
for n in ns[1:]:
    prev = max(m for m in H if m < n)
    H[n] = H[prev] * rat(A[n] / A[prev] / step ** (n - prev))
print("H(n) =", {n: str(H[n]) for n in ns})
# the constant: x5 := A(5) pi^4 / varpi^10 has x5^4 = 4/(3^17 5^4), i.e. x5 = sqrt(2) / (405 * 3^(1/4)), a 13-unit
x5 = A[5] * pari("Pi") ** 4 / varpi ** 10
assert rat(x5 ** 4) == pari("4/(3^17*5^4)")
print("A(5) pi^4 / varpi^10 = sqrt(2) / (405 * 3^(1/4))  [x^4 rational, exact fit]")

# Lemma 6.6.2 data: the g-adjoint xi^{1-c}, xi = nu psiE-bar^{l-1} lambda, has conductor (12) (norm 144) at l = 3, 15
for l in (3, 15):
    def xi(a, b, n=l - 1): return nu(a, b) * psiE(a, b).conjugate() ** n * lam8(a, b)
    Lg = fit_gchar(bi, prsI, genI, lambda ab: xi(*ab) / xi(ab[0], -ab[1]), 0, [[(2 * (l - 1),), (-2 * (l - 1),)]], [48, 96, 192])
    assert int(pari.lfunparams(Lg)[0]) == 576
print("g-adjoint conductor (12) at l = 3 and 15: ramified 2 and inert 3, so Do's Lemma 6.6.2(i) fails as stated")


def v13(q): return int(pari.valuation(q, 13))


N = {}
for l in LS:
    for br in ("chi", "psi"):
        n = l - 2 if br == "chi" else l
        r = rat(L_branch(l, br) / A[n])
        N[(br, l)] = r * H[n]
        g = (math.factorial((l - 5) // 2) * math.factorial((l - 1) // 2) if br == "chi"
             else math.factorial((l - 3) // 2) * math.factorial((l + 1) // 2))
        print(f"l = {l} {br}: L/A = {r}; N = {N[(br, l)]} = {pari.factor(N[(br, l)])}; v13(N) = {v13(N[(br, l)])};"
              f" v13(N Gamma_Sigma) = {v13(N[(br, l)] * g)}", flush=True)
        N[(br, l, "G")] = N[(br, l)] * g
assert N[("chi", 15)] == pari("1/2835") and N[("psi", 15)] == pari("289/430080")
if 27 in LS:
    for br in ("chi", "psi"):
        a, b = N[(br, 15, "G")], N[(br, 27, "G")]
        q = b / a
        ratio = pari("Mod(%s, 13) / Mod(%s, 13)" % (pari.numerator(q), pari.denominator(q)))
        print(f"l = 15 -> 27, {br}: v13(N Gamma) = {v13(a)}, {v13(b)}; ratio = {ratio}")
        assert v13(a) == 0 and v13(b) == 0 and ratio == pari("Mod(10, 13)")
# ---- 5. Euler factors at 13, exactly in Q(zeta_24) --------------------------------------------------
nf24 = pari.nfinit(pari.polcyclo(24))
pr24 = pari.idealprimedec(nf24, 13)
X = pari("Mod(x, polcyclo(24))")


def exact(c, n, with_lam):
    a, b = normI(c)
    _, (Ag, Bg) = prim_k(a, b)
    cc, dd = normRho(c)
    e = nu_exp(a, b) + 8 * LOG4[(cc % 2) + 2 * (dd % 2)] + (2 * lam_exp(a, b) if with_lam else 0)
    return pari.lift(X ** (e % 24) * (int(Ag) - int(Bg) * X ** 6) ** n * (int(cc) + int(dd) * X ** 8) ** 2)


for br, n, wl, expect, centre in (("chi", 13, False, [0, 2, 13, 15], 8), ("psi", 15, True, [0, 2, 15, 17], 9)):
    for pr in pari.idealprimedec(nf, 13):
        v = exact(coords(pr), n, wl)
        vals = sorted(int(pari.nfeltval(nf24, v, P)) for P in pr24)
        assert vals == expect, (br, vals)
        assert not set(vals) & {centre - 1, centre, centre + 1}
    print(f"{br}_15 at the primes above 13: valuations {expect}, central shift {centre}: no exceptional Euler factor")
print("done")
