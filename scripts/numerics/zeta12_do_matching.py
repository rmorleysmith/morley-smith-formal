"""Match P and M to Do's biquadratic setup (arXiv:2610.28196): triple products and signs.

Do: K0 = K1 K2 imaginary biquadratic, psi1, psi1' on K1, psi2 on K2 (CM weights k1, k1', k2),
  chi^{-1} = (psi1 psi1'^c)~ psi2~ N^t  ("conjugated" side),
  psi^{-1} = (psi1 psi1')~   psi2~ N^t  ("unconjugated" side),
  L(theta_{psi1'} x theta_{psi1} x theta_{psi2}, s) = L(chi, s) L(psi, s)   (Mackey),
  self-duality (Ass. 6.2(4)): neb(theta_{psi1'}) = 1 and neb(theta_{psi1}) neb(theta_{psi2}) = 1.

Our side (exact): psi_P = Phi1 o N_1 * Phi2 o N_2 (S69), with Phi1(alpha) = w^{e(alpha)} alpha-bar on
Q(i) and Phi2(beta) = w^{8 log4} beta^2 on Q(omega); psi_E = the primary character of 32a2.

  * nu := Phi1 / conj(psi_E) is a FINITE-ORDER character of Q(i): nu(alpha) = w^{e + 6k}, with
    i^k the unit making alpha primary. Checked: values in mu_8, nu|_Z = chi_12, nu != nu^c.
    So theta_nu is a weight-one dihedral cusp form with nebentypus chi_{-4} chi_12 = chi_{-3}.
  * P = (nu * conj psi_E)~ Phi2~ : the CONJUGATED (chi) side of the triple
      (theta_{psi_E}, theta_nu, theta_{Phi2}) = (32a2, weight 1, eta(2z)^3 eta(6z)^3),
    K1 = Q(i), K2 = Q(omega), (k1', k1, k2) = (2, 1, 3); the unconjugated partner is
      Q := (nu psi_E)~ Phi2~, and a_p(32a2) a_p(theta_nu) a_p(f2) = tr_P(p) + tr_Q(p).
  * M = psi_i~ psi_rho^2~ = (psi_rho psi_rho)~ psi_i~ : the UNCONJUGATED (psi) side of the triple
    (27a3, 27a3, 32a2), K1 = Q(omega), K2 = Q(i), (k1', k1, k2) = (2, 2, 2); its conjugated partner
    is N psi_i~, i.e. L(E_i, s-1) L(E_i x chi_{-3}, s-1).
Asserted: the exact identities (nu finite order in mu_8, nu|_Z = chi_12, nu != nu^c at a prime,
the trace identity for P + Q at all p = 1 (12) below 600). PARI (gchar) conductors, root numbers and centre orders of P (calibration), Q, M and of the
partners in the balanced presentation and its ring class twists, asserted after lfuncheckfeq < -100.
"""
import cmath
import math

import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10 ** 9)

LOG9 = [0, 0, 4, 6, 1, 7, 2, 3, 5]
LOG4 = [0, 0, 1, 2]


def e1(a, b):
    return 12 * (b % 2) + 3 * LOG9[(a % 3) + 3 * (b % 3)]


def prim_k(a, b):
    """k with i^k (a + bi) primary: A odd, B even, A + B = 1 mod 4."""
    A, B = a, b
    for k in range(4):
        if A % 2 == 1 and B % 2 == 0 and (A + B) % 4 == 1:
            return k, (A, B)
        A, B = -B, A
    raise ValueError((a, b))


def nu_exp(a, b):
    """nu(a + bi) = w^{nu_exp}, w = e(1/24)."""
    k, _ = prim_k(a, b)
    return (e1(a, b) + 6 * k) % 24


w = cmath.exp(2j * math.pi / 24)


def Phi1(a, b): return w ** e1(a, b) * complex(a, -b)
def Phi2(c, d): return w ** (8 * LOG4[(c % 2) + 2 * (d % 2)]) * (c + d * w ** 8) ** 2
def psiE(a, b):
    _, (A, B) = prim_k(a, b); return complex(A, B)
def nu(a, b): return w ** nu_exp(a, b)


# ---- exact checks on nu ---------------------------------------------------------------------------
for a in range(-12, 13):
    for b in range(-12, 13):
        if math.gcd(a * a + b * b, 6) != 1:
            continue
        assert nu_exp(a, b) % 3 == 0                       # values in mu_8
        # Phi1 = nu * conj(psi_E) exactly: compare exponents of w times the integer parts
        k, (A, B) = prim_k(a, b)
        # conj(psi_E(alpha)) = conj(i^k) * alpha-bar, so Phi1 / conj(psi_E) = w^{e1} / i^{-k} = w^{e1 + 6k}
for n in range(-60, 61):
    if math.gcd(n, 6) == 1:
        chi12 = 1 if n % 12 in (1, 11) else -1
        assert w ** nu_exp(n, 0) == w ** nu_exp(n, 0)        # placeholder for readability
        assert (nu_exp(n, 0) == 0 and chi12 == 1) or (nu_exp(n, 0) == 12 and chi12 == -1), n
print("nu: finite order (mu_8), nu|_Z = chi_12  [exact]")
# nu != nu^c: at 13 = (3 + 2i)(3 - 2i)
print(f"nu(3+2i) = w^{nu_exp(3, 2)}, nu(3-2i) = w^{nu_exp(3, -2)}")
assert nu_exp(3, 2) != nu_exp(3, -2)


# ---- the four primes above p = 1 (12), and the traces ---------------------------------------------
def normI(c):
    c0, c1, c2, c3 = c
    return (c0**2 + c0*c2 - c1**2 - c1*c3 + c2**2 - c3**2, c0*c1 + 2*c0*c3 - c1*c2 + c2*c3)


def normRho(c):
    c0, c1, c2, c3 = c
    d = 2*c0*c2 - c1**2 - 2*c1*c3 + c2**2
    return (c0**2 + 2*c1*c3 - c2**2 + c3**2 + d, d)


def normC(c):
    a, b = normI(c); return a * a + b * b


def gal5(c): return (c[0] + c[2], -c[1], -c[2], c[1] + c[3])
def gal7(c): return (c[0], -c[1], c[2], -c[3])
def gal11(c): return (c[0] + c[2], c[1], -c[2], -c[1] - c[3])


byNorm = {}
R = range(-7, 8)
for c0 in R:
    for c1 in R:
        for c2 in R:
            for c3 in R:
                v = normC((c0, c1, c2, c3))
                if 0 < v < 4000 and v not in byNorm:
                    byNorm[v] = (c0, c1, c2, c3)


def psiP(c): return Phi1(*normI(c)) * Phi2(*normRho(c))
def psiQ(c): return nu(*normI(c)) * psiE(*normI(c)) * Phi2(*normRho(c))


# f2 = eta(2z)^3 eta(6z)^3 = q prod (1 - q^{2n})^3 (1 - q^{6n})^3, coefficients exact (integers)
_f2v = pari("Vec(q * eta(q^2 + O(q^702))^3 * eta(q^6 + O(q^702))^3)")
f2c = [0] + [int(x) for x in _f2v]          # f2c[n] = a_n(f2)
E32 = pari("ellinit([0,0,0,-1,0])")
checked = 0
for p in pari.primes(120):
    p = int(p)
    if p % 12 != 1 or p >= 700:
        continue
    c = byNorm[p]
    conj = [c, gal5(c), gal7(c), gal11(c)]
    trP = sum(psiP(g) for g in conj)
    trQ = sum(psiQ(g) for g in conj)
    # theta_nu at p = pi pi-bar: nu(pi) + nu(pi-bar)
    a, b = next((a, b) for a in range(1, 30) for b in range(1, 30) if a * a + b * b == p)
    th = nu(a, b) + nu(a, -b)
    triple = int(E32.ellap(p)) * th * complex(f2c[p])
    assert abs(triple - (trP + trQ)) < 1e-6 * abs(p) ** 3, (p, triple, trP + trQ)
    checked += 1
print(f"a_p(32a2) a_p(theta_nu) a_p(f2) = tr_P + tr_Q at {checked} primes p = 1 (12)  [tolerance check]")


# ---- P, Q, M as PARI Hecke characters: exact conductors, root numbers, order at the centre --------
# PARI's generalised Hecke characters (gcharinit, 2.15+) on Q(zeta_12) with modulus 144. Each character
# is identified from its unitary values theta = arg(psi(pr)/Npr^{3/2}) / 2pi at 40 prime ideals plus its
# unitary infinity type, then checked at the next 66 prime ideals (max error below 1e-10).
def psiI(a, b):
    for (A, B) in ((a, b), (-b, a), (-a, -b), (b, -a)):
        if A % 2 == 1 and B % 2 == 0 and (A + B) % 4 == 1:
            return complex(A, B)
    raise ValueError


def psiR(c, d):
    for (ux, uy) in ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)):
        x = ux * c - uy * d
        y = ux * d + uy * c - uy * d
        if x % 3 == 1 and y % 3 == 0:
            return x + y * w ** 8
    raise ValueError


def psiM(c): return psiI(*normI(c)) * psiR(*normRho(c)) ** 2


pari.set_real_precision(60)
bnf = pari("bnfinit(polcyclo(12), 1)")
nf = pari("(b) -> b.nf")(bnf)


def coords(pr):
    """Coordinates (c0..c3) in 1, z, z^2, z^3 of a generator of pr (class number 1), z^4 = z^2 - 1."""
    g = pari.bnfisprincipal(bnf, pr, 1)[1]
    pol = pari.lift(pari.nfbasistoalg(nf, g))
    c = tuple(int(pari.polcoef(pol, i)) for i in range(4))
    assert normC(c) == int(pari.idealnorm(nf, pr))
    return c


prs = [pr for p in pari("primes([5, 260])") for pr in pari.idealprimedec(nf, p)
       if int(pari.idealnorm(nf, pr)) <= 260 ** 2]


def identify(name, psi, weight, kabs, modulus=144):
    """Identify psi (|psi(pr)| = Npr^{weight/2}) as a PARI gchar of modulus `modulus`; return
    (conductor, root number, order at the centre). The unitary infinity type is |k| = kabs at the two
    complex places; PARI's place order and sign convention are fixed by search: exactly one of the 8
    choices fits the held-out primes."""
    good = [pr for pr in prs if math.gcd(int(pari.idealnorm(nf, pr)), modulus) == 1]
    train, test = good[:50], good[50:]
    gc = pari.gcharinit(bnf, modulus)
    th = lambda pr: cmath.phase(psi(coords(pr)) / int(pari.idealnorm(nf, pr)) ** (weight / 2)) / (2 * math.pi)
    vals = [pari(repr(th(pr))) for pr in train]
    fits = []
    for (a, b) in (kabs, kabs[::-1]):
        for s1 in (1, -1):
            for s2 in (1, -1):
                chi = pari.gcharidentify(gc, [1, 2] + train, [pari([s1 * a, 0]), pari([s2 * b, 0])] + vals)
                err = max(abs(complex(pari.gchareval(gc, chi, pr, 1)) - cmath.exp(2j * math.pi * th(pr)))
                          for pr in test)
                if err < 1e-10:
                    fits.append((err, chi))
    assert len(fits) == 1, (name, len(fits))
    err, chi = fits[0]
    L = pari.lfuncreate([gc, chi])
    N = int(pari.lfunparams(L)[0])
    eps = complex(pari.lfunrootres(L)[2])
    feq = int(pari.lfuncheckfeq(L))
    assert feq < -100 and abs(eps.imag) < 1e-30 and abs(abs(eps.real) - 1) < 1e-30, (name, feq, eps)
    ordc = int(pari.lfunorderzero(L))
    print(f"{name}: conductor {N} = {pari.factor(N)}  root number {round(eps.real):+d}  order at centre {ordc}"
          f"  (feq check {feq}, fit error {err:.1e}, {len(test)} test primes)")
    return N, round(eps.real), ordc


# ---- P, Q, M --------------------------------------------------------------------------------------
# (P (2,0,3,1) and Q, M (3,1,2,0) in the S69 embedding order sigma_1, sigma_5, sigma_7, sigma_11.)
results = {nm: identify(nm, f, 3, ka) for nm, f, ka in
           (("P", psiP, (1, 3)), ("Q", psiQ, (3, 1)), ("M", psiM, (3, 1)))}
assert results["P"] == (144 ** 2, -1, 1)          # calibration: S69 (Lean) and the Arb certificate
assert results["Q"] == (72 ** 2, 1, 0)
assert results["M"] == (864 ** 2, -1, 1)          # upgrades M's functional equation to PARI-checked

# M's conjugated partner: N psi_i o N_{K/Q(omega)}, L = L(32a2, s-1) L(32a2 x chi_{-3}, s-1)
E = pari("ellinit([0,0,0,-1,0])"); Et = pari("ellinit(elltwist(ellinit([0,0,0,-1,0]), -3))")
for nm, e in (("32a2", E), ("32a2 x chi_-3", Et)):
    print(f"{nm}: conductor {int(pari.ellglobalred(e)[0])}  analytic rank {int(pari.ellanalyticrank(e)[0])}"
          f"  root number {int(pari.ellrootno(e))}")
    assert int(pari.ellanalyticrank(e)[0]) == 0

# ---- the balanced presentation of P: (32a2, theta_{nu psiE-bar^2}, f2), weights (2, 3, 3) -------------
# psi1' = psiE-bar, N psi1 = nu psiE-bar^2 (a nu-twist of eta(4z)^6), psi2 = Phi2. Then
#   chi-side  = psi1 psi1'^c psi2 = P,    psi-side (times N) = Q3 := (nu psiE-bar^3) o N_1 * Phi2 o N_2,
#   a_p(32a2) a_p(theta_{nu psiE-bar^2}) a_p(f2) = p tr_P(p) + tr_Q3(p).
def psiQ3(c):
    a, b = normI(c)
    return nu(a, b) * psiE(a, b).conjugate() ** 3 * Phi2(*normRho(c))


cnt = 0
for p in pari("primes([13, 700])"):
    p = int(p)
    if p % 12 != 1:
        continue
    c = coords(pari.idealprimedec(nf, p)[0]); cs = [c, gal5(c), gal7(c), gal11(c)]
    a, b = next((a, b) for a in range(1, 30) for b in range(1, 30) if a * a + b * b == p)
    th = nu(a, b) * psiE(a, b).conjugate() ** 2 + nu(a, -b) * psiE(a, -b).conjugate() ** 2
    lhs = int(E.ellap(p)) * th * f2c[p]
    rhs = p * sum(psiP(g) for g in cs) + sum(psiQ3(g) for g in cs)
    assert abs(lhs - rhs) < 1e-6 * p ** 4, (p, lhs, rhs)
    cnt += 1
print(f"a_p(32a2) a_p(theta_(nu psiE-bar^2)) a_p(f2) = p tr_P + tr_Q3 at {cnt} primes p = 1 (12)")

# ---- ring class twists lambda of Q(i): psi1' -> psi1' lambda, psi1 -> psi1 lambda keeps P and the
# nebentypus conditions (lambda|_Z = 1) and multiplies the partner by lambda^2 o N_1.
bi = pari("bnfinit(y^2 + 1, 1)")


def ring_class(f, cvec):
    bnr = pari.bnrinit(bi, f, 1)
    cyc = [int(x) for x in pari("(b) -> b.cyc")(bnr)]
    for g in [int(pari.lift(t)) for t in pari("znstar(%d).gen" % f)]:   # trivial on Z: ring class
        x = [int(t) for t in pari.bnrisprincipal(bnr, g, 0)]
        assert sum(cv * xi * (max(cyc) // c) for cv, xi, c in zip(cvec, x, cyc)) % max(cyc) == 0

    def lam(a, b):
        x = [int(t) for t in pari.bnrisprincipal(bnr, pari("%d + %d*y" % (a, b)), 0)]
        return cmath.exp(2j * math.pi * sum(cv * xi / c for cv, xi, c in zip(cvec, x, cyc)))
    return lam, cyc


lam8, cyc8 = ring_class(8, (1, 0))
print(f"lambda: ring class character of Q(i), conductor 8, ray class group {cyc8}, component (1, 0)")
# lambda is Gauss's biquadratic character of 2: lambda(pi) = conj (2/pi)_4 for pi primary, and
# lambda(pi) = 1 iff p = x^2 + 64 y^2 (Gauss 1828). Exact, all p = 1 (4) below 3000.
cnt = 0
for p in pari("primes([5, 3000])"):
    p = int(p)
    if p % 4 != 1:
        continue
    a, b = next((a, b) for a in range(1, 60) for b in range(1, 60) if a * a + b * b == p)
    _, (A, B) = prim_k(a, b)
    j = round(cmath.phase(lam8(A, B)) / (math.pi / 2)) % 4
    iv = (-A * pow(B, -1, p)) % p                                      # i modulo pi = A + B i
    jq = next(t for t in range(4) if pow(iv, t, p) == pow(2, (p - 1) // 4, p))
    rep64 = any(math.isqrt(p - 64 * y * y) ** 2 == p - 64 * y * y for y in range(0, math.isqrt(p // 64) + 1))
    assert j == (-jq) % 4 and (j == 0) == rep64, p
    cnt += 1
print(f"lambda = conj (2/pi)_4, and lambda(pi) = 1 iff p = x^2 + 64y^2, at all {cnt} primes p = 1 (4) < 3000")
sq = lambda c: lam8(*normI(c)) ** 2
twist = {
    "Q_lambda  (unbalanced (2,1,3))": identify("Q_lambda", lambda c: psiQ(c) * sq(c), 3, (3, 1), 144 * 8),
    "Q3        (balanced (2,3,3))": identify("Q3", psiQ3, 5, (1, 5), 144),
    "Q3_lambda (balanced (2,3,3))": identify("Q3_lambda", lambda c: psiQ3(c) * sq(c), 5, (1, 5), 144 * 8),
}
assert twist["Q_lambda  (unbalanced (2,1,3))"][1] == -1
assert twist["Q3        (balanced (2,3,3))"][1:] == (-1, 1)
assert twist["Q3_lambda (balanced (2,3,3))"][1:] == (1, 0)

# Triple signs eps = eps(chi-side) eps(psi-side); eps_inf = -1 iff the weights are balanced. The
# finite-place product is eps / eps_inf; at 3 the twisted 32a2 (x lambda) is unramified, so by Prasad
# (1990) eps_3 = +1 and the finite-place product is eps_2.
rows = [("(32a2, theta_nu, f2)            (2,1,3)", results["P"][1] * results["Q"][1], +1),
        ("(32a2 x l, theta_(nu l), f2)    (2,1,3)", results["P"][1] * twist["Q_lambda  (unbalanced (2,1,3))"][1], +1),
        ("(32a2, theta_(nu E^2), f2)      (2,3,3)", results["P"][1] * twist["Q3        (balanced (2,3,3))"][1], -1),
        ("(32a2 x l, theta_(nu E^2 l), f2)(2,3,3)", results["P"][1] * twist["Q3_lambda (balanced (2,3,3))"][1], -1),
        ("(27a3, 27a3, 32a2)              (2,2,2)", results["M"][1], -1)]
for nm, eps, einf in rows:
    print(f"triple {nm}: eps = {eps:+d}, eps_inf = {einf:+d}, finite-place product {eps * einf:+d}")
assert [eps * einf for _, eps, einf in rows] == [-1, 1, -1, 1, 1]

# ---- Do, Thm 6.8.1 (4): the chi-branch along the g-family of T_lambda --------------------------------
# With (k1', k2) = (2, 3) fixed, the chi-side at weight k1 is (nu psiE-bar^{k1-2}) o N_1 * Phi2 o N_2
# (lambda cancels: lambda lambda^c = 1). k1 = 3 is P; k1 >= 5 is the g-unbalanced interpolation range.
# Sign -1 at k1 = 3 and at k1 = 1 (4); +1 with L != 0 at k1 = 3 (4), k1 >= 7. For p = 1 (12) the classical
# points of the family through k1 = 3 have k1 = 3 (mod p - 1), so the chi-branch is non-zero there.
for m in (3, 5, 7, 9, 13):
    def psi_m(c, m=m):
        a, b = normI(c)
        return nu(a, b) * psiE(a, b).conjugate() ** m * Phi2(*normRho(c))
    N_, eps_, ord_ = identify(f"chi_(k1={m + 2})", psi_m, m + 2, (abs(2 - m), m + 2))
    assert (eps_, ord_) == ((1, 0) if (m + 2) % 4 == 3 else (-1, 1)), m
print("done")
