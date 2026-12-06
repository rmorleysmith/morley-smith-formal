"""S68 C2d: the root number of the piece P of C12: y^12 = x(1-x)^2, from Tate's local constants.
This replaces PARI's lfunrootres value (zeta12_fermat_quotients.py --signs) by a derivation.

Set-up (docs/CS-GKS-TRIPLE.md, section C2d).
- K = Q(zeta_12) has class number 1 (bnfinit; certified with bnfcertify). O_K = Z[zeta], with
  zeta = x mod Phi_12. P is the 4-dimensional piece of wedge^3 H^1(C12) on the Galois orbit of the
  triple (1, 2, 9). L(P, s) = L(psi, s) with psi the Hecke character of K given on primes
  pp = (p, zeta - z), p = 1 mod 12, z = g^{(p-1)/12}, by our own Jacobi sums
      psi(pp) = alpha_1 alpha_2 alpha_9,   alpha_u = -J(chi^u, chi^{2u}),   chi(g) = zeta.
- Step 1 (fit). With pp = (pi) and sigma_t: zeta -> zeta^t:
  - the infinity type is the valuation vector m_t = v_{sigma_t pp}(psi(pp)), t = 1, 5, 7, 11;
  - the finite part is chi_f(pi) = psi(pp) / prod_t sigma_t(pi)^{m_t}, a 12th root of unity.
  We read chi_f off at every prime p < 1200 and on the units zeta, zeta - 1 (chi_f(eps) =
  prod sigma_t(eps)^{-m_t}). We then find every character of (O/12)^x through which these values
  factor. The search covers all of (O/12)^x by brute force.
- Step 2 (conductor). ff is the smallest pp2^a pp3^b with chi_f trivial on 1 + ff.
- Step 3 (Tate). Pick gamma with (gamma) = ff dd, dd the different. Then
      W(psi) = W_inf * chi_u(gamma)^{e} * tau_e / sqrt(N ff),
      tau_e = sum_{x in (O/ff)^x} chi_f(x)^e exp(2 pi i Tr(x / gamma)),
      W_inf = prod over complex places of i^{e' |l_v|},   l_v = m_t - m_{-t}.
  Here chi_u(z) = prod_t (sigma_t z / |sigma_t z|)^{m_t} is the unitary infinity part. The product
  does not depend on gamma: replacing gamma by gamma eps multiplies tau_e by chi_f(eps)^e, and
  chi_u(eps)^e cancels it (asserted below for eps = zeta, zeta - 1, -1). The signs e, e' = +-1 fix
  the convention (chi or chi-bar, i or -i); they are calibrated on test characters, with PARI as a
  printed cross-check only (--pari).
  Ind_K^Q psi has the same root number as psi (the lambda-factor of K/Q is 1). So W(P) = W(psi).
- For P: ff = pp2^2 pp3 = (2) pp3, ff dd = (12), gamma = 12 (rational and positive, so
  chi_u(gamma) = 1), tau = -12 for both e, sum |l_v| = 1 + 3 = 4, so W_inf = 1 for both e'.
  Hence W(P) = -1 whatever the convention. Splitting by the idempotents 3, -2 of O/ff gives
  tau = tau_2 tau_3 with tau_2 = 4, tau_3 = -3: W_2 = +1, W_3 = -1, W_inf = +1. For these additive
  characters the sign sits at 3. There chi_f is tame (conductor exponent 1) and quartic on
  (O/pp3)^x = F_9^x, trivial on F_3^x. The additive character x -> e(-Tr(x/6)) is
  x -> e(Tr_{F_9/F_3}(2x)/3), since Tr_{K/Q} = 2 Tr_{F_9/F_3} mod pp3. So tau_3 = -3 is a pure
  Gauss sum and agrees with Stickelberger's evaluation (Berndt-Evans-Williams, Thm 11.6.3):
  3 = -1 mod 4 gives g = (-1)^{0 + (3+1)/4} sqrt 9 = -3. At 2, chi_f is wild (conductor
  exponent 2) of order 6 on (O/2)^x, and tau_2 = 4.
- Calibration. The same pipeline on six further Jacobi-sum characters (the (3,0) triple of C12,
  alpha_1, alpha_2, alpha_3, the (1,3,8) orbit of C^12_(1,1), the psi_rho^3 orbit of C^12_(1,4))
  agrees with PARI's lfunrootres in all four conventions (--pari). Every test value is real, so the
  tests do not separate the conventions; W(P) does not depend on them.

Lean: TauTrack/Zeta12/RootNumberLocal.lean proves the local Gauss sums tau_2 = 4, tau_3 = -3,
tau = -12 (also for chi-bar), and that chi_f is the unique character with the forced unit values
and conductor pp2^2 at 2; the tables there are checked against the fitted chi_f below.
TauTrack/Zeta12/JacobiHecke.lean checks the Jacobi sums against chi_f(pi) pi^T at the split primes
p < 300 (data: zeta12_jacobi_hecke.py), and TauTrack/Zeta12/TateGlobal.lean assembles Tate's formula
(W = -1 over C in every convention).

Exact: Z[zeta_L] group-ring sums reduced mod Phi_L. Floats only in the --pari cross-check.
Run: python3 scripts/numerics/zeta12_root_number_local.py [--pari]
"""
import importlib.util
import itertools
import os
import sys
from fractions import Fraction as Fr
from math import gcd, lcm

import cypari2
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('fq', os.path.join(HERE, 'zeta12_fermat_quotients.py'))
fq = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fq)

pari = cypari2.Pari()
pari.allocatemem(3 * 10**9)
bnf = pari.bnfinit(pari('polcyclo(12)'), 1)
assert int(pari('(b)->b.no')(bnf)) == 1 and int(pari.bnfcertify(bnf)) == 1
PHI = 'polcyclo(12)'
T_PLACES = (1, 5, 7, 11)


def alg(cf):
    return pari(f'Mod({cf[0]}+{cf[1]}*x+{cf[2]}*x^2+{cf[3]}*x^3,{PHI})')


def sig(t, a):
    return pari(f'Mod(subst(lift({a}),x,x^{t}),{PHI})')


def root_exp(u):
    for k in range(12):
        if u == pari(f'Mod(x^{k},{PHI})'):
            return k
    return None


p2 = pari.idealprimedec(bnf, 2)[0]
p3 = pari.idealprimedec(bnf, 3)[0]
assert (len(pari.idealprimedec(bnf, 2)), int(p2[2]), int(p2[3])) == (1, 2, 2)   # (2) = pp2^2, N = 4
assert (len(pari.idealprimedec(bnf, 3)), int(p3[2]), int(p3[3])) == (1, 2, 2)   # (3) = pp3^2, N = 9
DIFF = pari.idealhnf(bnf, pari('(b)->b.nf.diff')(bnf))
assert DIFF == pari.idealmul(bnf, pari.idealpow(bnf, p2, 2), p3)                   # dd = pp2^2 pp3

# ---- (O/12)^x once: discrete logs, valuations of x - 1, x as an algebra element ----------------
BID = pari.idealstar(bnf, 12, 2)
CYC = [int(c) for c in pari('(b)->b.cyc')(BID)]
D = lcm(*CYC)
UNITS = []
for cf in itertools.product(range(12), repeat=4):
    x = alg(cf)
    lx = pari.lift(x)
    if pari.idealval(bnf, lx, p2) == 0 and pari.idealval(bnf, lx, p3) == 0:
        y = pari.lift(x - 1)
        v2 = 4 if y == 0 else min(4, int(pari.idealval(bnf, y, p2)))
        v3 = 2 if y == 0 else min(2, int(pari.idealval(bnf, y, p3)))
        UNITS.append((x, [int(v) for v in pari.ideallog(bnf, x, BID)], v2, v3))
assert len(UNITS) == int(np.prod(CYC)) == 13824
LOGS = np.array([u[1] for u in UNITS], dtype=np.int64)


def fit(a, b, T, primes=range(13, 1200)):
    """Infinity type m and every finite part chi_f mod 12 matching psi = prod_{u in T} alpha_u."""
    U, _ = fq.chars(a, b)
    rows, ms = [], set()
    for p in primes:
        if p % 12 != 1 or not pari.isprime(p):
            continue
        al = fq.alphas(p, a, b, U)
        prod = [1, 0, 0, 0]
        for u in T:
            prod = fq.zmul(prod, al[u])
        alpha = alg(prod)
        g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fq.prime_set(p - 1)))
        zt = pow(g, (p - 1) // 12, p)
        dec = pari.idealprimedec(bnf, p)
        above = {t: next(P_ for P_ in dec if pari.idealval(bnf, pari(f'x-{pow(zt, t, p)}'), P_) > 0)
                 for t in T_PLACES}
        pi = pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, above[1])[1])
        m = tuple(int(pari.idealval(bnf, pari.lift(alpha), above[t])) for t in T_PLACES)
        ms.add(m)
        den = pari(f'Mod(1,{PHI})')
        for t, mt in zip(T_PLACES, m):
            den *= sig(t, pi) ** mt
        k = root_exp(alpha / den)
        assert k is not None
        rows.append((pi, k))
    assert len(ms) == 1
    m = dict(zip(T_PLACES, ms.pop()))
    cons = []
    for eps in (pari(f'Mod(x,{PHI})'), pari(f'Mod(x-1,{PHI})'), pari(f'Mod(-1,{PHI})')):
        v = pari(f'Mod(1,{PHI})')
        for t in T_PLACES:
            v *= sig(t, eps) ** (-m[t])
        cons.append((eps, root_exp(v)))
    cons += rows
    L = np.array([[int(v) for v in pari.ideallog(bnf, e, BID)] for e, _ in cons], dtype=np.int64)
    K = np.array([2 * k for _, k in cons], dtype=np.int64) * (D // 24)    # zeta_12^k = zeta_D^{.}
    allc = np.array(list(itertools.product(*[range(d) for d in CYC])), dtype=np.int64)
    W = (allc * (D // np.array(CYC))) @ L.T % D                           # exponents of zeta_D
    sols = allc[(W == K[None, :] % D).all(axis=1)]
    return m, [tuple(int(c) for c in s) for s in sols]


def chi_exps(c):
    """chi_f(x) = zeta_D^{e(x)} on all of (O/12)^x."""
    return (LOGS @ (np.array(c) * (D // np.array(CYC)))) % D


def conductor(e):
    ok = [(a2, a3) for a2 in range(5) for a3 in range(3)
          if all(e[i] == 0 for i, u in enumerate(UNITS) if u[2] >= a2 and u[3] >= a3)]
    a2, a3 = min(ok, key=lambda t: 4 ** t[0] * 9 ** t[1])
    assert all(t[0] >= a2 and t[1] >= a3 for t in ok)                     # a unique minimum
    return a2, a3


def cyclo_reduce(counts, L):
    """sum_k counts[k] zeta_L^k as coefficients in the power basis of Q(zeta_L) (exact)."""
    phi = [int(c) for c in reversed(list(pari.Vec(pari.polcyclo(L))))]
    poly = list(counts)
    for k in range(len(poly) - 1, len(phi) - 2, -1):
        c = poly[k]
        if c:
            for j, pc in enumerate(phi):
                poly[k - len(phi) + 1 + j] -= c * pc
    return poly[:len(phi) - 1]


def gauss_sum(e, a2, a3, gamma, sgn):
    """tau_e = sum over (O/ff)^x of chi_f(x)^sgn exp(2 pi i Tr(x/gamma)), exact in Z[zeta_L]."""
    trs = []
    for (x, _, _, _) in UNITS:
        q = Fr(str(pari.nfelttrace(bnf, pari.lift(x / gamma))))
        trs.append(q)
    L = lcm(D, *[q.denominator for q in trs])
    counts = [0] * L
    for ei, q in zip(e, trs):
        counts[(sgn * int(ei) * (L // D) + q.numerator * (L // q.denominator)) % L] += 1
    fibre = sum(1 for u in UNITS if u[2] >= a2 and u[3] >= a3)
    red = cyclo_reduce(counts, L)
    assert all(r % fibre == 0 for r in red)
    return [r // fibre for r in red], L


def analyse(a, b, T, label):
    m, sols = fit(a, b, T)
    assert len(sols) == 1, sols
    e = chi_exps(sols[0])
    a2, a3 = conductor(e)
    ff = pari.idealmul(bnf, pari.idealpow(bnf, p2, a2), pari.idealpow(bnf, p3, a3))
    Nf = 4 ** a2 * 9 ** a3
    fd = pari.idealmul(bnf, ff, DIFF)
    gens = pari.bnfisprincipal(bnf, fd)
    gamma = pari.nfbasistoalg(bnf, gens[1])
    for n in (1, 2, 3, 4, 6, 8, 12, 16, 18, 24, 36, 48, 72, 144):           # prefer a rational gamma
        if pari.idealhnf(bnf, n) == fd:
            gamma = pari(f'Mod({n},{PHI})')
    ell = [m[1] - m[11], m[5] - m[7]]
    taus = {s: gauss_sum(e, a2, a3, gamma, s) for s in (1, -1)}
    print(f'{label}: infinity type m = {tuple(m[t] for t in T_PLACES)}, l = {ell}, '
          f'chi_f = {sols[0]} on (O/12)^x = {CYC}, ff = pp2^{a2} pp3^{a3} (N = {Nf}), '
          f'gamma = {pari.lift(gamma)}')
    for s, (tau, L) in taus.items():
        print(f'   tau_(e={s:+d}) = {tau} in Z[zeta_{L}]')
    return dict(m=m, ell=ell, e=e, a2=a2, a3=a3, Nf=Nf, gamma=gamma, taus=taus, c=sols[0])


# ---- the piece P ----------------------------------------------------------------------------
P = analyse(1, 2, (1, 2, 9), 'P = C^12_(1,2), orbit of (1,2,9)')
assert tuple(P['m'][t] for t in T_PLACES) == (2, 0, 3, 1)
assert (P['a2'], P['a3']) == (2, 1) and P['Nf'] == 144
assert P['gamma'] == pari(f'Mod(12,{PHI})')                       # ff dd = (12)
for s in (1, -1):
    tau, L = P['taus'][s]
    assert tau == [-12] + [0] * (len(tau) - 1)                     # tau = -12 exactly
assert sum(abs(l) for l in P['ell']) == 4                          # W_inf = i^{+-4} = 1
print('W(P) = W_inf * chi_u(12) * tau / sqrt(144) = 1 * 1 * (-12) / 12 = -1, for every convention')

# ---- local factors at 2 and 3 for P ---------------------------------------------------------
# ff = (2) pp3 and 3 + (-2) = 1 with 3 in pp3, -2 in (2): the idempotent splitting gives
# tau = tau_2 tau_3, tau_2 = sum_{x in (O/2)^x} chi_2(x) e(Tr(x/4)), tau_3 = sum_{x in (O/pp3)^x}
# chi_3(x) e(-Tr(x/6)), with chi_2, chi_3 the restrictions of chi_f (x = 1 at the other place).
# W_2 = tau_2 / 4 and W_3 = tau_3 / 3 are Tate's local constants for these additive characters.


def local_sum(e, keep, scale, fib):
    L = lcm(D, scale.denominator)
    counts = [0] * L
    for ei, u in zip(e, UNITS):
        if keep(u):
            q = Fr(str(pari.nfelttrace(bnf, pari.lift(u[0])))) * scale
            counts[(int(ei) * (L // D) + q.numerator * (L // q.denominator)) % L] += 1
    red = cyclo_reduce(counts, L)
    assert all(r % fib == 0 for r in red)
    return [r // fib for r in red], L


fib2 = sum(1 for u in UNITS if u[2] >= 2 and u[3] >= 1)         # #{x = 1 mod ff}
tau2, L2 = local_sum(P['e'], lambda u: u[3] >= 1, Fr(1, 4), fib2)
tau3, L3 = local_sum(P['e'], lambda u: u[2] >= 2, Fr(-1, 6), fib2)
print(f'P local: tau_2 = {tau2} in Z[zeta_{L2}], tau_3 = {tau3} in Z[zeta_{L3}]')
assert L2 == L3 == 24
assert tau2 == [4] + [0] * 7 and tau3 == [-3] + [0] * 7          # W_2 = +1, W_3 = -1
print('P local: W_2 = tau_2 / 4 = +1 (wild, pp2^2), W_3 = tau_3 / 3 = -1 (tame, pp3), W_inf = +1')
prod = [0] * 15
for i, x in enumerate(tau2):
    for j, y in enumerate(tau3):
        prod[i + j] += x * y
assert cyclo_reduce(prod + [0] * (24 - len(prod)), 24) == P['taus'][1][0]   # tau = tau_2 tau_3
# chi_3 is quartic on F_9^x (values zeta_24^{0,6,12,18}) and chi_2 has order 6 on (O/2)^x
assert sorted({int(ei) for ei, u in zip(P['e'], UNITS) if u[2] >= 2}) == [0, 6, 12, 18]
assert sorted({int(ei) for ei, u in zip(P['e'], UNITS) if u[3] >= 1}) == [0, 4, 8, 12, 16, 20]


# ---- agreement with the Lean tables (TauTrack/Zeta12/RootNumberLocal.lean) ---------------------
# chi_f(x) = chi2(x mod 2) + chi3(x mod pp3) on all of (O/12)^x, where x mod 2 is encoded by its
# bits c0 + 2c1 + 4c2 + 8c3 and x mod pp3 = (c0 - c2) + (c1 - c3) i (zeta -> i) as a + 3b.
CHI2 = [0, 0, 16, 20, 8, 16, 12, 0, 0, 0, 8, 4, 4, 20, 0, 12]
CHI3 = [0, 0, 0, 12, 18, 6, 12, 6, 18]
for ei, u in zip(P['e'], UNITS):
    cf = [int(v) for v in pari.Vec(pari.lift(u[0]))][::-1] + [0] * 4
    x2 = sum((cf[i] % 2) << i for i in range(4))
    x3 = (cf[0] - cf[2]) % 3 + 3 * ((cf[1] - cf[3]) % 3)
    assert int(ei) * (24 // D) % 24 == (CHI2[x2] + CHI3[x3]) % 24
print('chi_f = chi2 (x) chi3 of RootNumberLocal.lean on all of (O/12)^x: OK')

# ---- the gamma-independence check (chi_u cancels chi_f on units), on P ------------------------
for eps in ('x', 'x-1', '-1'):
    ev = pari(f'Mod({eps},{PHI})')
    t1, L = gauss_sum(P['e'], 2, 1, P['gamma'] * ev, 1)
    # tau(gamma eps) = chi_f(eps) tau(gamma); chi_f(eps) = prod sigma_t(eps)^{-m_t}
    v = pari(f'Mod(1,{PHI})')
    for t in T_PLACES:
        v *= sig(t, ev) ** (-P['m'][t])
    kv = root_exp(v)
    expected = [0] * L
    expected[(kv * (L // 12)) % L] = -12
    assert t1 == cyclo_reduce(expected, L), (eps, t1)
print('gamma-independence: tau(12 eps) = chi_f(eps) tau(12) for eps = zeta, zeta - 1, -1: OK')

# ---- cross-check against PARI (floats, printed only) -----------------------------------------
if '--pari' in sys.argv:
    import cmath
    import math
    pari.set_real_precision(60)
    gc = pari.gcharinit(bnf, 144)
    roots = pari('(b)->b.nf.roots')(bnf)
    zeta = cmath.exp(2j * math.pi / 12)
    zv = lambda v: sum(c * zeta**k for k, c in enumerate(v))

    def chi_u(gamma, m):
        cf = [int(c) for c in pari.Vec(pari.lift(gamma))][::-1] + [0] * 4
        out = 1
        for t in T_PLACES:
            z = sum(cf[k] * zeta**(t * k) for k in range(4))
            out *= (z / abs(z)) ** m[t]
        return out

    def ours(R, s, sp):
        tau, L = R['taus'][s]
        zL = cmath.exp(2j * math.pi / L)
        tv = sum(c * zL**k for k, c in enumerate(tau))
        winf = 1j ** (sp * sum(abs(l) for l in R['ell']))
        return winf * chi_u(R['gamma'], R['m']) ** s * tv / math.sqrt(R['Nf'])

    def pari_w(a, b, T):
        U, hol = fq.chars(a, b)
        Lv, Lchi = [], []
        hv = lambda v: sum(((v * u) % 12) in hol for u in T)
        for i in range(2):
            v = round((cmath.phase(complex(roots[i])) / (2 * math.pi)) * 12) % 12
            Lv.append(i + 1)
            Lchi.append([(len(T) - hv(v)) - (len(T) - hv((-v) % 12)), 0])
        data = []
        for p in [p for p in range(13, 1200) if p % 12 == 1 and pari.isprime(p)][:40]:
            al = fq.alphas(p, a, b, U)
            prod = [1, 0, 0, 0]
            for u in T:
                prod = fq.zmul(prod, al[u])
            g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fq.prime_set(p - 1)))
            zt = pow(g, (p - 1) // 12, p)
            pr = [P_ for P_ in pari.idealprimedec(bnf, p) if pari.idealval(bnf, pari('x') - zt, P_) > 0][0]
            data.append((pr, cmath.phase(zv(prod) / p ** (len(T) / 2)) / (2 * math.pi)))
        chi = pari.gcharidentify(gc, Lv + [d[0] for d in data], Lchi + [pari(repr(d[1])) for d in data])
        return complex(pari.lfunrootres(pari.lfuncreate([gc, chi]))[2])

    tests = [((1, 2, (1, 2, 9)), 'P'), ((1, 2, (2, 3, 7)), 'C12 (3,0) triple'),
             ((1, 2, (1,)), 'C12 alpha_1'), ((1, 2, (3,)), 'C12 alpha_3'), ((1, 2, (2,)), 'C12 alpha_2'),
             ((1, 1, (1, 3, 8)), 'C^12_(1,1) (1,3,8)'), ((1, 4, (1, 4, 7)), 'C^12_(1,4) psi_rho^3 type')]
    print('\ncross-check: ours for (e, e\') in (+,+), (+,-), (-,+), (-,-) vs PARI lfunrootres')
    agree = {(s, sp): True for s in (1, -1) for sp in (1, -1)}
    for (a, b, T), label in tests:
        try:
            R = P if label == 'P' else analyse(a, b, T, label)
        except AssertionError as err:
            print(f'   {label}: skipped ({err})')
            continue
        w = pari_w(a, b, T)
        vals = {k: ours(R, *k) for k in agree}
        for k, v in vals.items():
            if abs(v - w) > 1e-9:
                agree[k] = False
        print(f'   {label}: PARI {w.real:+.6f}{w.imag:+.6f}i; ours ' +
              ', '.join(f'{v.real:+.6f}{v.imag:+.6f}i' for v in vals.values()))
    print('conventions agreeing with PARI on every test:', [k for k, ok in agree.items() if ok])
