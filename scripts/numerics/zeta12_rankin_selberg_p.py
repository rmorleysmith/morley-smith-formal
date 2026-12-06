"""S69 stage 0: the Rankin-Selberg identity for L(P, s), with every constant.

From zeta12_rankin_split.py: psi = Phi_1 o N_{K/Q(i)} * Phi_2 o N_{K/Q(rho)}, with
f_1 = sum a_n q^n in S_2(Gamma_0(288), chi_12) (CM by Q(i), coefficients in Q(sqrt -2)) and
f_2 = sum b_n q^n = eta(2z)^3 eta(6z)^3 in S_3(Gamma_0(12), chi_{-3}).

The identity, checked here.
- Euler factors (exact, every prime p < PMAX, as power series in T = p^{-s} to order KMAX):
      L(psi, s) = (1 + 27 * 9^{-s}) * L(2s - 3, chi_{-4}) * D(s),   D(s) = sum a_n b_n n^{-s}.
- Locally, for p >= 5 this is the Rankin-Selberg relation:
  - sum_k a_{p^k} b_{p^k} T^k = (1 - eps(p) p^3 T^2) / prod_{i,j} (1 - A_i B_j T),
    with eps = chi_12 chi_{-3} = chi_{-4} the product of the nebentypes;
  - prod_{i,j} (1 - A_i B_j T) = prod_{pp | p} (1 - psi(pp) T^{f_pp}), with
    psi(pp) = chi_f(pi) pi^T from the tables of RootNumberLocal (Mackey).
- At 2 every factor is 1. At 3, L(psi) and D have factor 1, and L(2s - 3, chi_{-4}) has
  (1 + 27 T^2)^{-1}; hence the correction (1 + 27 * 9^{-s}).
- The completed function: Lambda(s) = 20736^{s/2} Gamma_C(s) Gamma_C(s - 1) L(psi, s), with
  Lambda(4 - s) = -Lambda(s). Here 20736 = |d_K| N(ff) = 144 * 144, and
  Gamma_C(s) Gamma_C(s - 1) = Gamma_R(s - 1) Gamma_R(s)^2 Gamma_R(s + 1) comes from the Hodge types
  (2,1) at {sigma_1, sigma_11} and (0,3) at {sigma_5, sigma_7}. PARI's lfuncheckfeq is printed as a
  cross-check (floats, not asserted).

Run: python3 scripts/numerics/zeta12_rankin_selberg_p.py [PMAX]
"""
import contextlib
import importlib.util
import io
import os
import sys

import cypari2

HERE = os.path.dirname(os.path.abspath(__file__))
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200
KMAX = 6
with contextlib.redirect_stdout(io.StringIO()):
    argv, sys.argv = sys.argv, ['x', '200']
    spec = importlib.util.spec_from_file_location('rs', os.path.join(HERE, 'zeta12_rankin_split.py'))
    rs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rs)
    sys.argv = argv
red, mul, add, scal, wpow, ONE = rs.red, rs.mul, rs.add, rs.scal, rs.wpow, rs.ONE
ZERO = tuple([0] * 8)
pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
bnf = pari.bnfinit(pari('polcyclo(12)'), 1)
CHI2, CHI3 = rs.jh.CHI2, rs.jh.CHI3
M = {1: 2, 5: 0, 7: 3, 11: 1}


def chi_f(pc):
    x2 = sum((pc[i] % 2) << i for i in range(4))
    x3 = (pc[0] - pc[2]) % 3 + 3 * ((pc[1] - pc[3]) % 3)
    return wpow(CHI2[x2] + CHI3[x3])


def psi_of(pc):
    out = chi_f(pc)
    for t, m in M.items():
        for _ in range(m):
            out = mul(out, rs.sig12(t, pc))
    return out


# ---- power series in T with coefficients in Z[w] -------------------------------------------------
def pmul(P, Q):
    R = [ZERO] * (KMAX + 1)
    for i, a in enumerate(P[:KMAX + 1]):
        if a != ZERO:
            for j, b in enumerate(Q[:KMAX + 1 - i]):
                R[i + j] = add(R[i + j], mul(a, b))
    return R


def pconst(c):
    return [scal(c, ONE)] + [ZERO] * KMAX


# ---- the coefficients a_n(f_1), b_n(f_2) at prime powers, from the Hecke characters ----------------
def prime_power_coeffs(p, which):
    """[c_{p^k}] for k = 0..KMAX, c = a (which = 1, f_1 over Z[i]) or b (which = 2, f_2 over Z[rho]),
    as sums of the Hecke character over the ideals of norm p^k (the theta coefficients)."""
    out = [ONE] + [ZERO] * KMAX
    if which == 1:
        if p in (2, 3):
            return out                                   # conductor (2 + 2i) 3
        Phi = lambda a, b: rs.Phi1(a, b, rs.E1)
        split = p % 4 == 1
        gen = next(((a, b) for a in range(1, p) for b in range(0, p) if a * a + b * b == p), None)
        conj = lambda a, b: (a, -b)
        inert_gen = (p, 0)
    else:
        if p == 2:
            return out                                   # conductor (2)
        Phi = lambda a, b: rs.Phi2(a, b, rs.E2)
        if p == 3:                                       # (sqrt -3) = (1 + 2 rho), ramified
            X = Phi(1, 2)
            for k in range(1, KMAX + 1):
                out[k] = mul(out[k - 1], X)
            return out
        split = p % 3 == 1
        gen = next(((a, b) for a in range(-p, p) for b in range(-p, p) if a * a - a * b + b * b == p), None)
        conj = lambda a, b: (a - b, -b)                  # conj(a + b rho) = a + b rho^2 = (a - b) - b rho
        inert_gen = (p, 0)
    if split:
        X, Y = Phi(*gen), Phi(*conj(*gen))
        for k in range(1, KMAX + 1):
            t = ZERO
            for j in range(k + 1):
                term = ONE
                for _ in range(j):
                    term = mul(term, X)
                for _ in range(k - j):
                    term = mul(term, Y)
                t = add(t, term)
            out[k] = t
    else:
        X = Phi(*inert_gen)
        for k in range(2, KMAX + 1, 2):
            out[k] = mul(out[k - 2], X)
    return out


def chi_m4(p):
    return 0 if p % 2 == 0 else (1 if p % 4 == 1 else -1)


ok = 0
for p in range(2, PMAX):
    if not pari.isprime(p):
        continue
    # D_p(T) = sum_k a_{p^k} b_{p^k} T^k
    A, B = prime_power_coeffs(p, 1), prime_power_coeffs(p, 2)
    D = [mul(A[k], B[k]) for k in range(KMAX + 1)]
    # L(psi)_p(T)^{-1} = prod_{pp | p} (1 - psi(pp) T^{f})
    inv = pconst(1)
    if p > 3:
        for P_ in pari.idealprimedec(bnf, p):
            f = int(P_[3])
            pc = [int(c) for c in pari.Vec(pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, P_)[1])))][::-1]
            pc = (pc + [0] * 4)[:4]
            fac = pconst(1)
            fac[f] = scal(-1, psi_of(pc))
            inv = pmul(inv, fac)
    # L(2s - 3, chi_{-4})_p^{-1} = 1 - chi_{-4}(p) p^3 T^2, times the correction (1 + 27 T^2) at 3
    lhs = pmul(inv, D)
    want = pconst(1)
    want[2] = scal(-chi_m4(p) * p ** 3, ONE)
    if p == 3:
        # L(psi)_3 = 1 and D_3 = 1; L(2s - 3, chi_-4)_3 = (1 + 27 T^2)^{-1} is cancelled by the correction
        want = pconst(1)
    assert lhs == want, (p, lhs[:3], want[:3])
    ok += 1
print(f'Euler factors: L(psi) = (1 + 27 * 9^-s) L(2s - 3, chi_-4) D(s) at all {ok} primes p < {PMAX} '
      f'(to T^{KMAX}): OK')

# ---- PARI cross-check of the completed functional equation (floats, printed) --------------------
NC = 12000
an = [0] * (NC + 1)
an[1] = 1
# L(psi, s) coefficients from the Euler factors above, at primes up to NC
lp = {}
for p in range(2, NC + 1):
    if not pari.isprime(p):
        continue
    inv = pconst(1)
    if p > 3:
        for P_ in pari.idealprimedec(bnf, p):
            f = int(P_[3])
            if p ** f > NC:
                continue
            pc = [int(c) for c in pari.Vec(pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, P_)[1])))][::-1]
            pc = (pc + [0] * 4)[:4]
            fac = pconst(1)
            fac[f] = scal(-1, psi_of(pc))
            inv = pmul(inv, fac)
    # invert the polynomial as a power series
    ser = [ONE] + [ZERO] * KMAX
    for k in range(1, KMAX + 1):
        s = ZERO
        for j in range(1, k + 1):
            s = add(s, mul(inv[j], ser[k - j]))
        ser[k] = scal(-1, s)
    vals = []
    for k in range(KMAX + 1):
        assert all(c == 0 for c in ser[k][1:]), 'L(psi) coefficients are rational'
        vals.append(ser[k][0])
    lp[p] = vals
for n in range(2, NC + 1):
    m, v = n, 1
    for p in lp:
        if p > m:
            break
        k = 0
        while m % p == 0:
            m //= p
            k += 1
        if k:
            v *= lp[p][k] if k <= KMAX else 0
    an[n] = v
L = pari.lfuncreate([pari(an[1:]), 0, [-1, 0, 0, 1], 4, 20736, -1])
print('PARI lfuncheckfeq (log10 of the error; very negative = FE holds with W = -1):',
      pari.lfuncheckfeq(L))
L2 = pari.lfuncreate([pari(an[1:]), 0, [-1, 0, 0, 1], 4, 20736, 1])
print('  same with W = +1 (should fail):', pari.lfuncheckfeq(L2))
