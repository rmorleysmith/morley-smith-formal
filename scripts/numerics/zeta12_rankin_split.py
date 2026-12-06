"""S68 C2d: the Hecke character psi of P splits as a Gaussian character times an Eisenstein
character, and L(P, s) is the Rankin-Selberg L-function of two CM forms. One of them is Dedekind's
eta quotient eta(2z)^3 eta(6z)^3.

The split.
- K = Q(zeta_12) = Q(i) Q(rho), with i = zeta^3 and rho = zeta^4.
- N_1 = N_{K/Q(i)} = 1 * sigma_5 and N_2 = N_{K/Q(rho)} = 1 * sigma_7.
- The infinity type of psi is (m_1, m_5, m_7, m_11) = (2, 0, 3, 1). It splits as
  pi^T = sigma_1(pi)^2 sigma_7(pi)^3 sigma_11(pi) = conj(N_1 pi) * (N_2 pi)^2,
  because sigma_7 sigma_11 restricts to complex conjugation on Q(i).
- The finite part splits too. The claim is psi(pp) = Phi_1(N_1 pp) * Phi_2(N_2 pp), with
  - Phi_1((alpha)) = omega_1(alpha) conj(alpha), where alpha = 1 mod (2 + 2i) ("primary") and
    omega_1 is a character of (Z[i]/3)^x = F_9^x of order 8 (conductor (2+2i)3, level 4 * 72 = 288);
  - Phi_2((beta)) = omega_2(beta) beta^2, where omega_2 is the character of (Z[rho]/2)^x = F_4^x
    with omega_2(rho) = rho. Here omega_2(u) u^2 = 1 on the units, so no normalisation of beta is
    needed (conductor (2), level 3 * 4 = 12).
- Mackey: Ind_K^Q psi = Ind Phi_1 (x) Ind Phi_2, since Q(i) and Q(rho) are linearly disjoint. So
  L(P, s) = L(psi, s) = L(f_1 (x) f_2, s).
  - f_1 = (1/4) sum_{alpha in Z[i]} Phi_1 q^{N alpha} has weight 2 and coefficients in Q(sqrt -2).
  - f_2 = (1/6) sum_{beta in Z[rho]} Phi_2 q^{N beta} has weight 3.
  - Both are theta series of the Gaussian and Eisenstein lattices with the harmonic weights
    conj(alpha) and beta^2, and both unit groups are finite.
- f_2 = eta(2z)^3 eta(6z)^3 in S_3(Gamma_0(12), chi_{-3}). The q-expansions agree far beyond the
  Sturm bound (3/12 * [SL_2(Z) : Gamma_0(12)] = 6).

Checks (exact, in Z[zeta_24] = Z[w]/(w^8 - w^4 + 1); zeta_12 = w^2, i = w^6, rho = w^8):
- psi(pp) = alpha_1 alpha_2 alpha_9 from our Jacobi sums equals Phi_1(N_1 pi) Phi_2(N_2 pi) at every
  split prime p < PMAX, where pi generates pp;
- among the 8 x 3 candidate pairs (omega_1, omega_2), exactly omega_1 = zeta_8^k and zeta_8^{5k}
  (on (1 + i)^k mod 3) with omega_2(rho) = rho work; the two differ by chi_{-3} o N, which does not
  change L(f_1 (x) f_2) because f_2 has CM by Q(sqrt -3);
- f_2 = eta(2z)^3 eta(6z)^3 up to q^NMAX.

Run: python3 scripts/numerics/zeta12_rankin_split.py [PMAX]
"""
import contextlib
import importlib.util
import io
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1300
with contextlib.redirect_stdout(io.StringIO()):
    spec = importlib.util.spec_from_file_location('fq', os.path.join(HERE, 'zeta12_fermat_quotients.py'))
    fq = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fq)
    argv, sys.argv = sys.argv, ['x', str(PMAX)]
    spec = importlib.util.spec_from_file_location('jh', os.path.join(HERE, 'zeta12_jacobi_hecke.py'))
    jh = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(jh)
    sys.argv = argv

# ---- Z[w]/(w^8 - w^4 + 1), w = zeta_24 ----------------------------------------------------------


def red(v):
    v = list(v) + [0] * max(0, 8 - len(v))
    for d in range(len(v) - 1, 7, -1):          # w^8 = w^4 - 1
        c = v[d]
        if c:
            v[d] = 0
            v[d - 4] += c
            v[d - 8] -= c
    return tuple(v[:8])


def mul(x, y):
    r = [0] * 15
    for a, xa in enumerate(x):
        if xa:
            for b, yb in enumerate(y):
                r[a + b] += xa * yb
    return red(r)


def wpow(k):
    return red([0] * (k % 24) + [1])


def add(*xs):
    return tuple(sum(c) for c in zip(*xs))


def scal(n, x):
    return tuple(n * c for c in x)


ONE = wpow(0)


def from12(c):                                   # c0 + c1 zeta + c2 zeta^2 + c3 zeta^3, zeta = w^2
    return add(*[scal(cj, wpow(2 * j)) for j, cj in enumerate(c)])


def sig12(t, c):                                 # sigma_t on Z[zeta_12]
    return add(*[scal(cj, wpow(2 * t * j)) for j, cj in enumerate(c)])


def gauss(a, b):                                 # a + b i, i = w^6
    return add(scal(a, ONE), scal(b, wpow(6)))


def eis(a, b):                                   # a + b rho, rho = w^8
    return add(scal(a, ONE), scal(b, wpow(8)))


# coordinates: an element of Z[i] in Z[w] is a + b w^6; read a, b off by solving (exact, small)
def coords(x, basis):
    # basis: two elements u, v of Z[w]; find integers a, b with a u + b v = x
    u, v = basis
    for i in range(8):
        for j in range(8):
            det = u[i] * v[j] - u[j] * v[i]
            if det:
                a = (x[i] * v[j] - x[j] * v[i])
                b = (u[i] * x[j] - u[j] * x[i])
                assert a % det == 0 and b % det == 0
                a, b = a // det, b // det
                assert add(scal(a, u), scal(b, v)) == x, 'not in the subring'
                return a, b
    raise ValueError


# ---- the characters ------------------------------------------------------------------------------


def f9_log(a, b):
    """k with a + b i = (1 + i)^k mod 3."""
    x, y = 1, 0
    for k in range(8):
        if (x - a) % 3 == 0 and (y - b) % 3 == 0:
            return k
        x, y = x - y, x + y                      # times (1 + i)
    raise ValueError


def f4_log(a, b):
    """k with a + b rho = rho^k mod 2."""
    x, y = 1, 0
    for k in range(3):
        if (x - a) % 2 == 0 and (y - b) % 2 == 0:
            return k
        x, y = -y, x - y                         # times rho
    raise ValueError


def primary(a, b):
    for _ in range(4):
        if b % 2 == 0 and (a + b) % 4 == 1:
            return a, b
        a, b = -b, a
    raise ValueError


def Phi1(a, b, e1):
    """omega_1(alpha) conj(alpha), alpha primary, omega_1((1+i)^k) = zeta_8^{e1 k} = w^{3 e1 k}."""
    a, b = primary(a, b)
    return mul(wpow(3 * e1 * f9_log(a, b)), gauss(a, -b))


def Phi2(a, b, e2):
    """omega_2(beta) beta^2, omega_2(rho^k mod 2) = rho^{e2 k} = w^{8 e2 k}."""
    bt = eis(a, b)
    return mul(wpow(8 * e2 * f4_log(a, b)), mul(bt, bt))


# ---- psi(pp) = Phi_1(N_1 pp) Phi_2(N_2 pp) at the split primes ----------------------------------
U, _ = fq.chars(1, 2)
GI, ER = (ONE, wpow(6)), (ONE, wpow(8))
DATA = []
for d in jh.DATA:
    p, pc = d['p'], d['pc']
    al = fq.alphas(p, 1, 2, U)
    psi = [1, 0, 0, 0]
    for u in (1, 2, 9):
        psi = fq.zmul(psi, al[u])
    psi = from12(psi)
    pi = from12(pc)
    N1 = mul(pi, sig12(5, pc))
    N2 = mul(pi, sig12(7, pc))
    DATA.append((p, psi, coords(N1, GI), coords(N2, ER)))

good = [(e1, e2) for e1 in range(8) for e2 in range(3)
        if all(psi == mul(Phi1(*a, e1), Phi2(*b, e2)) for _, psi, a, b in DATA)]
print(f'(omega_1, omega_2) exponents with psi = Phi_1(N_1) Phi_2(N_2) at all {len(DATA)} split primes '
      f'p < {PMAX}: {good}')
# omega_1 and omega_1^5 = omega_1 * (chi_{-3} o N) both work: chi_{-3} o N_{K/Q} is trivial, and
# f_1 (x) chi_{-3} paired with f_2 = f_2 (x) chi_{-3} (CM by Q(sqrt -3)) gives the same L-function.
assert good == [(1, 1), (5, 1)]
E1, E2 = good[0]
assert E2 == 1                                   # omega_2(rho) = rho
assert all(mul(wpow(8 * E2 * f4_log(*u)), mul(eis(*u), eis(*u))) == ONE
           for u in [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)])   # omega_2(u) u^2 = 1

# ---- f_2 = eta(2z)^3 eta(6z)^3 --------------------------------------------------------------------
NMAX = 300


def etaq(pairs, N):
    c = [0] * (N + 1)
    c[0] = 1
    sh = sum(dd * e for dd, e in pairs) // 24
    for dd, e in pairs:
        for _ in range(e):
            for k in range(1, N // dd + 1):
                for n in range(N, dd * k - 1, -1):
                    c[n] -= c[n - dd * k]
    out = [0] * (N + 1)
    for n in range(N + 1 - sh):
        out[n + sh] = c[n]
    return out


R = int(NMAX ** 0.5) + 2
f2 = [tuple([0] * 8) for _ in range(NMAX + 1)]
for a in range(-2 * R, 2 * R + 1):
    for b in range(-2 * R, 2 * R + 1):
        n = a * a - a * b + b * b
        if 0 < n <= NMAX and n % 2:
            f2[n] = add(f2[n], Phi2(a, b, E2))
eta = etaq([(2, 3), (6, 3)], NMAX)
for n in range(1, NMAX + 1):
    assert f2[n] == scal(6 * eta[n], ONE), (n, f2[n], eta[n])
print(f'f_2 = (1/6) sum omega_2(beta) beta^2 q^N(beta) = eta(2z)^3 eta(6z)^3 up to q^{NMAX}: OK')

# ---- f_1: the coefficient field --------------------------------------------------------------------
f1 = {}
for a in range(-2 * R, 2 * R + 1):
    for b in range(-2 * R, 2 * R + 1):
        n = a * a + b * b
        if 0 < n <= NMAX and n % 2 and n % 3:
            f1[n] = add(f1.get(n, tuple([0] * 8)), Phi1(a, b, E1))
SQM2 = add(wpow(3), wpow(5), scal(-1, wpow(1)))   # sqrt(-2) = zeta_8 + zeta_8^3 = w^3 + w^9
assert mul(SQM2, SQM2) == scal(-2, ONE)
row = []
for p in sorted(q for q in f1 if q > 1 and q % 4 == 1 and all(q % r for r in range(2, int(q ** 0.5) + 1))):
    x, y = coords(f1[p], (ONE, SQM2))
    assert x % 4 == 0 and y % 4 == 0 and (x == 0 or y == 0) and (y == 0) == (p % 12 == 1)
    row.append(f'{p}: ' + (f'{x // 4}' if y == 0 else f'{y // 4}*sqrt(-2)'))
print('a_p(f_1), p = 1 mod 4 (integer for p = 1 mod 12, in sqrt(-2) Z for p = 5 mod 12):')
print('  ' + ', '.join(row[:16]))
print(f'omega_1((1 + i)^k) = zeta_8^({E1} k); omega_2(rho) = rho. '
      'L(P, s) = L(f_1 (x) eta(2z)^3 eta(6z)^3, s).')
