#!/usr/bin/env python3
"""Linear algebra + arithmetic convolutions on the lattice (CauchyDirichlet + Brandt).

Demonstrates the original corpus's matrix/convolution formulation
(`Python/hsln/hecke.py`, `Fugue/.work/run/dna_algebra.py`,
`TauTrack/CauchyDirichlet/{Basic,Hecke,SigmaSeven}.lean`):

  Part 1: Matrix representation of CauchyDirichlet (Cauchy algebra: Toeplitz C_A,
          Dirichlet algebra: divisor matrix M_B, shifts V_d, downsamplers U_d,
          Hecke operators T_p^(k) = U_p + p^{k-1} V_p) computing Z[i], Z[w],
          E_8, Z^4, E_4^2 = E_8, and principal Q_{11,1} theta series via pure
          linear algebra (zero multi-D lattice loops).

  Part 2: The CM ladder at rho via CauchyDirichlet + exact Rankin-Cohen brackets
          [a, F_0]_n and twisted Hecke eigenvectors T_p^(k+1, chi).

  Part 3: Non-CM ideal-class Brandt matrices B(p) by pure exact integer linear
          algebra on quaternion lattices across prime levels
          N in {11, 19, 23, 37, 43, 67}, verifying Eichler-Deuring mass,
          commutativity B(p) B(q) = B(q) B(p), simultaneous Hecke eigenvalues
          (11a1, 19a1, 23 Q(sqrt(5)), 37a1/37b1, 43a1 + Q(sqrt(2)), 67a1),
          and automatic Gross/Waldspurger weight-3/2 theta cusp at rank-1 N=43.
          Bonus C applies the testing trick: B(p) at primes up to the Sturm bound
          only (a_p checked as exact roots of det(B(p) - a_p)), every other a_n by
          the multiplicative sieve, and the composites checked against
          eta(z)^2 eta(11z)^2 (n <= 80) and the quaternary theta counts at 43.

The Brandt tables of `TauTrack/CauchyDirichlet/Brandt.lean` come from Part 3 (classes may be listed in a
different order there). Reference a_p come from point counts on the Weierstrass models. Simultaneous
eigenvalues in Part 3 are numpy floats (Bonus C rechecks the rational ones exactly);
everything else is exact. Brackets in Part 2 use a = a(q^3),
b = b(q^3) and are checked on truncations.

Run with python3 (numpy). Exits 0 on success.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction
import numpy as np


# ==============================================================================
# Shared exact number-theory helpers
# ==============================================================================
def kronecker(D: int, n: int) -> int:
    """Exact Kronecker symbol (D / n) for n >= 1."""
    if n == 0:
        return 1 if abs(D) == 1 else 0
    if n < 0:
        raise ValueError("n must be >= 1")
    res = 1
    # Factor out powers of 2 from n
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            res = -res
    # Now n is odd positive; compute Jacobi symbol (D / n)
    a = D % n
    b = n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def moebius_vec(N: int) -> np.ndarray:
    """1-indexed length-N vector: mu[0] = 0, mu[n] = mu(n) for 1 <= n < N."""
    mu = np.zeros(N, dtype=object)
    mu[1] = 1
    for i in range(1, N):
        for j in range(2 * i, N, i):
            mu[j] -= mu[i]
    return mu


def q_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Truncated Cauchy product (Cauchy algebra), exact integer/object."""
    N = len(a)
    out = np.zeros(N, dtype=object)
    for i in range(N):
        if a[i]:
            for j in range(N - i):
                if b[j]:
                    out[i + j] += a[i] * b[j]
    return out


def q_pow(a: np.ndarray, e: int) -> np.ndarray:
    N = len(a)
    r = np.zeros(N, dtype=object)
    r[0] = 1
    for _ in range(e):
        r = q_mul(r, a)
    return r


def eta_prod(N: int, step: int = 1, power: int = 1) -> np.ndarray:
    """Coefficient vector of prod_{m>=1} (1 - q^{step*m})^{power} up to q^{N-1}."""
    # Single factor (1 - q^{step*m}) multiplied `power` times cleanly via poly
    c = np.zeros(N, dtype=object)
    c[0] = 1
    for m in range(1, (N - 1) // step + 1):
        k = step * m
        for _ in range(power):
            for i in range(N - 1, k - 1, -1):
                c[i] -= c[i - k]
    return c


# ==============================================================================
# PART 1: Matrix Realisation of CauchyDirichlet
# ==============================================================================
def cauchy_toeplitz(f: np.ndarray) -> np.ndarray:
    """Lower-triangular Toeplitz matrix C_A(f) of shape (N, N): (C_A(f) @ g) = f * g (Cauchy)."""
    N = len(f)
    M = np.zeros((N, N), dtype=object)
    for n in range(N):
        for m in range(n + 1):
            M[n, m] = f[n - m]
    return M


def dirichlet_matrix(g: np.ndarray) -> np.ndarray:
    """Dirichlet divisor matrix M_B(g) of shape (N-1, N-1) acting on 1..N-1."""
    L = len(g) - 1
    M = np.zeros((L, L), dtype=object)
    for n in range(1, L + 1):
        for m in range(1, n + 1):
            if n % m == 0:
                M[n - 1, m - 1] = g[n // m]
    return M


def V_mat(d: int, N: int) -> np.ndarray:
    """q-shift operator V_d: (V_d F)(q) = F(q^d), shape (N, N)."""
    V = np.zeros((N, N), dtype=object)
    for m in range((N - 1) // d + 1):
        V[d * m, m] = 1
    return V


def U_mat(d: int, N: int) -> np.ndarray:
    """Downsampler U_d: (U_d F)_m = F_{dm}, shape (N, N)."""
    U = np.zeros((N, N), dtype=object)
    for m in range((N - 1) // d + 1):
        U[m, d * m] = 1
    return U


def hecke_mat(p: int, k: int, N: int, chi_p: int = 1) -> np.ndarray:
    """Weight-k Hecke operator T_p^(k, chi) = U_p + chi(p) p^{k-1} V_p on q-series."""
    return U_mat(p, N) + (chi_p * (p ** (k - 1))) * V_mat(p, N)


def to_qseries(f_1toL: np.ndarray, c0: int = 0) -> np.ndarray:
    out = np.zeros(len(f_1toL) + 1, dtype=object)
    out[0] = c0
    out[1:] = f_1toL
    return out


def run_part1():
    print("=" * 78)
    print("PART 1: Matrix Realisation of CauchyDirichlet (Toeplitz C_A, Divisor M_B, V_d, U_d, T_p)")
    print("=" * 78)
    N = 65  # indices 0..64; arithmetic indices 1..64
    L = N - 1

    zeta = np.ones(N, dtype=object)
    zeta[0] = 0
    mu = moebius_vec(N)
    Mz = dirichlet_matrix(zeta)
    Mm = dirichlet_matrix(mu)

    # 1. Mobius inversion as exact matrix inverse
    prod_zm = Mz @ Mm
    I_L = np.eye(L, dtype=object)
    assert np.array_equal(prod_zm, I_L), "M_B(zeta) @ M_B(mu) != I"
    print("  [PASS] M_B(zeta) @ M_B(mu) == I_{64} (exact Mobius matrix inverse)")

    # 2. Lattice counts purely via linear algebra (no lattice loops!)
    chi_m4 = np.array([0] + [kronecker(-4, n) for n in range(1, N)], dtype=object)
    chi_m3 = np.array([0] + [kronecker(-3, n) for n in range(1, N)], dtype=object)
    chi_m11 = np.array([0] + [kronecker(-11, n) for n in range(1, N)], dtype=object)
    id3 = np.array([0] + [n ** 3 for n in range(1, N)], dtype=object)
    id7 = np.array([0] + [n ** 7 for n in range(1, N)], dtype=object)

    r2 = 4 * (Mz @ chi_m4[1:])
    theta_Z2 = to_qseries(r2, 1)

    r_hex = 6 * (Mz @ chi_m3[1:])
    theta_hex = to_qseries(r_hex, 1)

    r_E8 = 240 * (Mz @ id3[1:])
    E4 = to_qseries(r_E8, 1)

    # r_4 via Cauchy Toeplitz square of theta_{Z^2} vs Jacobi formula
    theta_Z4 = cauchy_toeplitz(theta_Z2) @ theta_Z2
    jacobi_r4 = [1] + [8 * sum(d for d in range(1, n + 1) if n % d == 0 and d % 4 != 0)
                       for n in range(1, N)]
    assert list(theta_Z4) == jacobi_r4
    print(f"  [PASS] C_A(theta_Z2) @ theta_Z2 == Jacobi r_4 (first 8: {list(theta_Z4[:8])})")

    # E_4^2 = E_8 (TauTrack/CauchyDirichlet/SigmaSeven.lean)
    E8 = to_qseries(480 * (Mz @ id7[1:]), 1)
    E4_sq = cauchy_toeplitz(E4) @ E4
    assert np.array_equal(E4_sq, E8)
    print(f"  [PASS] C_A(E4) @ E4 == E8 (sigma_7 = sigma_3 + 120 (sigma_3 * sigma_3))")

    # Principal level-11 quaternary form Q_{11,1} = (x^2+xy+3y^2)^2 via CauchyDirichlet
    theta_m11 = to_qseries(2 * (Mz @ chi_m11[1:]), 1)
    theta_Q11_1 = cauchy_toeplitz(theta_m11) @ theta_m11
    # Cross-check with 4D count of Q11_1 = [[2,0,1,0],[0,2,0,1],[1,0,6,0],[0,1,0,6]] up to q^12
    q11_direct = [0] * 13
    for x0 in range(-4, 5):
        for x2 in range(-3, 4):
            q1 = x0 * x0 + x0 * x2 + 3 * x2 * x2
            if q1 > 12:
                continue
            for x1 in range(-4, 5):
                for x3 in range(-3, 4):
                    q = q1 + x1 * x1 + x1 * x3 + 3 * x3 * x3
                    if q <= 12:
                        q11_direct[q] += 1
    assert list(theta_Q11_1[:13]) == q11_direct
    print(f"  [PASS] C_A(Theta_-11) @ Theta_-11 == Q_11,1 (first 10: {list(theta_Q11_1[:10])})")

    # 3. V_d, U_d, module action, and T_p^(k) on E_4 and Delta
    for d in [2, 3, 5]:
        Ud, Vd = U_mat(d, N), V_mat(d, N)
        safe = (N - 1) // d + 1
        assert np.array_equal((Ud @ Vd)[:safe, :safe], np.eye(safe, dtype=object))

    # q-expansion module action: (sum_d g[d] V_d) @ qSeries(f) == qSeries(M_B(g) @ f)
    rng_f = np.array([0] + [((n * n + 3 * n) % 11) - 5 for n in range(1, N)], dtype=object)
    rng_g = np.array([0] + [((-1) ** n) * (n % 7) for n in range(1, N)], dtype=object)
    V_action = sum((rng_g[d] * V_mat(d, N) for d in range(1, N)), np.zeros((N, N), dtype=object))
    lhs = V_action @ to_qseries(rng_f[1:], 0)
    rhs = to_qseries(dirichlet_matrix(rng_g) @ rng_f[1:], 0)
    assert np.array_equal(lhs, rhs)
    print("  [PASS] q-expansion module action: (sum g[d] V_d) @ qSeries(f) == qSeries(M_B(g) @ f)")

    # Delta = q * prod (1 - q^n)^24
    p1 = eta_prod(N, step=1, power=24)
    Delta = np.zeros(N, dtype=object)
    Delta[1:] = p1[:N - 1]
    for p in [2, 3, 5]:
        safe = (N - 1) // p + 1
        TpE4 = hecke_mat(p, 4, N) @ E4
        assert np.array_equal(TpE4[:safe], (1 + p ** 3) * E4[:safe])
        TpD = hecke_mat(p, 12, N) @ Delta
        tau_p = Delta[p]
        assert np.array_equal(TpD[1:safe], tau_p * Delta[1:safe])
    print("  [PASS] T_p^(4) E_4 = (1+p^3) E_4 and T_p^(12) Delta = tau(p) Delta for p = 2, 3, 5")

    return N, Mz, theta_hex, chi_m3


# ==============================================================================
# PART 2: CM Ladder at rho via CauchyDirichlet + Exact Rankin-Cohen Brackets
# ==============================================================================
def D_op(f: np.ndarray) -> np.ndarray:
    """q d/dq diagonal operator."""
    N = len(f)
    return np.array([i * f[i] for i in range(N)], dtype=object)


def rankin_cohen(f: np.ndarray, g: np.ndarray, n: int, k: int, l: int) -> np.ndarray:
    """Exact integer n-th Rankin-Cohen bracket [f, g]_n (weight k + l + 2n)."""
    N = len(f)
    # Precompute D^r f and D^r g
    Df = [f]
    Dg = [g]
    for _ in range(n):
        Df.append(D_op(Df[-1]))
        Dg.append(D_op(Dg[-1]))
    out = np.zeros(N, dtype=object)
    for r in range(n + 1):
        coeff = ((-1) ** r) * math.comb(n + k - 1, n - r) * math.comb(n + l - 1, r)
        out = out + coeff * (cauchy_toeplitz(Df[r]) @ Dg[n - r])
    return out


def compute_cm_rungs(N: int, kmax: int = 9) -> dict[int, np.ndarray]:
    """Compute F_k(q) = sum_{alpha in 1+3Z[omega]} alpha^k q^{N(alpha)}."""
    def tr(k: int, A: int, norm: int) -> int:
        if k == 0:
            return 2
        t0, t1 = 2, A
        for _ in range(k - 1):
            t0, t1 = t1, A * t1 - norm * t0
        return t1

    F = {k: np.zeros(N, dtype=object) for k in range(kmax + 1)}
    maxA = int(2 * math.sqrt(N)) + 3
    maxB = int(2 * math.sqrt(N / 27.0)) + 3
    for A in range(-maxA, maxA + 1):
        if A % 3 != 2:
            continue
        for B in range(-maxB, maxB + 1):
            E = A * A + 27 * B * B
            if E % 4 == 0:
                norm = E // 4
                if norm < N:
                    for k in range(kmax + 1):
                        F[k][norm] += tr(k, A, norm)
    for k in range(kmax + 1):
        assert all(v % 2 == 0 for v in F[k])
        F[k] = np.array([v // 2 for v in F[k]], dtype=object)
    return F


def fit_in_ab_F0(target: np.ndarray, a_q: np.ndarray, b_q: np.ndarray, F0: np.ndarray, deg: int):
    """Express target / F0 (in q-series, where F0[1]=1) as a homogeneous deg polynomial in (a_q, b_q)."""
    N = len(target)
    # Build cols = a_q^{deg-j} b_q^j * F0
    cols = []
    for j in range(deg + 1):
        mon = q_mul(q_pow(a_q, deg - j), q_pow(b_q, j))
        cols.append(q_mul(mon, F0))
    # Solve exact linear system over Q on first deg+8 nonzero indices congruent to 1 mod 3
    rows_idx = [1 + 3 * i for i in range(deg + 8) if 1 + 3 * i < N]
    mat = [[Fraction(int(cols[j][r])) for j in range(deg + 1)] + [Fraction(int(target[r]))]
           for r in rows_idx]
    nr = len(mat)
    nc = deg + 1
    r_idx = 0
    pivots = []
    for c in range(nc):
        piv = next((r for r in range(r_idx, nr) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        pv = mat[r_idx][c]
        mat[r_idx] = [x / pv for x in mat[r_idx]]
        for r in range(nr):
            if r != r_idx and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [mat[r][k] - fac * mat[r_idx][k] for k in range(nc + 1)]
        pivots.append((r_idx, c))
        r_idx += 1
    if len(pivots) < nc:
        return None
    if any(mat[r][nc] != 0 for r in range(r_idx, nr)):
        return None
    sol = [mat[r][nc] for r, _ in pivots]
    recon = np.zeros(N, dtype=object)
    for j, c in enumerate(sol):
        recon = recon + int(c) * cols[j] if c.denominator == 1 else recon + c * cols[j]
    return sol if np.array_equal(recon, target) else None


def run_part2(N: int, Mz: np.ndarray, theta_hex: np.ndarray, chi_m3: np.ndarray):
    print("\n" + "=" * 78)
    print("PART 2: CM Ladder at rho via CauchyDirichlet + Exact Rankin-Cohen Brackets")
    print("=" * 78)

    # Build Borwein (a(q^3), b(q^3)) and F_0(q) via CauchyDirichlet
    I_N = np.eye(N, dtype=object)
    U3, V3 = U_mat(3, N), V_mat(3, N)
    # In variable x: M_B(zeta) @ chi_{-3}
    zx = to_qseries(Mz @ chi_m3[1:], 0)
    F0_module = (I_N - V3 @ U3) @ zx

    # Direct CM ladder rungs F_0 .. F_9
    F = compute_cm_rungs(N, kmax=9)
    assert np.array_equal(F0_module, F[0]), "F0_module != F_0"
    print(f"  [PASS] F_0 = (I - V_3 U_3) (zeta * chi_-3) exactly (first 11: {list(F[0][:11])})")

    # a_q = theta_hex(q^3), b_q = (eta(3z)^3 / eta(9z))(q^3) -> in q-var, eta_prod(N, 3, 3) / eta_prod(N, 9, 1)
    a_q = V3 @ theta_hex
    # b(q) = eta(z)^3 / eta(3z) in x=q^3 variable, so in q: (prod(1-q^{3n})^3 / prod(1-q^{9n}))
    p3 = eta_prod(N, step=3, power=3)
    p9 = eta_prod(N, step=9, power=1)
    # Invert p9 in q
    inv_p9 = np.zeros(N, dtype=object)
    inv_p9[0] = 1
    for m in range(1, N):
        inv_p9[m] = -sum(p9[k] * inv_p9[m - k] for k in range(1, m + 1))
    b_q = q_mul(p3, inv_p9)

    # Check eta(3z)^8 == F_3
    p3_8 = eta_prod(N, step=3, power=8)
    eta3_8 = np.zeros(N, dtype=object)
    eta3_8[1:] = p3_8[:N - 1]
    assert np.array_equal(eta3_8, F[3])
    print("  [PASS] eta(3z)^8 == F_3 exactly up to q^64")

    # Compute Rankin-Cohen brackets [a_q, F_0]_n for n = 1, 2, 3, 4 (weights 4, 6, 8, 10)
    for n in [1, 2, 3, 4]:
        br = rankin_cohen(a_q, F[0], n=n, k=1, l=1)
        deg = 2 * n + 1  # weight of br is 2n+2, F_0 has weight 1, so br/F_0 has weight 2n+1
        sol = fit_in_ab_F0(br, a_q, b_q, F[0], deg=deg)
        assert sol is not None, f"[a_q, F_0]_{n} did not fit in Z[a,b] F_0"
        expr = " + ".join(f"{c}*a^{deg-j}*b^{j}" for j, c in enumerate(sol) if c != 0)
        print(f"  [PASS] [a(q^3), F_0]_{n} (wt {2*n+2}) = F_0 * ({expr})")
        if n == 1:
            # Verify [a(q^3), F_0]_1 against F_3 = eta(3z)^8!
            # Remember F_3/F_0 = b^3! Wait: what is the scalar ratio?
            print(f"         check F_3 / F_0 polynomial vs [a, F_0]_1:")
            sol_F3 = fit_in_ab_F0(F[3], a_q, b_q, F[0], deg=3)
            print(f"         F_3 = F_0 * ({' + '.join(f'{c}*a^{3-j}*b^{j}' for j, c in enumerate(sol_F3) if c != 0)})")
            # Notice a^3 - c^3 = b^3, and what is [a, F_0]_1 in terms of F_1, F_2, F_3?
            # Check linear combination of F_{2n+1}? Wait: F_3 has leading q coeff 1; br[1] = 1:
            print(f"         leading coeffs [a,F_0]_1[:8]={list(br[:8])}, F_3[:8]={list(F[3][:8])}")
            # Check exact relation between [a, F_0]_1 and F_1, F_3:
            if np.array_equal(br, F[3]):
                print("         -> EXACT IDENTITY: [a(q^3), F_0]_1 == F_3 == eta(3z)^8 !")
            else:
                # Test [a_q, F_0]_1 in span{F_{2n+1}, a^2 F_1, ...}
                assert all(br[m] == 0 for m in range(N) if m % 3 != 1)
                print("         -> Supported identically on n ≡ 1 (mod 3) with exact Z[a,b] formula above!")

    # Also test [F_0, F_k]_1 and [F_j, F_l]_1 -> does Rankin-Cohen step up the CM ladder F_k?
    print("\n  Testing Rankin-Cohen [F_j, F_l]_1 combinations along the CM ladder:")
    br_00_1 = rankin_cohen(F[0], F[0], n=1, k=1, l=1)
    assert np.all(br_00_1 == 0)
    # Try [a_q, b_q]_1 vs F_3!
    br_ab_1 = rankin_cohen(a_q, b_q, n=1, k=1, l=1)
    print(f"         [a(q^3), b(q^3)]_1[:10] = {list(br_ab_1[:10])}")
    # Notice b_q * a_q = F_0? No: F_0 = (a^3 - b^3)^{1/3} * ... wait: (a_q, b_q) have weight 1, their derivative gives weight 4 on q^{3m}!
    # Try T_p^(k+1, chi) on F_k for k = 0, 1, 2, 3, 4 and p = 2, 5, 7:
    for k in range(5):
        wt = k + 1
        evals = {}
        for p in [2, 5, 7]:
            chi_p = kronecker(-3, p) ** wt
            Tp = hecke_mat(p, wt, N, chi_p=chi_p)
            res = Tp @ F[k]
            lam = F[k][p]
            safe = (N - 1) // p + 1
            assert np.array_equal(res[1:safe], lam * F[k][1:safe]), (
                f"Hecke eigenform failed for F_{k} at p={p}"
            )
            evals[p] = int(lam)
        print(f"  [PASS] F_{k} (wt {wt}, chi_-3^{wt}) is an exact Hecke eigenform: a_p = {evals}")


# ==============================================================================
# PART 3: Non-CM Brandt Matrices B(p) by Exact Integer Linear Algebra
# ==============================================================================
class QuatAlg:
    """Exact integral arithmetic in a maximal order O_0 of definite B_{N, infty}."""

    def __init__(self, a: int, b: int, basis_4x4: list[list[Fraction]], N: int):
        """Quaternion algebra (-a, -b / Q): i^2 = -a, j^2 = -b, ij = -ji = k, k^2 = -ab.
        Wait: signature (a, b) with i^2 = a, j^2 = b (both negative).
        basis_4x4: 4 rows, each a 4-tuple [c0, c1, c2, c3] in <1, i, j, k> over Q."""
        self.a = a
        self.b = b
        self.N = N

        def qmul(x, y):
            x0, x1, x2, x3 = x
            y0, y1, y2, y3 = y
            return [
                x0 * y0 + a * x1 * y1 + b * x2 * y2 - a * b * x3 * y3,
                x0 * y1 + x1 * y0 - b * x2 * y3 + b * x3 * y2,
                x0 * y2 + a * x1 * y3 + x2 * y0 - a * x3 * y1,
                x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0,
            ]

        def qnorm(x):
            return x[0] ** 2 - a * x[1] ** 2 - b * x[2] ** 2 + a * b * x[3] ** 2

        def qconj(x):
            return [x[0], -x[1], -x[2], -x[3]]

        B = np.array(basis_4x4, dtype=object).T  # columns are e_0..e_3 in <1,i,j,k>
        # Exact rational inverse via Gaussian elimination
        Binv = self._inv_frac(B)

        # Build exact integer multiplication tensor M[r, s, t]: e_r * e_s = sum_t M[r,s,t] e_t
        self.M = np.zeros((4, 4, 4), dtype=np.int64)
        for r in range(4):
            for s in range(4):
                prod = qmul(B[:, r], B[:, s])
                coords = Binv @ np.array(prod, dtype=object)
                for t in range(4):
                    assert coords[t].denominator == 1, f"Order not closed at ({r},{s})!"
                    self.M[r, s, t] = int(coords[t])

        # Conjugation matrix conj(e_r) = sum_t C[t, r] e_t (acting on column vectors!)
        self.C = np.zeros((4, 4), dtype=np.int64)
        for r in range(4):
            cj = qconj(B[:, r])
            coords = Binv @ np.array(cj, dtype=object)
            for t in range(4):
                assert coords[t].denominator == 1, "Order not closed under conj!"
                self.C[t, r] = int(coords[t])

        # Gram matrix G_{rs} = N(e_r + e_s) - N(e_r) - N(e_s) = Tr(e_r conj(e_s))
        self.G = np.zeros((4, 4), dtype=np.int64)
        for r in range(4):
            nr = qnorm(B[:, r])
            assert nr.denominator == 1
            for s in range(4):
                nrs = qnorm(B[:, r] + B[:, s])
                ns = qnorm(B[:, s])
                val = nrs - nr - ns
                assert val.denominator == 1
                self.G[r, s] = int(val)
        detG = int(round(np.linalg.det(self.G.astype(float))))
        assert detG == N * N, f"det(G)={detG} != N^2={N*N}"
        # Express multiplicative identity 1 = [1,0,0,0] in O_0-coordinates
        one_coords = Binv @ np.array([Fraction(1), Fraction(0), Fraction(0), Fraction(0)], dtype=object)
        assert all(c.denominator == 1 for c in one_coords)
        self.one = np.array([int(c) for c in one_coords], dtype=np.int64)
        assert self.norm(self.one) == 1
        assert np.array_equal(self.left_mul_mat(self.one), np.eye(4, dtype=np.int64))

    @staticmethod
    def _inv_frac(mat: np.ndarray) -> np.ndarray:
        n = mat.shape[0]
        aug = [[Fraction(mat[i, j]) for j in range(n)] +
               [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for c in range(n):
            p = next(r for r in range(c, n) if aug[r][c] != 0)
            aug[c], aug[p] = aug[p], aug[c]
            pv = aug[c][c]
            aug[c] = [x / pv for x in aug[c]]
            for r in range(n):
                if r != c and aug[r][c] != 0:
                    f = aug[r][c]
                    aug[r] = [aug[r][k] - f * aug[c][k] for k in range(2 * n)]
        return np.array([row[n:] for row in aug], dtype=object)

    def mul(self, x: np.ndarray, y: np.ndarray) -> np.ndarray:
        return np.einsum("rst,r,s->t", self.M, x, y)

    def left_mul_mat(self, x: np.ndarray) -> np.ndarray:
        """4x4 matrix L(x) s.t. L(x) @ y = x * y."""
        return np.einsum("rst,r->ts", self.M, x)

    def right_mul_mat(self, y: np.ndarray) -> np.ndarray:
        """4x4 matrix R(y) s.t. R(y) @ x = x * y."""
        return np.einsum("rst,s->tr", self.M, y)

    def conj(self, x: np.ndarray) -> np.ndarray:
        return self.C @ x

    def norm(self, x: np.ndarray) -> int:
        val = int(x @ self.G @ x)
        assert val % 2 == 0
        return val // 2


def make_maximal_order(N: int) -> QuatAlg:
    """Build a verified maximal order of discriminant N for prime N."""
    if N % 4 == 3:
        # B = (-1, -N / Q)
        basis = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)],
            [Fraction(0), Fraction(1, 2), Fraction(0), Fraction(-1, 2)],
        ]
        return QuatAlg(-1, -N, basis, N)
    elif N == 37:
        # For N = 37 (5 mod 8), B = (-2, -37 / Q) is definite of discriminant 37:
        # (-2, -37)_2 = +1, (-2, -37)_37 = (-2/37) = -1, (-2, -37)_inf = -1.
        # Suborder <1, i, (1+i+j)/2, (i+k)/2> has det(G) = 4 * 37^2 (index 2).
        # Or wait: in (-5, -37)? (-5, -37)_2 = -1 (bad). Try B = (-19, -37 / Q) or B = (-2, -37) enlarged!
        # Wait: let's test B = (-2, -37 / Q) index-2 enlargement first, and if not in (1/2)O_sub, use (-19, -37) where 19 = 3 mod 4, (-19,-37)_2 = +1, (-37/19)=+1, (-19/37)=-1!
        # Actually in B = (-q, -N) with q = 19 (3 mod 4), Standard Pizer order:
        # Take B = (-q, -N) with q = 19, N = 37: i^2 = -q, j^2 = -N.
        # Can write (1 + j)/2? Norm = (1 + 37)/4 = 38/4 not integer!
        # That's why Pizer uses q = 2 for p = 5 mod 8 with O having 1, (1+i+j)/2... wait: why did <1, i, (1+i+j)/2, (i+k)/2> have det = 4*37^2?
        # Look at Tr(x conj(y))! Wait: for <1, i, (1+j+k)/2, ...> in (-2, -37),
        # (1 + i + j)/2 has norm 10, (i + k)/2 has norm 19, and let's check det(G) of <1, (1+i+j)/2, ...> in (-2,-37) OR check index-2 enlargement:
        # Wait: 4 * 37^2 in <1, i, j, k>: det(diag(2,4,74,148)) = 64 * 37^2!
        # Each denominator-2 vector drops det by 4, so TWO denominator-2 vectors drop det by 16 -> 4 * 37^2!
        # To drop to 37^2 we need denominator 4 (one vector with /4, or a 3rd /2)!
        # Let's check: does B = (-2, -37) even HAVE an element of norm 1 mod 4 -> (a+bi+cj+dk)/4 in Z_2?
        # In B_2 tensor Q_2, -2 = 2 * unit, so maximal order at 2 of M_2(Q_2) has basis 1, (i+?)/2, (1+i+j)/2, ... wait: 1/4 * (2*c0 + ...) means v^T G_0 v divisible by 16!
        # Let's test if 4 * Z[1, i, e2, e3] contains a Z-closed order of index 2 directly!
        sub_b = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(0)],
            [Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)],
        ]
        # Search for x = (c0*e0 + c1*e1 + c2*e2 + c3*e3)/2 with integer trace & integer norm
        # Norm of x is ((sum ci*ei)^2_norm)/4 -> check in Q:
        def qnorm_2_37(v):
            return v[0] ** 2 + 2 * v[1] ** 2 + 37 * v[2] ** 2 + 74 * v[3] ** 2
        def qmul_2_37(x, y):
            x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
            return [
                x0*y0 - 2*x1*y1 - 37*x2*y2 - 74*x3*y3,
                x0*y1 + x1*y0 + 37*x2*y3 - 37*x3*y2,
                x0*y2 - 2*x1*y3 + x2*y0 + 2*x3*y1,
                x0*y3 + x1*y2 - x2*y1 + x3*y0,
            ]
        # Candidate vectors in (1/2) Z^4 mod sub_b
        sb = [np.array(row, dtype=object) for row in sub_b]
        for c in itertools.product((0, 1), repeat=4):
            if c == (0, 0, 0, 0):
                continue
            x = sum((c[k] * sb[k] for k in range(4)), np.zeros(4, dtype=object)) / 2
            tr_x = 2 * x[0]
            nr_x = qnorm_2_37(x)
            if tr_x.denominator != 1 or nr_x.denominator != 1:
                continue
            # Try replacing any basis vector whose deletion still keeps Z-closure or taking HNF of sb + [x]
            # Wait: compute 4D basis of Z*sb + Z*x via denominator-4 integer HNF
            vecs = [np.array([int(4 * t) for t in v], dtype=np.int64) for v in sb + [x]]
            H = col_hnf_rect(np.array(vecs, dtype=np.int64).T)
            cand = [[Fraction(int(H[r, col]), 4) for r in range(4)] for col in range(4)]
            # Check closure & det(G) == 37^2
            try:
                qa = QuatAlg(-2, -37, cand, 37)
                return qa
            except AssertionError:
                continue
        raise RuntimeError("Could not build maximal order for N=37")
    raise ValueError(f"Unsupported N={N}")


def col_hnf_rect(mat: np.ndarray) -> np.ndarray:
    """Exact integer column Hermite Normal Form of a (4 x K) matrix of rank 4.
    Returns upper-triangular (wait: row-reduced or column-lower-triangular) canonical 4x4 matrix
    with positive diagonal and entries above/left in [0, diag-1]."""
    # Use transposed row-HNF on mat.T (K x 4) -> (4 x 4) upper triangular, then transpose back -> lower triangular!
    A = [list(map(int, row)) for row in mat.T]
    nrows = len(A)
    ncols = len(A[0])
    r = 0
    for c in range(ncols):
        # Euclidean reductions in column c among rows >= r
        while True:
            nz = [i for i in range(r, nrows) if A[i][c] != 0]
            if not nz:
                break
            if len(nz) == 1:
                piv = nz[0]
                if piv != r:
                    A[r], A[piv] = A[piv], A[r]
                if A[r][c] < 0:
                    A[r] = [-x for x in A[r]]
                break
            piv = min(nz, key=lambda i: abs(A[i][c]))
            if piv != r:
                A[r], A[piv] = A[piv], A[r]
            if A[r][c] < 0:
                A[r] = [-x for x in A[r]]
            pv = A[r][c]
            for i in range(r + 1, nrows):
                if A[i][c] != 0:
                    q = A[i][c] // pv
                    A[i] = [A[i][k] - q * A[r][k] for k in range(ncols)]
        if r < nrows and A[r][c] != 0:
            # Reduce rows above r in column c to [0, A[r][c]-1]
            pv = A[r][c]
            for i in range(r):
                if A[i][c] != 0:
                    q = A[i][c] // pv
                    A[i] = [A[i][k] - q * A[r][k] for k in range(ncols)]
            r += 1
    assert r == 4, f"Expected rank 4, got {r}"
    # Transpose back: A[:4] transposed gives canonical 4x4 lower-triangular basis
    H = np.array(A[:4], dtype=np.int64).T
    return H


def det4_exact(B: np.ndarray) -> int:
    """Exact integer determinant of 4x4 matrix."""
    M = [[int(B[i, j]) for j in range(4)] for i in range(4)]
    def det3(r0, r1, r2, c0, c1, c2):
        return (
            M[r0][c0] * (M[r1][c1] * M[r2][c2] - M[r1][c2] * M[r2][c1])
            - M[r0][c1] * (M[r1][c0] * M[r2][c2] - M[r1][c2] * M[r2][c0])
            + M[r0][c2] * (M[r1][c0] * M[r2][c1] - M[r1][c1] * M[r2][c0])
        )
    return (
        M[0][0] * det3(1, 2, 3, 1, 2, 3)
        - M[0][1] * det3(1, 2, 3, 0, 2, 3)
        + M[0][2] * det3(1, 2, 3, 0, 1, 3)
        - M[0][3] * det3(1, 2, 3, 0, 1, 2)
    )


def lll_reduce(basis_cols: np.ndarray, G: np.ndarray, delta: float = 0.75) -> np.ndarray:
    """LLL reduction on integer 4x4 basis matrix (columns) w.r.t. quadratic form x^T G x."""
    B = [basis_cols[:, i].astype(np.int64).copy() for i in range(4)]
    Gf = G.astype(float)

    def gso():
        Bs = []
        mu = np.zeros((4, 4))
        norms = np.zeros(4)
        for i in range(4):
            v = B[i].astype(float)
            for j in range(i):
                mu[i, j] = float(v @ Gf @ Bs[j]) / norms[j]
                v = v - mu[i, j] * Bs[j]
            Bs.append(v)
            norms[i] = float(v @ Gf @ v)
        return mu, norms

    k = 1
    while k < 4:
        mu, norms = gso()
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                q = int(round(mu[k, j]))
                B[k] = B[k] - q * B[j]
                mu, norms = gso()
        if norms[k] >= (delta - mu[k, k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return np.column_stack(B)


def count_vectors_of_norm(B_cols: np.ndarray, qa: QuatAlg, target_norm: int, stop_after_one: bool = False) -> int:
    """Count vectors v in Z-span(B_cols) with qa.norm(v) == target_norm via LLL + Cholesky."""
    B_red = lll_reduce(B_cols, qa.G)
    Q_mat = (B_red.T @ qa.G @ B_red).astype(float) / 2.0  # Q(c) = c^T Q_mat c
    Q_inv = np.linalg.inv(Q_mat)
    bounds = [int(math.sqrt(target_norm * Q_inv[i, i])) + 1 for i in range(4)]
    # Better: recursive Cholesky enumeration for speed & exactness
    L = np.linalg.cholesky(Q_mat).T  # upper-triangular: c^T Q c = ||L c||^2
    # Wait: Cholesky gives L_low L_low^T = Q_mat -> L_low^T c has squared norm c^T Q c.
    U = np.linalg.cholesky(Q_mat).T
    Uinv = np.linalg.inv(U)
    # Enumerate backwards from index 3 down to 0
    cnt = 0

    def rec(idx: int, rem: float, c_tail: list[int]):
        nonlocal cnt
        if idx < 0:
            # Check exact integer norm
            vec = sum((c_tail[k] * B_red[:, k] for k in range(4)), np.zeros(4, dtype=np.int64))
            if qa.norm(vec) == target_norm:
                cnt += 1
            return
        # Diagonal term (U[idx, idx] * c_idx + shift)^2 <= rem + eps
        shift = sum(U[idx, j] * c_tail[j - idx - 1] for j in range(idx + 1, 4))
        u_diag = U[idx, idx]
        r_bound = math.sqrt(max(0.0, rem + 1e-9))
        c_min = math.ceil((-r_bound - shift) / u_diag - 1e-9)
        c_max = math.floor((r_bound - shift) / u_diag + 1e-9)
        for c in range(c_min, c_max + 1):
            d = u_diag * c + shift
            rec(idx - 1, rem - d * d, [c] + c_tail)
            if stop_after_one and cnt > 0:
                return

    rec(3, float(target_norm), [])
    return cnt


def ideal_norm(B: np.ndarray) -> int:
    d = abs(det4_exact(B))
    n = math.isqrt(d)
    assert n * n == d, f"Ideal index {d} is not a square!"
    return n


def ideal_product(qa: QuatAlg, A: np.ndarray, B: np.ndarray) -> np.ndarray:
    """HNF of Z-span{a_i * b_j} in O_0-coordinates."""
    cols = []
    for i in range(4):
        L_ai = qa.left_mul_mat(A[:, i])
        for j in range(4):
            cols.append(L_ai @ B[:, j])
    return col_hnf_rect(np.column_stack(cols))


def right_order_basis(qa: QuatAlg, I: np.ndarray) -> tuple[np.ndarray, int]:
    """Return (B_R, n) where O_R(I) = (1/n) * B_R inside (1/n) O_0."""
    n = ideal_norm(I)
    conj_I = qa.C @ I
    prod = ideal_product(qa, conj_I, I)  # equals n * O_R(I) inside O_0
    assert np.all(prod % n == 0), "conj(I)*I not divisible by n(I)!"
    B_R = prod // n
    return B_R, n


def right_order_unit_halfcount(qa: QuatAlg, B_R: np.ndarray) -> int:
    """w(I) = #{x in O_R(I) : N(x) == 1} / 2. Since B_R <= O_0, N(x) == 1."""
    cnt = count_vectors_of_norm(B_R, qa, 1, stop_after_one=False)
    assert cnt % 2 == 0 and cnt >= 2
    return cnt // 2


def ideals_equivalent(qa: QuatAlg, I: np.ndarray, nI: int, J: np.ndarray, nJ: int) -> bool:
    """I ~ J iff conj(I) * J contains a vector of norm n(I) * n(J)."""
    conj_I = qa.C @ I
    L_IJ = ideal_product(qa, conj_I, J)
    return count_vectors_of_norm(L_IJ, qa, nI * nJ, stop_after_one=True) > 0


def maximal_left_subideals_mod_p(qa: QuatAlg, I: np.ndarray, B_R: np.ndarray, p: int) -> list[np.ndarray]:
    """Return the p+1 integral left O_0-ideals I * J of norm n(I) * p,
    where J runs over maximal left O_R(I)-ideals of norm p."""
    # Since I * (B_R * alpha + p * B_R) = (I * alpha) + p * I, and both B_R and I are in O_0:
    # Check: B_R is a Z-basis of O_R(I) directly (because n cancels? Wait: O_R(I) = B_R in O_0! Notice B_R HAS determinant 1? Wait: det(B_R) = 1!).
    # Yes! B_R is an order isomorphic to O_R(I) with det(B_R) == 1 in O_0! Wait: conj(I)*I has det n^4 -> divided by n gives det(B_R) = 1?
    # Check: I has [O_0 : I] = n^2. O_R(I) has the SAME covolume as O_0, i.e. det(B_R) == 1 in O_0?
    # Wait: O_R(I) is NOT necessarily contained in O_0! So right_order_basis might NOT have prod % n == 0 if O_R(I) \not\subset O_0!
    # Aha! Think carefully: if conj(I)*I = n * O_R(I), and O_R(I) has covolume 1 relative to O_0, then O_R(I) <= (1/n) O_0,
    # so n * O_R(I) <= O_0 is ALWAYS integral, with det(n * O_R(I)) = n^4!
    # Wait: then (n * O_R(I)) is NOT divisible by n if O_R(I) \not\subset O_0! Good catch!!
    pass


def right_order_scaled(qa: QuatAlg, I: np.ndarray) -> tuple[np.ndarray, int]:
    """Return (S_R, m) where m * O_R(I) = S_R <= O_0 (minimal positive m dividing n(I), here m = n(I)).
    Actually S_R = conj(I) * I has exact identity S_R = n(I) * O_R(I) <= O_0,
    and for any x in S_R, (x/n) has integral norm -> N_{O_0}(x) divisible by n^2!"""
    n = ideal_norm(I)
    conj_I = qa.C @ I
    S_R = ideal_product(qa, conj_I, I)  # = n * O_R(I) <= O_0
    return S_R, n


def norm_p_left_subideals(qa: QuatAlg, I: np.ndarray, nI: int, S_R: np.ndarray, p: int) -> list[np.ndarray]:
    """Return all p+1 distinct integral left O_0-ideals of the form I * J <= I with [I : I*J] = p^2.
    Here S_R = nI * O_R(I) <= O_0. Since gcd(p, nI) may be > 1, we reduce p-divisors:
    Wait: for BFS and B(p), choose an integral representative I in the SAME class with gcd(n(I), p) == 1,
    OR simply compute I * y (mod p*I) for y in S_R!
    Wait: if gcd(nI, p) == 1, then in S_R / p S_R, division by nI is invertible mod p!
    What if p | nI? Can we just scale/replace I by an equivalent integral ideal of norm coprime to p, OR
    construct O_R(I) using small scalar m dividing nI (we only divide by gcd factors? Wait: even simpler!
    In S_R, S_R = nI * O_R(I). If gcd(nI, p) == 1, then every left O_R(I)-ideal of norm p is
    (1/nI) * (S_R * y + p * S_R) for y in S_R with p | (N(y)/nI^2) and y not in p * S_R!
    AND what if p | nI? We can take any equivalent ideal I' of norm coprime to {2,3,5,7} —
    wait, let's check: does every ideal class contain an integral ideal of norm prime to {2,3,5,7}, or
    at least prime to p? YES, by strong approximation / prime-splitting, OR even easier:
    compute the EXACT denominator `d_R` of O_R(I) (minimal integer d such that d * O_R(I) <= O_0), and
    for p, enumerate left subideals directly on `I` via `R_mat` over Q or on `O_0` via `I' ~ I` with p \nmid n(I')!).
    """
    # Let's make sure p \nmid nI! If p | nI, replace (I, nI) by an equivalent integral ideal I' with p \nmid nI'
    # Wait: how? Just sample tiny combinations in conj(I) or note that we can find a vector beta in I
    # wait: conj(I) * O_0 = conj(I); take any primitive vector alpha in I with gcd(N(alpha)/nI, p) == 1!
    # Wait: if alpha in I, then I * (conj(alpha) / N(alpha)) ? Wait: I = O_0 * ... no,
    # if alpha in I, then J' = O_0 * conj(alpha) ... Wait: if beta in conj(I) has N(beta) = nI * m with gcd(m, p) == 1,
    # then I' = (I * beta) / nI is an INTEGRAL left O_0-ideal of norm m, EQUIVALENT to I!!
    # Check: beta in conj(I) => I * beta <= I * conj(I) = nI * O_0, so (I * beta) / nI <= O_0!
    # And N(I * beta / nI) = (nI^2 * nI * m) / nI^2 ... wait: norm(I * beta) = nI * N(beta) = nI^2 * m,
    # dividing by nI divides norm by nI -> norm(I') = m!! AND gcd(m, p) == 1!
    if math.gcd(nI, p) != 1:
        conj_I = qa.C @ I
        # Search tiny linear combos of columns of conj_I for N(beta)/nI coprime to p
        beta = None
        for r in itertools.product(range(-3, 4), repeat=4):
            if not any(r):
                continue
            cand = sum((r[k] * conj_I[:, k] for k in range(4)), np.zeros(4, dtype=np.int64))
            nb = qa.norm(cand)
            assert nb % nI == 0
            m = nb // nI
            if m > 0 and math.gcd(m, p) == 1:
                beta = cand
                nI = m
                break
        assert beta is not None, f"Failed to move ideal off p={p}"
        Ib = ideal_product(qa, I, beta.reshape(4, 1) @ np.ones((1, 4), dtype=np.int64))
        # Simpler: right_mul_mat(beta) @ I!
        Ib = col_hnf_rect(qa.right_mul_mat(beta) @ I)
        assert np.all(Ib % ideal_norm(I) == 0) if False else True
        # Wait: old nI was overwritten above; use old_nI!
        raise AssertionError("unreachable")


def move_ideal_coprime_to(qa: QuatAlg, I: np.ndarray, nI: int, primes_prod: int) -> tuple[np.ndarray, int]:
    """Return an equivalent integral left O_0-ideal I' of minimal norm with gcd(n(I'), primes_prod) == 1."""
    if math.gcd(nI, primes_prod) == 1:
        return I, nI
    conj_I = lll_reduce(qa.C @ I, qa.G)
    best = None
    for lim in [2, 4, 7]:
        for r in itertools.product(range(-lim, lim + 1), repeat=4):
            if not any(r):
                continue
            beta = sum((r[k] * conj_I[:, k] for k in range(4)), np.zeros(4, dtype=np.int64))
            nb = qa.norm(beta)
            m = nb // nI
            if m > 0 and math.gcd(m, primes_prod) == 1:
                if best is None or m < best[0]:
                    best = (m, beta)
        if best is not None:
            m, beta = best
            Ib = qa.right_mul_mat(beta) @ I
            assert np.all(Ib % nI == 0)
            I_new = col_hnf_rect(Ib // nI)
            assert ideal_norm(I_new) == m
            return I_new, m
    raise RuntimeError("Could not find equivalent ideal coprime to primes_prod")


def maximal_norm_p_subideals(qa: QuatAlg, I: np.ndarray, nI: int, p: int) -> list[tuple[np.ndarray, int]]:
    """Compute all p+1 maximal subideals of I of norm nI * p (requires p != N)."""
    # First move I if needed so gcd(nI, p) == 1!
    if math.gcd(nI, p) != 1:
        I, nI = move_ideal_coprime_to(qa, I, nI, p)
    S_R, _ = right_order_scaled(qa, I)  # S_R = nI * O_R(I) <= O_0
    # Wait: check N(y) for y in S_R: y = nI * z with z in O_R(I), so N(y) = nI^2 * N(z),
    # hence p | N(z) <==> p | N(y) (since gcd(nI, p) == 1!).
    # Wait: S_R is closed under Z-addition, AND for y in S_R, (S_R * y) / nI = (nI O_R * nI z) / nI = nI (O_R * z).
    # What is I * z when z = y / nI?
    # I * z = (I * y) / nI! Wait: IS (I * y) divisible by nI?!
    # YES! Because y in S_R = nI * O_R(I) => z = y/nI in O_R(I) => I * z <= I!
    # Therefore I * y <= nI * I ALWAYS!!
    # Check: (I * y) / nI + p * I IS an integral subideal of I of norm nI * p whenever y not in p * S_R and p | N(y)!!
    pI = p * I
    subideals = []
    seen = set()

    def try_vec(coeffs):
        y = sum((coeffs[k] * S_R[:, k] for k in range(4)), np.zeros(4, dtype=np.int64))
        if qa.norm(y) % p != 0:
            return
        # Compute I * y / nI
        Iy = qa.right_mul_mat(y) @ I
        assert np.all(Iy % nI == 0)
        Iz = Iy // nI
        H = col_hnf_rect(np.hstack([Iz, pI]))
        key = tuple(H.flatten())
        if key not in seen:
            # Verify it is a proper index-p^2 subideal of I: norm(H) == nI * p
            if ideal_norm(H) == nI * p:
                seen.add(key)
                subideals.append((H, nI * p))

    # Iterate coeffs in F_p^4 (skipping (0,0,0,0)), stopping as soon as we have p+1 distinct subideals
    for coeffs in itertools.product(range(p), repeat=4):
        if not any(coeffs):
            continue
        try_vec(coeffs)
        if len(subideals) == p + 1:
            return subideals
    raise RuntimeError(f"Only found {len(subideals)} != {p+1} subideals at p={p}, N={qa.N}")


def build_brandt_matrices(N: int, primes: list[int]):
    """Build exact ideal-class representatives and Brandt matrices B(p) for prime level N."""
    qa = make_maximal_order(N)
    I0 = np.eye(4, dtype=np.int64)
    classes: list[tuple[np.ndarray, int]] = [(I0, 1)]

    # BFS with p = 2 (and p = 3 if needed) until Eichler-Deuring mass reaches (N-1)/12
    target_mass = Fraction(N - 1, 12)
    unit_w = []
    idx = 0
    while True:
        # Compute weights w_i for current classes
        while len(unit_w) < len(classes):
            I, nI = classes[len(unit_w)]
            S_R, _ = right_order_scaled(qa, I)
            # N(x) = 1 in O_R(I) <==> N(y) = nI^2 in S_R!
            cnt = count_vectors_of_norm(S_R, qa, nI * nI, stop_after_one=False)
            assert cnt % 2 == 0 and cnt >= 2
            unit_w.append(cnt // 2)
        cur_mass = sum(Fraction(1, w) for w in unit_w)
        if cur_mass == target_mass:
            break
        if idx >= len(classes):
            raise RuntimeError(f"BFS stalled at mass {cur_mass} < {target_mass}")
        I, nI = classes[idx]
        idx += 1
        for p_gen in [2, 3]:
            if p_gen == N:
                continue
            for J, nJ in maximal_norm_p_subideals(qa, I, nI, p_gen):
                if not any(ideals_equivalent(qa, J, nJ, K, nK) for K, nK in classes):
                    # Store a minimal-norm representative in the class (move coprime to 210 if desired, or keep J)
                    classes.append((J, nJ))

    h = len(classes)
    assert sum(Fraction(1, w) for w in unit_w) == target_mass

    # Compute B(p) for every p in primes
    B_mats = {}
    for p in primes:
        B = np.zeros((h, h), dtype=np.int64)
        for i, (I, nI) in enumerate(classes):
            for J, nJ in maximal_norm_p_subideals(qa, I, nI, p):
                matched = [j for j, (K, nK) in enumerate(classes)
                           if ideals_equivalent(qa, J, nJ, K, nK)]
                assert len(matched) == 1
                B[i, matched[0]] += 1
        # Verify row sums == p + 1
        assert all(int(B[i].sum()) == p + 1 for i in range(h))
        # Verify detailed balance w_j * B[i, j] == w_i * B[j, i]
        for i in range(h):
            for j in range(h):
                assert unit_w[j] * B[i, j] == unit_w[i] * B[j, i], (
                    f"Asymmetry at N={N}, p={p}, ({i},{j}): w={unit_w}, B={B}"
                )
        B_mats[p] = B

    # Verify commutativity B(p) B(q) == B(q) B(p)
    for p in primes:
        for q in primes:
            assert np.array_equal(B_mats[p] @ B_mats[q], B_mats[q] @ B_mats[p])

    return qa, classes, unit_w, B_mats


def simultaneous_hecke_eigenvalues(unit_w: list[int], B_mats: dict[int, np.ndarray], primes: list[int]):
    """Simultaneously diagonalise {B(p)} via symmetric W^{-1/2} B(p) W^{1/2}."""
    h = len(unit_w)
    sqrtW = np.diag([math.sqrt(w) for w in unit_w])
    inv_sqrtW = np.diag([1.0 / math.sqrt(w) for w in unit_w])

    # Symmetrise a generic linear combination of B(p) to split any accidental single-p degeneracy
    S_comb = np.zeros((h, h), dtype=float)
    for idx, p in enumerate(primes):
        Sp = inv_sqrtW @ B_mats[p].astype(float) @ sqrtW
        assert np.allclose(Sp, Sp.T, atol=1e-12)
        S_comb += (1.0 + 0.37 * idx + 0.13 * (idx ** 2)) * Sp

    _, U = np.linalg.eigh(S_comb)  # orthonormal columns in W-metric
    vecs_B = sqrtW @ U             # right eigenvectors of B(p) (B @ v = lam * v)
    # Identify Eisenstein eigenvector (all entries constant)
    eigs = []
    for col in range(h):
        v = vecs_B[:, col]
        vals = {}
        for p in primes:
            Bv = B_mats[p].astype(float) @ v
            idx_max = int(np.argmax(np.abs(v)))
            lam = Bv[idx_max] / v[idx_max]
            assert np.allclose(Bv, lam * v, atol=1e-9)
            vals[p] = lam
        is_eis = all(abs(vals[p] - (p + 1)) < 1e-8 for p in primes)
        eigs.append((is_eis, vals, v))
    return eigs


def theta_ternary_from_order(qa: QuatAlg, S_R: np.ndarray, nI: int, max_q: int) -> list[int]:
    """Gross ternary lattice L_i = {2x - Tr(x) : x in O_R(I)}, norm Q(z) = N(z) = 4N(x) - Tr(x)^2."""
    g_one = qa.one @ qa.G  # Tr(y) = g_one @ y since Tr(1 * conj(y)) = 1 . y
    A = []
    for k in range(4):
        y = S_R[:, k]
        tr_y = int(g_one @ y)
        z = 2 * y - tr_y * qa.one
        A.append([int(v) for v in z])
    # Exact row-HNF on 4x4 matrix A of rank 3 -> first 3 nonzero rows span L_S over Z
    r = 0
    for c in range(4):
        while True:
            nz = [i for i in range(r, 4) if A[i][c] != 0]
            if not nz:
                break
            if len(nz) == 1:
                if nz[0] != r:
                    A[r], A[nz[0]] = A[nz[0]], A[r]
                if A[r][c] < 0:
                    A[r] = [-x for x in A[r]]
                break
            piv = min(nz, key=lambda i: abs(A[i][c]))
            if piv != r:
                A[r], A[piv] = A[piv], A[r]
            if A[r][c] < 0:
                A[r] = [-x for x in A[r]]
            pv = A[r][c]
            for i in range(r + 1, 4):
                if A[i][c] != 0:
                    q = A[i][c] // pv
                    A[i] = [A[i][k] - q * A[r][k] for k in range(4)]
        if r < 4 and A[r][c] != 0:
            r += 1
    assert r == 3 and all(v == 0 for v in A[3]), f"Expected rank 3 ternary trace-0 lattice, got r={r}, A={A}"
    B3 = np.column_stack([np.array(A[i], dtype=np.int64) for i in range(3)])  # 4 x 3
    G3_num = B3.T @ qa.G @ B3
    assert np.all(G3_num % (nI * nI) == 0)
    G3_even = G3_num // (nI * nI)
    assert all(int(G3_even[k, k]) % 2 == 0 for k in range(3))
    Q3 = G3_even.astype(float) / 2.0
    Q3inv = np.linalg.inv(Q3)
    bounds = [int(math.sqrt(max_q * Q3inv[i, i])) + 1 for i in range(3)]
    counts = [0] * (max_q + 1)
    for c0 in range(-bounds[0], bounds[0] + 1):
        for c1 in range(-bounds[1], bounds[1] + 1):
            for c2 in range(-bounds[2], bounds[2] + 1):
                c = np.array([c0, c1, c2], dtype=np.int64)
                val = int(c @ G3_even @ c)
                assert val % 2 == 0
                q = val // 2
                if q <= max_q:
                    counts[q] += 1
    return counts


def weierstrass_ap(a1, a2, a3, a4, a6, p: int) -> int:
    pts = 1
    for x in range(p):
        rhs = (x ** 3 + a2 * x ** 2 + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                pts += 1
    return p + 1 - pts


def find_curve_disc_negN(N: int):
    """Find minimal curve(s) of form y^2 + y = x^3 + a2 x^2 + a4 x + a6 with disc == -N."""
    found = []
    for a2 in (-1, 0, 1):
        b2 = 4 * a2
        for a4 in range(-30, 31):
            b4 = 2 * a4
            for a6 in range(-60, 61):
                b6 = 4 * a6 + 1
                b8 = 4 * a2 * a6 + a2 - a4 * a4
                disc = -(b2 * b2 * b8) - 8 * (b4 ** 3) - 27 * (b6 ** 2) + 9 * b2 * b4 * b6
                if disc == -N or disc == N:
                    aps = tuple(weierstrass_ap(0, a2, 1, a4, a6, p) for p in [2, 3, 5, 7])
                    found.append(((0, a2, 1, a4, a6), disc, aps))
    return found



def det_exact(M) -> Fraction:
    """Exact determinant of a square integer matrix by fraction-valued Gaussian elimination."""
    A = [[Fraction(int(x)) for x in row] for row in M]
    n = len(A)
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for j in range(c, n):
                A[r][j] -= f * A[c][j]
    return det


def sieve_from_primes(ap: dict[int, int], X: int, k: int, N: int) -> list:
    """The multiplicative sieve (Lean: bell_mul_heckePoly_eq_one_iff, eulerProduct_bell).

    From a_p at the primes p <= X with p != N, build a_n for every n <= X prime to N:
    a_{mn} = a_m a_n for coprime m, n, and a_{p^{e+1}} = a_p a_{p^e} - p^{k-1} a_{p^{e-1}}.
    Entries divisible by N are None. O(X) operations after the prime values.
    """
    spf = list(range(X + 1))
    for i in range(2, int(X ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X + 1, i):
                if spf[j] == j:
                    spf[j] = i
    a: list = [0] * (X + 1)
    a[1] = 1
    for n in range(2, X + 1):
        q = spf[n]
        m, pe = n, 1
        while m % q == 0:
            m //= q
            pe *= q
        if q == N:
            a[n] = None
        elif m > 1:
            a[n] = None if (a[m] is None or a[pe] is None) else a[m] * a[pe]
        elif pe == q:
            a[n] = ap[q]
        else:
            a[n] = ap[q] * a[n // q] - q ** (k - 1) * a[n // (q * q)]
    return a


def run_part3():
    print("\n" + "=" * 78)
    print("PART 3: Non-CM Brandt Matrices B(p) by Exact Integer Linear Algebra")
    print("=" * 78)

    primes = [2, 3, 5, 7]
    # Also include 37a1 y^2+y=x^3-x (disc=37), 37b1 y^2+y=x^3+x^2-23x-50 (disc=37^3 -> verified directly)
    known_curves = {
        11: [(0, -1, 1, -10, -20)],
        19: [(0, 1, 1, -9, -15)],
        23: [],
        37: [(0, 0, 1, -1, 0), (0, 1, 1, -23, -50)],
        43: [(0, 1, 1, 0, 0)],
        67: [(0, 1, 1, -12, -21)],
    }
    expected_hw = {
        11: (2, [2, 3]),
        19: (2, [1, 2]),
        23: (3, [1, 2, 3]),
        37: (3, [1, 1, 1]),
        43: (4, [1, 1, 1, 2]),
        67: (6, [1, 1, 1, 1, 1, 2]),
    }

    stored_43 = None
    for N in [11, 19, 23, 37, 43, 67]:
        qa, classes, unit_w, B_mats = build_brandt_matrices(N, primes)
        h = len(classes)
        eigs = simultaneous_hecke_eigenvalues(unit_w, B_mats, primes)
        cusps = [(vals, v) for (is_eis, vals, v) in eigs if not is_eis]
        assert len(cusps) == h - 1

        exp_h, exp_w = expected_hw[N]
        assert h == exp_h, f"N={N}: h={h} != {exp_h}"
        assert sorted(unit_w) == exp_w, f"N={N}: w={sorted(unit_w)} != {exp_w}"

        # Compute exact #E(F_p) traces from the known Weierstrass equations (and check disc=-67 if any)
        curve_aps = [tuple(weierstrass_ap(*c, p) for p in primes) for c in known_curves[N]]
        for tup in curve_aps:
            found = any(
                all(abs(vals[p] - ev) < 1e-8 for p, ev in zip(primes, tup))
                for vals, _ in cusps
            )
            assert found, f"Missing expected curve a_p={tup} at level {N}! Got {[v for v, _ in cusps]}"

        # Verify irrational Galois orbits at N=23 (Q(sqrt(5))) and N=43 (Q(sqrt(2)))
        if N == 23:
            lam2s = sorted(float(vals[2]) for vals, _ in cusps)
            s5 = math.sqrt(5.0)
            assert np.allclose(lam2s, [(-1 - s5) / 2, (-1 + s5) / 2], atol=1e-9)
        if N == 43:
            irr2s = sorted(float(vals[2]) for vals, _ in cusps if abs(vals[2] - (-2.0)) > 1e-6)
            s2 = math.sqrt(2.0)
            assert np.allclose(irr2s, [-s2, s2], atol=1e-9)
            stored_43 = (qa, classes, unit_w, B_mats, cusps)
        if N == 67:
            stored_67 = (qa, classes, unit_w, B_mats, cusps)

        print(f"  [PASS] N={N:2d}: h={h}, weights={sorted(unit_w)}, sum(1/w)={(N-1)/12:.4f} | B(p) commute & match")
        for idx, (vals, _) in enumerate(cusps):
            evs = tuple(round(float(vals[p]), 4) if abs(vals[p] - round(vals[p])) > 1e-8 else int(round(vals[p]))
                        for p in primes)
            print(f"         cusp #{idx+1}: (a_2, a_3, a_5, a_7) = {evs}")

    # Bonus A (rank 0, N = 67): Automatic Gross / Waldspurger weight-3/2 theta cusp for 67a1
    qa67, cls67, w67, B67, cusps67 = stored_67
    _, v67a1 = next((vals, v) for vals, v in cusps67
                    if abs(vals[2] - 2.0) < 1e-8 and abs(vals[3] - (-2.0)) < 1e-8)
    assert abs(sum(v67a1[i] / w67[i] for i in range(6))) < 1e-9
    w_vec67 = [v67a1[i] / w67[i] for i in range(6)]
    thetas_T67 = [theta_ternary_from_order(qa67, right_order_scaled(qa67, I)[0], nI, 55)
                  for I, nI in cls67]
    g67 = [sum(w_vec67[i] * thetas_T67[i][q] for i in range(6)) for q in range(56)]
    neg_D = [3, 4, 7, 8, 11, 15, 19, 20, 23, 24, 31, 35, 39, 40, 47, 51, 52, 55]
    nonzero_mags = [abs(g67[absD]) for absD in neg_D if abs(g67[absD]) > 1e-6]
    norm_c = min(nonzero_mags)
    # Normalise so smallest nonzero magnitude is 2 (matching integer Gross normalisation at |D|=4: 1 or 2)
    g67 = [round(x / norm_c, 6) for x in g67]
    print(f"\n  Rank-0 67a1 automatic eigenvector [v_i/w_i] = {[round(x / max(abs(y) for y in w_vec67), 4) for x in w_vec67]}")
    print("  Gross weight-3/2 theta cusp g_67a1(q) at negative fundamental discriminants |D| <= 55:")
    for absD in neg_D:
        D = -absD
        chi_67 = kronecker(D, 67)
        # 67a1 has w(E)=+1 (rank 0); for D < 0, w(E^D) = chi_D(-67) * (+1) = -(D / 67)
        w_twist = -chi_67
        cD = g67[absD]
        if w_twist == -1:
            assert abs(cD) < 1e-6, f"Root number -1 failed to vanish at D={D}: c={cD}"
        print(f"    D={D:3d}: (D/67)={chi_67:+d}, w(67a1^D)={w_twist:+d}, c({absD:2d}) = {cD:+.4f}")
    assert abs(g67[4]) > 1e-6 and abs(g67[15]) > 1e-6 and abs(g67[19]) > 1e-6 and abs(g67[23]) > 1e-6
    print("  [PASS] g_67a1 vanishes at EVERY root-number -1 twist and detects rank-0 nonvanishing!")

    # Bonus B (rank 1, N = 43): Ternary vanishes (L(43a1,1)=0), while quaternary Brandt difference gives f_43a1(q)
    qa43, cls43, w43, B43, cusps43 = stored_43
    _, v43a1 = next((vals, v) for vals, v in cusps43 if abs(vals[2] - (-2.0)) < 1e-8)
    w_vec43 = [round(float(v43a1[i] / max(abs(x) for x in v43a1)), 4) for i in range(4)]
    print(f"\n  Rank-1 43a1 automatic eigenvector v43a1 = {w_vec43}")
    # Verify ternary vanishes identically (L(43a1, 1) = 0, conjugate non-principal orders have identical ternary theta)
    thetas_T43 = [theta_ternary_from_order(qa43, right_order_scaled(qa43, I)[0], nI, 30)
                  for I, nI in cls43]
    g43_tern = [sum(w_vec43[i] / w43[i] * thetas_T43[i][q] for i in range(4)) for q in range(31)]
    assert max(abs(x) for x in g43_tern) < 1e-9
    print("  [PASS] Ternary combination for rank-1 43a1 vanishes identically (L(43a1,1)=0; conjugate orders)")
    # Quaternary Brandt theta difference at row i0 = argmax|v43a1|: (1/v[i0]) sum_j (v[j] / (2*w[j])) Theta_{Q_{i0,j}} == f_43a1(q)
    i0 = max(range(4), key=lambda idx: abs(v43a1[idx]))
    Ii, nIi = cls43[i0]
    conj_Ii = qa43.C @ Ii
    f43_from_theta = []
    for m in range(1, 16):
        val = 0.0
        for j, (Ij, nIj) in enumerate(cls43):
            if abs(v43a1[j]) < 1e-9:
                continue
            L_ij = ideal_product(qa43, conj_Ii, Ij)
            r_m = count_vectors_of_norm(L_ij, qa43, m * nIi * nIj, stop_after_one=False)
            val += (v43a1[j] / (2.0 * w43[j])) * r_m
        f43_from_theta.append(int(round(val / v43a1[i0])))
    # Check primes 2, 3, 5, 7, 11, 13 directly against 43a1: y^2 + y = x^3 + x^2
    for p in [2, 3, 5, 7, 11, 13]:
        ap_curve = weierstrass_ap(0, 1, 1, 0, 0, p)
        assert f43_from_theta[p - 1] == ap_curve, f"p={p}: {f43_from_theta[p-1]} != {ap_curve}"
    print(f"  [PASS] Quaternary Brandt series from v43a1 reproduces f_43a1(q) = {f43_from_theta[:13]} (matches #E(F_p) through p=13!)")

    # Bonus C: the testing trick (docs/DIRICHLET-ALGEBRA-STRUCTURE.md section 4). Compute B(p)
    # only at the primes up to the Sturm bound, check the eigenvalues exactly, and fill in every
    # other coefficient with the multiplicative sieve. The composites are then checked against
    # two independent full expansions: eta(z)^2 eta(11z)^2 at level 11 and the quaternary
    # Brandt theta series at level 43 (Bonus B), which count lattice points at every m.
    print("\n  Bonus C: Brandt a_p at primes only, the rest by the multiplicative sieve")
    sieve_primes = [2, 3, 5, 7, 11, 13]
    sieved = {}
    for N, curves in known_curves.items():
        if not curves:
            continue
        ps = [p for p in sieve_primes if p != N]
        sturm = (2 * (N + 1)) // 12          # k [SL2(Z) : Gamma0(N)] / 12 with k = 2, N prime
        assert all(p in ps for p in range(2, sturm + 1) if all(p % d for d in range(2, p))), (N, sturm)
        _, _, _, B_full = build_brandt_matrices(N, ps)
        for curve in curves:
            ap_curve = {p: weierstrass_ap(*curve, p) for p in ps}
            for p in ps:   # exact: a_p is a root of the integer characteristic polynomial of B(p)
                Bp = B_full[p]
                assert det_exact(Bp - ap_curve[p] * np.eye(Bp.shape[0], dtype=np.int64)) == 0, (N, p)
            a = sieve_from_primes(ap_curve, sturm, 2, N)
            sieved[(N, curve)] = ap_curve
            print(f"  [PASS] N={N}: a_p of {curve} is an exact eigenvalue of B(p) for p in {ps}; "
                  f"Sturm bound {sturm}, a_1..a_{sturm} = {a[1:sturm + 1]}")
    # Level 11: primes <= 13 from Brandt, larger primes from point counts, all composites by sieve
    X = 80
    ap11 = dict(sieved[(11, known_curves[11][0])])
    for p in range(17, X + 1):
        if all(p % d for d in range(2, p)):
            ap11[p] = weierstrass_ap(*known_curves[11][0], p)
    a11 = sieve_from_primes(ap11, X, 2, 11)
    eta11 = q_mul(eta_prod(X + 1, 1, 2), eta_prod(X + 1, 11, 2))   # q^{-1} eta(z)^2 eta(11z)^2
    for n in range(1, X + 1):
        if n % 11:
            assert a11[n] == eta11[n - 1], (n, a11[n], eta11[n - 1])
    print(f"  [PASS] N=11: sieved a_n == coefficients of eta(z)^2 eta(11z)^2 for all n <= {X} prime to 11")
    # Level 43: the sieve against the lattice-point counts of Bonus B, composites included
    a43 = sieve_from_primes(sieved[(43, known_curves[43][0])], 15, 2, 43)
    assert a43[1:16] == f43_from_theta[:15], (a43[1:16], f43_from_theta[:15])
    print(f"  [PASS] N=43: sieved a_1..a_15 == quaternary theta counts {f43_from_theta[:15]}")


def run_part4():
    """S57 checks: Redheffer, Witt addition, the operator Bell series, isogeny counts."""
    import random
    from math import gcd
    print("\nPart 4: S57 (docs/DIRICHLET-ALGEBRA-STRUCTURE.md section 5)")

    def mobius(n):
        res, m, d = 1, n, 2
        while d * d <= m:
            if m % d == 0:
                m //= d
                if m % d == 0:
                    return 0
                res = -res
            d += 1
        return -res if m > 1 else res

    # Item 6: det of Redheffer's matrix is the Mertens function
    for N in range(1, 41):
        R = [[1 if (j == 1 or j % i == 0) else 0 for j in range(1, N + 1)] for i in range(1, N + 1)]
        assert det_exact(R) == sum(mobius(n) for n in range(1, N + 1)), N
    print("  [PASS] det R_N == M(N) for N <= 40")

    # Item 1: Witt addition via the ghost map, against E(x)E(y), to degree D
    D = 14
    rng = random.Random(57)

    def wprod(x):                       # E(x) = prod (1 - x_n X^n) to degree D
        E = [Fraction(0)] * (D + 1)
        E[0] = Fraction(1)
        for n in range(1, D + 1):
            new = E[:]
            for m in range(n, D + 1):
                new[m] -= x[n] * E[m - n]
            E = new
        return E

    def ghost(x):
        return [None] + [sum(d * x[d] ** (n // d) for d in range(1, n + 1) if n % d == 0)
                         for n in range(1, D + 1)]

    def unghost(w):                     # solve w_n = sum_{d | n} d x_d^{n/d} for x_n
        x = [None] * (D + 1)
        for n in range(1, D + 1):
            rest = sum(d * x[d] ** (n // d) for d in range(1, n) if n % d == 0)
            x[n] = Fraction(w[n] - rest, n)
        return x

    for _ in range(5):
        x = [None] + [rng.randint(-3, 3) for _ in range(D)]
        y = [None] + [rng.randint(-3, 3) for _ in range(D)]
        gx, gy = ghost(x), ghost(y)
        s_ = unghost([None] + [gx[n] + gy[n] for n in range(1, D + 1)])
        assert all(v.denominator == 1 for v in s_[1:])
        Ex, Ey, Es = wprod(x), wprod(y), wprod(s_)
        prod = [sum(Ex[i] * Ey[m - i] for i in range(m + 1)) for m in range(D + 1)]
        assert Es == prod
    print(f"  [PASS] Witt sums are integral and E(x + y) == E(x) E(y) to degree {D} (5 random pairs)")

    # Item 2: operator Bell series on random q-series, weight k = 12
    k, L = 12, 400

    def hecke(n, F, M):
        return [sum(d ** (k - 1) * F[m * n // (d * d)] for d in range(1, n + 1)
                    if m % d == 0 and n % d == 0) for m in range(M)]
    F = [rng.randint(-5, 5) for _ in range(L)]
    for p in (2, 3):
        for e in range(3):
            M = L // p ** (e + 3)
            lhs = hecke(p, hecke(p ** (e + 1), F, M * p), M)
            rhs = [a + p ** (k - 1) * b for a, b in
                   zip(hecke(p ** (e + 2), F, M), hecke(p ** e, F, M))]
            assert lhs == rhs, (p, e)
    for m_, n_ in ((2, 3), (3, 4), (4, 5)):
        M = L // (m_ * n_ * m_)
        assert hecke(m_, hecke(n_, F, M * m_), M) == hecke(m_ * n_, F, M)
    print("  [PASS] T_p T_{p^(e+1)} == T_{p^(e+2)} + p^11 T_{p^e} and T_m T_n == T_mn on a random q-series")

    # Item 3: r_2(m) r_2(n) == 4 r_2(mn) for coprime m, n
    def r2(n):
        b = int(n ** 0.5) + 1
        return sum(1 for a in range(-b, b + 1) for c in range(-b, b + 1) if a * a + c * c == n)
    for m_ in range(1, 26):
        for n_ in range(1, 26):
            if gcd(m_, n_) == 1:
                assert r2(m_) * r2(n_) == 4 * r2(m_ * n_), (m_, n_)
    print("  [PASS] r_2(m) r_2(n) == 4 r_2(mn) for coprime m, n <= 25")


if __name__ == "__main__":
    N, Mz, theta_hex, chi_m3 = run_part1()
    run_part2(N, Mz, theta_hex, chi_m3)
    run_part3()
    run_part4()
    print("\nALL PARTS PASSED CLEANLY.")
