"""S44 stage 5: Weil-type Jacobians. The curve C: y^2 = x h(x^2) with sigma(x, y) = (-x, iy), and where the Schottky
form vanishes on the Weil family.

C has branch points 0, +-a_1, ..., +-a_4 (h(t) = prod (t - a_j^2)) and infinity: genus 4, hyperelliptic. sigma^2 is
the hyperelliptic involution (y -> -y), which acts by -1 on H_1; sigma^* omega_k = (-1)^k i omega_k on
omega_k = x^k dx / y (k = 0..3): eigenvalues i, -i, i, -i.

Asserts (a = (0.6, 1.3, 2.1, 3.2); period machinery of genus4_jacobian.py):
A. sigma on the segment cycles: sigma_* gamma_j = (-1)^{j+1} gamma_{7-j}. Read off from the periods: for every j the four
   ratios (-1)^k i P[k][j] / P[k][7-j] (k = 0..3) agree and equal (-1)^{j+1} to 1e-12.
B. In the symplectic basis sigma_* is an integral matrix M with M^T J_symp M = J_symp and M^2 = -1, and M J_Z = J_Z M
   to 1e-12 (J_Z the complex structure of Z, Siegel convention): the Jacobian carries Q(i) = Z[M].
C. Signature (2, 2): the joint eigenspaces {M = i, J_Z = i} and {M = i, J_Z = -i} in C^8 both have dimension 2.
D. The hermitian form H(x, y) = E(x, My) + i E(x, y) (E the intersection form): its real part E(x, My) is a symmetric
   integral form of signature (4, 4) (= 2 x (2, 2)); A_1, ..., A_4 is a Z[i]-basis (det(A, MA) = +-1), and the Gram
   matrix of H in it has determinant det_H (printed), with the discriminant class of det_H in Q^x / Nm Q(i)^x.
E. The Jacobian is hyperelliptic (10 of 136 even theta constants vanish) and the Schottky form vanishes: |J|/|f4^2| < 1e-12.
F. The Weil family of S43 stage 6 (Q(i) acting by (i, i, -i, -i) on E_i^4, H = diag(1, 1, -1, -1)): at the CM point
   i 1_4 (E_i^4) J = 0; at the three Cayley points g = (1 - X)^{-1}(1 + X), X in u(H)(Q), the period matrix
   Z' = C^{-1} D + i C^{-1} of g J0 g^{-1} is symmetric with Im Z' > 0 (and J_{Z'} = g J0 g^{-1}); after Siegel
   reduction (LLL on Im Z', Re Z' mod 1, Z_11 -> -1/Z_11; the ratio J/f4^2 is invariant, checked at one point against
   the unreduced Z' with a longer sum) |J|/|f4^2| > 1e-7 at all three: these Weil-type fourfolds are neither Jacobians
   nor products. (Two even theta constants vanish at each; observed, not analysed.)
"""
import cmath
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from genus4_jacobian import seg_period, tridiag, symplectic_basis, cinv, chol_ok, lam_min, period_matrix  # noqa
from schottky_theta import theta_consts, f4_f8, R_for                                                     # noqa
from weil_classes import M_eps, lie_algebra, matmul, inverse, identity, J0                               # noqa

G = 4
A_PARAM = (0.6, 1.3, 2.1, 3.2)


def fmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def J_of_Z(Z):
    n = len(Z)
    X = [[Z[i][j].real for j in range(n)] for i in range(n)]
    Y = [[Z[i][j].imag for j in range(n)] for i in range(n)]
    Yi = [[x.real for x in r] for r in cinv(Y)]
    XYi, YiX = fmul(X, Yi), fmul(Yi, X)
    XYiX = fmul(XYi, X)
    top = [[-XYi[i][j] for j in range(n)] + [-(Y[i][j] + XYiX[i][j]) for j in range(n)] for i in range(n)]
    bot = [[Yi[i][j] for j in range(n)] + [YiX[i][j] for j in range(n)] for i in range(n)]
    return top + bot


def crank(rows, tol=1e-9):
    M = [list(r) for r in rows]
    rk, ncols = 0, len(M[0])
    for c in range(ncols):
        p = max(range(rk, len(M)), key=lambda i: abs(M[i][c]), default=None)
        if p is None or abs(M[p][c]) < tol:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def int_signature(S):
    A = [[Fr(x) for x in r] for r in S]
    pos = neg = 0
    while A:
        n = len(A)
        k = next((i for i in range(n) if A[i][i] != 0), None)
        if k is None:
            i, j = next((i, j) for i in range(n) for j in range(n) if A[i][j] != 0)
            for t in range(n):
                A[i][t] += A[j][t]
            for t in range(n):
                A[t][i] += A[t][j]
            k = i
        d = A[k][k]
        pos, neg = (pos + 1, neg) if d > 0 else (pos, neg + 1)
        rest = [t for t in range(n) if t != k]
        A = [[A[s][t] - A[s][k] * A[k][t] / d for t in rest] for s in rest]
    return pos, neg


def sum_two_squares(n):
    """n = x^2 + y^2 with x, y rational iff every prime 3 mod 4 divides n to an even power (n a positive rational)."""
    n = Fr(n)
    for m in (n.numerator, n.denominator):
        p, k = 2, m
        while p * p <= k:
            e = 0
            while k % p == 0:
                k //= p
                e += 1
            if p % 4 == 3 and e % 2:
                return False
            p += 1
        if k > 1 and k % 4 == 3:
            return False
    return True


def lll_gram(Y):
    n = len(Y)
    U = [[float(i == j) for j in range(n)] for i in range(n)]

    def gso():
        Gm = [[sum(U[a][i] * Y[i][j] * U[b][j] for i in range(n) for j in range(n)) for b in range(n)] for a in range(n)]
        mu, Bn = [[0.0] * n for _ in range(n)], [0.0] * n
        for i in range(n):
            Bn[i] = Gm[i][i]
            for j in range(i):
                mu[i][j] = (Gm[i][j] - sum(mu[j][l] * mu[i][l] * Bn[l] for l in range(j))) / Bn[j]
                Bn[i] -= mu[i][j] ** 2 * Bn[j]
        return mu, Bn

    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            mu, Bn = gso()
            q = round(mu[k][j])
            if q:
                U[k] = [a - q * b for a, b in zip(U[k], U[j])]
        mu, Bn = gso()
        if Bn[k] >= (0.75 - mu[k][k - 1] ** 2) * Bn[k - 1]:
            k += 1
        else:
            U[k], U[k - 1] = U[k - 1], U[k]
            k = max(k - 1, 1)
    return [[int(round(x)) for x in r] for r in U]


def reduce_siegel(Z):
    n = len(Z)
    for _ in range(60):
        U = lll_gram([[Z[i][j].imag for j in range(n)] for i in range(n)])
        Z = [[sum(U[i][a] * Z[a][b] * U[j][b] for a in range(n) for b in range(n)) for j in range(n)] for i in range(n)]
        Z = [[Z[i][j] - round(Z[i][j].real) for j in range(n)] for i in range(n)]
        if abs(Z[0][0]) >= 1:
            return Z
        z = Z[0][0]
        W = [[0j] * n for _ in range(n)]
        W[0][0] = -1 / z
        for j in range(1, n):
            W[0][j] = W[j][0] = Z[0][j] / z
        for i in range(1, n):
            for j in range(1, n):
                W[i][j] = Z[i][j] - Z[i][0] * Z[0][j] / z
        Z = W
    raise RuntimeError("Siegel reduction did not converge")


def ratio_and_vanishing(Z, R=None):
    if R is None:
        R = R_for(0.95 * lam_min([[Z[i][j].imag for j in range(G)] for i in range(G)]))
    th = theta_consts(Z, R)
    mx = max(abs(t) for t in th.values())
    nv = sum(1 for t in th.values() if abs(t) / mx < 1e-10)
    s8 = sum(t ** 8 for t in th.values()) / 2 ** G
    s16 = sum(t ** 16 for t in th.values()) / 2 ** G
    return abs(s8 * s8 - s16) / abs(s8 * s8), nv, R


def curve_data():
    """(Z, M, J_symp) for the curve: its period matrix and sigma_* in the symplectic basis (asserts A, B)."""
    e = sorted([-x for x in A_PARAM] + [0.0] + list(A_PARAM))
    gap, sgn, Z = period_matrix(e)
    P = [[seg_period(e, j, k) for j in range(2 * G)] for k in range(G)]
    c = [(-1) ** k * 1j for k in range(G)]
    for j in range(2 * G):
        for k in range(G):
            assert abs(c[k] * P[k][j] / P[k][7 - j] - (-1) ** (j + 1)) < 1e-12
    Mg = [[0] * 8 for _ in range(8)]
    for j in range(8):
        Mg[7 - j][j] = (-1) ** (j + 1)
    A, B = symplectic_basis(tridiag((sgn,) * 7))
    T = [[(A + B)[col][row] for col in range(8)] for row in range(8)]
    Ms = fmul(fmul(inverse(T), Mg), T)
    assert all(Fr(x).denominator == 1 for r in Ms for x in r)
    Ms = [[int(x) for x in r] for r in Ms]
    Js = [[0] * 8 for _ in range(8)]
    for k in range(G):
        Js[k][G + k], Js[G + k][k] = 1, -1
    return Z, Ms, Js


def curve_part():
    e = sorted([-x for x in A_PARAM] + [0.0] + list(A_PARAM))
    gap, sgn, Z = period_matrix(e)
    P = [[seg_period(e, j, k) for j in range(2 * G)] for k in range(G)]
    c = [(-1) ** k * 1j for k in range(G)]
    # A
    for j in range(2 * G):
        for k in range(G):
            r = c[k] * P[k][j] / P[k][7 - j]
            assert abs(r - (-1) ** (j + 1)) < 1e-12, (j, k, r)
    Mg = [[0] * 8 for _ in range(8)]
    for j in range(8):
        Mg[7 - j][j] = (-1) ** (j + 1)
    # B
    K = tridiag((sgn,) * 7)
    A, B = symplectic_basis(K)
    T = [[(A + B)[col][row] for col in range(8)] for row in range(8)]
    Ms = fmul(fmul(inverse(T), Mg), T)
    assert all(Fr(x).denominator == 1 for r in Ms for x in r)
    Ms = [[int(x) for x in r] for r in Ms]
    Js = [[0] * 8 for _ in range(8)]
    for k in range(G):
        Js[k][G + k], Js[G + k][k] = 1, -1
    MT = [list(r) for r in zip(*Ms)]
    assert fmul(fmul(MT, Js), Ms) == Js
    assert fmul(Ms, Ms) == [[-int(i == j) for j in range(8)] for i in range(8)]
    JZ = J_of_Z(Z)
    comm = max(abs(sum(Ms[i][k] * JZ[k][j] - JZ[i][k] * Ms[k][j] for k in range(8))) for i in range(8) for j in range(8))
    assert comm < 1e-12, comm
    # C
    I8 = [[complex(i == j) for j in range(8)] for i in range(8)]
    Mi = [[Ms[i][j] - 1j * I8[i][j] for j in range(8)] for i in range(8)]
    Jp = [[JZ[i][j] - 1j * I8[i][j] for j in range(8)] for i in range(8)]
    Jm = [[JZ[i][j] + 1j * I8[i][j] for j in range(8)] for i in range(8)]
    p = 8 - crank(Mi + Jp)
    q = 8 - crank(Mi + Jm)
    assert (p, q) == (2, 2), (p, q)
    # D: the hermitian form, with E(x, y) = x^T Js y in the symplectic basis
    S = fmul(Js, Ms)                                     # Re H: E(x, My) = x^T Js M y
    assert all(S[i][j] == S[j][i] for i in range(8) for j in range(8))
    assert int_signature(S) == (4, 4)
    basis = [[int(i == k) for i in range(8)] for k in range(G)]       # A_1..A_4 in symplectic coordinates
    cols = basis + [[sum(Ms[i][j] * v[j] for j in range(8)) for i in range(8)] for v in basis]
    detAMA = round(_det([[Fr(cols[c][r]) for c in range(8)] for r in range(8)]))
    assert abs(detAMA) == 1
    E_ = lambda x, y: sum(x[i] * Js[i][j] * y[j] for i in range(8) for j in range(8))
    Mv = lambda v: [sum(Ms[i][j] * v[j] for j in range(8)) for i in range(8)]
    Hgram = [[complex(E_(u, Mv(v)), E_(u, v)) for v in basis] for u in basis]
    detH = _cdet(Hgram)
    assert abs(detH.imag) < 1e-9 and abs(detH.real - round(detH.real)) < 1e-9
    detH = round(detH.real)
    # E
    rat, nv, R = ratio_and_vanishing(Z)
    assert nv == 10 and rat < 1e-12, (nv, rat)
    print(f"A. sigma_* gamma_j = (-1)^(j+1) gamma_(7-j), from the periods to 1e-12 (four differentials each)")
    print(f"B. M integral, symplectic, M^2 = -1, |[M, J_Z]| = {comm:.1e}")
    print(f"C. signature of Q(i) = Z[M]: ({p}, {q})")
    print(f"D. Re H = E(x, My): signature (4, 4); A_1..A_4 a Z[i]-basis (det(A, MA) = {detAMA}); det of H = {detH}, "
          f"a norm from Q(i): {sum_two_squares(detH) if detH > 0 else False}")
    print(f"E. hyperelliptic: {nv} even theta constants vanish; |J|/|f4^2| = {rat:.1e}")
    return detH


def _det(M):
    n = len(M)
    A = [list(r) for r in M]
    d = Fr(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return d


def _cdet(M):
    n = len(M)
    A = [list(r) for r in M]
    d = 1 + 0j
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c]))
        if abs(A[p][c]) < 1e-14:
            return 0j
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return d


def cayley_part():
    M = M_eps((1, 1, -1, -1))
    u = lie_algebra(M, False)
    # the CM point itself: Z = i 1_4
    Zcm = [[1j if i == j else 0j for j in range(G)] for i in range(G)]
    rcm, _, _ = ratio_and_vanishing(Zcm)
    assert rcm < 1e-12
    coeffs = [[1, 0, 2, -1, 0, 1, 1, 0, -2, 1, 0, 1, 1, -1, 0, 2],
              [0, 1, -1, 2, 1, 0, -1, 1, 0, 2, 1, -1, 0, 1, 2, 0],
              [2, -1, 0, 1, 1, 1, 0, -1, 1, 0, -2, 0, 1, 1, -1, 1]]
    out = []
    for idx, cs in enumerate(coeffs):
        X = [[sum((c * R[a][b] for c, R in zip(cs, u)), Fr(0)) for b in range(8)] for a in range(8)]
        Id = identity(8)
        g = matmul(inverse([[Id[a][b] - X[a][b] for b in range(8)] for a in range(8)]),
                   [[Id[a][b] + X[a][b] for b in range(8)] for a in range(8)])
        Jp = matmul(matmul(g, J0), inverse(g))
        assert matmul(M, Jp) == matmul(Jp, M)
        C = [[Jp[G + i][j] for j in range(G)] for i in range(G)]
        D = [[Jp[G + i][G + j] for j in range(G)] for i in range(G)]
        Y = inverse(C)
        Xr = matmul(Y, D)
        assert all(Y[i][j] == Y[j][i] and Xr[i][j] == Xr[j][i] for i in range(G) for j in range(G))
        Z = [[complex(float(Xr[i][j]), float(Y[i][j])) for j in range(G)] for i in range(G)]
        assert chol_ok([[Z[i][j].imag for j in range(G)] for i in range(G)])
        JZ = J_of_Z(Z)
        assert max(abs(JZ[i][j] - float(Jp[i][j])) for i in range(8) for j in range(8)) < 1e-9
        lam0 = lam_min([[Z[i][j].imag for j in range(G)] for i in range(G)])
        Zr = reduce_siegel(Z)
        rat, nv, R = ratio_and_vanishing(Zr)
        if idx == 0:                                    # invariance of the ratio under the reduction
            rat0, _, _ = ratio_and_vanishing(Z, R_for(0.95 * lam0))
            assert abs(rat0 - rat) / rat < 1e-6, (rat0, rat)
        assert rat > 1e-7, rat
        out.append((lam0, lam_min([[Zr[i][j].imag for j in range(G)] for i in range(G)]), rat, nv))
    print("F. Weil family of S43 stage 6: J = 0 at E_i^4 (%.1e); Cayley points (lam_min before -> after reduction, "
          "|J|/|f4^2|, vanishing thetas): %s" % (rcm, "; ".join("%.3f -> %.3f, %.2e, %d" % t for t in out)))


if __name__ == "__main__":
    curve_part()
    cayley_part()
    print("all assertions passed")
