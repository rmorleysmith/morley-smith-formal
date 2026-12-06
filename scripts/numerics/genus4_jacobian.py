"""S44 stage 4: a genus-4 Jacobian, numerically; the Schottky form vanishes on it, and only on it nearby.

C: y^2 = prod_{j=1}^{9} (x - e_j), nine real branch points e_1 < ... < e_9 and one at infinity: a hyperelliptic curve
of genus 4. Holomorphic differentials omega_k = x^k dx / y, k = 0, ..., 3.

Periods. gamma_j (j = 1, ..., 8) is the lift of the interval [e_j, e_{j+1}]: forward on one sheet, back on the other;
its period is 2 int_{e_j}^{e_{j+1}} omega_k with y = prod sqrt(x - e_l + i0) (upper bank). The substitution
x = mid + half sin(t) gives int = int_{-pi/2}^{pi/2} x^k / (i R(x)) dt with R = prod_{l != j, j+1} sqrt(x - e_l + i0),
a smooth integrand (the two square-root singularities cancel against dx exactly); Gauss-Legendre with 160 nodes.

Intersections. Lifts of adjacent intervals meet once, others not at all: the intersection matrix K is tridiagonal,
K_{j, j+1} = s_j = +-1. Riemann's first bilinear relation P K^{-1} P^T = 0 (P the 4 x 8 period matrix) decides the
signs, and the second (Im Z > 0) the overall orientation. A symplectic basis (A_k . B_l = delta) comes from integer
symplectic reduction of K; Z = Omega_A^{-1} Omega_B.

Asserts (for two curves):
A. Among the 128 sign patterns (s_1, ..., s_7), exactly the two uniform ones (all +1, all -1) satisfy the first bilinear
   relation (residual < 1e-12; every other pattern > 1e-2): the predicted intersection form, confirmed.
B. With the symplectic basis: Omega J_symp Omega^T = 0 (< 1e-12) before forming Z (a guard
   suggested by a second reading); Z = Z^T (< 1e-12); Im Z positive definite for exactly one of the two orientations.
C. Exactly 10 of the 136 even theta constants vanish (|theta| < 1e-12 max|theta|), the next one is > 1e-3 max|theta|:
   136 - C(9, 4) = 10, the count for hyperelliptic Jacobians of genus 4 [memory: Thomae, Mumford's Tata Lectures II].
D. The Schottky form vanishes: |J| / |f4^2| < 1e-12.
E. Off the locus it does not vanish: at Z + d X, d = 1e-2, for X real, imaginary and two random complex symmetric
   directions, |J| / |f4^2| > 1e-10 (and 1e4 times the value at Z). But it switches on at least quadratically:
   J(2d) / J(d) > 3 in every direction (a simple zero would give 2). At these hyperelliptic Jacobians the gradient
   of J vanishes. (First run assumed a linear switch-on and failed with ratio 4.0; recorded in the progress file.)
"""
import cmath
import itertools
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schottky_theta import theta_consts, f4_f8, R_for   # noqa: E402

G = 4


def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


XS, WS = gauss_legendre(160)


def seg_period(e, j, k):
    a, b = e[j], e[j + 1]
    mid, half = (a + b) / 2, (b - a) / 2
    tot = 0j
    for t, w in zip(XS, WS):
        x = mid + half * math.sin(t * math.pi / 2)
        R = 1 + 0j
        for l, el in enumerate(e):
            if l not in (j, j + 1):
                R *= cmath.sqrt(complex(x - el, 0.0))
        tot += w * (x ** k) / (1j * R)
    return 2 * tot * math.pi / 2


def cinv(M):
    n = len(M)
    A = [list(map(complex, r)) + [complex(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c]))
        A[c], A[p] = A[p], A[c]
        iv = 1 / A[c][c]
        A[c] = [x * iv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [r[n:] for r in A]


def tridiag(s):
    n = len(s) + 1
    K = [[0] * n for _ in range(n)]
    for j, sj in enumerate(s):
        K[j][j + 1], K[j + 1][j] = sj, -sj
    return K


def bilinear_residual(P, K):
    Ki = cinv(K)
    n = len(K)
    return max(abs(sum(P[a][i] * Ki[i][j] * P[b][j] for i in range(n) for j in range(n)))
               for a in range(G) for b in range(G))


def symplectic_basis(K):
    n = len(K)
    form = lambda x, y: sum(x[i] * K[i][j] * y[j] for i in range(n) for j in range(n))
    vecs = [[int(i == j) for j in range(n)] for i in range(n)]
    A, B = [], []
    while vecs:
        e0 = vecs.pop(0)
        idx = next(i for i, v in enumerate(vecs) if abs(form(e0, v)) == 1)
        f = vecs.pop(idx)
        if form(e0, f) == -1:
            f = [-x for x in f]
        vecs = [[w[i] - form(w, f) * e0[i] + form(w, e0) * f[i] for i in range(n)] for w in vecs]
        A.append(e0)
        B.append(f)
    for i in range(len(A)):
        for j in range(len(A)):
            assert form(A[i], B[j]) == int(i == j) and form(A[i], A[j]) == 0 and form(B[i], B[j]) == 0
    return A, B


def chol_ok(M):
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if s <= 0:
                    return False
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return True


def lam_min(Y):
    lo, hi = 0.0, 50.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if chol_ok([[Y[i][j] - (mid if i == j else 0) for j in range(len(Y))] for i in range(len(Y))]):
            lo = mid
        else:
            hi = mid
    return lo


def period_matrix(e):
    P = [[seg_period(e, j, k) for j in range(2 * G)] for k in range(G)]
    # A: the sign patterns
    res = sorted((bilinear_residual(P, tridiag(s)), s) for s in itertools.product((1, -1), repeat=7))
    good = [s for r, s in res if r < 1e-12]
    assert sorted(good) == [(-1,) * 7, (1,) * 7] and res[2][0] > 1e-2, res[:3]
    # B: symplectic basis, the guard, Z, orientation
    found = []
    for sgn in (1, -1):
        K = tridiag((sgn,) * 7)
        A, B = symplectic_basis(K)
        OA = [[sum(a[j] * P[k][j] for j in range(2 * G)) for a in A] for k in range(G)]
        OB = [[sum(b[j] * P[k][j] for j in range(2 * G)) for b in B] for k in range(G)]
        guard = max(abs(sum(OA[a][i] * OB[b][i] - OB[a][i] * OA[b][i] for i in range(G)))
                    for a in range(G) for b in range(G))
        assert guard < 1e-12, guard                         # Omega J_symp Omega^T = 0
        OAi = cinv(OA)
        Z = [[sum(OAi[i][k] * OB[k][j] for k in range(G)) for j in range(G)] for i in range(G)]
        assert max(abs(Z[i][j] - Z[j][i]) for i in range(G) for j in range(G)) < 1e-12
        Z = [[(Z[i][j] + Z[j][i]) / 2 for j in range(G)] for i in range(G)]
        if chol_ok([[Z[i][j].imag for j in range(G)] for i in range(G)]):
            found.append((sgn, Z))
    assert len(found) == 1
    return res[2][0], found[0][0], found[0][1]


def check_curve(e, label):
    gap, sgn, Z = period_matrix(e)
    lam = lam_min([[Z[i][j].imag for j in range(G)] for i in range(G)])
    R = R_for(lam)
    th = theta_consts(Z, R)
    mx = max(abs(t) for t in th.values())
    mags = sorted(abs(t) / mx for t in th.values())
    nvan = sum(1 for m in mags if m < 1e-12)
    assert len(th) == 136 and nvan == 10 and mags[10] > 1e-3, (nvan, mags[:12])
    f4, f8 = f4_f8(Z, R)
    j0 = abs(f4 * f4 - f8) / abs(f4 * f4)
    assert j0 < 1e-12, j0
    # E: off the locus, in four directions (real, imaginary, two random complex symmetric)
    import random
    r = random.Random(7)
    out = []
    for kind in ("real", "imag", "complex", "complex"):
        X = [[0j] * G for _ in range(G)]
        for i in range(G):
            for j in range(i, G):
                v = {"real": complex(r.uniform(-1, 1), 0), "imag": complex(0, r.uniform(-1, 1)),
                     "complex": complex(r.uniform(-1, 1), r.uniform(-1, 1))}[kind]
                X[i][j] = X[j][i] = v
        vals = []
        for d in (1e-2, 2e-2):
            Zd = [[Z[i][j] + d * X[i][j] for j in range(G)] for i in range(G)]
            a, b = f4_f8(Zd, R)
            vals.append(abs(a * a - b) / abs(f4 * f4))
        assert vals[0] > 1e-10 and vals[0] > 1e4 * j0, (kind, vals)      # J != 0 off the locus
        assert vals[1] / vals[0] > 3, (kind, vals)                        # no linear term: order >= 2
        out.append((kind, vals[0], vals[1] / vals[0]))
    print(f"{label}: next sign pattern {gap:.2f}; orientation {sgn:+d}; lam_min(Im Z) = {lam:.3f}, R = {R}; "
          f"vanishing even thetas {nvan} (next {mags[10]:.2e}); |J|/|f4^2| = {j0:.1e}")
    print("   off the locus, d = 1e-2: " + "; ".join(f"{k} {v:.1e} (J(2d)/J(d) = {q:.2f})" for k, v, q in out))
    return Z


if __name__ == "__main__":
    Z1 = check_curve([-3.1, -2.2, -1.4, -0.3, 0.5, 1.2, 2.6, 3.3, 4.7], "curve 1")
    print("   Z (curve 1, purely imaginary since the branch points are real):")
    for r in Z1:
        print("    ", ["%+.4fi" % z.imag for z in r], " max |Re| = %.1e" % max(abs(z.real) for z in r))
    check_curve([-2.7, -1.9, -0.8, 0.1, 0.9, 1.7, 2.4, 3.6, 5.2], "curve 2")
    print("all assertions passed")
