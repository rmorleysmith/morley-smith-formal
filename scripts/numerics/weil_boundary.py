"""S46 stage 7(b): Weil classes of S43's fourfold family at the boundary (exact over Q and Q(i), standard library).

Setup (S43 stage 6, weil_classes.py): V = Q^8 = H_1(A), symplectic form E(e_k, e_{4+k}) = 1, Q(i) acting by M
(M e_k = eps_k e_{4+k}, M e_{4+k} = -eps_k e_k, eps = (1, 1, -1, -1)), hermitian form H(x, y) = E(x, My) + i E(x, y)
(antilinear in x, linear in y) = diag(1, 1, -1, -1) on the Q(i)-basis e_1..e_4: signature (2, 2), det 1 (the split
case, stage 0(b) item 4). The Weil class w = (e_1 - iMe_1) ^ ... ^ (e_4 - iMe_4), the Q(i)-determinant; Re w, Im w are
rational classes in Lambda^4 Q^8.

A Q(i)-stable degeneration: a nilpotent N, Q(i)-linear (NM = MN) and skew for H (so in sp(E)), N x = sum_j a_j H(v_j, x) v_j
with v_j spanning a totally H-isotropic Q(i)-subspace and a_j in iQ; the form E(N x, y) is symmetric and semidefinite.
(The image of an isotropic Q(i)-line is a Q-plane, so such a pinch drops the dimension by 2: the boundary stratum is
A_2 for a line and A_0 for a plane, stage 0(b) item 5.) The monodromy weight filtration on H_1: W_0 = Im N, W_1 = ker N,
W_2 = V; on Lambda^4 the induced filtration (weights add).

Asserts:
A. The K-line pinch, v = e_1 + e_3 (H(v, v) = 0), a = i: N is Q(i)-linear, in sp(E), N^2 = 0, rank 2, E(N., .) positive
   semidefinite; the induced filtration on Lambda^4 satisfies N W_k in W_{k-2} and N^j : Gr_{4+j} = Gr_{4-j} (j = 1..4):
   it is the monodromy weight filtration. Re w, Im w are N-invariant and of weight exactly 4: the Weil classes
   survive. Gr_1 = ker N / Im N is the Q(i)-plane <e_2, e_4> with H = diag(1, -1): signature (1, 1), det -1, the split
   form of a U(1, 1) boundary component. The nilpotent orbit exp(zN) F_J from the base point J (E_i^4) stays in the
   Weil domain (N commutes with M) and (W, F_J) is a mixed Hodge structure (dimension checks of F^1 against W_0, W_1,
   W_2 over Q(i)); its Gr_1 is H_1 of E_i x E_i (factors 2 and 4) with Q(i) acting by (i, -i): S43's CyclesOnTori/WeilClassesOnSurface.lean.
   In the adapted Q(i)-basis (v, e_2, e_4, e_1) the Weil class is det(P) times v^+ ^ (e_2^+ ^ e_4^+) ^ e_1^+ (x^+ = x - iMx),
   weights 0, 1, 1, 2; the middle factor is the surface Weil class of S43: (e_2 - ie_6) ^ (e_4 + ie_8) =
   (e_24 + e_68) + i(e_28 + e_46), S43's weilRe + i weilIm, which S43 proves are [E x 0] + [0 x E] - [Gamma_i] and
   [Delta] - [E x 0] - [0 x E].
B. The K-plane pinch, v_1 = e_1 + e_3, v_2 = e_2 + e_4 (maximal: Im N = ker N, Gr_1 = 0, stratum A_0): Re w, Im w are
   invariant of weight 4, and the class factors with weights 0, 0, 2, 2 (purely Tate in the limit).
C. Control: the pinch of the last factor in Siegel coordinates (N e_8 = e_4, Phi of a general ppav) is not Q(i)-linear,
   and the Weil classes are not invariant under it; theta = sum e_k ^ e_{4+k} is invariant under all three.
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shioda_inose import G, ZERO, wedge, vec, rank, kernel  # noqa: E402
from weil_classes import M_eps, OMEGA, act, weil_class, re_im, theta, lie_algebra  # noqa: E402

m, n = 8, 4
EPS = (1, 1, -1, -1)
M = M_eps(EPS)
BASIS4 = list(combinations(range(m), 4))


def unit(k):
    return [Fr(int(i == k)) for i in range(m)]


def mv(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def E(x, y):
    return sum(x[i] * OMEGA[i][j] * y[j] for i in range(m) for j in range(m))


def H(x, y):
    return G(E(x, mv(M, y)), E(x, y))


def kmul(z, x):
    Mx = mv(M, x)
    return [z.re * a + z.im * b for a, b in zip(x, Mx)]


def add(*vs):
    return [sum(c) for c in zip(*vs)]


def N_of(vs, alphas):
    cols = []
    for j in range(m):
        col = [Fr(0)] * m
        for v, a in zip(vs, alphas):
            col = add(col, kmul(a * H(v, unit(j)), v))
        cols.append(col)
    return [[cols[j][i] for j in range(m)] for i in range(m)]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def det(A):
    A = [list(r) for r in A]
    k, d = len(A), Fr(1)
    for c in range(k):
        p = next((r for r in range(c, k) if A[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, k):
            f = A[r][c] / A[c][c]
            A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def psd(S):
    idx = range(len(S))
    return all(det([[S[i][j] for j in sub] for i in sub]) >= 0
               for r in range(1, len(S) + 1) for sub in combinations(idx, r))


def check_N(N):
    Z = [[Fr(0)] * m for _ in range(m)]
    assert matmul(N, N) == Z
    assert matmul(N, M) == matmul(M, N)
    NtO = matmul(transpose(N), OMEGA)
    ON = matmul(OMEGA, N)
    assert all(NtO[i][j] + ON[i][j] == 0 for i in range(m) for j in range(m))
    assert NtO == transpose(NtO)
    return NtO


def apply4(N, c):
    _, A = act(N, 4)
    return [sum(A[i][j] * c[j] for j in range(len(c))) for i in range(len(A))]


def coords4(*vs):
    X = {(): G(1)}
    for v in vs:
        X = wedge(X, vec(v))
    out = []
    for B in BASIS4:
        z = X.get(B, ZERO)
        assert z.im == 0
        out.append(z.re)
    return out


def extend(basis, cands):
    out = list(basis)
    for c in cands:
        if rank(out + [c], m) > rank(out, m):
            out.append(c)
    return out


def filtration4(N):
    cols = [[N[i][j] for i in range(m)] for j in range(m)]
    B0 = extend([], cols)
    B1 = extend(B0, kernel(N, m))
    B2 = extend(B1, [unit(k) for k in range(m)])
    assert len(B2) == m
    wts = [0] * len(B0) + [1] * (len(B1) - len(B0)) + [2] * (m - len(B1))
    gens = {k: [] for k in range(9)}
    for S in combinations(range(m), 4):
        wsum = sum(wts[s] for s in S)
        c = coords4(*[B2[s] for s in S])
        for k in range(wsum, 9):
            gens[k].append(c)
    return B0, B1, gens


def weight(c, gens):
    for k in range(9):
        if rank(gens[k] + [c], 70) == rank(gens[k], 70):
            return k
    return None


def check_weight_filtration(N, gens):
    dims = [rank(gens[k], 70) for k in range(9)]
    gr = [dims[0]] + [dims[k] - dims[k - 1] for k in range(1, 9)]
    for j in range(1, 5):
        assert gr[4 + j] == gr[4 - j]
    for k in range(2, 9):                                             # N W_k in W_{k-2}
        for c in gens[k]:
            assert rank(gens[k - 2] + [apply4(N, c)], 70) == rank(gens[k - 2], 70)
    for j in range(1, 5):                                             # N^j : Gr_{4+j} = Gr_{4-j}
        low = gens[3 - j] if 3 - j >= 0 else []
        imgs = []
        for c in gens[4 + j]:
            x = c
            for _ in range(j):
                x = apply4(N, x)
            imgs.append(x)
        r = rank(low + imgs, 70) - (rank(low, 70) if low else 0)
        assert r == gr[4 + j], (j, r, gr)
    return gr


# ---- complex rank over Q(i) ----
def ginv(z):
    d = z.re * z.re + z.im * z.im
    return G(z.re / d, -z.im / d)


def grank(rows):
    Mx = [list(r) for r in rows]
    r = 0
    ncols = len(Mx[0]) if Mx else 0
    for c in range(ncols):
        p = next((i for i in range(r, len(Mx)) if not Mx[i][c] == 0), None)
        if p is None:
            continue
        Mx[r], Mx[p] = Mx[p], Mx[r]
        inv = ginv(Mx[r][c])
        Mx[r] = [x * inv for x in Mx[r]]
        for i in range(len(Mx)):
            if i != r and not Mx[i][c] == 0:
                f = Mx[i][c]
                Mx[i] = [a - f * b for a, b in zip(Mx[i], Mx[r])]
        r += 1
    return r


def gvec(x):
    return [G(a) for a in x]


def plus(x):
    """x^+ = x - i M x, the projection to the i-eigenspace of M (times 2)."""
    Mx = mv(M, x)
    return [G(a, -b) for a, b in zip(x, Mx)]


def gdict(v):
    return {(j,): z for j, z in enumerate(v) if not z == 0}


def gwedge(*vs):
    X = {(): G(1)}
    for v in vs:
        X = wedge(X, gdict(v))
    return X


def omega(k):
    v = [ZERO] * m
    v[k], v[n + k] = G(1), G(0, -1)
    return v


def section_A(reW, imW, th):
    v = add(unit(0), unit(2))
    assert H(v, v) == 0
    N = None
    for a in (G(0, 1), G(0, -1)):
        Nc = N_of([v], [a])
        S = check_N(Nc)
        if psd(S):
            N, alpha = Nc, a
            break
    assert N is not None
    assert rank([[N[i][j] for i in range(m)] for j in range(m)], m) == 2
    su = lie_algebra(M, True)
    flat = lambda A: [A[i][j] for i in range(m) for j in range(m)]  # noqa: E731
    assert rank([flat(R) for R in su] + [flat(N)], m * m) == rank([flat(R) for R in su], m * m)
    B0, B1, gens = filtration4(N)
    gr = check_weight_filtration(N, gens)
    for c in (reW, imW, th):
        assert all(x == 0 for x in apply4(N, c))
    assert weight(reW, gens) == 4 and weight(imW, gens) == 4
    # Gr_1: <e_2, e_4> over Q(i), H = diag(1, -1)
    reps = [unit(1), unit(3)]
    for x in reps:
        assert all(t == 0 for t in mv(N, x))
    assert rank(B0 + reps + [mv(M, x) for x in reps], m) == 6 == len(B1)
    Hg = [[H(x, y) for y in reps] for x in reps]
    assert Hg[0][0] == 1 and Hg[1][1] == -1 and Hg[0][1] == 0
    # the MHS (W, F_J): F^1 = <omega_1..omega_4>
    F1 = [omega(k) for k in range(n)]
    W0c, W1c = [gvec(x) for x in B0], [gvec(x) for x in B1]
    Vc = [gvec(unit(k)) for k in range(m)]
    inter = lambda A, B: grank(A) + grank(B) - grank(A + B)  # noqa: E731
    assert inter(F1, W0c) == 0 and inter(F1, W1c) == 2 and grank(F1 + W1c) == 8 == grank(Vc)
    F1W1 = [omega(1), omega(3)]                                         # omega_2, omega_4 lie in ker N
    for w_ in F1W1:
        assert all(z == 0 for z in [sum((G(N[i][j]) * w_[j] for j in range(m)), ZERO) for i in range(m)])
    conjF = [[z.conj() for z in w_] for w_ in F1W1]
    assert grank(W0c + F1W1 + conjF) == 6                               # Gr_1 = F^1 + conj F^1, a weight-1 HS
    # factorisation of the Weil class in the adapted basis (v, e_2, e_4, e_1)
    P = [[1, 0, 0, 1], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0]]       # rows e_1..e_4, columns the new basis
    dP = det([[Fr(x) for x in r] for r in P])
    w = weil_class(EPS)
    wf = gwedge(plus(v), plus(unit(1)), plus(unit(3)), plus(unit(0)))
    keys = set(w) | set(wf)
    assert all(wf.get(K, ZERO) == w.get(K, ZERO) * G(dP) for K in keys)
    mid = gwedge(plus(unit(1)), plus(unit(3)))
    assert mid == {(1, 3): G(1), (5, 7): G(1), (1, 7): G(0, 1), (3, 5): G(0, 1)}
    print(f"A ok: K-line pinch (v = e1 + e3, a = {alpha.re} + {alpha.im}i): Q(i)-linear, in su(H), N^2 = 0, rank 2, "
          f"E(N., .) >= 0; Gr dims on Lambda^4 {gr} with N^j: Gr_(4+j) = Gr_(4-j); Re w, Im w invariant of weight 4; "
          f"Gr_1 = <e2, e4>, H = diag(1, -1) (U(1, 1), split); (W, F_J) a MHS with Gr_1 = H_1(E_i x E_i), Q(i) acting "
          f"by (i, -i); w = {dP} * v+ ^ (e2+ ^ e4+) ^ e1+ (weights 0, 1, 1, 2), middle factor = S43's "
          f"weilRe + i weilIm")
    return N


def section_B(reW, imW, th):
    v1, v2 = add(unit(0), unit(2)), add(unit(1), unit(3))
    assert H(v1, v1) == 0 and H(v2, v2) == 0 and H(v1, v2) == 0
    N = None
    for a in (G(0, 1), G(0, -1)):
        Nc = N_of([v1, v2], [a, a])
        S = check_N(Nc)
        if psd(S):
            N = Nc
            break
    assert N is not None
    B0, B1, gens = filtration4(N)
    assert len(B0) == len(B1) == 4                                       # Im N = ker N: Gr_1 = 0
    gr = check_weight_filtration(N, gens)
    for c in (reW, imW, th):
        assert all(x == 0 for x in apply4(N, c))
    assert weight(reW, gens) == 4 and weight(imW, gens) == 4
    print(f"B ok: K-plane pinch (v1 = e1 + e3, v2 = e2 + e4): Im N = ker N (Gr_1 = 0, stratum A_0); Gr dims {gr}; "
          f"Re w, Im w invariant of weight 4 (purely Tate in the limit: weights 0, 0, 2, 2)")


def section_C(reW, imW, th):
    N = [[Fr(0)] * m for _ in range(m)]
    N[3][7] = Fr(1)                                                      # N e_8 = e_4: b_4 -> a_4
    assert matmul(N, M) != matmul(M, N)
    assert all(x == 0 for x in apply4(N, th))
    moved = any(x != 0 for x in apply4(N, reW)) or any(x != 0 for x in apply4(N, imW))
    assert moved
    print("C ok: the Siegel pinch of the last factor (N e8 = e4) is not Q(i)-linear and moves the Weil classes; "
          "theta is invariant under all three pinches")


def main():
    w = weil_class(EPS)
    reW, imW = re_im(w, BASIS4)
    th = [Fr(0)] * 70
    for k in range(n):
        c = coords4(unit(k), unit(n + k))
        th = [a + b for a, b in zip(th, c)]
    section_A(reW, imW, th)
    section_B(reW, imW, th)
    section_C(reW, imW, th)


if __name__ == "__main__":
    main()
