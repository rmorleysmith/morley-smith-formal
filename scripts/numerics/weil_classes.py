"""S43 stage 6: Weil classes on abelian fourfolds with Q(i) acting with signature (2, 2).

Setup (Siegel coordinates, as shioda_inose.py, whose helpers this script imports): V = Q^8 = H_1(A), basis
e_1..e_4, e_5..e_8 (0-based 0..7); the symplectic form E(e_k, e_{4+k}) = 1; the base complex structure J of
Z = i 1_4 (J e_k = e_{4+k}, J e_{4+k} = -e_k), whose H^{1,0} is spanned by omega_k = e_k - i e_{4+k}.
For eps in {+1, -1}^4 the map M e_k = eps_k e_{4+k}, M e_{4+k} = -eps_k e_k is an action of Q(i) (M^2 = -1)
commuting with J and preserving E. Its hermitian form H(x, y) = E(x, My) + i E(x, y) is diag(eps) on the
Q(i)-basis e_1..e_4, and its i-eigenvectors are w_k = e_k - i eps_k e_{4+k}: omega_k if eps_k = 1 (in H^{1,0}),
conj(omega_k) if eps_k = -1 (in H^{0,1}). The signature is (#{+1}, #{-1}). The **Weil class** is the
Q(i)-determinant w = w_1 ^ w_2 ^ w_3 ^ w_4 in Lambda^4(V (x) C); its real and imaginary parts are rational.
The Weil family: the complex structures g J g^-1, g in U(H)(R) (all commute with M and preserve E).

Asserts (eps = (1, 1, -1, -1) unless said):
A. u(H) = {R : RM = MR, R^T E + E R = 0} has dimension 16, su(H) = u(H) with tr(MR) = 0 has dimension 15.
   J lies in su(H) iff p = q (tr(MJ) = -2(p - q)): the Hodge circle sits in SU(H) only for signature (2, 2).
B. SU(H)-invariants in Lambda^k Q^8 have dimensions 1, 3, 1 (k = 2, 4, 6): theta = sum e_k ^ e_{4+k} in
   Lambda^2; theta^2 and Re w, Im w in Lambda^4. U(H)-invariants: 1, 1, 1 (theta, theta^2, theta^3); the
   centre M acts on w by 4i, so the Weil classes are invariants of SU(H) and not of U(H).
C. Hodge at every member: intersecting the Hodge conditions at J and at Cayley points g = (1 - X)^-1 (1 + X),
   X in u(H)(Q), the common Hodge classes fall 16 -> ... -> 1 in H^2 and 36 -> ... -> 3 in H^4, and equal the
   SU(H)-invariants. (Every SU(H)-invariant is Hodge at every member since the Hodge group lies in SU(H), A;
   so these are exactly the classes that are Hodge on every member of the family.)
D. Divisors cannot: on all members the H^2 Hodge classes are Q theta, whose products give Q theta^2 in H^4;
   the Weil classes are the 2 dimensions left over.
E. At the CM point J itself (E_i^4, Q(i) acting by (i, i, -i, -i)): Re w, Im w are Hodge and lie in the span
   of products of the 16 four-curve classes (stage 5); explicitly w = -(a + ib) ^ (a' + ib'), where
   a + ib, a' + ib' are the surface Weil classes of CyclesOnTori/WeilClassesOnSurface.lean on the factor pairs (1, 3), (2, 4):
   a = [E x 0] + [0 x E] - [Gamma_i], b = [Delta] - [E x 0] - [0 x E] on each pair.
F. For eps of signature (4, 0), (3, 1), (2, 2), (1, 3), (0, 4): Re w and Im w are Hodge at J exactly for (2, 2).
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shioda_inose import (G, ZERO, I, wedge, vec, as_list, kernel, rank, hodge_rows,  # noqa: E402
                          omegas_diag)

n, m = 4, 8


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Fr(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def identity(k):
    return [[Fr(int(i == j)) for j in range(k)] for i in range(k)]


def inverse(A):
    k = len(A)
    M = [list(map(Fr, r)) + identity(k)[i] for i, r in enumerate(A)]
    for c in range(k):
        p = next(i for i in range(c, k) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(k):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [r[k:] for r in M]


def M_eps(eps):
    M = [[Fr(0)] * m for _ in range(m)]
    for k in range(n):
        M[n + k][k] = Fr(eps[k])          # M e_k = eps_k e_{4+k}
        M[k][n + k] = Fr(-eps[k])         # M e_{4+k} = -eps_k e_k
    return M


OMEGA = [[Fr(0)] * m for _ in range(m)]
for k in range(n):
    OMEGA[k][n + k], OMEGA[n + k][k] = Fr(1), Fr(-1)
J0 = [[Fr(0)] * m for _ in range(m)]
for k in range(n):
    J0[n + k][k], J0[k][n + k] = Fr(1), Fr(-1)


def lie_algebra(M, special):
    """Basis of u(H) (or su(H)) as 8x8 rational matrices."""
    rows = []
    idx = lambda a, b: m * a + b
    for a in range(m):
        for b in range(m):
            r = [Fr(0)] * (m * m)                     # (RM - MR)_{ab}
            for c in range(m):
                r[idx(a, c)] += M[c][b]
                r[idx(c, b)] -= M[a][c]
            rows.append(r)
            r = [Fr(0)] * (m * m)                     # (R^T E + E R)_{ab}
            for c in range(m):
                r[idx(c, a)] += OMEGA[c][b]
                r[idx(c, b)] += OMEGA[a][c]
            rows.append(r)
    if special:
        r = [Fr(0)] * (m * m)                         # tr(MR) = sum M[a][c] R[c][a]
        for a in range(m):
            for c in range(m):
                r[idx(c, a)] += M[a][c]
        rows.append(r)
    return [[v[m * a:m * a + m] for a in range(m)] for v in kernel(rows, m * m)]


def act(R, k):
    """The matrix of R acting as a derivation on Lambda^k Q^8 (columns: images of the basis e_I)."""
    basis = list(combinations(range(m), k))
    col = {B: i for i, B in enumerate(basis)}
    A = [[Fr(0)] * len(basis) for _ in basis]
    for j, B in enumerate(basis):
        for pos, b in enumerate(B):
            for t in range(m):
                c = R[t][b]
                if c == 0 or (t in B and t != b):
                    continue
                new = list(B)
                new[pos] = t
                inv = sum(1 for x in range(k) for y in range(x + 1, k) if new[x] > new[y])
                A[col[tuple(sorted(new))]][j] += -c if inv % 2 else c
    return basis, A


def invariants(algebra, k):
    rows = []
    for R in algebra:
        basis, A = act(R, k)
        rows += A
    return kernel(rows, len(list(combinations(range(m), k))))


def weil_class(eps):
    ws = []
    for k in range(n):
        v = [ZERO] * m
        v[k] = G(1)
        v[n + k] = G(0, -eps[k])
        ws.append(vec(v))
    w = {(): G(1)}
    for x in ws:
        w = wedge(w, x)
    return w


def re_im(X, basis):
    return [X.get(B, ZERO).re for B in basis], [X.get(B, ZERO).im for B in basis]


def theta():
    return {(k, n + k): G(1) for k in range(n)}


def section_A():
    out = {}
    for eps in ((1, 1, -1, -1), (1, 1, 1, -1), (1, 1, 1, 1)):
        M = M_eps(eps)
        assert matmul(M, M) == [[-x for x in r] for r in identity(m)]
        assert matmul(M, J0) == matmul(J0, M)
        assert matmul(matmul(transpose(M), OMEGA), M) == OMEGA
        u, su = lie_algebra(M, False), lie_algebra(M, True)
        assert len(u) == 16 and len(su) == 15
        tr = sum(matmul(M, J0)[a][a] for a in range(m))
        p = sum(1 for e in eps if e == 1)
        assert tr == -2 * (p - (n - p))
        in_su = rank([sum(R, []) for R in su] + [sum(J0, [])], m * m) == 15
        assert in_su == (p == 2)
        out[eps] = in_su
    print("A. dim u(H) = 16, dim su(H) = 15; tr(MJ) = -2(p - q); J in su(H) only for signature (2, 2):", out)


def section_BCD():
    eps = (1, 1, -1, -1)
    M = M_eps(eps)
    u, su = lie_algebra(M, False), lie_algebra(M, True)
    inv_su = {k: invariants(su, k) for k in (2, 4, 6)}
    inv_u = {k: invariants(u, k) for k in (2, 4, 6)}
    assert [len(inv_su[k]) for k in (2, 4, 6)] == [1, 3, 1]
    assert [len(inv_u[k]) for k in (2, 4, 6)] == [1, 1, 1]
    b2 = list(combinations(range(m), 2))
    b4 = list(combinations(range(m), 4))
    th = as_list(theta(), b2)
    assert rank(inv_su[2] + [th], len(b2)) == 1
    th2 = as_list(wedge(theta(), theta()), b4)
    w = weil_class(eps)
    wr, wi = re_im(w, b4)
    assert rank([th2, wr, wi], len(b4)) == 3 and rank(inv_su[4] + [th2, wr, wi], len(b4)) == 3
    assert rank(inv_u[4] + [th2], len(b4)) == 1
    # the centre M acts on w by 4i
    _, AM = act(M, 4)
    Mw = [sum((AM[r][c] * (G(wr[c], wi[c])) for c in range(len(b4))), ZERO) for r in range(len(b4))]
    assert all(Mw[r] == G(0, 4) * G(wr[r], wi[r]) for r in range(len(b4)))
    print("B. SU(H)-invariants in Lambda^2, ^4, ^6: 1, 3, 1 = theta; theta^2, Re w, Im w; theta^3. "
          "U(H)-invariants: 1, 1, 1; M acts on w by 4i")
    # C: Hodge classes common to J and Cayley points of U(H)
    om0 = omegas_diag([1] * n)
    coeffs = [[1, 0, 2, -1, 0, 1, 1, 0, -2, 1, 0, 1, 1, -1, 0, 2],
              [0, 1, -1, 2, 1, 0, -1, 1, 0, 2, 1, -1, 0, 1, 2, 0],
              [2, -1, 0, 1, 1, 1, 0, -1, 1, 0, -2, 0, 1, 1, -1, 1]]
    rows2, rows4 = hodge_rows(om0, 2)[1], hodge_rows(om0, 4)[1]
    traj2, traj4 = [len(kernel(rows2, 28))], [len(kernel(rows4, 70))]
    for cs in coeffs:
        X = [[sum((c * R[a][b] for c, R in zip(cs, u)), Fr(0)) for b in range(m)] for a in range(m)]
        Id = identity(m)
        g = matmul(inverse([[Id[a][b] - X[a][b] for b in range(m)] for a in range(m)]),
                   [[Id[a][b] + X[a][b] for b in range(m)] for a in range(m)])
        assert matmul(matmul(transpose(g), OMEGA), g) == OMEGA and matmul(g, M) == matmul(M, g)
        om = [[sum((G(g[a][c]) * w_[c] for c in range(m)), ZERO) for a in range(m)] for w_ in om0]
        rows2 += hodge_rows(om, 2)[1]
        rows4 += hodge_rows(om, 4)[1]
        traj2.append(len(kernel(rows2, 28)))
        traj4.append(len(kernel(rows4, 70)))
    common2, common4 = kernel(rows2, 28), kernel(rows4, 70)
    assert traj2[0] == 16 and traj4[0] == 36 and traj2[-1] == 1 and traj4[-1] == 3
    assert rank(common2 + inv_su[2], 28) == 1 and rank(common4 + inv_su[4], 70) == 3
    print("C. common Hodge classes at J and Cayley points of U(H): H^2", traj2, " H^4", traj4,
          "; equal to the SU(H)-invariants")
    # D: products of the common H^2 classes
    prods = [as_list(wedge({B: G(c) for B, c in zip(b2, x) if c}, {B: G(c) for B, c in zip(b2, y) if c}), b4)
             for x in common2 for y in common2]
    assert rank(prods, 70) == 1 and rank(prods + [th2], 70) == 1
    assert rank(prods + [wr], 70) == 2 and rank(prods + [wr, wi], 70) == 3
    print("D. products of H^2 classes Hodge on all members: span 1 (theta^2); the Weil classes are the other 2")
    return w


def section_E(w):
    b4 = list(combinations(range(m), 4))
    wr, wi = re_im(w, b4)
    _, rows4 = hodge_rows(omegas_diag([1] * n), 4)
    for v in (wr, wi):
        assert all(sum((r[c] * v[c] for c in range(70)), Fr(0)) == 0 for r in rows4)
    # the 16 four-curve classes of stage 5 and their products
    def unit(j):
        e = [0] * m
        e[j] = 1
        return e
    add = lambda u, v, s=1: [a + s * b for a, b in zip(u, v)]
    curves = set()
    for j, k in combinations(range(n), 2):
        e1, e2, e3, e4 = unit(j), unit(k), unit(n + j), unit(n + k)
        for u, v in ((e1, e3), (e2, e4), (add(e1, e2), add(e3, e4)), (add(e1, e4), add(e3, e2, -1))):
            curves.add((tuple(u), tuple(v)))
    cls = [wedge(vec(list(u)), vec(list(v))) for u, v in curves]
    prods = [as_list(wedge(cls[a], cls[b]), b4) for a in range(16) for b in range(a + 1, 16)]
    assert rank(prods, 70) == 36 and rank(prods + [wr, wi], 70) == 36
    # explicit: surface Weil classes on the pairs (1,3), (2,4) (0-based factors (0,2), (1,3))
    def surface_weil(j, k):
        e12, e34 = {(j, k): G(1)}, {(n + j, n + k): G(1)}
        e14, e23 = {(j, n + k): G(1)}, {(k, n + j): G(1)}
        a = {**e12, **e34}                          # weilRe = e12 + e34 = [E x 0] + [0 x E] - [Gamma_i]
        b = {**e14, **e23}                          # weilIm = e14 + e23 = [Delta] - [E x 0] - [0 x E]
        return a, b
    a, b = surface_weil(0, 2)
    a2, b2 = surface_weil(1, 3)
    s1 = {K: a.get(K, ZERO) + I * b.get(K, ZERO) for K in set(a) | set(b)}
    s2 = {K: a2.get(K, ZERO) + I * b2.get(K, ZERO) for K in set(a2) | set(b2)}
    prod_ = wedge(s1, s2)
    assert all(prod_.get(K, ZERO) == -w.get(K, ZERO) for K in set(prod_) | set(w))
    # and the surface classes are the four-curve combinations of CyclesOnTori/WeilClassesOnSurface.lean, on the pair (0, 2)
    j, k = 0, 2
    e1, e2, e3, e4 = unit(j), unit(k), unit(n + j), unit(n + k)
    c = {name: wedge(vec(u), vec(v)) for name, (u, v) in
         {"Ex0": (e1, e3), "0xE": (e2, e4), "Delta": (add(e1, e2), add(e3, e4)),
          "Gamma": (add(e1, e4), add(e3, e2, -1))}.items()}
    comb_ = lambda terms: {K: sum((s * c[t].get(K, ZERO) for s, t in terms), ZERO)
                           for K in set().union(*(c[t] for _, t in terms))}
    ra = comb_([(1, "Ex0"), (1, "0xE"), (-1, "Gamma")])
    rb = comb_([(1, "Delta"), (-1, "Ex0"), (-1, "0xE")])
    assert all(ra.get(K, ZERO) == a.get(K, ZERO) for K in set(ra) | set(a))
    assert all(rb.get(K, ZERO) == b.get(K, ZERO) for K in set(rb) | set(b))
    print("E. at the CM point E_i^4 (Q(i) acting by (i, i, -i, -i)): Re w, Im w are Hodge, in the span of products "
          "of the 16 four-curve classes, and w = -(a + ib) ^ (a' + ib') with a = [Ex0] + [0xE] - [Gamma_i], "
          "b = [Delta] - [Ex0] - [0xE] on the pairs (1,3), (2,4)")


def section_F():
    b4 = list(combinations(range(m), 4))
    _, rows4 = hodge_rows(omegas_diag([1] * n), 4)
    out = {}
    for eps in ((1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, -1), (1, -1, -1, -1), (-1, -1, -1, -1)):
        wr, wi = re_im(weil_class(eps), b4)
        hodge = all(sum((r[c] * v[c] for c in range(70)), Fr(0)) == 0 for r in rows4 for v in (wr, wi))
        p = sum(1 for e in eps if e == 1)
        out[(p, n - p)] = hodge
        assert hodge == (p == 2)
    print("F. Weil class w = det of W+ is Hodge at J exactly for signature (2, 2):", out)


if __name__ == "__main__":
    section_A()
    w = section_BCD()
    section_E(w)
    section_F()
    print("all assertions passed")
