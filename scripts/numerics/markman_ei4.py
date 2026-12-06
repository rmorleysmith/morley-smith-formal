r"""Two actions of Q(i) on E_i^4: Markman's and S43's, compared exactly (S48 stage 6(c), 26 Nov 2026).

Coordinates of S43 stage 6 (weil_classes.py, whose helpers are imported): V = Q^8 = H_1(E_i^4), basis e_1..e_4,
e_5..e_8 (0-based 0..7); factor k carries (e_k, e_{4+k}); J e_k = e_{4+k}; theta = sum e_k ^ e_{4+k}.

Two endomorphisms of square -1, both commuting with J and preserving the polarisation, both of signature (2, 2):
  M  (S43):     multiplication by (i, i, -i, -i) on the four factors: M e_k = eps_k e_{4+k}, eps = (1, 1, -1, -1).
  N  (Markman): the swap (z_1, z_2, z_3, z_4) -> (z_3, z_4, -z_1, -z_2). It is eta of stage 6(a) for X = factors 1, 2
                and X^ = factors 3, 4, d = 1. It is defined on E^4 for every elliptic curve E.
The isogeny c : (z_k, z_{k+2}) -> (z_k + z_{k+2}, i z_k - i z_{k+2}), k = 1, 2, intertwines them: N c = c M.

Weil classes: w_M = wedge of the i-eigenvectors e_k - i eps_k e_{4+k} of M (S43);
              w_N = wedge of the i-eigenvectors e_k + i e_{k+2}, e_{4+k} + i e_{4+k+2} of N.

Asserts (exact, Gaussian rationals):
A. M^2 = N^2 = -1; M, N, c commute with J; M, N preserve the symplectic form; c scales it by 2; N c = c M;
   det c = 16 (an isogeny of degree 16).
B. Stage 6(a, b) in these coordinates: w_N = Omega^2 / 2 with Omega = B - A + i pi, B = theta on factors 1, 2,
   A = theta on factors 3, 4, pi = D_13 + D_24, D_ab = e_a ^ e_{4+b} + e_b ^ e_{4+a} = [Delta_ab] - [E_a] - [E_b].
C. **Lambda^4(c) w_M = 4 w_N** (the constant is asserted), and Lambda^2(c) theta = 2 theta.
D. **The image of P (x) P in degree 4** (stage 6(a): the span of Re w_N, Im w_N and (B + A)^2/2 = theta^2/2) **is the
   space of SU(H_N)-invariants of Lambda^4** (dimension 3), and Lambda^4(c) carries S43's SU(H_M)-invariants
   <theta^2, Re w_M, Im w_M> onto it.
E. Re w_N, Im w_N, Re w_M, Im w_M are Hodge classes at J.
F. **w_N needs no complex multiplication, w_M does.** Let G be the span of the products of two classes among the
   axis curves E_k and the diagonals Delta_ab (the curves that exist on E^4 for every E). dim G = 20.
   Re w_N and Im w_N lie in G; Re w_M and Im w_M do not.
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shioda_inose import G, ZERO, I, wedge, vec, rank, det, hodge_rows, omegas_diag   # noqa: E402
from weil_classes import (matmul, transpose, identity, M_eps, OMEGA, J0, lie_algebra,  # noqa: E402
                          invariants, weil_class, re_im)

n, m = 4, 8
b4 = list(combinations(range(m), 4))
b2 = list(combinations(range(m), 2))

def unit(j, c=1):
    v = [Fr(0)] * m
    v[j] = Fr(c)
    return v

def from_images(images):
    """8x8 matrix with given columns (images of e_0..e_7)."""
    return [[images[j][i] for j in range(m)] for i in range(m)]

def addv(u, v):
    return [a + b for a, b in zip(u, v)]

# N: e_k -> -e_{k+2}, e_{k+2} -> e_k (k = 0, 1), and the same on e_{4+k}
imgN = [None] * m
for off in (0, 4):
    for k in (0, 1):
        imgN[off + k] = unit(off + k + 2, -1)
        imgN[off + k + 2] = unit(off + k)
N = from_images(imgN)
M = M_eps((1, 1, -1, -1))
# c: e_k -> e_k + e_{4+k+2};  e_{4+k} -> e_{4+k} - e_{k+2};  e_{k+2} -> e_k - e_{4+k+2};  e_{4+k+2} -> e_{4+k} + e_{k+2}
imgC = [None] * m
for k in (0, 1):
    imgC[k] = addv(unit(k), unit(4 + k + 2))
    imgC[4 + k] = addv(unit(4 + k), unit(k + 2, -1))
    imgC[k + 2] = addv(unit(k), unit(4 + k + 2, -1))
    imgC[4 + k + 2] = addv(unit(4 + k), unit(k + 2))
C = from_images(imgC)

# A.
neg1 = [[-x for x in r] for r in identity(m)]
assert matmul(M, M) == neg1 and matmul(N, N) == neg1
for X in (M, N, C):
    assert matmul(X, J0) == matmul(J0, X)
for X in (M, N):
    assert matmul(matmul(transpose(X), OMEGA), X) == OMEGA
assert matmul(matmul(transpose(C), OMEGA), C) == [[2 * x for x in r] for r in OMEGA]
assert matmul(N, C) == matmul(C, M)
assert det(C) == 16
print("A. M^2 = N^2 = -1; both commute with J and preserve the form; N c = c M; c scales the form by 2; det c = 16")

def gvec(coeffs):
    """coeffs: dict index -> G"""
    v = [ZERO] * m
    for j, cf in coeffs.items():
        v[j] = cf
    return vec(v)

def mv_add(X, Y, c=G(1)):
    out = dict(X)
    for K, v in Y.items():
        out[K] = out.get(K, ZERO) + c * v
    return {K: v for K, v in out.items() if not v == 0}

def mv_scale(X, c):
    return {K: c * v for K, v in X.items() if not (c * v) == 0}

def mv_eq(X, Y):
    return all(X.get(K, ZERO) == Y.get(K, ZERO) for K in set(X) | set(Y))

def apply_mat(A, X):
    """Lambda^k(A) on a multivector."""
    cols = [vec([G(A[i][j]) for i in range(m)]) for j in range(m)]
    out = {}
    for K, v in X.items():
        term = {(): v}
        for j in K:
            term = wedge(term, cols[j])
        out = mv_add(out, term)
    return out

ONE = {(): G(1)}
# eigenvectors
def is_eigen(A, x):
    Ax = apply_mat(A, x)
    return mv_eq(Ax, mv_scale(x, I))

wN = ONE
for k in (0, 1):
    u1 = gvec({k: G(1), k + 2: I})
    u2 = gvec({4 + k: G(1), 4 + k + 2: I})
    assert is_eigen(N, u1) and is_eigen(N, u2)
    wN = wedge(wedge(wN, u1), u2)
wM = weil_class((1, 1, -1, -1))
for k in range(4):
    assert is_eigen(M, gvec({k: G(1), 4 + k: G(0, -(1 if k < 2 else -1))}))

# B. Omega = B - A + i pi
e = lambda a, b: {(a, b): G(1)} if a < b else {(b, a): G(-1)}
Bc = mv_add(e(0, 4), e(1, 5))
Ac = mv_add(e(2, 6), e(3, 7))
D = lambda a, b: mv_add(e(a, 4 + b), e(b, 4 + a))
PI = mv_add(D(0, 2), D(1, 3))
Omega = mv_add(mv_add(Bc, Ac, G(-1)), PI, I)
assert mv_eq(wN, mv_scale(wedge(Omega, Omega), G(Fr(1, 2))))
axis = lambda k: e(k, 4 + k)
diag = lambda a, b: wedge(gvec({a: G(1), b: G(1)}), gvec({4 + a: G(1), 4 + b: G(1)}))
for a, b in ((0, 2), (1, 3)):
    assert mv_eq(D(a, b), mv_add(mv_add(diag(a, b), axis(a), G(-1)), axis(b), G(-1)))
print("B. w_N = Omega^2/2, Omega = B - A + i pi; pi = D_13 + D_24, D_ab = [Delta_ab] - [E_a] - [E_b]")

# C.
theta = {(k, 4 + k): G(1) for k in range(4)}
assert mv_eq(apply_mat(C, theta), mv_scale(theta, G(2)))
cw = apply_mat(C, wM)
key = next(iter(wN))
kappa = None
for cand_re in range(-8, 9):
    for cand_im in range(-8, 9):
        if cw.get(key, ZERO) == G(cand_re, cand_im) * wN[key]:
            kappa = G(cand_re, cand_im)
assert kappa is not None and mv_eq(cw, mv_scale(wN, kappa))
assert kappa == G(4, 0), kappa
print("C. Lambda^4(c) w_M = 4 w_N;  Lambda^2(c) theta = 2 theta")

# D.
th2 = wedge(theta, theta)
lst = lambda X: [X.get(K, ZERO).re for K in b4]
wNr, wNi = re_im(wN, b4)
wMr, wMi = re_im(wM, b4)
assert all(v.im == 0 for v in th2.values())
img = [lst(th2), wNr, wNi]
assert rank(img, 70) == 3
h = mv_add(Bc, Ac)
assert mv_eq(h, theta)                                 # (B + d A) = theta for d = 1: the third class is theta^2/2
suN = lie_algebra(N, True)
assert len(suN) == 15
invN = invariants(suN, 4)
assert len(invN) == 3 and rank(invN + img, 70) == 3
cimg = []
for vct in (lst(th2), wMr, wMi):
    X = {K: G(vct[i]) for i, K in enumerate(b4) if vct[i] != 0}
    Y = apply_mat(C, X)
    assert all(v.im == 0 for v in Y.values())
    cimg.append(lst(Y))
assert rank(cimg, 70) == 3 and rank(cimg + img, 70) == 3
print("D. image of P (x) P in degree 4 = <theta^2, Re w_N, Im w_N> = SU(H_N)-invariants (dim 3) "
      "= Lambda^4(c) <theta^2, Re w_M, Im w_M>")

# E.
_, rows4 = hodge_rows(omegas_diag([1] * n), 4)
for v in (wNr, wNi, wMr, wMi):
    assert all(sum((r[i] * v[i] for i in range(70)), Fr(0)) == 0 for r in rows4)
print("E. Re w_N, Im w_N, Re w_M, Im w_M are Hodge at J")

# F.
generic = [axis(k) for k in range(4)] + [diag(a, b) for a, b in combinations(range(4), 2)]
prods = [lst(wedge(generic[a], generic[b])) for a in range(10) for b in range(a, 10)]
dG = rank(prods, 70)
assert dG == 20
assert rank(prods + [wNr], 70) == 20 and rank(prods + [wNi], 70) == 20
assert rank(prods + [wMr], 70) == 21 and rank(prods + [wMi], 70) == 21
assert rank(prods + [wMr, wMi], 70) == 22
print("F. dim G = 20 (products of axis curves and diagonals); Re w_N, Im w_N in G; Re w_M, Im w_M not in G")
print("\nall assertions passed")
