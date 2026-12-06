"""S44 stage 6: what the curve gives. On J(C), C: y^2 = x h(x^2) (stage 5), every class built from the curve, the
polarisation and Z[i] = Z[sigma] lies in Q theta^k; the Weil classes do not, though they are Hodge.

Homology picture (as in S43): the lattice is H_1(J(C)) = H_1(C) = Z^8 in the symplectic basis A_1..A_4, B_1..B_4 of
stage 5 (A_k . B_l = delta), M = sigma_* (integral, M^2 = -1), E = the intersection form. The class of an image is the
pushforward: phi(C) has class Lambda^2 phi([C]); the surface C + phi(C) (image of C x C under (p, q) -> p + phi(q)) has
the Pontryagin product [C] ^ phi_*[C], and the Pontryagin product on the homology of a torus is the wedge product.
The class of C itself is theta_vee = sum_k A_k ^ B_k, and the image W_d of the d-th symmetric power is
theta_vee^d / d! [memory: Poincare's formula].

Asserts:
A. For phi = a + b M (N(phi) = a^2 + b^2): phi_*[C] = N(phi) [C] for (a, b) in a range; phi_* W_2 = N(phi)^2 W_2; the surfaces
   C + phi(C) have class N(phi) theta_vee^2 and phi(C) + psi(C) class N(phi) N(psi) theta_vee^2 (exact, Gaussian
   rationals). Every curve-built class lies in Q theta_vee^k.
B. u(H) (16-dimensional: R M = M R, R^T E + E R = 0) and su(H) (15): the u(H)-invariants in Lambda^4 are Q theta_vee^2
   (dimension 1), the su(H)-invariants have dimension 3; every class in A is u(H)-invariant (killed by all 16).
C. The Weil classes: w = w_1 ^ w_2 ^ w_3 ^ w_4, w_k = A_k - i M A_k (i-eigenvectors of M): Re w, Im w are su(H)-invariant,
   independent of theta_vee^2, and not u(H)-invariant: the centre M acts by M.Re w = -4 Im w, M.Im w = 4 Re w.
D. They are Hodge on this Jacobian: the derivation of J_Z (the complex structure of the curve's period matrix) kills
   theta_vee^2, Re w and Im w to 1e-10 relative, and moves a control class (A_1 ^ A_2 ^ A_3 ^ A_4) by order 1.
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shioda_inose import G as Gq, wedge, vec, as_list, rank            # noqa: E402
from weil_classes import lie_algebra, act, invariants                  # noqa: E402
from weil_jacobian import curve_data, J_of_Z                           # noqa: E402

n, m = 4, 8
B2 = list(combinations(range(m), 2))
B4 = list(combinations(range(m), 4))


def push(phi, X):
    """Lambda^k phi applied to a multivector X (dict index tuple -> Gaussian rational)."""
    out = {}
    for I, c in X.items():
        Y = {(): Gq(1)}
        for idx in I:
            Y = wedge(Y, vec([phi[r][idx] for r in range(m)]))
        for K, v in Y.items():
            out[K] = out.get(K, Gq()) + c * v
    return {K: v for K, v in out.items() if not v == 0}


def scale(X, s):
    return {K: v * Gq(s) for K, v in X.items() if not (v * Gq(s)) == 0}


def same(X, Y):
    return all(X.get(K, Gq()) == Y.get(K, Gq()) for K in set(X) | set(Y))


def main():
    Z, M, Js = curve_data()
    theta = {(k, n + k): Gq(1) for k in range(n)}
    th2 = wedge(theta, theta)
    W2 = scale(th2, Fr(1, 2))
    W3 = scale(wedge(th2, theta), Fr(1, 6))
    assert len(W3) == 4 * 1                                   # theta^3/3! = sum of the 4 products of three A^B
    # A
    I8 = [[int(i == j) for j in range(m)] for i in range(m)]
    phis = {}
    for a in range(-2, 3):
        for b in range(-2, 3):
            if (a, b) == (0, 0):
                continue
            phi = [[a * I8[i][j] + b * M[i][j] for j in range(m)] for i in range(m)]
            N = a * a + b * b
            assert same(push(phi, theta), scale(theta, N)), (a, b)
            assert same(push(phi, W2), scale(W2, N * N)), (a, b)
            assert same(wedge(theta, push(phi, theta)), scale(th2, N)), (a, b)
            phis[(a, b)] = (phi, N)
    for (p1, (f1, N1)), (p2, (f2, N2)) in combinations(list(phis.items())[:8], 2):
        assert same(wedge(push(f1, theta), push(f2, theta)), scale(th2, N1 * N2))
    print("A. phi_*[C] = N(phi)[C], phi_*W_2 = N(phi)^2 W_2, [C + phi(C)] = N(phi) theta^2 for all phi = a + b sigma, |a|,|b| <= 2;"
          " products of images: N N' theta^2")
    # B
    Mf = [[Fr(x) for x in r] for r in M]
    u, su = lie_algebra(Mf, False), lie_algebra(Mf, True)
    assert len(u) == 16 and len(su) == 15
    inv_u, inv_su = invariants(u, 4), invariants(su, 4)
    th2v = as_list(th2, B4)
    assert len(inv_u) == 1 and rank(inv_u + [th2v], 70) == 1 and len(inv_su) == 3
    built = [th2, W2] + [wedge(push(f1, theta), push(f2, theta)) for (f1, _), (f2, _) in
                         combinations(list(phis.values())[:6], 2)]
    for X in built:
        v = as_list(X, B4)
        for R in u:
            _, A = act(R, 4)
            assert all(sum(A[r][c] * v[c] for c in range(70)) == 0 for r in range(70))
    print(f"B. dim u(H) = 16, su(H) = 15; u(H)-invariants in Lambda^4: 1 (theta^2), su(H)-invariants: 3; "
          f"all {len(built)} curve-built classes are u(H)-invariant")
    # C
    ws = []
    for k in range(n):
        v = [Gq(int(i == k)) for i in range(m)]
        Mv = [Gq(M[i][k]) for i in range(m)]
        w = [v[i] - Gq(0, 1) * Mv[i] for i in range(m)]
        Mw = [sum((Gq(M[i][j]) * w[j] for j in range(m)), Gq()) for i in range(m)]
        assert all(Mw[i] == Gq(0, 1) * w[i] for i in range(m))
        ws.append(vec(w))
    W = {(): Gq(1)}
    for x in ws:
        W = wedge(W, x)
    re = [W.get(B, Gq()).re for B in B4]
    im = [W.get(B, Gq()).im for B in B4]
    assert rank([th2v, re, im], 70) == 3 and rank(inv_su + [re, im], 70) == 3
    _, AM = act(Mf, 4)
    Mre = [sum(AM[r][c] * re[c] for c in range(70)) for r in range(70)]
    Mim = [sum(AM[r][c] * im[c] for c in range(70)) for r in range(70)]
    assert Mre == [-4 * x for x in im] and Mim == [4 * x for x in re]
    print("C. Weil classes Re w, Im w: su(H)-invariant, independent of theta^2; the centre M: M.Re w = -4 Im w, "
          "M.Im w = 4 Re w (not u(H)-invariant)")
    # D: Hodge at the curve's own Z
    JZ = J_of_Z(Z)
    _, AJ = act(JZ, 4)
    def rel(v):
        Jv = [sum(AJ[r][c] * float(v[c]) for c in range(70)) for r in range(70)]
        return (sum(x * x for x in Jv) ** 0.5) / (sum(float(x) ** 2 for x in v) ** 0.5)
    ctrl = [Fr(int(B == (0, 1, 2, 3))) for B in B4]
    vals = [rel(th2v), rel(re), rel(im)]
    assert max(vals) < 1e-10 and rel(ctrl) > 0.1, (vals, rel(ctrl))
    print("D. Hodge on J(C): |J_Z . x| / |x| = %.1e, %.1e, %.1e for theta^2, Re w, Im w; control %.2f"
          % (vals[0], vals[1], vals[2], rel(ctrl)))


if __name__ == "__main__":
    main()
    print("all assertions passed")
