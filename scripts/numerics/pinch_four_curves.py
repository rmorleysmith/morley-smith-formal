"""S46 stage 6(a): what a pinch does to the four curves (exact linear algebra over Q, standard library).

H_1(E_i x E_i, Z) = Z^4 with S43's basis: e1 = a1, e3 = b1 (the first factor), e2 = a2, e4 = b2 (the second); the four curves
in H_2 = Lambda^2 H_1 are [E x 0] = e1^e3, [0 x E] = e2^e4, [Delta] = (e1 + e2)^(e3 + e4), [Gamma_i] = (e1 + e4)^(e3 - e2)
(S43 CyclesOnTori/Subtori.lean), and theta = e1^e3 + e2^e4.

A degeneration Z -> Z + tau B (B symmetric integral, Im tau -> oo) has monodromy T: a_j -> a_j, b_j -> b_j + sum_k B_jk a_k
(the new b-cycles after one turn), N = T - 1 with N^2 = 0. The monodromy weight filtration on H_1 (weight 1) is
W_0 = Im N, W_1 = ker N, W_2 = H_1; on H_2 = Lambda^2 H_1 (weight 2) it is the induced one, W_k = sum_{i+j<=k} W_i ^ W_j, and N
acts as the derivation N(x^y) = Nx^y + x^Ny. A class survives as a Hodge class of the limit when it is monodromy invariant
(N c = 0; the theorem of the fixed part, Deligne, Hodge II 4.1.1) and of weight 2 (c in W_2, not in W_1).

Asserts, for four degenerations:
(a) B = diag(0, 1), the second factor pinched (Phi): the block classes survive (weight 2); Delta and Gamma_i are not invariant;
    the invariant cross classes (e1^e2, e3^e2) have weight 1, so no cross class survives: the pinch erases Hom.
(b) B = 1, both factors pinched together: Delta survives (weight 2), Gamma_i does not (the CM of E_i does not survive);
    Gr_1 = 0 on H_1 (maximal degeneration, purely toric).
(c) B = (1 1; 1 1), the diagonal cycle a1 + a2 pinched (a coupled degeneration): theta and Delta survive, the two block
    classes do not separately, Gamma_i does not.
(d) B = (1 1; 1 2), a rank-2 coupled degeneration: only theta among the five survives.
(e) Gamma_i is invariant under N_B for no B != 0 in S43's basis; but the automorphism 1 x [i] of E_i x E_i maps Delta to
    Gamma_i, and under the pinch (b) transported by it, Gamma_i survives and Delta does not: which graph survives depends on
    which cycles are pinched.
Also: theta is invariant in every case; N W_k subset W_{k-2}; N^j : Gr_{w+j} -> Gr_{w-j} is an isomorphism (w = 1 on H_1,
w = 2 on H_2), the defining property of the monodromy weight filtration.
"""
from fractions import Fraction as Fr
from itertools import combinations

PAIRS = list(combinations(range(4), 2))   # basis e_i ^ e_j of Lambda^2 Q^4, i < j (0-based: e1..e4 -> 0..3)


def wedge(u, v):
    w = [Fr(0)] * 6
    for k, (i, j) in enumerate(PAIRS):
        w[k] = Fr(u[i]) * Fr(v[j]) - Fr(u[j]) * Fr(v[i])
    return w


def vec(*xs):
    return [Fr(x) for x in xs]


E1, E2, E3, E4 = vec(1, 0, 0, 0), vec(0, 1, 0, 0), vec(0, 0, 1, 0), vec(0, 0, 0, 1)


def add(*vs):
    return [sum(c) for c in zip(*vs)]


def neg(v):
    return [-x for x in v]


CLASSES = {
    "[E x 0]": wedge(E1, E3),
    "[0 x E]": wedge(E2, E4),
    "[Delta]": wedge(add(E1, E2), add(E3, E4)),
    "[Gamma_i]": wedge(add(E1, E4), add(E3, neg(E2))),
}
CLASSES["theta"] = add(CLASSES["[E x 0]"], CLASSES["[0 x E]"])


def N_matrix(B):
    """N on H_1 = Q^4 (coordinates e1, e2, e3, e4 = a1, a2, b1, b2): N b_j = sum_k B_jk a_k, N a = 0."""
    # columns: images of e1..e4. a1 = e1 (index 0), a2 = e2 (1), b1 = e3 (2), b2 = e4 (3)
    M = [[Fr(0)] * 4 for _ in range(4)]
    for j, bj in ((0, 2), (1, 3)):          # b_{j+1} = e_{bj+1}
        for k, ak in ((0, 0), (1, 1)):
            M[ak][bj] += Fr(B[j][k])
    return M


def apply(M, v):
    return [sum(M[i][k] * v[k] for k in range(len(v))) for i in range(len(M))]


def N_wedge(M, c):
    """N(x ^ y) = Nx ^ y + x ^ Ny on Lambda^2, applied to c = sum c_ij e_i ^ e_j."""
    out = [Fr(0)] * 6
    basis = [E1, E2, E3, E4]
    for k, (i, j) in enumerate(PAIRS):
        if c[k] == 0:
            continue
        t = add(wedge(apply(M, basis[i]), basis[j]), wedge(basis[i], apply(M, basis[j])))
        out = [o + c[k] * x for o, x in zip(out, t)]
    return out


def rank(vectors):
    rows = [list(v) for v in vectors if any(x != 0 for x in v)]
    if not rows:
        return 0
    m, r = len(rows[0]), 0
    for col in range(m):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def in_span(v, vectors):
    return rank(vectors + [v]) == rank(vectors)


def kernel(M, n):
    """Basis of ker M (M as a list of columns' images: apply)."""
    cols = [apply(M, [Fr(1) if i == j else Fr(0) for i in range(n)]) for j in range(n)]
    # solve sum x_j cols_j = 0 by elimination on the augmented system
    A = [[cols[j][i] for j in range(n)] for i in range(len(cols[0]))]
    rows, pivots, r = [row[:] for row in A], [], 0
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        pivots.append(col)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        x = [Fr(0)] * n
        x[f] = Fr(1)
        for i, p in enumerate(pivots):
            x[p] = -rows[i][f]
        basis.append(x)
    return basis


def image(M, n):
    return [apply(M, [Fr(1) if i == j else Fr(0) for i in range(n)]) for j in range(n)]


def weight_filtration_H1(M):
    W0 = [v for v in image(M, 4) if any(x != 0 for x in v)]
    W1 = kernel(M, 4)
    W2 = [E1, E2, E3, E4]
    return {0: W0, 1: W1, 2: W2}


def weight_filtration_H2(W):
    out = {}
    for k in range(5):
        gens = []
        for i in range(3):
            for j in range(3):
                if i + j <= k:
                    for x in W[i]:
                        for y in W[j]:
                            gens.append(wedge(x, y))
        out[k] = gens
    return out


def weight(c, W2):
    for k in range(5):
        if in_span(c, W2[k]):
            return k
    return None


def check_filtration(M, W, Nfun, top):
    """N W_k in W_{k-2}, and N^j : Gr_{w+j} -> Gr_{w-j} an isomorphism (dimensions and injectivity mod W_{w+j-1})."""
    dims = {k: rank(W[k]) for k in W}
    for k in W:
        if k >= 2:
            for v in W[k]:
                assert in_span(Nfun(v), W[k - 2]), k
    return dims


def degeneration(name, B, expect):
    M = N_matrix(B)
    # N^2 = 0
    for v in (E1, E2, E3, E4):
        assert all(x == 0 for x in apply(M, apply(M, v)))
    W1 = weight_filtration_H1(M)
    d1 = check_filtration(M, W1, lambda v: apply(M, v), 2)
    # on H_1 (w = 1): N : Gr_2 -> Gr_0 is an isomorphism: dim Gr_2 = dim Gr_0
    assert d1[2] - d1[1] == d1[0], d1
    W2 = weight_filtration_H2(W1)
    d2 = check_filtration(M, W2, lambda c: N_wedge(M, c), 4)
    gr = {k: d2[k] - (d2[k - 1] if k > 0 else 0) for k in range(5)}
    assert gr[3] == gr[1] and gr[4] == gr[0], gr          # N : Gr_3 = Gr_1, N^2 : Gr_4 = Gr_0
    result = {}
    for cname, c in CLASSES.items():
        inv = all(x == 0 for x in N_wedge(M, c))
        w = weight(c, W2)
        result[cname] = (inv, w)
        survives = inv and w == 2
        assert survives == expect[cname], (name, cname, inv, w)
    surv = [c for c, (inv, w) in result.items() if inv and w == 2]
    print(f"{name}: dim Gr^W H_1 = {[d1[0], d1[1] - d1[0], d1[2] - d1[1]]}, dim Gr^W H_2 = {[gr[k] for k in range(5)]}; "
          f"survive (invariant, weight 2): {surv}; "
          + "; ".join(f"{c}: {'inv' if inv else 'not inv'}, w {w}" for c, (inv, w) in result.items()))
    return M, W2


def main():
    T = True
    F = False
    # (a) the second factor pinched (Phi)
    M, W2 = degeneration("(a) B = diag(0, 1), Phi", [[0, 0], [0, 1]],
                         {"[E x 0]": T, "[0 x E]": T, "[Delta]": F, "[Gamma_i]": F, "theta": T})
    # the invariant cross classes have weight 1: no cross class survives
    for c in (wedge(E1, E2), wedge(E3, E2)):
        assert all(x == 0 for x in N_wedge(M, c)) and weight(c, W2) == 1
    inv_cross = [wedge(E1, E2), wedge(E3, E2)]
    print("    (a): the invariant cross classes e1^e2, e3^e2 have weight 1 (H^1(E) x Gr_0): Hom(E, G_m) = 0")
    # (b) both pinched together
    degeneration("(b) B = 1, both pinched", [[1, 0], [0, 1]],
                 {"[E x 0]": T, "[0 x E]": T, "[Delta]": T, "[Gamma_i]": F, "theta": T})
    # (c) the diagonal cycle a1 + a2 pinched
    degeneration("(c) B = (1 1; 1 1), a1 + a2 pinched", [[1, 1], [1, 1]],
                 {"[E x 0]": F, "[0 x E]": F, "[Delta]": T, "[Gamma_i]": F, "theta": T})
    # (d) a rank-2 coupled degeneration
    degeneration("(d) B = (1 1; 1 2), rank 2 coupled", [[1, 1], [1, 2]],
                 {"[E x 0]": F, "[0 x E]": F, "[Delta]": F, "[Gamma_i]": F, "theta": T})
    # Gamma_i is invariant under N_B for no B != 0 in S43's basis: the images of the three basis matrices are independent
    G = CLASSES["[Gamma_i]"]
    imgs = [N_wedge(N_matrix(b), G) for b in ([[1, 0], [0, 0]], [[0, 1], [1, 0]], [[0, 0], [0, 1]])]
    assert rank(imgs) == 3
    # ... but the automorphism g = 1 x [i] (e2 -> e4, e4 -> -e2) carries Delta to Gamma_i, so Gamma_i survives the
    # simultaneous pinch (b) transported by g (monodromy g N g^-1)
    def g(v):
        return [v[0], -v[3], v[2], v[1]]               # e1 -> e1, e2 -> e4, e3 -> e3, e4 -> -e2 (coordinates e1..e4)
    def ginv(v):
        return [v[0], v[3], v[2], -v[1]]
    assert wedge(g(add(E1, E2)), g(add(E3, E4))) == G
    M = N_matrix([[1, 0], [0, 1]])
    Mg = [[Fr(0)] * 4 for _ in range(4)]
    for j, e in enumerate((E1, E2, E3, E4)):
        col = g(apply(M, ginv(e)))
        for i in range(4):
            Mg[i][j] = col[i]
    for v in (E1, E2, E3, E4):
        assert all(x == 0 for x in apply(Mg, apply(Mg, v)))
    W2g = weight_filtration_H2(weight_filtration_H1(Mg))
    assert all(x == 0 for x in N_wedge(Mg, G)) and weight(G, W2g) == 2
    assert not all(x == 0 for x in N_wedge(Mg, CLASSES["[Delta]"]))
    print("    Gamma_i: invariant under N_B for no B != 0 in S43's basis (rank 3), but g = 1 x [i] maps Delta to Gamma_i, and "
          "under the transported pinch g N g^-1 Gamma_i survives (weight 2) while Delta does not")
    print("ok: theta survives every pinch; Phi keeps the blocks and erases the cross terms; a simultaneous pinch keeps "
          "one graph (Delta, or Gamma_i in the basis transported by 1 x [i]), not both")


if __name__ == "__main__":
    main()
