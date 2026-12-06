"""S46 stage 3: the genus of birth of the Schottky form J = Theta_{E8+E8} - Theta_{D16+}, by Fourier coefficients.

The Fourier coefficient of a theta series of degree g at the Gram matrix G counts g-tuples of lattice vectors with that
Gram matrix: r_L(G) = #{(v_1, ..., v_g) in L^g : <v_i, v_j> = G_ij}. J^(g) = 0 means r_{E8+E8}(G) = r_{D16+}(G) for every
G of size g. All the Gram matrices below have 2 on the diagonal, so only roots (norm-2 vectors) enter: E8 + E8 has the 480
roots of its two E8 components, D16+ the 480 roots +-e_i +- e_j of D16 (its glue vectors (+-1/2)^16 have norm 4).

Asserts (exact integer counts, standard library):
A. both root systems have 480 roots, inner products in {-2, -1, 0, 1, 2};
B. degrees 1, 2, 3: r_{E8+E8}(G) = r_{D16+}(G) for the Gram matrices of all root lattices of rank g with 2 on the diagonal
   (A1; A2, A1^2; A3, A2+A1, A1^3), consistent with J^(1) = J^(2) = J^(3) = 0 (TauCeti / Witt / Igusa, Kneser);
C. degree 4: the counts differ at G = D4 (the Cartan matrix of D4): r_{E8+E8}(D4) != r_{D16+}(D4), so J^(4) != 0 and its
   Fourier coefficient at D4 is the difference; the counts are recorded at A4, A3+A1, A2+A2, A2+A1+A1, A1^4 as well.
So the pair (E8 + E8, D16+) is born in degree 4: in ker(Phi) there, by the Lean theorem isCusp_schottky_four.
"""
from itertools import combinations, product


def e8_roots():
    """E8 roots in doubled coordinates (so all entries are integers): inner product = dot / 4."""
    roots = []
    for i, j in combinations(range(8), 2):
        for si, sj in product((2, -2), repeat=2):
            v = [0] * 8
            v[i], v[j] = si, sj
            roots.append(tuple(v))
    for signs in product((1, -1), repeat=8):
        if signs.count(-1) % 2 == 0:
            roots.append(signs)
    return roots


def d16_roots():
    roots = []
    for i, j in combinations(range(16), 2):
        for si, sj in product((2, -2), repeat=2):
            v = [0] * 16
            v[i], v[j] = si, sj
            roots.append(tuple(v))
    return roots


def e8e8_roots():
    r = e8_roots()
    z = (0,) * 8
    return [v + z for v in r] + [z + v for v in r]


def ip(u, v):
    s = sum(a * b for a, b in zip(u, v))
    assert s % 4 == 0
    return s // 4


def neighbour_table(roots):
    """by_val[a][x] = set of roots b with <roots[a], roots[b]> = x."""
    N = len(roots)
    by_val = [{} for _ in range(N)]
    for a in range(N):
        for b in range(N):
            by_val[a].setdefault(ip(roots[a], roots[b]), set()).add(b)
    return by_val


def count(by_val, G):
    """r_L(G) for a Gram matrix G with 2 on the diagonal.

    The Weyl group (W(E8) x W(E8) with the swap; W(D16)) acts transitively on the 480 roots and preserves inner products,
    so the number of completions does not depend on the first root: r(G) = 480 * (completions of roots[0]). The last
    vector is counted as the size of an intersection.
    """
    N = len(by_val)
    g = len(G)
    if g == 1:
        return N

    def rec(chosen):
        k = len(chosen)
        cand = set.intersection(*(by_val[chosen[i]].get(G[i][k], set()) for i in range(k)))
        if k == g - 1:
            return len(cand)
        return sum(rec(chosen + [c]) for c in cand)
    return N * rec([0])


def blocks(*Ms):
    n = sum(len(M) for M in Ms)
    G = [[0] * n for _ in range(n)]
    o = 0
    for M in Ms:
        for i in range(len(M)):
            for j in range(len(M)):
                G[o + i][o + j] = M[i][j]
        o += len(M)
    return G


A1 = [[2]]
A2 = [[2, -1], [-1, 2]]
A3 = [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]
A4 = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
D4 = [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]


def main():
    R1, R2 = e8e8_roots(), d16_roots()
    assert len(R1) == len(R2) == 480
    T1, T2 = neighbour_table(R1), neighbour_table(R2)
    vals = {ip(u, v) for u in R1[:60] for v in R1} | {ip(u, v) for u in R2[:60] for v in R2}
    assert vals <= {-2, -1, 0, 1, 2}
    print("A ok: 480 roots each; inner products in {-2, -1, 0, 1, 2}")
    low = {"A1": A1, "A2": A2, "A1^2": blocks(A1, A1), "A3": A3, "A2+A1": blocks(A2, A1), "A1^3": blocks(A1, A1, A1)}
    for name, G in low.items():
        c1, c2 = count(T1, G), count(T2, G)
        assert c1 == c2, (name, c1, c2)
        print(f"B ok: degree {len(G)}, G = {name}: r(E8+E8) = r(D16+) = {c1}")
    four = {"D4": D4, "A4": A4, "A3+A1": blocks(A3, A1), "A2+A2": blocks(A2, A2), "A2+A1^2": blocks(A2, A1, A1),
            "A1^4": blocks(A1, A1, A1, A1)}
    res = {}
    for name, G in four.items():
        res[name] = (count(T1, G), count(T2, G))
    c1, c2 = res["D4"]
    assert c1 != c2, res["D4"]
    for name, (a, b) in res.items():
        print(f"C   : degree 4, G = {name}: r(E8+E8) = {a}, r(D16+) = {b}, difference {a - b}")
    print(f"C ok: the counts differ at D4 (a_J(D4) = {c1 - c2}): J^(4) != 0, born in degree 4")


if __name__ == "__main__":
    main()
