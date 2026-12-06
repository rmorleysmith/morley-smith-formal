"""S46 stage 7(a): the obstruction at 4 and its matroids (exact, standard library).

A matroid on a finite set E is represented over Q by vectors x_e; it is *regular* if it has a totally unimodular
representation (every square minor in {-1, 0, 1}); M(G), the *graphic* matroid of a graph G, is represented by the
signed incidence vectors of the edges (its circuits are the cycles of G); M*(G), the *cographic* matroid, is its dual
(its bases are the complements of spanning forests), represented by the edge coordinates on the cycle space H_1(G).
For a degeneration of curves the vanishing cycles x_e (one per node) represent M*(dual graph) and the monodromy form is
sum_e t_e x_e x_e^T (Engel-de Gaay Fortman-Schreieder, claimed, arXiv:2507.15704, Sec. 1.3).

Asserts:
A. M(K5): the ten vectors e_i - e_j (0 <= i < j <= 4, e_0 = 0) in Z^4 have rank 4; all 1000 square minors lie in
   {-1, 0, 1} (regular); the minimal dependent sets are exactly the 37 cycles of K5 (10 triangles, 15 four-cycles,
   12 five-cycles), so the matroid is M(K5); it has 125 = 5^3 bases (Cayley), and det(sum x_e x_e^T) = 125 (Cauchy-Binet
   with total unimodularity: each basis contributes det^2 = 1). The form sum x_e x_e^T is the reduced Laplacian of K5;
   in the basis f_k = e_1 + ... + e_k it is the matrix min(i, j)(5 - max(i, j)), which is 5 C^{-1} for the Cartan
   matrix C of A_4: five times the Gram matrix of the dual root lattice A_4^* (checked: C times it is 5 times 1).
B. Not cographic: K5 has 10 > 3*5 - 6 edges and K_{3,3} has 9 > 2*6 - 4 (Euler's bounds for simple planar graphs,
   and for bipartite ones), so neither is planar; by Whitney, M(G) is cographic iff G is planar. Ranks: r(M(K5)) = 4,
   r(M(K_{3,3})) = 5 (exact), r(M*(K_{3,3})) = 9 - 5 = 4.
C. The rank-<= 3 inference (ours, not stated by Engel-de Gaay Fortman-Schreieder): Tutte: a regular matroid is
   cographic iff it has no minor M(K5) or M(K_{3,3}); a minor has rank at most the rank of the matroid; the two excluded
   minors have ranks 4 and 5; so every regular matroid of rank <= 3 is cographic, and in rank 4 a regular matroid is
   non-cographic iff it contains M(K5) as a restriction (a rank-4 minor of a rank-4 matroid only deletes elements and
   contracts loops). Checked here: the ranks (B), and, as a check of the minor operations on this representation, that
   each contraction M(K5)/e has rank 3.
D. The four curves: the curve E u E (two elliptic curves meeting in a point; its class in E x E is the minimal class
   [E x 0] + [0 x E], stage 5), with both components pinched, has dual graph two loops l1, l2 joined by a bridge b.
   Its cographic matroid has the unique basis {l1, l2} (the complement of the unique spanning tree {b}); the bridge is a
   loop (a separating node does not degenerate the Jacobian: J(E u E) = E x E); rank 2 = g. The monodromy form is
   diag(t1, t2), the cone of stage 6(a)'s pinches (a) and (b). For the two-parameter degeneration (monodromies N1, N2,
   weight filtration of N1 + N2, Cattani-Kaplan), the surviving classes among the four curves and theta are exactly
   [E x 0], [0 x E], theta: the components of the minimal-class curve survive; Delta and Gamma_i do not.
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pinch_four_curves import CLASSES, N_matrix, N_wedge, kernel, rank, weight, weight_filtration_H1, \
    weight_filtration_H2  # noqa: E402


def det(M):
    """Exact determinant (Fraction Gaussian elimination)."""
    A = [[Fr(x) for x in row] for row in M]
    n = len(A)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def incidence_vectors(edges, nverts, drop=0):
    """Signed incidence vectors e_i - e_j of the edges, with vertex `drop` deleted (a basis of the cut space)."""
    keep = [v for v in range(nverts) if v != drop]
    out = []
    for (i, j) in edges:
        x = [0] * len(keep)
        if i != drop:
            x[keep.index(i)] += 1
        if j != drop:
            x[keep.index(j)] -= 1
        out.append(x)
    return out


def cycles_as_edge_sets(edges, nverts):
    """All edge sets of simple cycles: connected subgraphs with every degree 2."""
    out = set()
    for r in range(3, len(edges) + 1):
        for S in combinations(range(len(edges)), r):
            deg = [0] * nverts
            for e in S:
                i, j = edges[e]
                deg[i] += 1
                deg[j] += 1
            if any(d not in (0, 2) for d in deg):
                continue
            # connected?
            verts = {v for e in S for v in edges[e]}
            start = next(iter(verts))
            seen, stack = {start}, [start]
            while stack:
                v = stack.pop()
                for e in S:
                    i, j = edges[e]
                    for a, b in ((i, j), (j, i)):
                        if a == v and b not in seen:
                            seen.add(b)
                            stack.append(b)
            if seen == verts:
                out.add(frozenset(S))
    return out


def circuits(vectors, maxsize):
    """Minimal dependent subsets (by size, up to maxsize)."""
    found = []
    for r in range(1, maxsize + 1):
        for S in combinations(range(len(vectors)), r):
            if any(c <= set(S) for c in found):
                continue
            if rank([[Fr(x) for x in vectors[e]] for e in S]) < r:
                found.append(set(S))
    return {frozenset(c) for c in found}


def check_A():
    K5 = list(combinations(range(5), 2))
    X = incidence_vectors(K5, 5)                     # e_i - e_j with e_0 = 0 (vertex 0 dropped)
    assert rank([[Fr(x) for x in v] for v in X]) == 4
    nminors = 0
    for r in range(1, 5):
        for rows in combinations(range(4), r):
            for cols in combinations(range(10), r):
                d = det([[X[c][rw] for c in cols] for rw in rows])
                assert d in (-1, 0, 1), (rows, cols, d)
                nminors += 1
    assert nminors == 1000
    cyc = cycles_as_edge_sets(K5, 5)
    sizes = sorted(len(c) for c in cyc)
    assert len(cyc) == 37 and sizes.count(3) == 10 and sizes.count(4) == 15 and sizes.count(5) == 12
    assert circuits(X, 5) == cyc
    nbases = sum(1 for S in combinations(range(10), 4) if det([X[e] for e in S]) != 0)
    assert nbases == 125 == 5 ** 3
    L = [[sum(X[e][i] * X[e][j] for e in range(10)) for j in range(4)] for i in range(4)]
    assert L == [[4 if i == j else -1 for j in range(4)] for i in range(4)]
    assert det(L) == 125
    U = [[1 if i <= k else 0 for k in range(4)] for i in range(4)]       # columns f_k = e_1 + ... + e_k
    UtLU = [[sum(U[a][i] * L[a][b] * U[b][j] for a in range(4) for b in range(4)) for j in range(4)] for i in range(4)]
    G = [[min(i, j) * (5 - max(i, j)) for j in range(1, 5)] for i in range(1, 5)]
    assert UtLU == G
    C = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(4)] for i in range(4)]
    CG = [[sum(C[i][a] * G[a][j] for a in range(4)) for j in range(4)] for i in range(4)]
    assert CG == [[5 if i == j else 0 for j in range(4)] for i in range(4)]
    print("A ok: M(K5) = the 10 vectors e_i - e_j in Z^4: rank 4, all 1000 square minors in {-1, 0, 1} (regular), circuits = "
          "the 37 cycles of K5 (10 + 15 + 12), 125 = 5^3 bases, det(sum x x^T) = 125; sum x x^T = 5 Gram(A_4^*) "
          "(C_{A4} * U^T L U = 5 * 1)")
    return X


def check_B():
    K5 = list(combinations(range(5), 2))
    K33 = [(i, j) for i in range(3) for j in range(3, 6)]
    assert len(K5) > 3 * 5 - 6 and len(K33) > 2 * 6 - 4
    r5 = rank([[Fr(x) for x in v] for v in incidence_vectors(K5, 5)])
    r33 = rank([[Fr(x) for x in v] for v in incidence_vectors(K33, 6)])
    assert r5 == 4 and r33 == 5 and len(K33) - r33 == 4
    print(f"B ok: K5 has 10 > 9 = 3V - 6 edges, K33 has 9 > 8 = 2V - 4 (neither planar); r(M(K5)) = {r5}, "
          f"r(M(K33)) = {r33}, r(M*(K33)) = {len(K33) - r33}")


def check_C(X):
    # contracting an element e of a represented matroid: project the other vectors along x_e; rank drops by 1
    for e in range(10):
        xe = [Fr(x) for x in X[e]]
        p = next(i for i in range(4) if xe[i] != 0)
        proj = []
        for f in range(10):
            if f == e:
                continue
            xf = [Fr(x) for x in X[f]]
            c = xf[p] / xe[p]
            proj.append([a - c * b for a, b in zip(xf, xe)])
        assert rank(proj) == 3
    print("C ok: the excluded minors of Tutte's theorem have ranks 4 (M(K5)) and 5 (M(K33)); every contraction of M(K5) "
          "has rank 3; so (with Tutte) every regular matroid of rank <= 3 is cographic, and M(K5) is a regular matroid "
          "of rank 4 that is not")


def check_D():
    # dual graph of E u E pinched: vertices u = 0, v = 1; edges l1 = (0, 0), l2 = (1, 1), b = (0, 1)
    # cycle space basis: l1, l2 (the bridge lies on no cycle); x_e = coordinates of e on this basis
    x = {"l1": (1, 0), "l2": (0, 1), "b": (0, 0)}
    names = list(x)
    bases = [S for S in combinations(names, 2) if det([x[s] for s in S]) != 0]
    assert bases == [("l1", "l2")]
    # M(G): spanning trees of the graph (2 vertices: one non-loop edge joining them)
    ends = {"l1": (0, 0), "l2": (1, 1), "b": (0, 1)}
    trees = [S for S in combinations(names, 1) if set(ends[S[0]]) == {0, 1}]
    assert trees == [("b",)] and [set(names) - set(T) for T in trees] == [set(bases[0])]
    assert rank([[Fr(c) for c in x["b"]]]) == 0                       # the bridge is a loop of M*(G)
    B = [[sum(x[e][i] * x[e][j] for e in names) for j in range(2)] for i in range(2)]
    assert B == [[1, 0], [0, 1]]
    N1, N2 = N_matrix([[1, 0], [0, 0]]), N_matrix([[0, 0], [0, 1]])
    W2 = weight_filtration_H2(weight_filtration_H1(N_matrix(B)))
    survive = []
    for name, c in CLASSES.items():
        inv = all(v == 0 for v in N_wedge(N1, c)) and all(v == 0 for v in N_wedge(N2, c))
        if inv and weight(c, W2) == 2:
            survive.append(name)
    assert survive == ["[E x 0]", "[0 x E]", "theta"], survive
    print(f"D ok: E u E pinched: dual graph = two loops and a bridge; cographic matroid with unique basis {{l1, l2}} "
          f"(complement of the spanning tree {{b}}), the bridge a loop, rank 2; monodromy form diag(t1, t2); under both "
          f"monodromies the survivors are {survive}")


def main():
    X = check_A()
    check_B()
    check_C(X)
    check_D()


if __name__ == "__main__":
    main()
