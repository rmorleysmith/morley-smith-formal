r"""S48 stage 2: the curve class gamma = sum a_k ^ b_k is Hodge off the product locus; the axis classes are not.

The torus C^g/(Z^g + Z Z^g), Z = X + iY, has H_1 = Z^{2g} with basis a_k, b_k (columns of 1 and of Z), and complex
structure J_Z: multiplication by i under (a, b) -> a + Z b. From i(a + Zb) = a' + Z b':
    b' = Y^{-1}(a + X b),   a' = -Y b - X b'.
A class c in Lambda^2 H_1 is Hodge iff the derivation J_*(u ^ v) = Ju ^ v + u ^ Jv kills it (the derivative at
theta = 0 of the Deligne circle; [hand] for the equivalence, the circle statement is Lean:
TauTrack/CyclesOnTori/AbelJacobiClass.lean, curveClass_mem_siegel).

Asserts (exact rationals), at g = 2, Z = [[i, 1/2], [1/2, i]] (X = [[0, 1/2], [1/2, 0]], Y = 1):
A. J^2 = -1, and J preserves the symplectic form omega(a_k, b_l) = delta_kl.
B. J a_1 = b_1 - a_2/2, J b_1 = -(5/4) a_1 + b_2/2 (and the same with 1, 2 exchanged).
C. J_*(a_1 ^ b_1) = (a_1 ^ b_2 - a_2 ^ b_1)/2 != 0: **the axis class a_1 ^ b_1 is not Hodge here**;
   J_*(a_2 ^ b_2) is its negative; **J_*(gamma) = 0**.
D. At Z = diag(i, i) (X = 0), each axis class is Hodge: J_*(a_k ^ b_k) = 0.
E. For g = 1 and tau = x + iy: det J = 1 and tr J = 0, so det(cos t + sin t J) = 1 (checked at tau = 1/2 + i).

Record: docs/batches/S48-progress.md, "Stage 2".
"""
from fractions import Fraction as Fr
from itertools import combinations


def J_of(X, Yinv, Y, g):
    """Matrix of J_Z in the basis a_1..a_g, b_1..b_g (columns are images)."""
    n = 2 * g
    cols = []
    for j in range(n):
        a = [Fr(1) if j == k else Fr(0) for k in range(g)]
        b = [Fr(1) if j == g + k else Fr(0) for k in range(g)]
        t = [a[k] + sum(X[k][l] * b[l] for l in range(g)) for k in range(g)]
        bp = [sum(Yinv[k][l] * t[l] for l in range(g)) for k in range(g)]
        ap = [-sum(Y[k][l] * b[l] for l in range(g)) - sum(X[k][l] * bp[l] for l in range(g)) for k in range(g)]
        cols.append(ap + bp)
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def wedge(u, v):
    n = len(u)
    return {(i, j): u[i] * v[j] - u[j] * v[i] for i, j in combinations(range(n), 2)}


def add(c, d, s=1):
    return {k: c.get(k, 0) + s * d.get(k, 0) for k in set(c) | set(d)}


def Jstar(J, u, v):
    n = len(u)
    Ju = [sum(J[i][k] * u[k] for k in range(n)) for i in range(n)]
    Jv = [sum(J[i][k] * v[k] for k in range(n)) for i in range(n)]
    return add(wedge(Ju, v), wedge(u, Jv))


def e(n, i):
    return [Fr(1) if k == i else Fr(0) for k in range(n)]


def run():
    g = 2
    one = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]
    X = [[Fr(0), Fr(1, 2)], [Fr(1, 2), Fr(0)]]
    J = J_of(X, one, one, g)
    n = 4
    # A.
    J2 = matmul(J, J)
    assert all(J2[i][j] == (-1 if i == j else 0) for i in range(n) for j in range(n))
    Om = [[Fr(0)] * n for _ in range(n)]
    for k in range(g):
        Om[k][g + k], Om[g + k][k] = Fr(1), Fr(-1)
    Jt = [[J[j][i] for j in range(n)] for i in range(n)]
    assert matmul(matmul(Jt, Om), J) == Om
    # B. (indices: a_1 = 0, a_2 = 1, b_1 = 2, b_2 = 3)
    col = lambda j: [J[i][j] for i in range(n)]  # noqa: E731
    assert col(0) == [0, Fr(-1, 2), 1, 0] and col(2) == [Fr(-5, 4), 0, 0, Fr(1, 2)]
    assert col(1) == [Fr(-1, 2), 0, 0, 1] and col(3) == [0, Fr(-5, 4), Fr(1, 2), 0]
    # C.
    c1 = Jstar(J, e(n, 0), e(n, 2))
    c2 = Jstar(J, e(n, 1), e(n, 3))
    nz = {k: v for k, v in c1.items() if v != 0}
    assert nz == {(0, 3): Fr(1, 2), (1, 2): Fr(-1, 2)}          # (a_1 ^ b_2 - a_2 ^ b_1)/2
    assert all(v == 0 for v in add(c1, c2).values())
    # D.
    J0 = J_of([[Fr(0)] * 2, [Fr(0)] * 2], one, one, g)
    assert all(v == 0 for v in Jstar(J0, e(n, 0), e(n, 2)).values())
    assert all(v == 0 for v in Jstar(J0, e(n, 1), e(n, 3)).values())
    # E.
    x, y = Fr(1, 2), Fr(1)
    J1 = J_of([[x]], [[1 / y]], [[y]], 1)
    assert J1 == [[-x / y, -(x * x + y * y) / y], [1 / y, x / y]] == [[Fr(-1, 2), Fr(-5, 4)], [1, Fr(1, 2)]]
    assert J1[0][0] * J1[1][1] - J1[0][1] * J1[1][0] == 1 and J1[0][0] + J1[1][1] == 0
    print("A. J^2 = -1 and J^T Omega J = Omega at Z = [[i, 1/2], [1/2, i]]")
    print("B. J a_1 = b_1 - a_2/2, J b_1 = -(5/4) a_1 + b_2/2 (and 1 <-> 2)")
    print("C. J_*(a_1 ^ b_1) = (a_1 ^ b_2 - a_2 ^ b_1)/2 != 0; J_*(a_2 ^ b_2) is its negative; J_*(gamma) = 0")
    print("D. at Z = diag(i, i) both axis classes are killed by J_*")
    print("E. g = 1, tau = 1/2 + i: J = [[-1/2, -5/4], [1, 1/2]], det 1, trace 0")
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
