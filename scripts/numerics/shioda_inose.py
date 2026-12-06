"""S43 stage 5: the abelian surfaces E_i x E_{Ni}, the Shioda-Inose and Kummer models of the Fermat quartic,
and the Hodge classes of X x X read through products of CM elliptic curves.

Siegel convention (TauCeti, S42 9(b)): the lattice Z^{n+n} with basis e_1..e_n (inl), e_{n+1}..e_{2n} (inr);
at Z = X + iY the complex structure is J_Z = [[-X Y^-1, -Y - X Y^-1 X], [Y^-1, Y^-1 X]], and H^{1,0} is the
i-eigenspace of J_Z. For Z = diag(i y_k) the vectors omega_k = y_k e_k - i e_{n+k} span it.
Exact arithmetic over Q(i) (pairs of Fractions). Standard library only.

Asserts:
A. (n = 2, Z = diag(i, Ni), N = 1..8) omega_1 = e1 - i e3 and omega_2 = N e2 - i e4 are i-eigenvectors of J_Z,
   and omega_1 ^ omega_2 = Omega_N = N e12 - i e14 + Ni e23 - e34 (Lean: plucker_omegaN). The Hodge classes,
   computed from the type conditions alone, are the x with x12 = N x34, x23 = N x14 (rank 4; Lean:
   mem_hodgeClasses_N). The sign of the intersection form, three ways: the complex orientation
   (e1, J e1, e2, J e2) is odd against (e1, e2, e3, e4); the Neron-Severi lattice has signature (1, 3) for
   -wedge (Hodge index); -wedge(Omega, conj Omega) = 4N > 0 (Hodge-Riemann). So intersection = -wedge.
   NS = U + <-2N> + <-2N> on f1 = N e12 + e34, e13, e24, f2 = e14 + N e23 (a Z-basis of the saturated
   lattice); T = NS^perp = Z t1 + Z t2 (t1 = e34 - N e12, t2 = e14 - N e23) with Gram diag(2N, 2N);
   Omega = -(t1 + i t2); [Lambda^2 Z^4 : NS + T] = 4N^2, glued by e12 = (f1 - t1)/2N, e23 = (f2 - t2)/2N,
   q_NS = -q_T = diag(-1/2N, -1/2N) mod 2.
B. Schutt's formula: for T = (2a b; b 2c) = diag(2N, 2N), tau = (-b + sqrt D)/2a = i, tau' = (b + sqrt D)/2 = Ni
   recover Z = diag(i, Ni). T(E_i x E_4i) = diag(8, 8) = T(X), the Fermat quartic (fermat_glue.py). Kummer:
   T(Km A) = T(A)(2), so E_i x E_2i gives diag(8, 8) too; T(X) = diag(4, 4)(2) with diag(4, 4) even.
C. (n = 4) For Z = diag(i, i, i, i) (E_i^4) and Z = diag(i, 4i, i, 4i) ((E_i x E_4i)^2): the rational Hodge
   classes in H^2, H^4, H^6 have dimensions 16, 36, 16 = C(4,p)^2, the number of characters
   w_S ^ conj(w_T) with |S| = |T| = p; and products of two classes of H^2 span all 36 classes of H^4.
D. Characters of X x X, X = X_4^2: of the 21 primitive characters 19 are Hodge; the Hodge classes in
   H^4(X x X) number 2 + 20*20 + 2 = 404 (S42 9(d)); the two transcendental pairs (1111)*(3333), (3333)*(1111)
   are Hodge and linear characters of length 8 (pairs 1 + 3 = 4); sigma: x0 -> i x0 acts on (1111), (3333)
   by i and -i (complex multiplication on T).
E. Four curves give everything, on E_i^4 (lattice = H_1, Z = i 1_4): E x 0, 0 x E, Delta, Gamma_i placed on each
   of the 6 pairs of factors give 16 distinct J-stable planes (4 axes, 6 diagonals, 6 graphs of i). Their
   classes u ^ Ju span the integral Hodge classes of Lambda^2 Z^8 = H_2 (rank 16, all elementary divisors 1),
   and the 120 classes u ^ Ju ^ v ^ Jv (abelian surfaces E_u + E_v, with multiplicity) span the integral Hodge
   classes of Lambda^4 Z^8 = H_4 (rank 36, all elementary divisors 1).
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb


class G:
    """Gaussian rationals a + bi."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = Fr(re), Fr(im)

    def __add__(self, o):
        o = g(o)
        return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-g(o))

    def __mul__(self, o):
        o = g(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def __eq__(self, o):
        o = g(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


def g(x):
    return x if isinstance(x, G) else G(x)


I = G(0, 1)
ZERO = G()


# ---------- exterior algebra on dicts {sorted index tuple: coefficient} ----------
def sign_merge(A, B):
    return -1 if sum(1 for a in A for b in B if a > b) % 2 else 1


def wedge(X, Y):
    out = {}
    for A, a in X.items():
        for B, b in Y.items():
            if set(A) & set(B):
                continue
            K = tuple(sorted(A + B))
            out[K] = out.get(K, ZERO) + sign_merge(A, B) * (a * b)
    return {K: v for K, v in out.items() if not v == 0}


def vec(v):
    return {(j,): g(c) for j, c in enumerate(v) if not g(c) == 0}


def conj_mv(X):
    return {K: v.conj() for K, v in X.items()}


def top(X, m):
    return X.get(tuple(range(m)), ZERO)


# ---------- exact linear algebra over Q ----------
def rref(rows, ncols):
    M = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def rank(rows, ncols):
    return len(rref(rows, ncols)[1]) if rows else 0


def kernel(rows, ncols):
    R, piv = rref(rows, ncols)
    out = []
    for f in (c for c in range(ncols) if c not in piv):
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def det(M):
    n = len(M)
    s = Fr(0)
    for p in permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        t = Fr(1)
        for i in range(n):
            t *= M[i][p[i]]
        s += -t if inv % 2 else t
    return s


def signature(Gm):
    """(positive, negative) inertia of a rational symmetric matrix, by congruence."""
    A = [[Fr(x) for x in r] for r in Gm]
    pos = neg = 0
    while A:
        n = len(A)
        k = next((i for i in range(n) if A[i][i] != 0), None)
        if k is None:
            pair = next(((i, j) for i in range(n) for j in range(n) if A[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair                       # replace e_i by e_i + e_j: A_ii becomes 2 A_ij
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


# ---------- the Siegel point and its Hodge classes ----------
def complex_structure_diag(y):
    """J_Z for Z = diag(i y): [[0, -Y], [Y^-1, 0]]."""
    n = len(y)
    J = [[Fr(0)] * (2 * n) for _ in range(2 * n)]
    for k in range(n):
        J[k][n + k] = -Fr(y[k])
        J[n + k][k] = 1 / Fr(y[k])
    return J


def omegas_diag(y):
    n = len(y)
    out = []
    for k in range(n):
        v = [ZERO] * (2 * n)
        v[k] = G(y[k])
        v[n + k] = -I
        out.append(v)
    return out


def hodge_classes(omegas, k):
    """A rational basis of the Hodge classes in Lambda^k Q^{2n}: x has no component of type (a', b') with
    a' != b', i.e. x ^ y = 0 for every y = omega_S ^ conj(omega_T) of complementary type (n-a', n-b')."""
    basis, rows = hodge_rows(omegas, k)
    return basis, kernel(rows, len(basis))


def hodge_rows(omegas, k):
    """The rational linear conditions (real and imaginary parts) cutting out the Hodge classes of Lambda^k."""
    n = len(omegas)
    m = 2 * n
    p = k // 2
    W = [vec(w) for w in omegas]
    Wb = [conj_mv(w) for w in W]
    basis = list(combinations(range(m), k))
    rows = []
    for a in range(0, m - k + 1):
        b = m - k - a
        if a > n or b > n or (a, b) == (n - p, n - p):
            continue
        for S in combinations(range(n), a):
            for T in combinations(range(n), b):
                y = {(): G(1)}
                for s in S:
                    y = wedge(y, W[s])
                for t in T:
                    y = wedge(y, Wb[t])
                row = []
                for B in basis:
                    Bc = tuple(j for j in range(m) if j not in B)
                    row.append(sign_merge(B, Bc) * y.get(Bc, ZERO))
                rows.append([c.re for c in row])
                rows.append([c.im for c in row])
    return basis, rows


def as_mv(v, basis):
    return {B: G(c) for B, c in zip(basis, v) if c != 0}


def as_list(X, basis):
    for K, v in X.items():
        assert v.im == 0
    return [X.get(B, ZERO).re for B in basis]


# coordinates of Lambda^2 Z^4 (0-based: e1..e4 = 0..3)
E12, E13, E14, E23, E24, E34 = (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)


def lam2(**kw):
    names = {"e12": E12, "e13": E13, "e14": E14, "e23": E23, "e24": E24, "e34": E34}
    return {names[k]: G(v) for k, v in kw.items() if v != 0}


def wz(x, y):
    """The integral wedge pairing on Lambda^2 Z^4: the coefficient of e1234 in x ^ y."""
    return top(wedge(x, y), 4)


def section_A():
    for N in range(1, 9):
        y = [1, N]
        J = complex_structure_diag(y)
        om = omegas_diag(y)
        for w in om:                                        # J omega = i omega
            Jw = [sum((G(J[r][c]) * w[c] for c in range(4)), ZERO) for r in range(4)]
            assert all(Jw[r] == I * w[r] for r in range(4)), (N, w)
        Om = wedge(vec(om[0]), vec(om[1]))
        target = {E12: G(N), E13: ZERO, E14: -I, E34: G(-1), E24: ZERO, E23: G(0, N)}
        assert all(Om.get(K, ZERO) == v for K, v in target.items()) and set(Om) <= set(target), (N, Om)
        assert wz(Om, Om) == 0 and wz(Om, conj_mv(Om)) == G(-4 * N)
        # Hodge classes from the type conditions alone
        basis, ker = hodge_classes(om, 2)
        assert len(ker) == 4
        col = {B: i for i, B in enumerate(basis)}
        for v in ker:
            assert v[col[E12]] == N * v[col[E34]] and v[col[E23]] == N * v[col[E14]]
        # an explicit Z-basis of the saturated lattice: coordinates (x34, x13, x24, x14) are free
        f1, e13, e24, f2 = lam2(e12=N, e34=1), lam2(e13=1), lam2(e24=1), lam2(e14=1, e23=N)
        NS = [f1, e13, e24, f2]
        assert rank([as_list(x, basis) for x in NS] + ker, 6) == 4
        assert [[as_list(x, basis)[col[B]] for B in (E34, E13, E24, E14)] for x in NS] == \
            [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
        # orientation: (e1, J e1, e2, J e2) against (e1, e2, e3, e4)
        cols = lambda c: [J[r][c] for r in range(4)]
        e = lambda j: [Fr(int(r == j)) for r in range(4)]
        assert det([e(0), cols(0), e(1), cols(1)]) < 0
        inter = lambda x, z: -wz(x, z)
        Gns = [[inter(a, b).re for b in NS] for a in NS]
        assert signature(Gns) == (1, 3)
        assert Gns == [[-2 * N, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, -2 * N]]   # U + <-2N>^2
        assert inter(Om, conj_mv(Om)) == G(4 * N)
        # T = NS^perp
        Tker = kernel([[wz(a, {B: G(1)}).re for B in basis] for a in NS], 6)
        t1, t2 = lam2(e34=1, e12=-N), lam2(e14=1, e23=-N)
        assert len(Tker) == 2 and rank(Tker + [as_list(t1, basis), as_list(t2, basis)], 6) == 2
        assert [[inter(a, b).re for b in (t1, t2)] for a in (t1, t2)] == [[2 * N, 0], [0, 2 * N]]
        minusOm = {K: -v for K, v in Om.items()}
        tt = {K: t1.get(K, ZERO) + I * t2.get(K, ZERO) for K in set(t1) | set(t2)}
        assert all(minusOm.get(K, ZERO) == tt.get(K, ZERO) for K in set(Om) | set(tt))
        # index and glue
        six = [as_list(x, basis) for x in NS + [t1, t2]]
        assert abs(det(six)) == 4 * N * N
        assert {K: (f1.get(K, ZERO) - t1.get(K, ZERO)) for K in (E12, E34)} == {E12: G(2 * N), E34: ZERO}
        assert {K: (f2.get(K, ZERO) - t2.get(K, ZERO)) for K in (E23, E14)} == {E23: G(2 * N), E14: ZERO}
        qT = [Fr(1, 2 * N), Fr(1, 2 * N)]                   # (t/2N)^2 = 2N/4N^2
        qNS = [Fr(-2 * N, 4 * N * N), Fr(-2 * N, 4 * N * N)]  # (f/2N)^2
        assert all((a + b) % 2 == 0 for a, b in zip(qT, qNS))
    print("A. Z = diag(i, Ni), N = 1..8: Omega_N = omega1 ^ omega2; NS rank 4 = U + <-2N>^2 of signature (1,3);"
          " T = diag(2N, 2N), Omega = -(t1 + i t2); index 4N^2; q_NS = -q_T")


def section_B():
    TX = [[8, 0], [0, 8]]                                   # fermat_glue.py
    found_SI, found_Km = [], []
    for N in range(1, 9):
        a, b, c = N, 0, N                                   # T(A_N) = (2a b; b 2c) = diag(2N, 2N)
        D = b * b - 4 * a * c
        sqrtD = G(0, 2 * N)                                 # sqrt(-4N^2), Im > 0
        assert sqrtD * sqrtD == G(D)
        tau = (G(-b) + sqrtD) * G(Fr(1, 2 * a))
        taup = (G(b) + sqrtD) * G(Fr(1, 2))
        assert tau == I and taup == G(0, N)
        T = [[2 * N, 0], [0, 2 * N]]
        if T == TX:
            found_SI.append(N)
        if [[2 * x for x in r] for r in T] == TX:          # T(Km A) = T(A)(2)
            found_Km.append(N)
    assert found_SI == [4] and found_Km == [2]
    half = [[x // 2 for x in r] for r in TX]
    assert all(x % 2 == 0 for r in TX for x in r) and half == [[4, 0], [0, 4]] and half[0][0] % 2 == 0
    print("B. Schutt: tau = i, tau' = Ni from T = diag(2N, 2N); T(X) = diag(8, 8) = T(E_i x E_4i) "
          "= T(E_i x E_2i)(2); T(X)/2 = diag(4, 4) even")


def section_C():
    out = {}
    for y in ([1, 1, 1, 1], [1, 4, 1, 4]):
        om = omegas_diag(y)
        dims = {}
        bases = {}
        for k in (2, 4, 6):
            basis, ker = hodge_classes(om, k)
            dims[k] = len(ker)
            bases[k] = (basis, ker)
            p = k // 2
            assert dims[k] == comb(4, p) ** 2, (y, k, dims[k])   # characters w_S ^ conj(w_T), |S| = |T| = p
        b2, ns = bases[2]
        b4, h4 = bases[4]
        prods = []
        for i in range(len(ns)):
            for j in range(i, len(ns)):
                prods.append(as_list(wedge(as_mv(ns[i], b2), as_mv(ns[j], b2)), b4))
        rk = rank(prods, len(b4))
        assert rk == 36 and rank(prods + h4, len(b4)) == 36
        out[tuple(y)] = (dims, len(prods), rk)
    print("C. E_i^4 and (E_i x E_4i)^2: Hodge classes in H^2, H^4, H^6 =", out[(1, 1, 1, 1)][0],
          "; the", out[(1, 1, 1, 1)][1], "products of H^2 classes span", out[(1, 1, 1, 1)][2], "(both points)")


def section_D():
    d = 4
    U = [1, 3]
    chars = [a for a in product(range(1, d), repeat=4) if sum(a) % d == 0]
    assert len(chars) == 21

    def weight(a, t):
        return sum((t * x) % d for x in a)

    def hodge(a):
        return all(weight(a, t) == d * len(a) // 2 for t in U)

    hod = [a for a in chars if hodge(a)]
    trans = [a for a in chars if not hodge(a)]
    assert len(hod) == 19 and sorted(trans) == [(1, 1, 1, 1), (3, 3, 3, 3)]
    # H^2(X) characters: the hyperplane class h (type (1,1) under every t) and the 21 primitive ones.
    # A product class a (x) b in H^2 (x) H^2 is Hodge iff q(t a) + q(t b) = 2 for every t, q(a) = |a|/d - 1.
    def q(a, t):
        return 1 if a == "h" else weight(a, t) // d - 1
    H2 = ["h"] + chars
    pairs = [(a, b) for a in H2 for b in H2 if all(q(a, t) + q(b, t) == 2 for t in U)]
    TT = [(a, b) for a, b in pairs if a in trans or b in trans]
    total = 1 + len(pairs) + 1                             # H^0 (x) H^4, H^2 (x) H^2, H^4 (x) H^0
    assert len(pairs) == 20 * 20 + 2 and total == 404
    assert sorted(TT) == [((1, 1, 1, 1), (3, 3, 3, 3)), ((3, 3, 3, 3), (1, 1, 1, 1))]
    for a, b in TT:
        j = a + b
        assert hodge(j)
        lin = sorted(j)
        assert all(x + y == d for x, y in zip(lin[:4], lin[4:][::-1]))   # pairs 1 + 3
    # sigma = (i, 1, 1, 1) acts on V(a) by i^{a_0}
    assert [I if a[0] % 4 == 1 else -I for a in trans] == [I, -I]
    print("D. X = X_4^2: 19 Hodge of 21 primitive characters; H^4(X x X): 2 + 400 + 2 = 404 Hodge classes; "
          "T (x) T: (1111)*(3333), (3333)*(1111), linear of length 8; sigma acts by i, -i")


def diagonal_product(M):
    """|product of the diagonal| after diagonalising an integer matrix by unimodular row and column
    operations: the product of its elementary divisors (1 iff the row span is saturated in Z^n)."""
    A = [list(r) for r in M]
    m, n = len(A), len(A[0])
    prod_, t = 1, 0
    while t < min(m, n):
        entries = [(abs(A[i][j]), i, j) for i in range(t, m) for j in range(t, n) if A[i][j] != 0]
        if not entries:
            break
        _, i, j = min(entries)
        A[t], A[i] = A[i], A[t]
        for r in A:
            r[t], r[j] = r[j], r[t]
        while True:
            p = A[t][t]
            for i in range(t + 1, m):
                qq = A[i][t] // p
                if qq:
                    A[i] = [a - qq * b for a, b in zip(A[i], A[t])]
            for j in range(t + 1, n):
                qq = A[t][j] // p
                if qq:
                    for r in A:
                        r[j] -= qq * r[t]
            rest = [(abs(A[i][t]), i, t) for i in range(t + 1, m) if A[i][t] != 0] + \
                   [(abs(A[t][j]), t, j) for j in range(t + 1, n) if A[t][j] != 0]
            if not rest:
                break
            _, i, j = min(rest)
            if i != t:
                A[t], A[i] = A[i], A[t]
            if j != t:
                for r in A:
                    r[t], r[j] = r[j], r[t]
        prod_ *= abs(A[t][t])
        t += 1
    return prod_, t


def section_E():
    """Four curves give everything, on E_i^4. The lattice Z^8 is H_1(E_i^4) (e_j the real period, e_{4+j}
    the period i of factor j; J e_j = e_{4+j} at Z = i 1_4), so an elliptic curve spanned by u, Ju has class
    u ^ Ju in Lambda^2 H_1 = H_2. Put the four curves of E_i x E_i (CyclesOnTori/Subtori.lean: E x 0 = (e1, e3),
    0 x E = (e2, e4), Delta = (e1 + e2, e3 + e4), Gamma_i = (e1 + e4, e3 - e2)) on each pair of factors."""
    m, n = 8, 4

    def unit(j):
        v = [0] * m
        v[j] = 1
        return v

    def add(u, v, s=1):
        return [a + s * b for a, b in zip(u, v)]

    curves = set()
    for j, k in combinations(range(n), 2):
        e1, e2, e3, e4 = unit(j), unit(k), unit(4 + j), unit(4 + k)
        for u, v in ((e1, e3), (e2, e4), (add(e1, e2), add(e3, e4)), (add(e1, e4), add(e3, e2, -1))):
            curves.add((tuple(u), tuple(v)))
    assert len(curves) == 16                                # 4 axes, 6 diagonals, 6 graphs of i
    J = complex_structure_diag([1] * n)
    for u, v in curves:                                     # each is J-stable: v = J u
        assert [sum(J[r][c] * u[c] for c in range(m)) for r in range(m)] == list(v)
    basis2, hod2 = hodge_classes(omegas_diag([1] * n), 2)
    cls = [wedge(vec(list(u)), vec(list(v))) for u, v in curves]
    rows = [[int(x) for x in as_list(c, basis2)] for c in cls]
    assert rank([[Fr(x) for x in r] for r in rows] + hod2, len(basis2)) == 16 == rank(
        [[Fr(x) for x in r] for r in rows], len(basis2))
    dp, rk = diagonal_product(rows)
    assert (dp, rk) == (1, 16)                              # saturated: all integral Hodge classes
    basis4, hod4 = hodge_classes(omegas_diag([1] * n), 4)
    surf = []
    cl = list(cls)
    for a in range(len(cl)):
        for b in range(a + 1, len(cl)):
            w = wedge(cl[a], cl[b])
            if w:
                surf.append([int(x) for x in as_list(w, basis4)])
    rk4 = rank([[Fr(x) for x in r] for r in surf], len(basis4))
    assert rk4 == 36 and rank([[Fr(x) for x in r] for r in surf] + hod4, len(basis4)) == 36
    dp4, r4 = diagonal_product(surf)
    assert len(surf) == 120 and (dp4, r4) == (1, 36)        # saturated: all integral Hodge classes of H_4
    print("E. four curves on each pair of factors of E_i^4: 16 curves, J-stable; they span the integral Hodge "
          "lattice of Lambda^2 Z^8 (rank 16, elementary divisors all 1); their", len(surf),
          "nonzero sums u^Ju^v^Jv span the 36 rational Hodge classes of Lambda^4; elementary-divisor product",
          dp4)
    return dp4


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    print("all assertions passed")
