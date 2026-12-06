"""S43 stage 8: special cycles and theta series. Gauss's r_3(n) = 12 H(4n) as a count of CM points, and the
Fermat quartic X as a point on many Noether-Lefschetz divisors (its local theta series).

Hurwitz class number H(N) (N > 0): the number of SL_2(Z)-classes of positive definite binary forms
ax^2 + bxy + cy^2 (primitive or not) with b^2 - 4ac = -N, the class of a(x^2 + y^2) counted 1/2 and that of
a(x^2 + xy + y^2) counted 1/3. Each reduced form (|b| <= a <= c, b >= 0 if |b| = a or a = c) gives one CM point
tau = (-b + sqrt(-N))/2a of the fundamental domain: H(N) is the degree of the special 0-cycle of discriminant
-N on the modular curve, the weights 1/2, 1/3 being 1/|Aut| at i and at rho.

Asserts:
A. Gauss (with Kronecker and Hurwitz): r_3(n) = 12 (H(4n) - 2 H(n)) for 1 <= n <= 1000, hence r_3(n) = 12 H(4n)
   when n = 1, 2 mod 4 (then H(n) = 0); r_3(n) = 0 exactly for n = 4^a (8b + 7). First values:
   r_3 = 6, 12, 8, 6, 24, 24; H(3), H(4), H(7), H(8), H(11), H(12) = 1/3, 1/2, 1, 1, 1, 4/3.
B. CM points of discriminant -4, -16, -64: H = 1/2, 3/2, 7/2, with points {i}, {2i, i}, {4i, 2i, i, -1/2 + i}:
   the curves E_i, E_2i, E_4i of the Kummer and Shioda-Inose models of X (stage 5) are CM points of
   discriminant -64.
C. NS(X) from the 48 lines (S41's intersection test over F_17 and F_41): the lines span a lattice of rank 20 and
   determinant -64 = -det T(X), so they span NS(X); h = the 4 lines of the plane section {x0 = z x1} has h^2 = 4
   and h.L = 1 for every line.
D. The local theta series of X: the number N(d, s) of classes beta in NS(X) with h.beta = d and beta^2 = s
   (each a branch through X of the Noether-Lefschetz divisor of quartics whose Picard lattice contains
   <h, beta>), by enumeration in the negative definite lattice h^perp (rank 19, LLL + Fincke-Pohst, exact
   check): N(1, 0) = N(2, 0) = 0; N(0, -2) = 0 (no (-2)-class of degree 0: h is ample); N(1, -2) = 48 (the
   lines); N(2, -2) = 656 = 336 + 320 (each line meets 14 others: 336 meeting pairs, and 320 more classes,
   which are irreducible conics by the K3 argument in the progress file); N(0, -4) = 7554,
   N(1, -4) = N(3, -2) = 12144; and the symmetry beta -> h - beta: N(3, 0) = N(1, -2), N(3, -2) = N(1, -4).
"""
import math
from fractions import Fraction as Fr

# ---------------- A, B: class numbers and sums of three squares ----------------


def hurwitz(N):
    if N <= 0 or N % 4 not in (0, 3):
        return Fr(0)
    total = Fr(0)
    a = 1
    while 3 * a * a <= N:
        for b in range(-a + 1, a + 1):
            if (b * b + N) % (4 * a):
                continue
            c = (b * b + N) // (4 * a)
            if c < a:
                continue
            if c == a and b < 0:
                continue
            w = Fr(1)
            if b == 0 and a == c:
                w = Fr(1, 2)
            elif b == a == c:
                w = Fr(1, 3)
            total += w
        a += 1
    return total


def reduced_points(N):
    out = []
    a = 1
    while 3 * a * a <= N:
        for b in range(-a + 1, a + 1):
            if (b * b + N) % (4 * a):
                continue
            c = (b * b + N) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            out.append((a, b, c))
        a += 1
    return out


def r3(n):
    cnt = 0
    m = math.isqrt(n)
    for x in range(-m, m + 1):
        for y in range(-m, m + 1):
            rest = n - x * x - y * y
            if rest < 0:
                continue
            z = math.isqrt(rest)
            if z * z == rest:
                cnt += 1 if z == 0 else 2
    return cnt


def legendre_excluded(n):
    while n % 4 == 0:
        n //= 4
    return n % 8 == 7


def section_AB():
    for n in range(1, 1001):
        r = r3(n)
        assert r == 12 * (hurwitz(4 * n) - 2 * hurwitz(n)), n
        if n % 4 in (1, 2):
            assert hurwitz(n) == 0 and r == 12 * hurwitz(4 * n)
        assert (r == 0) == legendre_excluded(n)
    assert [r3(n) for n in range(1, 7)] == [6, 12, 8, 6, 24, 24]
    assert [hurwitz(N) for N in (3, 4, 7, 8, 11, 12)] == [Fr(1, 3), Fr(1, 2), 1, 1, 1, Fr(4, 3)]
    print("A. r_3(n) = 12 (H(4n) - 2H(n)) for n <= 1000; = 12 H(4n) for n = 1, 2 mod 4; zero iff n = 4^a(8b+7)")
    pts = {}
    for N in (4, 16, 64):
        pts[N] = reduced_points(N)
    assert [hurwitz(N) for N in (4, 16, 64)] == [Fr(1, 2), Fr(3, 2), Fr(7, 2)]
    # tau = (-b + i sqrt(N)) / 2a: record (real part, imaginary part squared)
    taus = {N: sorted((Fr(-b, 2 * a), Fr(N, 4 * a * a)) for a, b, c in pts[N]) for N in pts}
    assert taus[4] == [(0, 1)]                                   # i
    assert taus[16] == sorted([(0, 4), (0, 1)])                   # 2i, i
    assert taus[64] == sorted([(0, 16), (0, 4), (0, 1), (Fr(-1, 2), 1)])   # 4i, 2i, i, -1/2 + i
    print("B. CM points: disc -4: {i}, H = 1/2; -16: {2i, i}, H = 3/2; -64: {4i, 2i, i, -1/2+i}, H = 7/2")


# ---------------- C, D: NS(X) and its local theta series ----------------
# S41 fermat_quartic_ns.py: lines x_i = z^a x_j, x_k = z^b x_l (z = zeta_8, a, b odd); meeting tested over F_p.
PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
ODD = (1, 3, 5, 7)
LINES = [(P, a, b) for P in range(3) for a in ODD for b in ODD]


def equations(line, z, p):
    P, a, b = line
    (i, j), (k, l) = PAIRINGS[P]
    e1 = [0] * 4
    e1[i] = 1
    e1[j] = (-pow(z, a, p)) % p
    e2 = [0] * 4
    e2[k] = 1
    e2[l] = (-pow(z, b, p)) % p
    return [e1, e2]


def det_mod(M, p):
    M = [r[:] for r in M]
    n = len(M)
    d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p


def gram(p):
    z = next(g for g in range(2, p) if pow(g, 4, p) == p - 1)
    eq = [equations(L, z, p) for L in LINES]
    n = len(LINES)
    return [[-2 if s == t else (1 if det_mod(eq[s] + eq[t], p) == 0 else 0) for t in range(n)] for s in range(n)]


def hnf_rows(rows):
    """Integer row echelon (Hermite-style) basis of the Z-span of integer rows."""
    A = [list(r) for r in rows if any(r)]
    out = []
    ncols = len(rows[0])
    col = 0
    while A and col < ncols:
        nz = [r for r in A if r[col] != 0]
        if not nz:
            col += 1
            continue
        while len([r for r in A if r[col] != 0]) > 1:
            A.sort(key=lambda r: (r[col] == 0, abs(r[col])))
            p = A[0]
            for i in range(1, len(A)):
                if A[i][col]:
                    q = A[i][col] // p[col]
                    A[i] = [x - q * y for x, y in zip(A[i], p)]
            A = [r for r in A if any(r)]
        A.sort(key=lambda r: (r[col] == 0, abs(r[col])))
        out.append(A[0])
        A = [r for r in A[1:] if any(r)]
        col += 1
    return out


def solve_rational(M, y):
    n = len(M)
    A = [[Fr(x) for x in M[i]] + [Fr(y[i])] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [A[i][n] for i in range(n)]


def det_frac(M):
    n = len(M)
    A = [[Fr(x) for x in r] for r in M]
    d = Fr(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return d


def lll(B, Q, delta=Fr(3, 4)):
    """LLL on integer coordinate vectors B (rows) for the positive definite rational form Q."""
    B = [list(b) for b in B]
    n = len(B)
    ip = lambda u, v: sum(u[i] * Q[i][j] * v[j] for i in range(len(u)) for j in range(len(v)) if Q[i][j])

    def gso():
        Bs, mu, nrm = [], [[Fr(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fr(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = ip(B[i], Bs[j]) / nrm[j]
                v = [a - mu[i][j] * b for a, b in zip(v, Bs[j])]
            Bs.append(v)
            nrm.append(ip(v, v))
        return Bs, mu, nrm

    k = 1
    Bs, mu, nrm = gso()
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu, nrm = gso()
        if nrm[k] >= (delta - mu[k][k - 1] ** 2) * nrm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu, nrm = gso()
            k = max(k - 1, 1)
    return B


def section_CD():
    G = gram(17)
    assert G == gram(41)
    # a Q-basis of 20 lines, coordinates of all 48 lines in it, then a Z-basis of their span
    basis_idx = []
    red = []
    for idx in range(48):
        v = [Fr(x) for x in G[idx]]
        for piv, b in red:
            if v[piv]:
                f = v[piv] / b[piv]
                v = [x - f * y for x, y in zip(v, b)]
        piv = next((c for c, x in enumerate(v) if x), None)
        if piv is not None:
            red.append((piv, v))
            basis_idx.append(idx)
    assert len(basis_idx) == 20
    G20 = [[G[i][j] for j in basis_idx] for i in basis_idx]
    coords = [solve_rational(G20, [G[i][j] for j in basis_idx]) for i in range(48)]
    den = 1
    for c in coords:
        for x in c:
            den = den * x.denominator // math.gcd(den, x.denominator)
    Zrows = hnf_rows([[int(x * den) for x in c] for c in coords])
    assert len(Zrows) == 20
    Bq = [[Fr(x, den) for x in r] for r in Zrows]                 # Z-basis of NS in line coordinates
    ip20 = lambda u, v: sum(u[i] * G20[i][j] * v[j] for i in range(20) for j in range(20))
    GNS = [[ip20(u, v) for v in Bq] for u in Bq]
    assert all(x.denominator == 1 for r in GNS for x in r)
    GNS = [[int(x) for x in r] for r in GNS]
    assert det_frac(GNS) == -64
    # every line in Z-coordinates
    line_z = [solve_rational(GNS, [sum(coords[i][a] * G20[a][b] * Bq[j][b] for a in range(20) for b in range(20))
                                   for j in range(20)]) for i in range(48)]
    assert all(x.denominator == 1 for c in line_z for x in c)
    line_z = [[int(x) for x in c] for c in line_z]
    ip = lambda u, v: sum(u[i] * GNS[i][j] * v[j] for i in range(20) for j in range(20) if GNS[i][j])
    sec = [LINES.index((0, 1, b)) for b in ODD]
    h = [sum(line_z[i][k] for i in sec) for k in range(20)]
    assert ip(h, h) == 4 and all(ip(h, line_z[i]) == 1 for i in range(48))
    print("C. the 48 lines span NS(X): rank 20, det -64; h = 4 coplanar lines, h^2 = 4, h.L = 1 for all lines")
    # K = h^perp in NS: integer kernel of the form x -> h.x
    f = [ip(h, [int(i == j) for j in range(20)]) for i in range(20)]
    U = [[int(i == j) for j in range(20)] for i in range(20)]        # columns transform; rows of U = basis vectors
    f = list(f)
    vecs = [list(r) for r in U]
    while sum(1 for x in f if x) > 1:
        idx = sorted((i for i in range(20) if f[i]), key=lambda i: abs(f[i]))
        p = idx[0]
        for i in idx[1:]:
            q = f[i] // f[p]
            f[i] -= q * f[p]
            vecs[i] = [a - q * b for a, b in zip(vecs[i], vecs[p])]
    K = [vecs[i] for i in range(20) if f[i] == 0]
    assert len(K) == 19 and abs(next(x for x in f if x)) == 1
    GK = [[ip(u, v) for v in K] for u in K]
    Q = [[-x for x in r] for r in GK]
    Kred = lll([[int(i == j) for j in range(19)] for i in range(19)], [[Fr(x) for x in r] for r in Q])
    KB = [[sum(c[j] * K[j][t] for j in range(19)) for t in range(20)] for c in Kred]   # reduced basis of K in NS
    QK = [[-ip(u, v) for v in KB] for u in KB]
    # Cholesky of QK (floats) for Fincke-Pohst
    n = 19
    Lc = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = QK[i][j] - sum(Lc[i][k] * Lc[j][k] for k in range(j))
            Lc[i][j] = math.sqrt(s) if i == j else s / Lc[j][j]
    # q(x) = sum_j (sum_i>=j L[i][j] x_i)^2 ; enumerate from the last coordinate down
    L0 = line_z[0]

    def count(d, s):
        beta0 = [d * x for x in L0]
        g = [ip(beta0, k) for k in KB]
        y = solve_rational(QK, g)                                # center: (x - y)^T QK (x - y) = R
        R = ip(beta0, beta0) - s + sum(y[i] * QK[i][j] * y[j] for i in range(n) for j in range(n))
        if R < 0:
            return 0
        yf = [float(v) for v in y]
        Rf = float(R) + 1e-7
        found = 0
        x = [0] * n

        def rec(j, partial):
            nonlocal found
            # contribution of coordinate j: (L[j][j] (x_j - y_j) + sum_{i>j} L[i][j] (x_i - y_i))^2
            t = sum(Lc[i][j] * (x[i] - yf[i]) for i in range(j + 1, n))
            rem = Rf - partial
            if rem < 0:
                return
            w = math.sqrt(rem) / Lc[j][j]
            c = yf[j] - t / Lc[j][j]
            for xj in range(math.ceil(c - w), math.floor(c + w) + 1):
                x[j] = xj
                val = (Lc[j][j] * (xj - yf[j]) + t) ** 2
                if j == 0:
                    if partial + val <= Rf:
                        beta = [beta0[k] + sum(x[i] * KB[i][k] for i in range(n)) for k in range(20)]
                        if ip(beta, beta) == s and ip(h, beta) == d:
                            found += 1
                else:
                    rec(j - 1, partial + val)
            x[j] = 0

        rec(n - 1, 0.0)
        return found

    slices = [(1, 0), (2, 0), (0, -2), (1, -2), (3, 0), (2, -2), (0, -4), (1, -4), (3, -2)]
    table = {ds: count(*ds) for ds in slices}
    meeting_pairs = sum(G[s][t] for s in range(48) for t in range(s + 1, 48))
    assert all(sum(G[s][t] for t in range(48) if t != s) == 14 for s in range(48)) and meeting_pairs == 336
    assert table[(1, 0)] == 0 and table[(2, 0)] == 0             # no curve of degree 1 or 2 with square 0
    assert table[(0, -2)] == 0                                   # h is ample: no (-2)-class orthogonal to it
    assert table[(1, -2)] == 48                                  # the lines
    assert table[(3, 0)] == table[(1, -2)] and table[(3, -2)] == table[(1, -4)]   # beta -> h - beta
    assert table[(2, -2)] == 656 == meeting_pairs + 320          # 336 line pairs + 320 irreducible conics
    assert table[(0, -4)] == 7554 and table[(1, -4)] == 12144
    # the local theta series sum_v q^{-v^2/2} over v = beta - (h.beta/4) h, graded by d mod 4
    theta = {}
    for (d, s), N in table.items():
        theta[(d % 4, Fr(d * d, 8) - Fr(s, 2))] = N
    print("D. N(d, s) = #{beta in NS(X) : h.beta = d, beta^2 = s}:", table)
    print("   local theta series of X (coset d mod 4, exponent -v^2/2): ",
          sorted((k, v) for k, v in theta.items()))
    return table


if __name__ == "__main__":
    section_AB()
    section_CD()
    print("all assertions passed")
