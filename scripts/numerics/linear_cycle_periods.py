"""S43 stage 4: the classes of the lines on X and the planes on Y in the coordinates of characters.

X = X_4^2 (Fermat quartic surface), Y = X_4^4 (Fermat quartic fourfold). A linear subspace is given by a
perfect matching of the coordinates into pairs (p_j, q_j) and roots zeta_8^{c_j} (c_j odd, (zeta_8^c)^4 = -1):
L = {x_{p_j} = zeta_8^{c_j} x_{q_j}}. 3 * 4^2 = 48 lines on X, 15 * 4^3 = 960 planes on Y.

The class [L]_0 (primitive part) in the basis of eigenvectors omega_alpha of the characters alpha (Griffiths'
basis of the Fermat form): Villaflor Loyola 2022, Cor. 8.3, as quoted in Miranda-Movasati-Rufino-Villaflor
arXiv:2609.27301 Prop. 3.6, for L = {x_0 - zeta_{2d} x_1 = x_2 - zeta_{2d} x_3 = ... = 0}:
  [L]_0 = const * sum_{i_0..i_{n/2}} zeta_{2d}^{i_0 + ... + i_{n/2}} omega_{(d-i_0, i_0, ..., d-i_{n/2}, i_{n/2})}.
Moving L by the symmetries (permuting coordinates, scaling x_q by zeta_d) gives the rule used here, up to a
constant per subspace (which does not affect ranks):
  coefficient of [L]_0 on alpha = prod_j zeta_8^{c_j alpha_{q_j}}  if alpha_{p_j} + alpha_{q_j} = 4 for all j,
                                  0                               otherwise.
These coefficients are the periods of the subspace against the Fermat forms, normalised.

Asserts:
A. Supports. Every line's class is supported on exactly 9 characters and every plane's on 27, all of them
   Hodge characters (paired, hence of the middle type); together the supports cover all 19 (resp. 141) Hodge
   characters, and nothing else.
B. Ranks. The 48 x 19 and 960 x 141 coefficient matrices have full column rank 19 and 141: modulo the prime
   p = 2^32 + 81 (a prime = 1 mod 8, with zeta_8 mapped to an element of order 8), the rank is already 19 and
   141, and reduction modulo a prime above p cannot raise the rank, so it is the rank over Q(zeta_8). With the hyperplane class h (each subspace has h-component
   1/4 of h^{n/2}, and the primitive parts of all subspaces sum to 0, asserted), the subspaces span
   20 and 142 dimensions: NS(X) and the plane lattice of S42, recovered from periods.
C. Intersections. For the lines, the primitive intersection numbers G(L, L') - 1/4 (S41 fermat_quartic_ns.py:
   G = -2 on the diagonal, 1 if the lines meet, 0 otherwise) equal
   sum_alpha W(alpha) c_L(alpha) conj(c_L'(alpha)) eps(P) eps(P'), with one real weight W(alpha) per Hodge
   character and a sign eps per pairing: a least-squares fit over all 48^2 = 2304 entries leaves a residual
   below 1e-9, with W(alpha) = -1/4 for every alpha and eps the sign of the permutation (p_0 q_0 p_1 q_1).
   So   L.L' = 1/4 - (1/4) sum_alpha eps eps' zeta_8^(e_L(alpha) - e_L'(alpha)):   the period coordinates
   reproduce S41's intersection matrix.
D. Planes. The same formula with the sign of the middle dimension flipped,
   P.P' = 1/4 + (1/4) sum_alpha eps eps' zeta_8^(e_P(alpha) - e_P'(alpha)),
   gives an integer matrix with diagonal 7, off-diagonal entries in {-2, 1, 0} and every row summing to 240,
   equal entry by entry to the geometric intersection numbers (7, -2, 1, 0 for planes equal, meeting in a
   line, in a point, disjoint; the dimension of the intersection computed as in s42_evidence.py part E):
   the intersection lattice of the 960 planes of S42 stage 8, from periods alone. Each plane meets 33 others
   in a line, 299 in a point and misses 627.
"""
import cmath
import contextlib
import importlib.util
import io
import os
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
D = 4


def matchings(idx):
    if not idx:
        yield []
        return
    a = idx[0]
    for k in range(1, len(idx)):
        rest = idx[1:k] + idx[k + 1:]
        for m in matchings(rest):
            yield [(a, idx[k])] + m


def subspaces(n):
    out = []
    for M in matchings(list(range(n + 2))):
        for cs in product((1, 3, 5, 7), repeat=len(M)):
            out.append((tuple(M), cs))
    return out


def hodge_chars(n):
    out = []
    for a in product(range(1, D), repeat=n + 2):
        if sum(a) % D:
            continue
        if sum(a) == D * (n + 2) // 2 and sum((3 * x) % D for x in a) == D * (n + 2) // 2:
            out.append(a)
    return out


def coeff_exp(L, alpha):
    """Exponent e with coefficient zeta_8^e, or None if alpha is not paired along L's matching."""
    M, cs = L
    e = 0
    for (p, q), c in zip(M, cs):
        if alpha[p] + alpha[q] != D:
            return None
        e += c * alpha[q]
    return e % 8


# a prime = 1 mod 8 and an element of order 8 in F_p
P = 4294967377          # prime, = 1 mod 8
assert all(P % d for d in range(2, 70000)) and P % 8 == 1
g = next(x for x in range(2, 100) if pow(x, (P - 1) // 2, P) == P - 1)
Z8 = pow(g, (P - 1) // 8, P)
assert pow(Z8, 4, P) == P - 1


def rank_mod_p(rows, ncols):
    rows = [r[:] for r in rows]
    rank = 0
    col = 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] % P), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], P - 2, P)
        rows[rank] = [x * inv % P for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % P:
                f = rows[i][col]
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def analyse(n, expect_count, expect_hodge, expect_support):
    subs = subspaces(n)
    chars = hodge_chars(n)
    allchars = [a for a in product(range(1, D), repeat=n + 2) if sum(a) % D == 0]
    assert len(subs) == expect_count and len(chars) == expect_hodge
    # A: supports
    covered = set()
    for L in subs:
        supp = [a for a in allchars if coeff_exp(L, a) is not None]
        assert len(supp) == expect_support, (L, len(supp))
        assert all(a in chars for a in supp)
        covered.update(supp)
    assert covered == set(chars)
    # sum of all primitive parts vanishes
    for a in chars:
        s = sum(cmath.exp(2j * cmath.pi * coeff_exp(L, a) / 8) for L in subs if coeff_exp(L, a) is not None)
        assert abs(s) < 1e-9
    # B: rank mod P
    rows = [[pow(Z8, coeff_exp(L, a), P) if coeff_exp(L, a) is not None else 0 for a in chars] for L in subs]
    r = rank_mod_p(rows, len(chars))
    assert r == len(chars), r
    return subs, chars, r


def solve_complex(A, b):
    """Least squares by normal equations, complex Gauss elimination."""
    n = len(A[0])
    N = [[sum(A[k][i].conjugate() * A[k][j] for k in range(len(A))) for j in range(n)] for i in range(n)]
    y = [sum(A[k][i].conjugate() * b[k] for k in range(len(A))) for i in range(n)]
    M = [N[i] + [y[i]] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: abs(M[i][c]))
        M[c], M[piv] = M[piv], M[c]
        for i in range(n):
            if i != c:
                f = M[i][c] / M[c][c]
                M[i] = [x - f * z for x, z in zip(M[i], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def main():
    lines, chars2, r2 = analyse(2, 48, 19, 9)
    planes, chars4, r4 = analyse(4, 960, 141, 27)
    print("A. lines: 48, each on 9 Hodge characters, covering all 19; planes: 960, each on 27, covering all 141")
    print("B. rank of the line classes on characters 19 (+ h = 20); of the plane classes 141 (+ h = 142)")

    # C: fit S41's intersection matrix
    spec = importlib.util.spec_from_file_location("fqns", os.path.join(HERE, "fermat_quartic_ns.py"))
    fqns = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(fqns)
    PAIR = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    s41 = fqns.LINES                      # (pairing index, a, b): x_i = z^a x_j, x_k = z^b x_l
    G = fqns.G
    as_ours = [(tuple(PAIR[Pi]), (a, b)) for (Pi, a, b) in s41]
    best = None
    for e1, e2 in product((1, -1), repeat=2):
        eps = (1, e1, e2)
        A, bvec = [], []
        for u, L in enumerate(as_ours):
            for v, Lp in enumerate(as_ours):
                row = []
                for a in chars2:
                    eu, ev = coeff_exp(L, a), coeff_exp(Lp, a)
                    if eu is None or ev is None:
                        row.append(0j)
                    else:
                        row.append(cmath.exp(2j * cmath.pi * (eu - ev) / 8) * eps[s41[u][0]] * eps[s41[v][0]])
                A.append(row)
                bvec.append(complex(G[u][v] - 0.25))
        W = solve_complex(A, bvec)
        res = max(abs(sum(A[k][i] * W[i] for i in range(len(W))) - bvec[k]) for k in range(len(A)))
        if best is None or res < best[0]:
            best = (res, eps, W)
    res, eps, W = best
    assert res < 1e-9, res
    assert all(abs(w.imag) < 1e-9 for w in W)
    assert all(abs(w.real + 0.25) < 1e-9 for w in W)
    assert eps == tuple(perm_sign([x for pr in PAIR[i] for x in pr]) for i in range(3))
    wvals = sorted({round(w.real, 9) for w in W})
    print("C. S41's 48 x 48 intersection matrix reproduced from the period coordinates: residual %.1e;"
          " pairing signs %s; weights W(alpha) take the values %s" % (res, eps, wvals))
    # D: the plane Gram matrix from periods
    data = []
    for L in planes:
        M, cs = L
        sgn = perm_sign([x for pr in M for x in pr])
        ex = {a: coeff_exp(L, a) for a in chars4 if coeff_exp(L, a) is not None}
        data.append((sgn, ex))
    zeta = [cmath.exp(2j * cmath.pi * k / 8) for k in range(8)]
    # geometry: x_p = zeta^c x_q on each pair; two planes meet in dimension k = number of cycles of the
    # alternating walk through their pairs whose total exponent is 0 mod 8 (as in s42_evidence.py part E)
    GEOM = {3: 7, 2: -2, 1: 1, 0: 0}
    steps = []
    for M, cs in planes:
        st = {}
        for (a, b), c in zip(M, cs):
            st[a] = (b, c)
            st[b] = (a, -c)
        steps.append(st)

    def common_dim(Pst, Rst):
        seen, k = set(), 0
        for v0 in range(6):
            if v0 in seen:
                continue
            w, e = v0, 0
            while True:
                seen.add(w)
                w2, c = Pst[w]
                seen.add(w2)
                e += c
                w, c = Rst[w2]
                e += c
                if w == v0:
                    break
            k += (e % 8 == 0)
        return k
    rowsum = [0] * len(planes)
    hist = {}
    for u in range(len(planes)):
        su, eu = data[u]
        for v in range(u, len(planes)):
            sv, ev = data[v]
            S = sum(zeta[(eu[a] - ev[a]) % 8] for a in eu.keys() & ev.keys()) * su * sv
            val = 0.25 + 0.25 * S
            iv = round(val.real)
            assert abs(val - iv) < 1e-9, (u, v, val)
            assert iv == GEOM[common_dim(steps[u], steps[v])], (u, v, iv)
            if u == v:
                assert iv == 7
            else:
                assert iv in (-2, 1, 0), iv
                hist[iv] = hist.get(iv, 0) + 1
                rowsum[v] += iv
            rowsum[u] += iv
    assert all(r == 240 for r in rowsum), set(rowsum)
    assert hist == {-2: 15840, 1: 143520, 0: 300960}
    assert (2 * 15840 // 960, 2 * 143520 // 960, 2 * 300960 // 960) == (33, 299, 627)
    print("D. plane intersection numbers from periods: diagonal 7, off-diagonal counts %s, every row sum 240"
          % dict(sorted(hist.items())))
    print("all assertions passed")


def perm_sign(seq):
    seq = list(seq)
    sgn = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                sgn = -sgn
    return sgn


if __name__ == "__main__":
    main()
