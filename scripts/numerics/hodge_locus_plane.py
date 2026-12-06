"""S43 stage 7: the Hodge locus of a plane on the Fermat quartic fourfold, at the Fermat point, via the
Jacobian ring (Griffiths, Carlson-Griffiths); and the warm-up with a line on the Fermat quartic surface.

Model. The change of coordinates y_q = zeta_8 x_q (q the second index of each pair) takes the Fermat
hypersurface sum x_i^4 and the linear subspace {x_p = zeta_8 x_q} to F = sum_j (x_{p_j}^4 - x_{q_j}^4) and
P = {x_{p_j} = x_{q_j}}, both defined over Q. Jacobian ideal J = (x_i^3) (up to units), so the Jacobian ring
R = C[x]/J has the monomials with every exponent <= 2 as a basis, Hilbert series (1 + t + t^2)^N.

Griffiths: H^{n-q,q}_prim = R_{(q+1)d - n - 2}; T_(moduli) = R_d (deformations F + tG modulo coordinate
changes, whose tangent directions x_k dF/dx_i span J_d). For a Hodge class lambda, let c_lambda be its periods
on H^{n/2,n/2}_prim = R_s (s = (n/2 + 1)d - n - 2). The Hodge locus of lambda (where it stays of type
(n/2, n/2)) has tangent space T_lambda = {G in R_d : c_lambda(G Q) = 0 for all Q in R_{(n/2)d - n - 2}}
(Carlson-Griffiths, Villaflor Loyola).
The locus of hypersurfaces containing a deformation of P: if F = sum_j l_j A_j (l_j = x_p - x_q), first-order
deformations are G = sum_j m_j A_j + sum_j l_j B_j (m_j linear, B_j of degree d - 1): T_cont = image of
I(P)_d + S_1 A_1 + ... + S_1 A_k in R_d.

Asserts:
A. (surface X = X_4^2, a line L) dim R_4 = 19 (moduli), R_0 = 1 (h^{2,0}); the periods of L on R_4 vanish on
   T_cont, which has dimension 18; so c_L is the functional with kernel T_cont, it is the indicator of the
   9 monomials with pair sums (2, 2), and T_L = T_cont: the Noether-Lefschetz locus of a line is the divisor
   of quartic surfaces containing a line (dimension 18 = 4 + 30 - 16).
B. (fourfold Y = X_4^4, a plane P) R has Hilbert function 1, 6, 21, 50, 90, 126, 141, ...: moduli 90,
   h^{3,1} = 21, h^{2,2}_prim = 141, h^{1,3} = 21; 21 + 141 + 21 + 1 = 184 = b_4(Y).
C. T_cont has dimension 84 (= 9 + 111 - 36: planes, quartics through a plane, coordinate changes).
D. The products T_cont * R_2 span 140 of the 141 dimensions of R_6. Since a plane that deforms keeps a Hodge
   class, c_P vanishes on them; [P]_prim != 0 (stage 4), so c_P is the unique functional (up to scale) with
   that kernel. It is the indicator of the 27 monomials with pair sums (2, 2, 2) (the 27 characters of stage 4).
E. T_P = {G : c_P(G Q) = 0, Q in R_2}: the 21 conditions (one per Q, as many as h^{3,1}) have rank 6, one per
   pair-sum class of Q; dim T_P = 90 - 6 = 84 = dim T_cont, and T_cont is inside T_P: equal. To first order the
   Hodge locus of [P] at the Fermat point is the locus of quartic fourfolds containing a plane.
"""
from fractions import Fraction as Fr
from itertools import product


def monomials(N, deg, maxexp=None):
    out = []
    for e in product(range(deg + 1), repeat=N):
        if sum(e) == deg and (maxexp is None or max(e) <= maxexp):
            out.append(e)
    return out


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def rref_rank(rows, ncols, want_kernel=False):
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
    if not want_kernel:
        return r
    ker = []
    for f in (c for c in range(ncols) if c not in piv):
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        ker.append(v)
    return r, ker


def basis_rows(rows, ncols):
    """A row-reduced basis of the span (nonzero rows of the RREF)."""
    M = [list(r) for r in rows]
    out, r = [], 0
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
        r += 1
        if r == len(M):
            break
    return M[:r]


class Setup:
    def __init__(self, n, d=4):
        self.n, self.d, self.N = n, d, n + 2
        N = self.N
        self.pairs = [(2 * j, 2 * j + 1) for j in range(N // 2)]
        self.Rd = monomials(N, d, d - 2)
        self.idx_d = {m: i for i, m in enumerate(self.Rd)}
        self.qdeg = (n // 2) * d - n - 2
        self.sdeg = (n // 2 + 1) * d - n - 2
        self.Rq = monomials(N, self.qdeg, d - 2)
        self.Rs = monomials(N, self.sdeg, d - 2)
        self.idx_s = {m: i for i, m in enumerate(self.Rs)}

    def unit(self, k):
        return tuple(int(i == k) for i in range(self.N))

    def spanning_cont(self):
        """Polynomials (dicts monomial -> coefficient) spanning I(P)_d + sum_j S_1 A_j."""
        N, d = self.N, self.d
        polys = []
        for p, q in self.pairs:
            for m in monomials(N, d - 1):
                polys.append({add(m, self.unit(p)): Fr(1), add(m, self.unit(q)): Fr(-1)})
            A = {}
            for a in range(d):                   # (x_p^d - x_q^d)/(x_p - x_q) = sum x_p^a x_q^(d-1-a)
                mono = tuple((a if i == p else (d - 1 - a if i == q else 0)) for i in range(N))
                A[mono] = Fr(1)
            for k in range(N):
                polys.append({add(mono, self.unit(k)): c for mono, c in A.items()})
        # check: F = sum_j l_j A_j
        F = {}
        for p, q in self.pairs:
            F[tuple(d if i == p else 0 for i in range(N))] = Fr(1)
            F[tuple(d if i == q else 0 for i in range(N))] = Fr(-1)
        LA = {}
        for p, q in self.pairs:
            for a in range(d):
                mono = tuple((a if i == p else (d - 1 - a if i == q else 0)) for i in range(N))
                for k, s in ((p, 1), (q, -1)):
                    mm = add(mono, self.unit(k))
                    LA[mm] = LA.get(mm, Fr(0)) + s
        assert {k: v for k, v in LA.items() if v != 0} == F
        return polys

    def project_d(self, poly):
        v = [Fr(0)] * len(self.Rd)
        for mono, c in poly.items():
            if mono in self.idx_d:
                v[self.idx_d[mono]] += c
        return v

    def pair_sums(self, mono):
        return tuple(mono[p] + mono[q] for p, q in self.pairs)

    def indicator(self):
        full = tuple([self.d - 2] * len(self.pairs))
        return [Fr(int(self.pair_sums(b) == full)) for b in self.Rs]

    def tangent_rows(self, c):
        """Rows (one per Q in R_q) of G -> c(G Q) on R_d."""
        rows = []
        for Qm in self.Rq:
            row = []
            for g in self.Rd:
                b = add(g, Qm)
                row.append(c[self.idx_s[b]] if b in self.idx_s else Fr(0))
            rows.append(row)
        return rows


def section_A():
    S = Setup(2)
    assert len(S.Rd) == 19 and len(S.Rq) == 1 and len(S.Rs) == 19 and S.Rs == S.Rd
    cont = basis_rows([S.project_d(p) for p in S.spanning_cont()], 19)
    assert len(cont) == 18 == 4 + 30 - 16
    c = S.indicator()
    assert sum(c) == 9
    for v in cont:                                       # c_L vanishes on T_cont
        assert sum(a * b for a, b in zip(v, c)) == 0
    rows = S.tangent_rows(c)
    r, ker = rref_rank(rows, 19, True)
    assert r == 1 and len(ker) == 18 and rref_rank(ker + cont, 19) == 18
    print("A. X_4^2, a line: moduli 19, T_cont 18, c_L = indicator of 9 monomials, T_L = T_cont (codim 1)")


def section_BCDE():
    S = Setup(4)
    hilb = [len(monomials(6, k, 2)) for k in range(13)]
    assert hilb == [1, 6, 21, 50, 90, 126, 141, 126, 90, 50, 21, 6, 1]
    assert hilb[2] + hilb[6] + hilb[10] + 1 == 184
    assert (len(S.Rd), len(S.Rq), len(S.Rs)) == (90, 21, 141)
    print("B. Y = X_4^4: Hilbert function", hilb[:7], "...; moduli 90, h^{3,1} = 21, h^{2,2}_prim = 141; b_4 = 184")
    cont = basis_rows([S.project_d(p) for p in S.spanning_cont()], 90)
    assert len(cont) == 84 == 9 + 111 - 36
    print("C. T_cont: dimension", len(cont))
    # D: products T_cont * R_2 in R_6
    prods = []
    for v in cont:
        for Qm in S.Rq:
            w = [Fr(0)] * 141
            for g, coef in zip(S.Rd, v):
                if coef:
                    b = add(g, Qm)
                    if b in S.idx_s:
                        w[S.idx_s[b]] += coef
            prods.append(w)
    rk, ann = rref_rank(basis_rows(prods, 141), 141, True)
    # ann = kernel of the products as rows = functionals vanishing on them
    assert rk == 140 and len(ann) == 1
    c = ann[0]
    ind = S.indicator()
    scale = next(x for x in c if x != 0)
    assert [x / scale for x in c] == ind and sum(ind) == 27
    print("D. T_cont * R_2 spans 140 of 141; the period functional c_P is the indicator of the 27 monomials "
          "with pair sums (2,2,2)")
    # E: T_P
    rows = S.tangent_rows(ind)
    r, ker = rref_rank(rows, 90, True)
    classes = {}
    for Qm, row in zip(S.Rq, rows):
        classes.setdefault(S.pair_sums(Qm), set()).add(tuple(row))
    assert r == 6 and len(classes) == 6 and all(len(v) == 1 for v in classes.values())
    assert len(ker) == 84 and rref_rank(ker + cont, 90) == 84
    for v in cont:
        assert all(sum(a * b for a, b in zip(row, v)) == 0 for row in rows)
    print("E. T_P: 21 conditions of rank 6 (one per pair-sum class of Q); dim T_P = 84 = dim T_cont, "
          "T_cont inside T_P: equal")


if __name__ == "__main__":
    section_A()
    section_BCDE()
    print("all assertions passed")
