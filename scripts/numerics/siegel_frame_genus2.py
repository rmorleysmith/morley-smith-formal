"""Genus-2 Cayley frame at iI_2 (Hub/SiegelCayley.lean).

M = (A B; C D) in Sp(4,Z)  <->  (P, Q) Gaussian 2x2 with PP* - QQ* = 4, PQ^T = QP^T, P = conj Q mod 2.
Energy matrix E = QQ* (Hermitian, psd, over Z[i]); tr E = sum M_kl^2 - 4.

We count frames N(E) = #{M : Q Q* = E} through the bijection and compare with the Hermitian
representation numbers r(E) = #{X in M_2(Z[i]) : X X* = E}.  Checks (asserted, exact integers):
  1. brute force over Sp(4,Z) with sum M^2 <= 4 + T agrees with the (P,Q) count by trace;
  2. N(0) = 32 (the stabiliser of iI_2) and the counts by trace up to 6;
  3. charpoly(MM^T)(x) = x^2 charpoly(E)(x + 1/x - 2) exactly (cartan_check); now also a theorem in
     Lean: SiegelLinks.energy_eq_gram, gram_mul_J_gram, gram_add_inv; N(0) = 32 is
     SiegelStabiliser.ncard_stabiliser_two;
  4. the multiplicities N(E) / (r(E) r(4+E)) are printed for inspection (not asserted).
"""
import itertools
from collections import Counter, defaultdict

T = 6  # trace energy bound for the brute-force check

def gauss(R):
    return [complex(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1) if a * a + b * b <= R * R]

def n2(z):
    return int(round(z.real ** 2 + z.imag ** 2))

def rows_of_norm(s):
    """Gaussian vectors (z1, z2) with |z1|^2 + |z2|^2 = s."""
    R = int(s ** 0.5) + 1
    G = gauss(R)
    return [(x, y) for x in G for y in G if n2(x) + n2(y) == s]

def key(E):
    return tuple((int(round(e.real)), int(round(e.imag))) for e in E)

def herm(X):
    (a, b), (c, d) = X
    # X X^*: entries (0,0), (0,1), (1,1)
    e00 = n2(a) + n2(b)
    e11 = n2(c) + n2(d)
    e01 = a * c.conjugate() + b * d.conjugate()
    return (e00, (int(round(e01.real)), int(round(e01.imag))), e11)

def frames_by_trace(T):
    """Count (P, Q) pairs, grouped by E = QQ*, with tr E <= T."""
    N = Counter()
    for t in range(T + 1):
        for s0 in range(t + 1):
            s1 = t - s0
            for q0 in rows_of_norm(s0):
                for q1 in rows_of_norm(s1):
                    Q = (q0, q1)
                    E = herm(Q)
                    for p0 in rows_of_norm(4 + s0):
                        # parity: p = conj q mod 2 entrywise
                        if any(int(round((p - q.conjugate()).real)) % 2 or int(round((p - q.conjugate()).imag)) % 2
                               for p, q in zip(p0, q0)):
                            continue
                        for p1 in rows_of_norm(4 + s1):
                            if any(int(round((p - q.conjugate()).real)) % 2 or int(round((p - q.conjugate()).imag)) % 2
                                   for p, q in zip(p1, q1)):
                                continue
                            P = (p0, p1)
                            # PP* - QQ* = 4: off-diagonal
                            off = p0[0] * p1[0].conjugate() + p0[1] * p1[1].conjugate() - E_off(Q)
                            if abs(off) > 1e-9:
                                continue
                            # P Q^T symmetric: (PQ^T)_{01} = (PQ^T)_{10}
                            a = p0[0] * q1[0] + p0[1] * q1[1]
                            b = p1[0] * q0[0] + p1[1] * q0[1]
                            if abs(a - b) > 1e-9:
                                continue
                            N[E] += 1
    return N

def E_off(Q):
    (a, b), (c, d) = Q
    return a * c.conjugate() + b * d.conjugate()

def brute(T):
    """Sp(4,Z) with sum M^2 <= 4 + T, by enumerating symplectic bases row by row."""
    B = 4 + T
    vecs = [v for v in itertools.product(range(-3, 4), repeat=4) if 0 < sum(x * x for x in v) <= B]
    def om(u, v):  # omega(u, v) for J = (0 -I; I 0): u^T J v = -u0 v2 - u1 v3 + u2 v0 + u3 v1
        return -u[0] * v[2] - u[1] * v[3] + u[2] * v[0] + u[3] * v[1]
    cnt = Counter()
    # M J M^T = J: rows r0..r3 with om(r_i, r_j) = J_ij: J_02 = -1, J_13 = -1, others zero (antisymmetric)
    for r0 in vecs:
        s0 = sum(x * x for x in r0)
        for r2 in vecs:
            if om(r0, r2) != -1 or s0 + sum(x * x for x in r2) > B:
                continue
            for r1 in vecs:
                if om(r0, r1) or om(r2, r1) or s0 + sum(x * x for x in r2) + sum(x * x for x in r1) > B:
                    continue
                for r3 in vecs:
                    if om(r0, r3) or om(r2, r3) or om(r1, r3) != -1:
                        continue
                    tot = s0 + sum(x * x for x in r2) + sum(x * x for x in r1) + sum(x * x for x in r3)
                    if tot <= B:
                        cnt[tot - 4] += 1
    return cnt

def rep(E):
    """#{X in M_2(Z[i]) : X X* = E}."""
    e00, e01, e11 = E
    c = 0
    for x0 in rows_of_norm(e00):
        for x1 in rows_of_norm(e11):
            z = x0[0] * x1[0].conjugate() + x0[1] * x1[1].conjugate()
            if (int(round(z.real)), int(round(z.imag))) == e01:
                c += 1
    return c

def cartan_check(trials=60):
    """Exact: charpoly(M M^T)(x) = x^2 * charpoly(E)(x + 1/x - 2), E = Q Q^*.

    So the eigenvalues of E are s^2 + s^-2 - 2 = 4 sinh^2(t) over the singular values s = e^t of M:
    the energy matrix is the Cartan (polar) projection of M, i.e. the vector-valued distance from
    iI_2 to M(iI_2), and tr E = sum 4 sinh^2(t_k) generalises N(B) = 4 sinh^2(d/2)."""
    import random
    import sympy as sp
    x = sp.symbols("x")
    g = 2
    J = sp.Matrix([[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])
    gens = [sp.Matrix([[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
            sp.Matrix([[1, 0, 0, 1], [0, 1, 1, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
            sp.Matrix([[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, -1, 1]]), J]
    random.seed(1)
    for _ in range(trials):
        M = sp.eye(4)
        for _ in range(random.randint(1, 7)):
            h = random.choice(gens)
            M = M * (h if random.random() < 0.5 else h.inv())
        assert M * J * M.T == J
        A, B, C, D = M[:2, :2], M[:2, 2:], M[2:, :2], M[2:, 2:]
        Q = (A - D) - sp.I * (B + C)
        E = sp.expand(Q * Q.H)
        lhs = sp.expand((M * M.T).charpoly(x).as_expr())
        rhs = sp.expand(x ** g * E.charpoly(x).as_expr().subs(x, x + 1 / x - 2))
        assert sp.simplify(lhs - rhs) == 0
    return True

if __name__ == "__main__":
    assert cartan_check()
    print("charpoly(MM^T)(x) = x^2 charpoly(E)(x + 1/x - 2): checked exactly")
    N = frames_by_trace(T)
    bytr = Counter()
    for E, c in N.items():
        bytr[E[0] + E[2]] += c
    bf = brute(T)
    for t in range(T + 1):
        assert bytr[t] == bf[t], (t, bytr[t], bf[t])
    # the stabiliser of iI_2: P = 2U with U a monomial unitary over Z[i], order 2!*4^2 = 32
    assert N[(0, (0, 0), 0)] == 32
    assert [bytr[t] for t in range(T + 1)] == [32, 256, 768, 1024, 3840, 6400, 4096]
    print("brute force = Cayley count, by trace energy:", [bytr[t] for t in range(T + 1)])
    print("E = (e00, e01, e11) : N(E), r(E), r(4+E)")
    for E in sorted(N, key=lambda e: (e[0] + e[2], e)):
        F = (E[0] + 4, E[1], E[2] + 4)
        print(E, N[E], rep(E), rep(F))
