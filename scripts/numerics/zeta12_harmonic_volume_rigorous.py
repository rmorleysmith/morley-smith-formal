"""S68 C3b: the Abel-Jacobi point of the Gross-Kudla-Schoen cycle of C12: y^12 = x(1-x)^2 in J(P),
with rigorous error bounds (Arb ball arithmetic via python-flint).

The formula (docs/CS-GKS-TRIPLE.md, section C3b).
- Notation as in zeta12_harmonic_volume.py: eta_u = x^{A_u - 1}(1-x)^{B_u - 1} dx with
  A_u = <u/12>, B_u = <2u/12>; kappa = path_0 . path_2^{-1}; the loops sigma^m kappa (m = 0..7)
  form a Z-basis of H_1 (H_1 = Z[x]/(Phi_12 Phi_6 Phi_4)).
- The Abel-Jacobi functional on xi (x) eta_a (x) eta_b, with eta_a, eta_b holomorphic, is the
  linear extension to PD(xi) of gamma -> int_gamma (log of the group-like element). This is the
  Lie / antisymmetric part zhat_ab(gamma) = (int eta_a eta_b - int eta_b eta_a)/2 on the basis
  loops: the Hodge-theoretic splitting kills iterated integrals of holomorphic forms (Hain;
  Darmon-Rotger-Sols).
- Coordinates on the rational sub-Hodge structure spanned by the ordered triples
  (3,7,2)g, g in (Z/12)^x: the (3,0) line eta_3 (x) eta_7 (x) eta_2 and its Galois conjugate under
  x7, the (2,1) line conj(eta_3) (x) eta_1 (x) eta_2.
  - A = zhat_72(kappa) * S_3 * p_3 and B = -zhat_12(kappa) * S_3 * conj(p_3), with
    S_3 = -24 i J_3 / |p_3|^2 = -6i exactly. The complex Beta integral gives
    J_c / B_c^2 = sin(pi A) sin(pi B) / sin(pi C).
  - The lattice is {(phi_1(t) X, phi_7(t) Y) : t in Z[zeta]} with X = p_3 p_7 p_2,
    Y = conj(p_3) p_1 p_2.
  - So the point is t = sum n_m zeta^m with A/X = phi_1(t) and B/Y = phi_7(t).
- The point is zero (respectively torsion) iff n is in Z^4 (respectively Q^4).

The check, with all error bounds rigorous.
- I_uv is computed as two certified integrals with analytic integrands, after the substitutions
  t = r^12 on [0, 1/2] and 1 - t = r^12 on [1/2, 1].
- n comes from a 4x4 solve in ball arithmetic.
- We certify that k n is not in Z^4 for k = 1..KMAX, i.e. the point is not torsion of order <= KMAX.
  This covers the normalisation factors (+-1, 2, the Ceresa/GKS factor) between conventions.

Run: python3 scripts/numerics/zeta12_harmonic_volume_rigorous.py [KMAX]
"""
import sys

from flint import acb, arb, arb_mat, ctx

ctx.prec = 160
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000

AB = {1: (1, 2), 2: (2, 4), 3: (3, 6), 7: (7, 2)}   # (12 A_u, 12 B_u)


def q12(k):
    return arb(k) / 12


def beta(A, B):
    return A.gamma() * B.gamma() / (A + B).gamma()


def guard(w, analytic):
    """2F1(.; w) and (1 - w)^s are analytic for |w| < 1; otherwise return a non-finite ball."""
    return analytic and not (abs(w) < 1)


R1 = arb(2) ** (arb(-1) / 12)   # r at t = 1/2


def I_uv(u, v):
    """int_{0<s<t<1} f_u(s) f_v(t) ds dt, certified."""
    a, b = AB[u]
    c, d = AB[v]
    Au, Bu, Av, Bv = q12(a), q12(b), q12(c), q12(d)
    Bfull = beta(Au, Bu)

    def g1(r, analytic):         # t = r^12, t in [0, 1/2]
        w = r ** 12
        if guard(w, analytic):
            return acb('nan')
        F = w.hypgeom_2f1(Au, 1 - Bu, Au + 1)
        return 12 * r ** (a + c - 1) / Au * F * (1 - w) ** (Bv - 1)

    def g2(r, analytic):         # 1 - t = r^12, t in [1/2, 1]
        w = r ** 12
        if guard(w, analytic):
            return acb('nan')
        F = w.hypgeom_2f1(Bu, 1 - Au, Bu + 1)
        Xu = Bfull - r ** b / Bu * F
        return 12 * r ** (d - 1) * (1 - w) ** (Av - 1) * Xu

    tol = arb(2) ** -120
    return (acb.integral(g1, 0, R1, rel_tol=tol) + acb.integral(g2, 0, R1, rel_tol=tol)).real


def R(u, v):
    a, b = AB[u]
    c, d = AB[v]
    return I_uv(u, v) / (beta(q12(a), q12(b)) * beta(q12(c), q12(d)))


R72, R12 = R(7, 2), R(1, 2)
R27 = R(2, 7)
print('R_72 =', R72.str(30, radius=True))
print('R_12 =', R12.str(30, radius=True))
print('shuffle check R_27 + R_72 - 1 contains 0:', (R27 + R72 - 1).contains(0))

z = acb(arb(1) / 6).exp_pi_i()   # zeta_12


def zp(k):
    return z ** (k % 12)


def beta_ab(a, b, Rab):
    lam2 = zp(2 * (a + b))
    return ((1 - lam2) * Rab + lam2 - zp(2 * b)) / ((1 - zp(2 * a)) * (1 - zp(2 * b)))


# exact constant S_3 = -24 i J_3/|p_3|^2 from the complex Beta integral:
A3, B3 = q12(3), q12(6)
C3 = 1 - A3 - B3
S3 = acb(0, -24) * (arb.pi() * A3).sin() * (arb.pi() * B3).sin() / (arb.pi() * C3).sin() \
    / abs(1 - zp(6)) ** 2
print('S_3 =', S3.str(20), '(exactly -6i)')

half = arb(1) / 2
al = (beta_ab(7, 2, R72) - half) * S3          # A / X
be = -(beta_ab(1, 2, R12) - half) * S3         # B / Y
M = arb_mat(4, 4)
for m in range(4):
    M[0, m] = zp(m).real
    M[1, m] = zp(m).imag
    M[2, m] = zp(7 * m).real
    M[3, m] = zp(7 * m).imag
rhs = arb_mat([[al.real], [al.imag], [be.real], [be.imag]])
n = [M.solve(rhs)[i, 0] for i in range(4)]
for i, x in enumerate(n):
    print(f'n_{i} =', x.str(25, radius=True))


def certified_nonint(x):
    """True if the ball x certainly contains no integer."""
    f = x.floor()
    return f.is_exact() and not x.contains(f.mid()) and not x.contains(f.mid() + 1)


bad = [k for k in range(1, KMAX + 1)
       if not any(certified_nonint(k * x) for x in n)]
print(f'k in 1..{KMAX} with k*n not certified outside Z^4: {bad}')
print('certified: the point is not torsion of order <= %d' % KMAX if not bad else 'NOT certified')
