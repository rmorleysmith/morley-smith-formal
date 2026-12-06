r"""S48 stage 3(a): Markman's secant sheaves, as arithmetic in Q[Theta] (exact).

X is a principally polarised abelian variety of dimension n with theta class Theta; int Theta^n = n!, so the class of
a point is [pt] = Theta^n/n!. We work in the subring Q[Theta]/(Theta^(n+1)) of the even cohomology H^ev(X, Q) = S^+.

Markman (arXiv:2509.23403 Example 5.1; arXiv:2502.03415 Thm 1.4.1; [source, P], docs/batches/S48-sources.md):
- for K = Q(sqrt(-d)) the pure spinors of the K-structure are exp(+-sqrt(-d) Theta) = alpha +- sqrt(-d) beta,
      alpha = sum_j (-d)^j Theta^(2j)/(2j)!,   beta = sum_j (-d)^j Theta^(2j+1)/(2j+1)!;
- a sheaf F is K-secant when ch(F) lies in the plane P = <alpha, beta>;
- for n = 3, X the Jacobian of a genus-3 curve C: F_1 = I(Theta), I the ideal sheaf of d + 1 generic translates of the
  Abel-Jacobi curve (he takes d >= 3); the line through ch(F_1^dual) and ch(F_2) meets the spinor variety in
  exp(+-sqrt(-d) Theta).

Chern characters used ([hand]; Grothendieck-Riemann-Roch on an abelian variety, where the Todd class is 1):
- a smooth curve C of genus g in X: ch(O_C) = [C] + (1 - g)[pt]; on a Jacobian [C] = Theta^(g-1)/(g-1)! (Poincare,
  [memory]);
- a point: ch(O_pt) = [pt]; an ideal sheaf of m disjoint copies: ch(I) = 1 - m ch(O_Z); a twist by k Theta multiplies
  by exp(k Theta); the dual changes the sign of the odd-degree parts; chi(F) = int ch(F).

Asserts (exact rationals, standard library):
A. n = 3 (genus 3): ch(I(k Theta)) = 1 + k Theta + ((k^2 - m)/2) Theta^2 + (k^3/6 - km/2 + m/3) Theta^3 for m translates;
   chi(I(Theta)) = 1 - m, agreeing with chi(O(Theta)) - m chi(O_C(Theta)) = 1 - m (chi(O(Theta)) = 1, Theta.C = 3).
B. **The secant condition for n = 3**: ch(I(k Theta)) lies in P = <alpha, beta> iff k = 1 and m = d + 1 (exhaustive for
   1 <= d <= 60, |k| <= 30, 0 <= m <= 1200, through A's formula, itself checked against the general computation for
   m <= 40, |k| <= 8); the identity behind it: with m = k^2 + d the Theta^3 condition is
   -2 (k - 1)(k^2 + d) = 0. Then ch = alpha + beta: for d = 1, cos Theta + sin Theta; for d = 4 (K = Q(i) with
   Markman's d >= 3), cos 2Theta + (1/2) sin 2Theta, five translates.
C. Duals and the line: ch(F^dual) = alpha - beta, ch(F) = alpha + beta; a point alpha + s beta of their line equals
   exp(t Theta) iff t = s and t^2 = -d: the line meets the twisted cubic of pure spinors t -> exp(t Theta) exactly at
   t = +-sqrt(-d), two conjugate points over Q(sqrt(-d)), not rational.
D. n = 2 (an abelian surface, [pt] = Theta^2/2): the ideal sheaf of m points twisted by k Theta is secant iff
   m = k^2 + d, for every k; for k = 0, **the ideal sheaf of d points has ch = alpha**.
E. n = 1 (an elliptic curve): P is all of H^ev, so every sheaf is secant.
F. Genus g = 4, ..., 8 (n = g): the ideal sheaf of translates of the Abel-Jacobi curve, twisted by k Theta, is never
   secant: the Theta^2 coefficient k^2/2 cannot be -d/2. (The curve has codimension 2 only for g = 3.)

Record: docs/batches/S48-progress.md, "Stage 3(a)".
"""
from fractions import Fraction as Fr
from math import factorial


def mul(a, b, n):
    out = [Fr(0)] * (n + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= n:
                out[i + j] += x * y
    return out


def exp_theta(k, n):
    return [Fr(k) ** j / factorial(j) for j in range(n + 1)]


def alpha_beta(d, n):
    a = [Fr(0)] * (n + 1)
    b = [Fr(0)] * (n + 1)
    for j in range(n + 1):
        if j % 2 == 0:
            a[j] = Fr(-d) ** (j // 2) / factorial(j)
        else:
            b[j] = Fr(-d) ** ((j - 1) // 2) / factorial(j)
    return a, b


def in_plane(ch, d, n):
    """Is ch in <alpha, beta>? The coefficients are forced by degrees 0 and 1."""
    a, b = alpha_beta(d, n)
    r, s = ch[0], ch[1]
    return all(ch[j] == r * a[j] + s * b[j] for j in range(n + 1))


def pt(n):
    return [Fr(0)] * n + [Fr(1, factorial(n))]


def curve(g):
    """ch(O_C) for the Abel-Jacobi curve in a Jacobian of genus g = n."""
    out = [Fr(0)] * (g + 1)
    out[g - 1] = Fr(1, factorial(g - 1))
    out[g] += Fr(1 - g, factorial(g))
    return out


def ideal_twist(chZ, m, k, n):
    I = [Fr(1)] + [Fr(0)] * n
    I = [I[j] - m * chZ[j] for j in range(n + 1)]
    return mul(exp_theta(k, n), I, n)


def chi(ch, n):
    return ch[n] * factorial(n)


def dual(ch):
    return [(-1) ** j * c for j, c in enumerate(ch)]


def run():
    print("S48 stage 3(a): the secant condition for ideal sheaves, in Q[Theta]\n")
    # A.
    n = 3
    for m in range(0, 41):
        for k in range(-8, 9):
            ch = ideal_twist(curve(3), m, k, n)
            assert ch == [1, k, Fr(k * k - m, 2), Fr(k ** 3, 6) - Fr(k * m, 2) + Fr(m, 3)]
        assert chi(ideal_twist(curve(3), m, 1, n), n) == 1 - m
    OTheta = exp_theta(1, n)
    OC_Theta = mul(exp_theta(1, n), curve(3), n)
    assert chi(OTheta, n) == 1 and chi(OC_Theta, n) == 1 and chi(mul([0, 1, 0, 0], curve(3), n), n) == 3
    print("A. n = 3: ch(I(k Theta)) = (1, k, (k^2 - m)/2, k^3/6 - km/2 + m/3); chi(I(Theta)) = 1 - m"
          " = chi(O(Theta)) - m chi(O_C(Theta))")
    # B.
    # with A's formula, 6 ch = (6, 6k, 3(k^2 - m), k^3 - 3km + 2m), and 6(alpha + k beta) = (6, 6k, -3d, -kd)
    for d in range(1, 61):
        sols = [(k, m) for k in range(-30, 31) for m in range(0, 1201)
                if 3 * (k * k - m) == -3 * d and k ** 3 - 3 * k * m + 2 * m == -k * d]
        assert sols == [(1, d + 1)], (d, sols)
        assert in_plane(ideal_twist(curve(3), d + 1, 1, n), d, n)
        assert not in_plane(ideal_twist(curve(3), d + 2, 1, n), d, n)
        assert not in_plane(ideal_twist(curve(3), d + 4, 2, n), d, n)
    for d in range(1, 20):
        for k in range(-12, 13):
            m = k * k + d
            assert 6 * (Fr(k ** 3, 6) - Fr(k * m, 2) + Fr(m, 3)) + k * d == -2 * (k - 1) * (k * k + d)
    a1, b1 = alpha_beta(1, n)
    a4, b4 = alpha_beta(4, n)
    assert ideal_twist(curve(3), 2, 1, n) == [1, 1, Fr(-1, 2), Fr(-1, 6)] == [x + y for x, y in zip(a1, b1)]
    assert ideal_twist(curve(3), 5, 1, n) == [1, 1, -2, Fr(-2, 3)] == [x + y for x, y in zip(a4, b4)]
    cos2 = [1, 0, -2, 0]
    half_sin2 = [0, 1, 0, Fr(-2, 3)]
    assert a4 == cos2 and b4 == half_sin2
    print("B. n = 3: secant iff k = 1 and m = d + 1 (d <= 60, |k| <= 30, m <= 1200); d = 1: cos Theta + sin Theta;"
          " d = 4: cos 2Theta + (1/2) sin 2Theta, five translates")
    # C.
    for d in range(1, 30):
        a, b = alpha_beta(d, n)
        F = ideal_twist(curve(3), d + 1, 1, n)
        assert F == [x + y for x, y in zip(a, b)] and dual(F) == [x - y for x, y in zip(a, b)]
        # alpha + s beta = exp(t Theta): degree 1 gives t = s; degree 2: t^2/2 = -d/2; degree 3: t^3/6 = -s d/6
        # so t^2 = -d, and then degree 3 holds; no rational t
        assert all(Fr(t, u) ** 2 != -d for t in range(-40, 41) for u in range(1, 41))
        assert a[2] == Fr(-d, 2) and b[3] == Fr(-d, 6)
    print("C. ch(F^dual) = alpha - beta, ch(F) = alpha + beta; the line meets t -> exp(t Theta) only at t^2 = -d")
    # D.
    n2 = 2
    for d in range(1, 30):
        for k in range(-10, 11):
            for m in range(0, 140):
                assert in_plane(ideal_twist(pt(n2), m, k, n2), d, n2) == (m == k * k + d)
        assert ideal_twist(pt(n2), d, 0, n2) == alpha_beta(d, n2)[0]
    print("D. n = 2: m points twisted by k Theta are secant iff m = k^2 + d; the ideal sheaf of d points has ch = alpha")
    # E.
    a, b = alpha_beta(7, 1)
    assert a == [1, 0] and b == [0, 1]
    print("E. n = 1: P = <1, Theta> is all of H^ev")
    # F.
    for g in range(4, 9):
        for d in range(1, 12):
            assert not any(in_plane(ideal_twist(curve(g), m, k, g), d, g)
                           for k in range(-8, 9) for m in range(0, 60))
    print("F. genus 4..8: ideal sheaves of translates of the Abel-Jacobi curve, twisted by k Theta, are never secant")
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
