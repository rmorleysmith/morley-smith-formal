"""S45 stage 5(a): the squeeze in genus 1. The systole goes to 0 at the cusp; the torus becomes the nodal cubic.

Asserts:
A. (The q-formula.) On the fundamental domain sys(tau) = 2 pi / log(1/|q|), q = e^{2 pi i tau} (the Lean theorem
   sys_eq_neg_two_pi_div_log_norm_q), at 300 random points, against a brute-force systole, to 1e-12; and along the
   imaginary axis sys(i y) = 1/y for y = 10, 100, 1000 while |q| = e^{-2 pi y} (2e-28, 7e-274, 0 in floats): the
   systole dies only logarithmically in |q|.
B. (The Tate curve.) E_q : y^2 + xy = x^3 + a4 x + a6, a4 = -5 s3, a6 = -(5 s3 + 7 s5)/12, s_k = sum n^k q^n/(1 - q^n).
   Its discriminant equals q prod (1 - q^n)^24 (the cusp form Delta): at 6 real q in 60-digit decimals, relative
   error < 1e-40; at 12 real and complex q (|q| <= 0.2) in floats, error < 1e-13 times the size of the cancelling
   terms (a first run with a plain relative tolerance 1e-12 failed at q = 0.2, relative error 1e-8, from
   cancellation: the discriminant 2.8e-4 is a sum of terms of size 1e2). And Delta/q -> 1 as q -> 0: the discriminant vanishes to order exactly 1 at the cusp
   (one node, Kodaira type I_1). Also j = c4^3/Delta = 1/q + 744 + 196884 q + ..., checked in 60-digit decimals at q = 1e-8:
   (j - 1/q - 744)/q = 196884 to within 1 (a first run checked j q = 1 to 1e-3 at q = 1e-4, a wrong tolerance:
   j q = 1 + 744 q + ...).
C. (The Hessian finds the node; exact rational arithmetic.) At q = 0 the curve is F = y^2 + xy - x^3 = 0. Its
   singular points (F = F_x = F_y = 0) are exactly (0, 0); there the Hessian of F is [[0, 1], [1, 2]], determinant
   -1 != 0, so (0, 0) is a non-degenerate critical point of F: a node. In TauCeti's form
   (`isUnit_det_hessian_iff_isUnit_discrim`): the quadratic part xy + y^2 = a s^2 + b s t + c t^2 with a = 0, b = 1,
   c = 1 has discriminant b^2 - 4ac = 1, a unit; its two tangent lines are y = 0 and y = -x.
D. (The vanishing cycle and the monodromy.) Going once around q = 0 is tau -> tau + 1, which acts on H_1 with basis
   a = [1], b = [tau] (intersection <a, b> = 1) by a -> a, b -> b + a: the transvection x -> x + <a, x> a about a
   (Picard-Lefschetz, in this sign convention). The cycle a is the one that is pinched: its squared length in area 1
   is 1/y -> 0, while every other primitive class has squared length >= y -> infinity (checked at y = 10, 100).
"""
import cmath
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr


def sys_val(x, y, N=15):
    return min(((m + n * x) ** 2 + (n * y) ** 2) / y
               for m in range(-N, N + 1) for n in range(-N, N + 1) if (m, n) != (0, 0))


def s_k(q, k, terms=400):
    return sum((n ** k) * q ** n / (1 - q ** n) for n in range(1, terms))


def tate_disc(q):
    a1, a2, a3 = 1, 0, 0
    a4 = -5 * s_k(q, 3)
    a6 = -(5 * s_k(q, 3) + 7 * s_k(q, 5)) / 12
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    c4 = b2 * b2 - 24 * b4
    return disc, c4


def tate_disc_terms(q):
    """The four terms of the discriminant, to measure cancellation."""
    a4 = -5 * s_k(q, 3)
    a6 = -(5 * s_k(q, 3) + 7 * s_k(q, 5)) / 12
    b2, b4, b6, b8 = 1, 2 * a4, 4 * a6, a6 - a4 * a4
    return [-b2 * b2 * b8, -8 * b4 ** 3, -27 * b6 * b6, 9 * b2 * b4 * b6]


def tate_disc_decimal(q, terms=400):
    """The same discriminant in 60-digit decimal arithmetic, for real q."""
    getcontext().prec = 60
    q = Decimal(q)
    s3 = sum(Decimal(n) ** 3 * q ** n / (1 - q ** n) for n in range(1, terms))
    s5 = sum(Decimal(n) ** 5 * q ** n / (1 - q ** n) for n in range(1, terms))
    a4 = -5 * s3
    a6 = -(5 * s3 + 7 * s5) / 12
    b2, b4, b6, b8 = 1, 2 * a4, 4 * a6, a6 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    p = q
    for n in range(1, terms):
        p *= (1 - q ** n) ** 24
    return disc, p, b2 * b2 - 24 * b4


def delta_product(q, terms=400):
    p = q
    for n in range(1, terms):
        p *= (1 - q ** n) ** 24
    return p


def main():
    # A
    rnd = random.Random(5)
    for _ in range(300):
        while True:
            x, y = rnd.uniform(-0.5, 0.5), rnd.uniform(0.87, 6.0)
            if x * x + y * y >= 1:
                break
        q = cmath.exp(2j * math.pi * complex(x, y))
        assert abs(sys_val(x, y) - 2 * math.pi / math.log(1 / abs(q))) < 1e-12
    for y in (10.0, 100.0, 1000.0):
        assert abs(sys_val(0.0, y) - 1 / y) < 1e-15
    print("A ok: sys = 2 pi / log(1/|q|) on the fundamental domain; sys(iy) = 1/y -> 0")

    # B
    qs = [0.2, 0.1, 0.05, 0.01, 1e-3, -0.1, 0.15j, 0.1 * cmath.exp(1j), 0.2 * cmath.exp(2.5j), 1e-4, -1e-3j,
          0.05 * cmath.exp(-0.7j)]
    # floats: the discriminant is a small sum of large terms, so bound the error by their size
    for q in qs:
        disc, _ = tate_disc(q)
        d2 = delta_product(q)
        scale = sum(abs(t) for t in tate_disc_terms(q))
        assert abs(disc - d2) < 1e-13 * scale, (q, disc, d2, scale)
    # real q in 60-digit decimals: relative agreement to 1e-40
    for q in ("0.2", "0.1", "0.05", "0.01", "0.001", "-0.1"):
        disc, d2, _ = tate_disc_decimal(q)
        assert abs((disc - d2) / d2) < Decimal("1e-40"), q
    for q in (1e-3, 1e-5, 1e-7):
        assert abs(tate_disc(q)[0] / q - 1) < 30 * q
    disc, _, c4 = tate_disc_decimal("1e-8", terms=60)
    q = Decimal("1e-8")
    j = c4 ** 3 / disc
    assert abs((j - 1 / q - 744) / q - 196884) < 1  # next term 21493760 q
    print("B ok: disc(E_q) = q prod (1 - q^n)^24 (1e-40 in decimals; floats to the cancellation bound); Delta/q -> 1 (order 1, one node); j = 1/q + 744 + 196884 q")

    # C
    def F(x, y):
        return y * y + x * y - x ** 3

    def grad(x, y):
        return (y - 3 * x * x, 2 * y + x)
    # F_x = y - 3x^2 = 0 and F_y = 2y + x = 0 give 6x^2 + x = 0, so x in {0, -1/6}
    sing = []
    for x in (Fr(0), Fr(-1, 6)):
        y = -x / 2
        assert grad(x, y) == (0, 0)
        if F(x, y) == 0:
            sing.append((x, y))
    assert sing == [(0, 0)]
    hess = [[Fr(-6) * 0, Fr(1)], [Fr(1), Fr(2)]]
    det = hess[0][0] * hess[1][1] - hess[0][1] * hess[1][0]
    assert det == -1
    a, b, c = 0, 1, 1  # quadratic part xy + y^2 in s = x, t = y
    assert b * b - 4 * a * c == 1
    for (u, v) in ((Fr(1), Fr(0)), (Fr(1), Fr(-1))):  # tangent lines y = 0 and y = -x
        assert a * u * u + b * u * v + c * v * v == 0
    print("C ok: y^2 + xy = x^3 has one singular point (0,0); Hessian [[0,1],[1,2]], det -1: a node (tangents y=0, y=-x)")

    # D
    a_vec, b_vec = (1, 0), (0, 1)          # coordinates of [1], [tau] in the basis (1, tau)
    T = [[1, 1], [0, 1]]                   # tau -> tau + 1 sends (1, tau) to (1, tau + 1)

    def apply(M, v):
        return (M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1])

    def inter(u, v):
        return u[0] * v[1] - u[1] * v[0]   # <a, b> = 1

    def transvection(x, d):
        k = inter(d, x)
        return (x[0] + k * d[0], x[1] + k * d[1])
    assert inter(a_vec, b_vec) == 1
    for x in (a_vec, b_vec, (2, 3), (-1, 5)):
        assert apply(T, x) == transvection(x, a_vec)
    for y in (10.0, 100.0):
        assert abs(1 / y - sys_val(0.0, y)) < 1e-15
        others = [((m + 0 * n) ** 2 + (n * y) ** 2) / y for m in range(-8, 9) for n in range(-8, 9)
                  if n != 0 and math.gcd(m, n) == 1]
        assert min(others) >= y - 1e-9
    print("D ok: monodromy tau -> tau+1 is the transvection about the pinched cycle [1]; the other cycles grow like y")


if __name__ == "__main__":
    main()
