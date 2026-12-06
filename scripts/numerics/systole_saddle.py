"""S45 stage 3: the systole of a flat torus near its two orbifold points; Hessians, gradients, ties.

Coordinates tau = x + iy in the upper half-plane, hyperbolic metric g = (dx^2 + dy^2)/y^2. The length functions
are l_(m,n)(tau) = |m + n tau|^2 / y = (m + n x)^2 / y + n^2 y, and sys = min over (m, n) != 0.

Asserts:
A. (Where the Hessian enters.) Every length function has Riemannian Hessian l * g: with the Christoffel symbols
   G^x_xy = -1/y, G^y_xx = 1/y, G^y_yy = -1/y, Hess_xx = Hess_yy = l / y^2 and Hess_xy = 0. Exactly, in rational
   arithmetic (fractions), for 40 length functions at 12 rational points; and independently by central finite
   differences (step 1e-4) at 6 real points, relative error < 1e-6.
B. (Akrout's index at the corners.) Euclidean gradients of the tying lengths:
   at i: grad l_(1,0) = (0, -1), grad l_(0,1) = (0, 1); they sum to 0, rank 1: eutactic of rank 1, index 1 (saddle);
   at rho: (0, -4/3), (-2/sqrt3, 2/3), (2/sqrt3, 2/3) for (1,0), (0,1), (1,1); sum 0, rank 2: index 2 (maximum).
   The Riemannian gradient is y^2 times the Euclidean one, so eutaxy and rank are the same.
C. (Ties.) Brute force over |m|, |n| <= 6: 4 shortest vectors at i, 6 at rho, 2 at 200 random interior points of
   the fundamental domain, 4 at 50 random points of the open arc |tau| = 1, |x| < 1/2.
D. (The two geodesics through i, unit speed.) up(s) = i e^s: sys = e^{-|s|}; arc(s) = tanh s + i sech s:
   sys = cosh s while |tanh s| <= 1/2; hyperbolic distance from i equal to |s| along both
   (cosh d(z, w) = 1 + |z - w|^2 / (2 Im z Im w)); 401 values of s, to 1e-12.
E. (Where the arc meets rho.) At s* = artanh(1/2) = (log 3)/2, arc(s*) = 1/2 + i sqrt3/2 = rho + 1, glued to rho by
   T; sys = cosh s* = 2/sqrt3 = gamma_2; and d(i, rho) = (log 3)/2, so tanh d(i, rho) = 1/2 (ModularSystole).
F. (Saddle shape.) Along the arc sys increases strictly in |s| on (0, s*]; along the axis it decreases strictly in
   |s|; so i is neither a local maximum nor a local minimum (the Lean statements are not_isLocalMax_sys_I and
   not_isLocalMin_sys_I).
"""
import math
import random
from fractions import Fraction as Fr


def length(m, n, x, y):
    return ((m + n * x) ** 2 + (n * y) ** 2) / y


def sys_brute(x, y, N=20):
    return min(length(m, n, x, y) for m in range(-N, N + 1) for n in range(-N, N + 1) if (m, n) != (0, 0))


def shortest(x, y, N=6, tol=1e-12):
    s = sys_brute(x, y, N)
    return [(m, n) for m in range(-N, N + 1) for n in range(-N, N + 1)
            if (m, n) != (0, 0) and abs(length(m, n, x, y) - s) < tol]


# Analytic derivatives of l = (m + n x)^2 / y + n^2 y.
def grad(m, n, x, y):
    u = m + n * x
    return (2 * n * u / y, n * n - u * u / (y * y))


def hess_cov(m, n, x, y):
    u = m + n * x
    lx, ly = grad(m, n, x, y)
    lxx, lyy, lxy = 2 * n * n / y, 2 * u * u / y ** 3, -2 * n * u / y ** 2
    # Hess_ij = d_i d_j l - G^k_ij d_k l
    return (lxx - (1 / y) * ly, lyy - (-1 / y) * ly, lxy - (-1 / y) * lx)


def main():
    # A. exact
    pts = [(Fr(0), Fr(1)), (Fr(-1, 2), Fr(7, 8)), (Fr(1, 3), Fr(2)), (Fr(2, 5), Fr(1, 7)), (Fr(-3), Fr(5, 2)),
           (Fr(1, 2), Fr(9, 10)), (Fr(7, 11), Fr(13, 4)), (Fr(-5, 6), Fr(1, 3)), (Fr(0), Fr(1, 100)),
           (Fr(11, 3), Fr(3)), (Fr(-1, 7), Fr(6, 5)), (Fr(2), Fr(1, 2))]
    vecs = [(m, n) for m in range(-3, 4) for n in range(-3, 4) if (m, n) != (0, 0)][:40]
    for (x, y) in pts:
        for (m, n) in vecs:
            hxx, hyy, hxy = hess_cov(Fr(m), Fr(n), x, y)
            L = length(Fr(m), Fr(n), x, y)
            assert hxx == L / y ** 2 and hyy == L / y ** 2 and hxy == 0
    # A. finite differences
    h = 1e-4
    for (x, y) in [(0.0, 1.0), (0.3, 1.2), (-0.45, 0.95), (1.7, 0.4), (0.1, 3.0), (-2.2, 1.5)]:
        for (m, n) in [(1, 0), (0, 1), (1, 1), (2, -3), (-1, 2)]:
            f = lambda a, b: length(m, n, a, b)
            fx = (f(x + h, y) - f(x - h, y)) / (2 * h)
            fy = (f(x, y + h) - f(x, y - h)) / (2 * h)
            fxx = (f(x + h, y) - 2 * f(x, y) + f(x - h, y)) / h ** 2
            fyy = (f(x, y + h) - 2 * f(x, y) + f(x, y - h)) / h ** 2
            fxy = (f(x + h, y + h) - f(x + h, y - h) - f(x - h, y + h) + f(x - h, y - h)) / (4 * h * h)
            Hxx, Hyy, Hxy = fxx - fy / y, fyy + fy / y, fxy + fx / y
            ref = f(x, y) / y ** 2
            assert abs(Hxx / ref - 1) < 1e-6 and abs(Hyy / ref - 1) < 1e-6 and abs(Hxy / ref) < 1e-6
    print("A ok: Hess l = l g exactly (480 rational cases) and by finite differences (30 cases)")

    # B. gradients at i and rho
    gi = [grad(1, 0, 0.0, 1.0), grad(0, 1, 0.0, 1.0)]
    assert gi == [(0.0, -1.0), (0.0, 1.0)]
    s3 = math.sqrt(3)
    xr, yr = -0.5, s3 / 2
    gr = [grad(1, 0, xr, yr), grad(0, 1, xr, yr), grad(1, 1, xr, yr)]
    want = [(0.0, -4 / 3), (-2 / s3, 2 / 3), (2 / s3, 2 / 3)]
    for a, b in zip(gr, want):
        assert abs(a[0] - b[0]) < 1e-12 and abs(a[1] - b[1]) < 1e-12
    for g in (gi, gr):
        assert abs(sum(v[0] for v in g)) < 1e-12 and abs(sum(v[1] for v in g)) < 1e-12

    def rank(vs):
        if all(abs(v[0]) < 1e-12 and abs(v[1]) < 1e-12 for v in vs):
            return 0
        return 2 if any(abs(a[0] * b[1] - a[1] * b[0]) > 1e-9 for a in vs for b in vs) else 1
    assert rank(gi) == 1 and rank(gr) == 2
    print("B ok: at i gradients (0,-1), (0,1): sum 0, rank 1 (index 1); at rho three gradients, sum 0, rank 2")

    # C. ties
    assert len(shortest(0.0, 1.0)) == 4
    assert sorted(shortest(-0.5, s3 / 2)) == sorted([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)])
    rnd = random.Random(45)
    for _ in range(200):
        while True:
            x, y = rnd.uniform(-0.499, 0.499), rnd.uniform(0.87, 4.0)
            if x * x + y * y > 1.001:
                break
        assert sorted(shortest(x, y)) == [(-1, 0), (1, 0)]
    for _ in range(50):
        x = rnd.uniform(-0.499, 0.499)
        if abs(x) < 1e-3:
            continue
        y = math.sqrt(1 - x * x)
        assert len(shortest(x, y, tol=1e-10)) == 4
    print("C ok: ties 4 at i, 6 at rho, 2 in the interior, 4 on the open arc")

    # D. geodesics
    def hdist(z, w):
        return math.acosh(1 + abs(z - w) ** 2 / (2 * z.imag * w.imag))
    sstar = math.atanh(0.5)
    for k in range(-200, 201):
        s = 2 * k / 200
        z = complex(0, math.exp(s))
        assert abs(sys_brute(z.real, z.imag) - math.exp(-abs(s))) < 1e-12
        assert abs(hdist(1j, z) - abs(s)) < 1e-9
        t = sstar * k / 200
        w = complex(math.tanh(t), 1 / math.cosh(t))
        assert abs(abs(w) - 1) < 1e-14
        assert abs(sys_brute(w.real, w.imag) - math.cosh(t)) < 1e-12
        assert abs(hdist(1j, w) - abs(t)) < 1e-9
    print("D ok: sys(up s) = e^-|s|, sys(arc s) = cosh s, both at hyperbolic distance |s| from i")

    # E. the arc meets rho + 1
    assert abs(sstar - math.log(3) / 2) < 1e-15
    w = complex(math.tanh(sstar), 1 / math.cosh(sstar))
    assert abs(w - complex(0.5, s3 / 2)) < 1e-15
    assert abs(math.cosh(sstar) - 2 / s3) < 1e-15
    assert abs(hdist(1j, complex(-0.5, s3 / 2)) - math.log(3) / 2) < 1e-12
    print(f"E ok: arc(s*) = rho + 1 at s* = (log 3)/2 = {sstar:.15f}; sys = 2/sqrt3 = {2 / s3:.15f}")

    # F. saddle shape
    prev_arc, prev_up = 1.0, 1.0
    for k in range(1, 101):
        t = sstar * k / 100
        a = sys_brute(math.tanh(t), 1 / math.cosh(t))
        u = sys_brute(0.0, math.exp(t))
        d = sys_brute(0.0, math.exp(-t))
        assert a > prev_arc and u < prev_up and abs(u - d) < 1e-15
        prev_arc, prev_up = a, u
    print("F ok: along the arc sys rises from 1, along the axis it falls from 1: a saddle at i")


if __name__ == "__main__":
    main()
