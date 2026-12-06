"""S45 stage 8: the Epstein zeta function as the smooth systole.

Z(tau, s) = sum_{(m, n) != 0} l_{m,n}(tau)^(-s), l_{m,n}(tau) = |m + n tau|^2 / Im tau, is the real-analytic Eisenstein
series E*(tau, s) of this library (S27, Zeros/RealEisenstein.lean). Laplacian convention here: Delta = y^2 (d_x^2 + d_y^2)
(TauCeti's operator is -Delta). Standard library only; asserting.

A. (exact, hyper-dual numbers over Q) every length function has |grad l|^2 = y^2 (l_x^2 + l_y^2) = l^2 and Delta l = 2 l
   (the trace of Hess l = l g); hence Delta(phi o l) = phi''(l) l^2 + 2 phi'(l) l, and for phi = l^(-s):
   Delta(l^(-s)) = s (s - 1) l^(-s), checked exactly for s = 1..4 at 12 rational points and 6 vectors.
B. special functions: zeta by Euler-Maclaurin (zeta(2), zeta(4), zeta(1/2), Stieltjes gamma_0), K_nu by the trapezoid rule
   on int_0^oo e^(-x cosh t) cosh(nu t) dt (K_{1/2} exact, K_0(1), K_1(1)).
C. the Fourier expansion (Zeros/RealEisenstein.lean, completedEisenstein_fourier, divided by pi^(-s) Gamma(s))
     E*(z, s) = 2 zeta(2s) y^s + 2 sqrt(pi) Gamma(s - 1/2) zeta(2s - 1)/Gamma(s) y^(1-s)
                + 8 sqrt(y) pi^s/Gamma(s) sum_m m^(s-1/2) sigma_{1-2s}(m) K_{s-1/2}(2 pi m y) cos(2 pi m x)
   agrees with the direct lattice sum (box 200, s = 3, 4) to 1e-8 relative at 4 points.
D. the soft minimum: Z^(-1/s) < sys and Z^(-1/s) -> sys; sys^s Z -> number of shortest vectors: 2 (interior of the
   fundamental domain), 4 (i), 6 (rho), 4 (open arc |tau| = 1), 2 (line x = -1/2 above rho), at s = 80 to 1e-6.
E. the eigenvalue equation Delta Z = s (s - 1) Z by fourth-order finite differences, s = 1.5, 2, 3, 8 points, 1e-7 rel.
F. the forced critical points: grad Z = 0 at i and rho; at rho the Hessian is scalar, y^2 Hess = (1/2) s (s - 1) Z * id
   (forced by the order-3 rotation and the eigenvalue equation), so rho is a strict local minimum; at i, H_xy = 0 and
   y^2 H_xx < 0 < y^2 H_yy (a saddle) with trace s (s - 1) Z; on a grid of the fundamental domain (s = 1.5, 2, 3, 6) Z is
   minimal at rho and the relative hyperbolic gradient y |grad Z| / Z is bounded away from 0 outside discs of radius
   0.06 around i and rho (no other critical point; Betermin 2018 for s > 1).
G. Kronecker's first limit formula E*(tau, s) = pi/(s - 1) + 2 pi (gamma - log 2) - (pi/6) log(y^6 |Delta(tau)|) + O(s - 1)
   at 5 points (Richardson in s - 1, 1e-7); the completed Lambda(i, s) - 1/(s - 1) -> -0.89912030107... (S42 stage 4's
   constant, which is that of Lambda, not of E*); Delta log(y^6 |Delta|) = -6 (from Delta Z = s(s-1) Z at order (s-1)^0:
   Delta C = pi); its Hessian at rho is -3 * id (forced: a strict local maximum of y^6 |Delta|, i.e. of the determinant of
   the Laplacian det' = y |eta|^4 = (y^6 |Delta|)^(1/6), Osgood-Phillips-Sarnak), a saddle at i; y^6 |Delta| is maximal at
   rho on the grid; at the node Delta(q)/q -> 1 (|Delta/q - 1| <= 25 |q|).
H. the Mellin/Moebius question: Delta_z Theta_z(t) = d_t (t^2 d_t Theta_z(t)) for the theta function
   Theta_z(t) = sum exp(-pi t l(z)) (the Laplacian on moduli acts as a scaling operator in t; its Mellin symbol is
   s (s - 1), invariant under s -> 1 - s); Theta_z(1/t) = t Theta_z(t); Lambda(z, s) = Lambda(z, 1 - s) through the
   Fourier expansion (s = 0.3, 0.7); Riemann's split of the Mellin integral at t = 1 for Jacobi's theta on the imaginary
   axis (the fixed point of S is i); Theta_Z^2 = Theta_{Z^2} but Z_{Z^2}(2) = 4 zeta(2) G != (2 zeta(4))^2.
"""
import cmath
import math
import random
from fractions import Fraction as Fr
from functools import lru_cache

PI = math.pi
EULER = 0.57721566490153286061


# ---------------------------------------------------------------------------------------------------------- A
class HD:
    """Hyper-dual numbers a + b e1 + c e2 + d e1 e2 (e1^2 = e2^2 = 0) over Q: d of f(x + e1 + e2) is f''(x)."""

    def __init__(self, a, b=0, c=0, d=0):
        self.a, self.b, self.c, self.d = Fr(a), Fr(b), Fr(c), Fr(d)

    def __add__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return HD(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return HD(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __mul__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return HD(self.a * o.a, self.a * o.b + self.b * o.a, self.a * o.c + self.c * o.a,
                  self.a * o.d + self.b * o.c + self.c * o.b + self.d * o.a)

    __rmul__ = __mul__

    def inv(self):
        a = self.a
        return HD(1 / a, -self.b / a ** 2, -self.c / a ** 2, 2 * self.b * self.c / a ** 3 - self.d / a ** 2)

    def __truediv__(self, o):
        o = o if isinstance(o, HD) else HD(o)
        return self * o.inv()

    def __pow__(self, k):
        r = HD(1)
        base = self if k >= 0 else self.inv()
        for _ in range(abs(k)):
            r = r * base
        return r


def ell(m, n, x, y):
    u = m + n * x
    return (u * u + n * n * y * y) / y


def check_A():
    pts = [(Fr(0), Fr(1)), (Fr(-1, 2), Fr(7, 8)), (Fr(1, 3), Fr(2)), (Fr(2, 5), Fr(1, 7)), (Fr(-3), Fr(5, 2)),
           (Fr(1, 2), Fr(9, 10)), (Fr(7, 11), Fr(13, 4)), (Fr(-5, 6), Fr(1, 3)), (Fr(0), Fr(1, 100)),
           (Fr(11, 3), Fr(3)), (Fr(-1, 7), Fr(6, 5)), (Fr(2), Fr(1, 2))]
    vecs = [(1, 0), (0, 1), (1, 1), (2, -3), (-5, 7), (4, 6)]
    count = 0
    for (x, y) in pts:
        for (m, n) in vecs:
            # first and second derivatives along x and along y
            lx = ell(m, n, HD(x, 1, 1), HD(y))
            ly = ell(m, n, HD(x), HD(y, 1, 1))
            l0 = lx.a
            assert y * y * (lx.b ** 2 + ly.b ** 2) == l0 ** 2          # |grad l|^2 = l^2
            assert y * y * (lx.d + ly.d) == 2 * l0                      # Delta l = 2 l
            for s in (1, 2, 3, 4):
                fx = ell(m, n, HD(x, 1, 1), HD(y)) ** (-s)
                fy = ell(m, n, HD(x), HD(y, 1, 1)) ** (-s)
                assert y * y * (fx.d + fy.d) == s * (s - 1) * fx.a      # Delta l^-s = s(s-1) l^-s
                count += 1
    print(f"A ok: |grad l|^2 = l^2, Delta l = 2 l, Delta l^-s = s(s-1) l^-s exactly ({count} cases over Q)")


# ---------------------------------------------------------------------------------------------------------- B
BERN = [Fr(1, 6), Fr(-1, 30), Fr(1, 42), Fr(-1, 30), Fr(5, 66), Fr(-691, 2730), Fr(7, 6), Fr(-3617, 510)]


def zeta(sig, N=30):
    """Riemann zeta at real sig != 1 by Euler-Maclaurin (valid as the continuation for every real sig != 1)."""
    total = sum(n ** -sig for n in range(1, N)) + N ** (1 - sig) / (sig - 1) + 0.5 * N ** -sig
    poch = sig
    for k in range(1, len(BERN) + 1):
        total += float(BERN[k - 1]) / math.factorial(2 * k) * poch * N ** (-sig - 2 * k + 1)
        poch *= (sig + 2 * k - 1) * (sig + 2 * k)
    return total


@lru_cache(maxsize=None)
def besselK(nu, x):
    """K_nu(x) = int_0^oo exp(-x cosh t) cosh(nu t) dt (trapezoid rule; the integrand decays doubly exponentially)."""
    h = 1 / 32
    total = 0.5 * math.exp(-x)
    j = 1
    while True:
        t = j * h
        e = -x * math.cosh(t) + abs(nu) * t
        if e < -x - 60:
            break
        total += math.exp(-x * math.cosh(t)) * math.cosh(nu * t)
        j += 1
    return h * total


def check_B():
    assert abs(zeta(2) - PI ** 2 / 6) < 1e-14 and abs(zeta(4) - PI ** 4 / 90) < 1e-14
    assert abs(zeta(0.5) + 1.4603545088095868) < 1e-13
    for d in (1e-4, 1e-6):
        sg = 1 + d
        # zeta(s) = 1/(s - 1) + gamma_0 - gamma_1 (s - 1) + O((s - 1)^2); 1/(sg - 1), not 1/d: 1 + d is rounded
        assert abs(zeta(sg) - 1 / (sg - 1) - EULER - 0.0728158454836767 * (sg - 1)) < 1e-9
    for x in (0.3, 1.0, 4.0, 20.0):
        assert abs(besselK(0.5, x) - math.sqrt(PI / (2 * x)) * math.exp(-x)) < 1e-15 * math.exp(-x) * 10
    assert abs(besselK(0.0, 1.0) - 0.42102443824070834) < 1e-15
    assert abs(besselK(1.0, 1.0) - 0.60190723019723457) < 1e-15
    print("B ok: zeta by Euler-Maclaurin (zeta(2), zeta(4), zeta(1/2), gamma_0); K_nu (K_1/2 exact, K_0(1), K_1(1))")


# ---------------------------------------------------------------------------------------------------------- C
def sigma(m, a):
    return sum(d ** a for d in range(1, m + 1) if m % d == 0)


@lru_cache(maxsize=None)
def coeffs(y, s):
    """E*(x + iy, s) = c0 + sum_m a_m cos(2 pi m x)."""
    c0 = 2 * zeta(2 * s) * y ** s + 2 * math.sqrt(PI) * math.gamma(s - 0.5) * zeta(2 * s - 1) / math.gamma(s) * y ** (1 - s)
    pref = 8 * math.sqrt(y) * PI ** s / math.gamma(s)
    a = []
    m = 1
    while 2 * PI * m * y < 48:
        a.append(pref * m ** (s - 0.5) * sigma(m, 1 - 2 * s) * besselK(s - 0.5, 2 * PI * m * y))
        m += 1
    return c0, tuple(a)


def Ef(x, y, s):
    c0, a = coeffs(y, s)
    return c0 + sum(am * math.cos(2 * PI * (k + 1) * x) for k, am in enumerate(a))


def E_direct(x, y, s, N):
    tot = 0.0
    for c in range(-N, N + 1):
        for d in range(-N, N + 1):
            if c == 0 and d == 0:
                continue
            u = c * x + d
            tot += y ** s / (u * u + c * c * y * y) ** s
    return tot


def check_C():
    for (x, y) in ((0.0, 1.0), (-0.5, math.sqrt(3) / 2), (0.21, 1.37), (0.4, 2.3)):
        for s in (3.0, 4.0):
            ef, ed = Ef(x, y, s), E_direct(x, y, s, 200)
            assert abs(ef - ed) < 1e-8 * ed, (x, y, s, ef, ed)
    print("C ok: the Fourier expansion of E*(z, s) agrees with the lattice sum (box 200; s = 3, 4; 4 points) to 1e-8")


# ---------------------------------------------------------------------------------------------------------- D
def lengths(x, y, N):
    out = []
    for m in range(-N, N + 1):
        for n in range(-N, N + 1):
            if m or n:
                out.append(ell(m, n, x, y))
    return out


def check_D():
    th = 1.8
    cases = [((0.17, 1.31), 2), ((0.0, 1.0), 4), ((-0.5, math.sqrt(3) / 2), 6),
             ((math.cos(th), math.sin(th)), 4), ((-0.5, 1.4), 2)]
    for (x, y), count in cases:
        L = lengths(x, y, 12)
        sy = min(L)
        prev = None
        for s in (10.0, 20.0, 40.0, 80.0):
            Z = sum(l ** -s for l in L)
            soft = Z ** (-1 / s)
            assert soft < sy                                            # Z^(-1/s) < sys (at least two terms)
            ties = sy ** s * Z
            assert ties >= count - 1e-12
            if prev is not None:
                assert ties <= prev + 1e-12                             # decreasing towards the count
                assert abs(soft - sy) < abs(prev_soft - sy)              # Z^(-1/s) -> sys
            prev, prev_soft = ties, soft
        assert abs(ties - count) < 1e-6, (x, y, ties)
        assert abs(soft / sy - count ** (-1 / 80)) < 1e-8
    print("D ok: Z^(-1/s) < sys, Z^(-1/s) -> sys, and sys^s Z -> 2, 4 (i), 6 (rho), 4 (arc), 2 (x = -1/2) at s = 80")


# ---------------------------------------------------------------------------------------------------------- E, F
def d2(f, h):
    """Fourth-order second derivative of a function of one variable at 0."""
    return (-f(2 * h) + 16 * f(h) - 30 * f(0) + 16 * f(-h) - f(-2 * h)) / (12 * h * h)


def d1(f, h):
    return (-f(2 * h) + 8 * f(h) - 8 * f(-h) + f(-2 * h)) / (12 * h)


def hessian(F, x, y, h=1e-3):
    fxx = d2(lambda t: F(x + t, y), h)
    fyy = d2(lambda t: F(x, y + t), h)
    fxy = (F(x + h, y + h) - F(x + h, y - h) - F(x - h, y + h) + F(x - h, y - h)) / (4 * h * h)
    return fxx, fyy, fxy


def check_E():
    rnd = random.Random(8)
    pts = [(rnd.uniform(-0.5, 0.5), rnd.uniform(0.7, 2.0)) for _ in range(8)]
    for s in (1.5, 2.0, 3.0):
        for (x, y) in pts:
            fxx, fyy, _ = hessian(lambda u, v: Ef(u, v, s), x, y)
            Z = Ef(x, y, s)
            assert abs(y * y * (fxx + fyy) - s * (s - 1) * Z) < 1e-7 * Z, (s, x, y)
    print("E ok: y^2 (Z_xx + Z_yy) = s(s - 1) Z by finite differences (s = 1.5, 2, 3; 8 points; 1e-7 relative)")


def check_F():
    yr = math.sqrt(3) / 2
    for s in (1.5, 2.0, 3.0, 6.0):
        F = lambda u, v: Ef(u, v, s)
        for (x, y) in ((0.0, 1.0), (-0.5, yr)):
            gx, gy = d1(lambda t: F(x + t, y), 1e-3), d1(lambda t: F(x, y + t), 1e-3)
            Z = F(x, y)
            assert abs(gx) < 1e-9 * Z and abs(gy) < 1e-9 * Z, (s, x, y, gx, gy)
        # rho: scalar Hessian fixed by the eigenvalue equation
        Zr = F(-0.5, yr)
        hxx, hyy, hxy = hessian(F, -0.5, yr)
        target = 0.5 * s * (s - 1) * Zr
        assert abs(yr * yr * hxx - target) < 1e-6 * Zr and abs(yr * yr * hyy - target) < 1e-6 * Zr
        assert abs(hxy) < 1e-6 * Zr and target > 0
        # i: a saddle
        Zi = F(0.0, 1.0)
        hxx, hyy, hxy = hessian(F, 0.0, 1.0)
        assert hxx < 0 < hyy and abs(hxy) < 1e-6 * Zi and abs(hxx + hyy - s * (s - 1) * Zi) < 1e-6 * Zi
        # the grid on the half fundamental domain -1/2 <= x <= 0, |tau| >= 1, y <= 2.5
        hy = 1e-4
        best = Zr
        gmin = float("inf")
        for i in range(26):
            x = -0.5 + 0.02 * i
            for j in range(86, 251):
                y = 0.01 * j
                if x * x + y * y < 1:
                    continue
                Z = F(x, y)
                assert Z >= Zr - 1e-12 * Zr                             # the minimum is at rho
                if abs(complex(x, y) - 1j) < 0.06 or abs(complex(x, y) - complex(-0.5, yr)) < 0.06:
                    continue
                c0, a = coeffs(y, s)
                gx = -sum(am * 2 * PI * (k + 1) * math.sin(2 * PI * (k + 1) * x) for k, am in enumerate(a))
                gy = (F(x, y + hy) - F(x, y - hy)) / (2 * hy)
                gmin = min(gmin, y * math.hypot(gx, gy) / Z)
        assert Zr < Zi and gmin > 1e-3, (s, gmin)
        print(f"F ok (s = {s}): grad Z = 0 at i and rho; y^2 Hess Z(rho) = {target:.6f} * id = (1/2)s(s-1)Z(rho) "
              f"(strict minimum); i a saddle; grid: min at rho, relative gradient >= {gmin:.4f} elsewhere")


# ---------------------------------------------------------------------------------------------------------- G
def log_y6_delta(x, y):
    q = cmath.exp(2j * PI * complex(x, y))
    s = 0.0
    qn = q
    while abs(qn) > 1e-18:
        s += math.log(abs(1 - qn))
        qn *= q
    return 6 * math.log(y) - 2 * PI * y + 24 * s


def check_G():
    def const(x, y, eps):
        s = 1 + eps
        return Ef(x, y, s) - PI / (s - 1)
    for (x, y) in ((0.0, 1.0), (-0.5, math.sqrt(3) / 2), (0.21, 1.37), (0.4, 2.3), (0.1, 0.9)):
        e = 2e-4
        rich = 2 * const(x, y, e / 2) - const(x, y, e)
        kron = 2 * PI * (EULER - math.log(2)) - PI / 6 * log_y6_delta(x, y)
        assert abs(rich - kron) < 1e-7, (x, y, rich, kron)
    # S42 stage 4: the constant of the completed Lambda(i, s) = pi^-s Gamma(s) E*(i, s)
    def lam_const(eps):
        s = 1 + eps
        return PI ** -s * math.gamma(s) * Ef(0.0, 1.0, s) - 1 / (s - 1)
    rich = 2 * lam_const(1e-4) - lam_const(2e-4)
    assert abs(rich - (-0.8991203010720860017)) < 1e-7, rich
    # Delta log(y^6 |Delta|) = -6; the Hessian at rho is -3 id (forced); i is a saddle
    rnd = random.Random(9)
    for _ in range(8):
        x, y = rnd.uniform(-0.5, 0.5), rnd.uniform(0.7, 2.0)
        fxx, fyy, _ = hessian(log_y6_delta, x, y)
        assert abs(y * y * (fxx + fyy) + 6) < 1e-6
    yr = math.sqrt(3) / 2
    hxx, hyy, hxy = hessian(log_y6_delta, -0.5, yr)
    assert abs(yr * yr * hxx + 3) < 1e-6 and abs(yr * yr * hyy + 3) < 1e-6 and abs(hxy) < 1e-6
    hxx, hyy, hxy = hessian(log_y6_delta, 0.0, 1.0)
    assert hyy < 0 < hxx and abs(hxy) < 1e-6
    # the maximum of y^6 |Delta| (the determinant of the Laplacian, Osgood-Phillips-Sarnak) on the grid
    vr = log_y6_delta(-0.5, yr)
    for i in range(26):
        x = -0.5 + 0.02 * i
        for j in range(86, 401):
            y = 0.01 * j
            if x * x + y * y >= 1:
                assert log_y6_delta(x, y) <= vr + 1e-12
    det_rho = math.exp(vr / 6)
    det_i = math.exp(log_y6_delta(0.0, 1.0) / 6)
    # the node: Delta(q)/q -> 1
    for y in (2.0, 4.0, 8.0):
        q = math.exp(-2 * PI * y)
        ratio = math.exp(log_y6_delta(0.0, y) - 6 * math.log(y) + 2 * PI * y)
        assert abs(ratio - 1) <= 25 * q
    print("G ok: Kronecker E* = pi/(s-1) + 2pi(gamma - log 2) - (pi/6) log(y^6|Delta|) + O(s-1) at 5 points (1e-7);")
    print("      Lambda(i, s) - 1/(s-1) -> -0.8991203011 (S42); Delta log(y^6|Delta|) = -6; Hess at rho = -3 id (max),")
    print(f"      saddle at i; det' = (y^6|Delta|)^(1/6): {det_rho:.10f} at rho > {det_i:.10f} at i, maximal at rho on the")
    print("      grid; Delta(q)/q -> 1 at the node")


# ---------------------------------------------------------------------------------------------------------- H
def theta(x, y, t, N=14):
    tot = 0.0
    for m in range(-N, N + 1):
        for n in range(-N, N + 1):
            tot += math.exp(-PI * t * ell(m, n, x, y))
    return tot


def xi(w):
    """Riemann's completed xi(w) = pi^(-w/2) Gamma(w/2) zeta(w) for real w != 0, 1."""
    return PI ** (-w / 2) * math.gamma(w / 2) * zeta(w)


def Lam(x, y, s):
    """The completed Eisenstein series through its Fourier expansion (Zeros/RealEisenstein.lean, completedEisenstein_fourier)."""
    c0 = 2 * xi(2 * s) * y ** s + 2 * xi(2 * s - 1) * y ** (1 - s)
    tot = c0
    m = 1
    while 2 * PI * m * y < 48:
        tot += 8 * math.sqrt(y) * m ** (s - 0.5) * sigma(m, 1 - 2 * s) * besselK(s - 0.5, 2 * PI * m * y) * \
            math.cos(2 * PI * m * x)
        m += 1
    return tot


def check_H():
    # the Laplacian on moduli acts on theta as the scaling operator d_t t^2 d_t
    for (x, y, t) in ((0.3, 1.1, 0.8), (-0.2, 0.9, 1.5), (0.45, 1.6, 1.0)):
        fxx, fyy, _ = hessian(lambda u, v: theta(u, v, t), x, y)
        lhs = y * y * (fxx + fyy)
        g = lambda tt: theta(x, y, tt)
        rhs = t * t * d2(lambda e: g(t + e), 1e-3) + 2 * t * d1(lambda e: g(t + e), 1e-3)
        assert abs(lhs - rhs) < 1e-7 * abs(theta(x, y, t)), (x, y, t, lhs, rhs)
        assert abs(theta(x, y, 1 / t) - t * theta(x, y, t)) < 1e-12 * theta(x, y, 1 / t)
    # the functional equation term by term
    for (x, y) in ((0.0, 1.0), (0.21, 1.37), (-0.4, 0.95)):
        a, b = Lam(x, y, 0.3), Lam(x, y, 0.7)
        assert abs(a - b) < 1e-10 * abs(a), (x, y, a, b)
    # Riemann's split at t = 1 (the fixed point i of S on the imaginary axis tau = it)
    def jac(t):
        return sum(math.exp(-PI * n * n * t) for n in range(1, 40))   # (theta(it) - 1)/2
    for s in (0.3, 0.75, 2.5):
        # int_1^oo jac(t) (t^(s/2) + t^((1-s)/2)) dt/t, with t = e^u, Simpson's rule on [0, 3.5]
        # (the trapezoid rule fails here: its endpoint error O(h^2) was 5e-6 at h = 1/64)
        n, U = 1792, 3.5
        h = U / n
        f = [jac(math.exp(k * h)) * (math.exp(k * h * s / 2) + math.exp(k * h * (1 - s) / 2)) for k in range(n + 1)]
        tot = (f[0] + f[-1] + 4 * sum(f[1:-1:2]) + 2 * sum(f[2:-1:2])) / 3
        riemann = 1 / (s * (s - 1)) + h * tot
        assert abs(riemann - xi(s)) < 1e-10, (s, riemann, xi(s))
    # theta of a direct sum is the product; Epstein zeta of a direct sum is not
    for t in (0.5, 1.0, 2.0):
        th1 = sum(math.exp(-PI * n * n * t) for n in range(-30, 31))
        th2 = sum(math.exp(-PI * (m * m + n * n) * t) for m in range(-30, 31) for n in range(-30, 31))
        assert abs(th1 * th1 - th2) < 1e-13 * th2
    G = 0.0
    N = 20000
    partial = [0.0]
    for k in range(N + 1):
        partial.append(partial[-1] + (-1) ** k / (2 * k + 1) ** 2)
    G = 0.5 * (partial[-1] + partial[-2])
    assert abs(G - 0.915965594177219015) < 1e-12
    Z2 = Ef(0.0, 1.0, 2.0)
    assert abs(Z2 - 4 * zeta(2) * G) < 1e-10 * Z2
    assert abs(Z2 - (2 * zeta(4)) ** 2) > 1
    print("H ok: Delta_z Theta_z(t) = d_t(t^2 d_t Theta_z(t)); Theta_z(1/t) = t Theta_z(t); Lambda(z, 0.3) = Lambda(z, 0.7)")
    print("      term by term; Riemann's split at t = 1 gives xi(s) (s = 0.3, 0.75, 2.5); Theta_Z^2 = Theta_{Z^2} but")
    print(f"      Z_(Z^2)(2) = 4 zeta(2) G = {Z2:.10f} != (2 zeta(4))^2 = {(2 * zeta(4)) ** 2:.10f}")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    check_H()


if __name__ == "__main__":
    main()
