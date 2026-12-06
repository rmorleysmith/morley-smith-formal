r"""S46 stage 6(b): from the cusp. Gradient flow lines of det'Delta and of E*(., 2) on the modular curve, the reflection
lines, the Morse-Smale picture, and the genus-2 reflection locus.

Functions (both SL(2, Z)-invariant on the upper half-plane, tau = x + iy):
  u(tau) = log(y^6 |Delta(tau)|)  (12 log det'Delta up to a constant; Delta = q prod (1 - q^n)^24, q = e^{2 pi i tau}),
           with gradient d_x u - i d_y u = 2 pi i E2hat, E2hat = E2 - 3/(pi y) (E2 = 1 - 24 sum sigma_1(n) q^n);
  E(tau) = E*(tau, 2) = sum_{(c, d) != 0} y^2/|c tau + d|^4, in closed form at s = 2 (K_{3/2} is elementary):
           E = (pi^4/45) y^2 + pi zeta(3)/y + sum_m 4 pi^2 m sigma_{-3}(m) e^{-2 pi m y} (1 + 1/(2 pi m y)) cos(2 pi m x).
The hyperbolic gradient y^2 grad f is a positive multiple of the Euclidean one, so flow lines are traced with the
Euclidean gradient at unit hyperbolic speed (RK4, step 0.01) and reduced to the fundamental domain after every step
(the flow commutes with SL(2, Z)). Double precision throughout.

Asserts:
A. The closed form of E*(., 2) against the general Fourier expansion of systole_epstein.py (1e-12 relative) and the
   lattice sum over the box 400 (tail ~ pi/400^2: 1e-4 relative); both gradients against central differences (1e-7).
B. The reflection lines (the numerical shadow of Schottky/ReflectionLines.lean): d_x u = d_x E = 0 on x = 0 and x = -1/2, and
   the radial derivative is 0 on |tau| = 1 (to 1e-12 of |grad|, at 12 points per line). Off the lines the normal
   derivative is not 0.
C. Critical points: grad u = grad E = 0 at i and rho (1e-12). Hessians: u has a maximum at rho (scalar Hessian, both
   eigenvalues equal) and a saddle at i; E has a minimum at rho and a saddle at i. The eigenvalue equations fix the
   scalar Hessians at rho (-3/y^2 = -4 for u, E*(rho, 2)/y^2 for E) and the trace of Hess u (-6/y^2), to 1e-4.
D. Flows from 200 random starts in the fundamental domain: every ascending line of u ends at rho, every descending one
   reaches the cusp (y > 12, where d_y u < 0); every descending line of E ends at rho, every ascending one reaches the
   cusp.
E. Separatrices: the ascending line of u from x = 0, y = 3 stays on x = 0 and ends at i (the stable manifold of the
   saddle); from a point of the arc it stays on |tau| = 1 (to 1e-5, the RK4 error, outside the 0.01-disc about rho,
   where the unit-speed field is singular) and ends at rho (the unstable manifold); a start at
   x = 1e-6, y = 3 passes within 0.02 of i (two steps) and then follows the arc to rho. The line x = -1/2 is a flow line (from the
   cusp to rho) but not a separatrix: starts at x = -1/2 + 1e-6 end at rho and stay far from i. A generic flow line
   is not a geodesic: the line from 0.2 + 3i to rho + 1 leaves the geodesic through its ends by more than 0.1.
F. Morse counts. On the compactified coarse curve (a sphere) the critical points are rho (maximum) and the cusp
   (minimum): 1 + 1 = 2 = chi(S^2); i is a regular point there (a saddle upstairs with stabiliser of order 2 acting by
   -1: f = f(i) + a Re(v^2) is linear in the coarse coordinate w = v^2). On the orbifold, weighted by 1/|Stab| in
   PSL(2, Z): 1/3 - 1/2 + 1 = 5/6 = chi_orb(PSL(2, Z) \ H) + 1 = -area/(2 pi) + 1, area = pi/3 (exact).
G. Genus 2: f(Z) = det(Y)^4 |Theta_E8(Z)|^2 (Sp(4, Z)-invariant). At diag(tau1, tau2) the derivative in the coupling
   z12 vanishes (the reflection Z -> DZD of Schottky/ProductLocusReflection.lean) while the diagonal derivatives do not; at
   diag(i, i) all six real derivatives vanish (a forced critical point: the stabiliser has no fixed tangent vector).
"""
import cmath
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from systole_epstein import Ef, E_direct  # noqa: E402
from schottky_theta import f4_f8, R_for  # noqa: E402

PI = math.pi
ZETA3 = 1.2020569031595942
RHO = complex(-0.5, math.sqrt(3) / 2)
I = 1j


def sigma(m, a):
    return sum(d ** a for d in range(1, m + 1) if m % d == 0)


SIG3 = [0.0] + [sigma(m, -3) for m in range(1, 80)]
SIG1 = [0] + [sigma(m, 1) for m in range(1, 200)]


# ------------------------------------------------------------------------------------------------ the two functions
def E2(x, y):
    """E*(tau, 2) and its gradient (d_x, d_y)."""
    val = PI ** 4 / 45 * y * y + PI * ZETA3 / y
    dx = 0.0
    dy = 2 * PI ** 4 / 45 * y - PI * ZETA3 / (y * y)
    m = 1
    while 2 * PI * m * y < 45:
        c = 2 * PI * m
        e = math.exp(-c * y)
        A = 4 * PI * PI * m * SIG3[m]
        am = A * e * (1 + 1 / (c * y))
        dam = -A * e * (c + 1 / y + 1 / (c * y * y))
        val += am * math.cos(c * x)
        dx -= am * c * math.sin(c * x)
        dy += dam * math.cos(c * x)
        m += 1
    return val, dx, dy


def U(x, y):
    """u = log(y^6 |Delta|) and its gradient: d_x u - i d_y u = 2 pi i (E2(tau) - 3/(pi y))."""
    q = cmath.exp(2j * PI * complex(x, y))
    s = 0.0
    e2 = 1.0 + 0j
    qn = q
    n = 1
    while abs(qn) > 1e-18:
        s += math.log(abs(1 - qn))
        e2 -= 24 * SIG1[n] * qn
        qn *= q
        n += 1
    val = 6 * math.log(y) - 2 * PI * y + 24 * s
    w = 2j * PI * (e2 - 3 / (PI * y))
    return val, w.real, -w.imag


def reduce(z):
    """Reduce to the standard fundamental domain |x| <= 1/2, |z| >= 1."""
    for _ in range(100):
        z = complex(z.real - round(z.real), z.imag)
        if abs(z) < 1 - 1e-15:
            z = -1 / z
        else:
            return z
    raise RuntimeError("reduction did not terminate")


def flow(F, z, sign, dt=0.01, steps=6000, stop_y=12.0, reduce_steps=True):
    """Unit-speed hyperbolic gradient flow of sign*F from z (RK4). Stops at a critical point (backtracking on the
    value) or when y > stop_y. Returns the end point and the path (reduced)."""
    def vel(w):
        _, gx, gy = F(w.real, w.imag)
        nrm = math.hypot(gx, gy)
        if nrm < 1e-300:
            return 0j
        return sign * w.imag * complex(gx, gy) / nrm

    path = [z]
    h = dt
    for _ in range(steps):
        if z.imag > stop_y:
            return z, path, "cusp"
        k1 = vel(z)
        k2 = vel(z + h / 2 * k1)
        k3 = vel(z + h / 2 * k2)
        k4 = vel(z + h * k3)
        z1 = z + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        if sign * F(z1.real, z1.imag)[0] <= sign * F(z.real, z.imag)[0]:
            h /= 2
            if h < 1e-10:
                return z, path, "critical"
            continue
        z = reduce(z1) if reduce_steps else z1
        path.append(z)
    return z, path, "steps"


def dist_rho(z):
    return min(abs(z - RHO), abs(z - (RHO + 1)))


# ---------------------------------------------------------------------------------------------------------------- A
def check_A():
    for (x, y) in ((0.0, 1.0), (-0.5, math.sqrt(3) / 2), (0.21, 1.37), (0.4, 2.3), (-0.13, 0.95)):
        v = E2(x, y)[0]
        assert abs(v - Ef(x, y, 2.0)) < 1e-12 * v, (x, y)
    for (x, y) in ((0.21, 1.37), (-0.5, math.sqrt(3) / 2)):
        v, vd = E2(x, y)[0], E_direct(x, y, 2.0, 400)
        assert abs(v - vd) < 1e-4 * v, (v, vd)
    h = 1e-5
    for F in (E2, U):
        for (x, y) in ((0.21, 1.37), (-0.31, 1.05), (0.05, 2.2)):
            _, gx, gy = F(x, y)
            nx = (F(x + h, y)[0] - F(x - h, y)[0]) / (2 * h)
            ny = (F(x, y + h)[0] - F(x, y - h)[0]) / (2 * h)
            assert abs(gx - nx) < 1e-7 * (1 + abs(gx)) and abs(gy - ny) < 1e-7 * (1 + abs(gy)), (F, x, y)
    print("A ok: E*(., 2) in closed form = the general Fourier expansion (1e-12) = the lattice sum (box 400, 1e-4); "
          "both gradients = central differences (1e-7)")


# ---------------------------------------------------------------------------------------------------------------- B
def check_B():
    worst = 0.0
    for F in (U, E2):
        for k in range(12):
            y = 1.05 + 0.25 * k
            for x in (0.0, -0.5):
                _, gx, gy = F(x, y)
                worst = max(worst, abs(gx) / math.hypot(gx, gy))
            th = PI / 2 + (PI / 6) * (k + 0.5) / 12           # the arc from i to rho
            z = cmath.exp(1j * th)
            _, gx, gy = F(z.real, z.imag)
            radial = gx * z.real + gy * z.imag
            worst = max(worst, abs(radial) / math.hypot(gx, gy))
        # off the lines the normal derivative is not zero
        _, gx, _ = F(0.2, 1.3)
        assert abs(gx) > 1e-3
    assert worst < 1e-12, worst
    print(f"B ok: the normal derivative of u and of E*(., 2) vanishes on x = 0, x = -1/2 and |tau| = 1 "
          f"(worst ratio {worst:.1e} at 72 points); off the lines it does not")


# ---------------------------------------------------------------------------------------------------------------- C
def hessian(F, z, h=1e-4):
    x, y = z.real, z.imag
    f = lambda a, b: F(a, b)[0]  # noqa: E731
    fxx = (f(x + h, y) - 2 * f(x, y) + f(x - h, y)) / h ** 2
    fyy = (f(x, y + h) - 2 * f(x, y) + f(x, y - h)) / h ** 2
    fxy = (f(x + h, y + h) - f(x + h, y - h) - f(x - h, y + h) + f(x - h, y - h)) / (4 * h * h)
    tr, det = fxx + fyy, fxx * fyy - fxy * fxy
    disc = math.sqrt(max(tr * tr / 4 - det, 0.0))
    return tr / 2 - disc, tr / 2 + disc


def check_C():
    out = {}
    for name, F in (("u", U), ("E", E2)):
        for pname, p in (("i", I), ("rho", RHO)):
            _, gx, gy = F(p.real, p.imag)
            assert math.hypot(gx, gy) < 1e-12, (name, pname, gx, gy)
            out[(name, pname)] = hessian(F, p)
    lu_r, lu_i, le_r, le_i = out[("u", "rho")], out[("u", "i")], out[("E", "rho")], out[("E", "i")]
    assert lu_r[1] < 0 and abs(lu_r[0] - lu_r[1]) < 1e-4 * abs(lu_r[0])          # maximum, scalar Hessian
    assert lu_i[0] < 0 < lu_i[1]                                                  # saddle
    assert le_r[0] > 0 and abs(le_r[0] - le_r[1]) < 1e-4 * abs(le_r[0])          # minimum, scalar Hessian
    assert le_i[0] < 0 < le_i[1]                                                  # saddle
    # the eigenvalue equations fix the scalar Hessians at rho: Delta_E u = -6/y^2, Delta_E E* = s(s - 1) E*/y^2 (s = 2)
    y2 = RHO.imag ** 2
    assert abs(lu_r[0] + 3 / y2) < 1e-4 and abs(le_r[0] - E2(RHO.real, RHO.imag)[0] / y2) < 1e-4 * le_r[0]
    for (a, b), p in ((lu_i, I), (lu_r, RHO)):
        assert abs(a + b + 6 / p.imag ** 2) < 1e-4                                 # trace of Hess u
    print(f"C ok: grad = 0 at i and rho for u and E; Hess u(rho) = {lu_r[0]:.4f} (x2, maximum), "
          f"Hess u(i) = ({lu_i[0]:.4f}, {lu_i[1]:.4f}) (saddle); Hess E(rho) = {le_r[0]:.4f} (x2, minimum), "
          f"Hess E(i) = ({le_i[0]:.4f}, {le_i[1]:.4f}) (saddle)")


# ---------------------------------------------------------------------------------------------------------------- D
def random_start(r):
    while True:
        x, y = r.uniform(-0.5, 0.5), r.uniform(0.87, 3.0)
        if x * x + y * y > 1.0:
            return complex(x, y)


def check_D():
    r = random.Random(46)
    starts = [random_start(r) for _ in range(200)]
    tally = {}
    for name, F, up_end in (("u", U, "rho"), ("E", E2, "cusp")):
        for z0 in starts:
            for sign in (1, -1):
                z, _, how = flow(F, z0, sign)
                if how == "critical":
                    assert dist_rho(z) < 1e-4, (name, z0, sign, z)
                    end = "rho"
                else:
                    assert how == "cusp", (name, z0, sign, how, z)
                    _, _, gy = F(z.real, z.imag)
                    assert sign * gy > 0 and (gy < 0 if name == "u" else gy > 0), (name, z, gy)
                    end = "cusp"
                expect = up_end if sign == 1 else ("cusp" if up_end == "rho" else "rho")
                assert end == expect, (name, z0, sign, end)
                tally[(name, sign, end)] = tally.get((name, sign, end), 0) + 1
    print(f"D ok: 200 random starts: ascending u -> rho {tally[('u', 1, 'rho')]}, descending u -> cusp "
          f"{tally[('u', -1, 'cusp')]}; descending E -> rho {tally[('E', -1, 'rho')]}, ascending E -> cusp "
          f"{tally[('E', 1, 'cusp')]}")


# ---------------------------------------------------------------------------------------------------------------- E
def check_E():
    # the stable manifold of the saddle i: x = 0 above i
    z, path, how = flow(U, complex(0.0, 3.0), 1)
    assert how == "critical" and abs(z - I) < 1e-4, (z, how)
    assert max(abs(w.real) for w in path) < 1e-14
    # the unstable manifold: the arc from i to rho
    z0 = cmath.exp(1j * (PI / 2 + 0.05))
    z, path, how = flow(U, z0, 1)
    assert how == "critical" and dist_rho(z) < 1e-4, (z, how)
    # off the circle by the RK4 error only, away from rho (where the unit-speed field is singular)
    dev_arc = max(abs(abs(w) - 1) for w in path if dist_rho(w) > 1e-2)
    assert dev_arc < 1e-5, dev_arc
    # just off the stable manifold: down to i, then along the arc to rho
    z, path, how = flow(U, complex(1e-6, 3.0), 1)
    dmin_i = min(abs(w - I) for w in path)
    assert how == "critical" and dist_rho(z) < 1e-4 and dmin_i < 2e-2, (z, dmin_i)   # step 0.01
    # x = -1/2: a flow line from the cusp to rho, not a separatrix
    z, path, how = flow(U, complex(-0.5, 3.0), 1)
    assert how == "critical" and dist_rho(z) < 1e-4
    assert max(min(abs(w.real + 0.5), abs(w.real - 0.5)) for w in path if dist_rho(w) > 1e-2) < 1e-14
    z, path, how = flow(U, complex(-0.5 + 1e-6, 3.0), 1)
    dmin_i2 = min(abs(w - I) for w in path)
    assert how == "critical" and dist_rho(z) < 1e-4 and dmin_i2 > 0.3, dmin_i2
    # a generic flow line from high up to rho + 1 is not a geodesic (unreduced path; the geodesic through its two ends is
    # the circle centred on the real axis at c)
    z0 = complex(0.2, 3.0)
    z, path, how = flow(U, z0, 1, reduce_steps=False)
    assert how == "critical" and abs(z - (RHO + 1)) < 1e-4, z
    c = (abs(z0) ** 2 - abs(z) ** 2) / (2 * (z0.real - z.real))
    r = abs(z0 - c)
    geo_dev = max(abs(abs(w - c) - r) for w in path)
    assert geo_dev > 0.1, geo_dev
    # the same picture for -E
    z, path, how = flow(E2, complex(0.0, 3.0), -1)
    assert how == "critical" and abs(z - I) < 1e-4 and max(abs(w.real) for w in path) < 1e-14
    z, path, how = flow(E2, complex(1e-6, 3.0), -1)
    assert how == "critical" and dist_rho(z) < 1e-4 and min(abs(w - I) for w in path) < 2e-2
    print(f"E ok: x = 0 (above i) flows into the saddle i; the arc flows from i to rho (off the circle {dev_arc:.0e}); "
          f"a start 1e-6 off x = 0 passes {dmin_i:.1e} from i and ends at rho; x = -1/2 flows from the cusp to rho, and a "
          f"start 1e-6 off it stays {dmin_i2:.2f} from i: the separatrices are x = 0 and the arc, not x = -1/2 "
          f"(the same for -E*(., 2)); the flow line from 0.2 + 3i to rho + 1 leaves the geodesic through its ends by "
          f"{geo_dev:.2f}")


# ---------------------------------------------------------------------------------------------------------------- F
def check_F():
    from fractions import Fraction as Fr
    area = 2 * math.asin(0.5)                    # int_{-1/2}^{1/2} dx / sqrt(1 - x^2)
    assert abs(area - PI / 3) < 1e-15
    coarse = 1 + 1                                # rho (index 2) + cusp (index 0); i regular
    assert coarse == 2
    orb = Fr(1, 3) - Fr(1, 2) + 1                 # rho (Z/3), i (Z/2, index 1), cusp
    assert orb == Fr(-1, 6) + 1 and orb == Fr(5, 6)
    print("F ok: coarse sphere: rho (max) + cusp (min) = 2 = chi(S^2); orbifold: 1/3 - 1/2 + 1 = 5/6 = "
          "-area/(2 pi) + 1 with area = pi/3")


# ---------------------------------------------------------------------------------------------------------------- G
def fgen2(Z, R):
    f4, _ = f4_f8(Z, R)
    y11, y12, y22 = Z[0][0].imag, Z[0][1].imag, Z[1][1].imag
    return (y11 * y22 - y12 * y12) ** 4 * abs(f4) ** 2


def partials(Z0, R, h=1e-3):
    """The six real partial derivatives of fgen2 (Re, Im of z11, z12, z22), fourth-order central differences."""
    def shifted(j, k, t):
        Z = [row[:] for row in Z0]
        Z[j][k] += t
        if j != k:
            Z[k][j] += t
        return fgen2(Z, R)
    out = []
    for (j, k) in ((0, 0), (0, 1), (1, 1)):
        for d in (1, 1j):
            fp1, fm1 = shifted(j, k, h * d), shifted(j, k, -h * d)
            fp2, fm2 = shifted(j, k, 2 * h * d), shifted(j, k, -2 * h * d)
            out.append((-fp2 + 8 * fp1 - 8 * fm1 + fm2) / (12 * h))
    return out


def check_G():
    R = R_for(0.8)
    P = [[complex(0.17, 1.1), 0j], [0j, complex(-0.29, 0.93)]]
    d = partials(P, R)
    f0 = fgen2(P, R)
    coupling = max(abs(d[2]), abs(d[3]))
    diagonal = max(abs(d[0]), abs(d[1]), abs(d[4]), abs(d[5]))
    assert coupling < 1e-8 * f0 and diagonal > 1e-2 * f0, (coupling, diagonal, f0)
    Q = [[1j, 0j], [0j, 1j]]
    dq = partials(Q, R_for(1.0))
    fq = fgen2(Q, R_for(1.0))
    assert max(abs(t) for t in dq) < 1e-8 * fq, dq
    print(f"G ok: genus 2, f = det(Y)^4 |Theta_E8|^2: at diag(tau1, tau2) the coupling derivative is "
          f"{coupling / f0:.1e} of f (diagonal derivatives {diagonal / f0:.2f} of f); at diag(i, i) all six vanish "
          f"({max(abs(t) for t in dq) / fq:.1e} of f)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()


if __name__ == "__main__":
    main()
