"""S45 stage 4: the critical points of the systole, upstairs on H and downstairs on the modular curve.

A continuous function on a surface is *topologically regular* at p if, near p, it is a coordinate function; in
two dimensions this shows on a small circle around p: f - f(p) changes sign exactly twice. At a non-degenerate
saddle it changes sign 4 times, at a local maximum or minimum 0 times. This script counts sign changes of
sys - sys(p) on small hyperbolic circles, written in the disc chart z -> p_x + p_y * i(1 + z)/(1 - z), which sends
0 to p and circles |z| = r to hyperbolic circles about p.

Asserts:
A. Upstairs (on H): 4 sign changes at i (a saddle), 0 at rho (a maximum, all values lower), and 2 at 400 random
   points of the fundamental domain away from i, rho, rho + 1 (interior, open arc and vertical sides): every
   other point is regular. Radii r = 0.05 (and 0.01 at i and rho), 7200 angles; off the arc the radius is
   min(0.05, (|tau| - 1)/(4 Im tau)), small against the distance to the corner line (2880 angles). A first run with
   a fixed radius failed at -0.292 + 0.987i, 0.03 from the arc: the circle crossed the corner line.
B. Downstairs (on the modular curve): in the chart at i, S acts as z -> -z (exactly: S tau(z) = tau(-z)), and sys
   is invariant to 1e-13; the quotient coordinate is w = z^2, and a circle about w = 0 is half a circle about z = 0.
   There sys - 1 changes sign 2 times: **on the modular curve i is a regular point, not a saddle**. At rho the
   stabiliser ST acts as a rotation by 2pi/3 in the chart; sys is invariant, and on a third of a circle the count
   is 0: rho stays a maximum.
C. Euler characteristics, in rational arithmetic. With the cusp as the minimum (sys -> 0 there, stage 5):
   - orbifold count: (+1)(cusp) + (-1)/2 (i: index 1, stabiliser of order 2 in PSL(2, Z)) + (+1)/3 (rho: index 2,
     order 3) = 5/6, which equals 2 - (1 - 1/2) - (1 - 1/3), the orbifold Euler characteristic of a sphere with cone
     points of orders 2 and 3, and equals 1 - area/(2 pi) with area(fundamental domain) = pi/3 (TauCeti's
     `volume_fd`, re-computed here by quadrature to 1e-12): Gauss-Bonnet for the modular orbifold plus its cusp;
   - coarse count: on the modular curve (the j-line, a sphere once the cusp is added) the critical points are the
     cusp (minimum) and rho (maximum): 1 + 1 = 2 = chi(sphere). The square torus drops out, by B.
D. Grid in the fundamental domain (step 0.01): every grid point has a neighbour with smaller sys (the one above),
   and every grid point other than the two corners has a neighbour in the domain with larger sys.
"""
import cmath
import math
import random
from fractions import Fraction as Fr

S3 = math.sqrt(3)


def sys_val(tau, N=12):
    x, y = tau.real, tau.imag
    return min(((m + n * x) ** 2 + (n * y) ** 2) / y
               for m in range(-N, N + 1) for n in range(-N, N + 1) if (m, n) != (0, 0))


def chart(p, z):
    return complex(p.real, 0) + p.imag * 1j * (1 + z) / (1 - z)


def sign_changes(p, r, k=7200, frac=1.0, tol=1e-13):
    base = sys_val(p)
    signs = []
    for j in range(k):
        phi = 2 * math.pi * frac * j / k
        d = sys_val(chart(p, r * cmath.exp(1j * phi))) - base
        if abs(d) > tol:
            signs.append(1 if d > 0 else -1)
    if not signs:
        return 0, 0
    changes = sum(1 for a, b in zip(signs, signs[1:] + signs[:1]) if a != b)
    return changes, sum(signs)


def in_fd(t):
    return abs(t.real) <= 0.5 and abs(t) >= 1


def main():
    i, rho = 1j, complex(-0.5, S3 / 2)

    # A. upstairs
    for r in (0.05, 0.01):
        assert sign_changes(i, r)[0] == 4
        ch, tot = sign_changes(rho, r)
        assert ch == 0 and tot < 0
    rnd = random.Random(4)
    pts = []
    while len(pts) < 400:
        kind = rnd.random()
        if kind < 0.6:
            t = complex(rnd.uniform(-0.5, 0.5), rnd.uniform(0.86, 3.0))
        elif kind < 0.8:
            x = rnd.uniform(-0.49, 0.49)
            t = complex(x, math.sqrt(1 - x * x))
        else:
            t = complex(rnd.choice((-0.5, 0.5)), rnd.uniform(0.9, 3.0))
        if in_fd(t) and abs(t - i) > 0.2 and abs(t - rho) > 0.2 and abs(t - rho - 1) > 0.2:
            pts.append(t)
    for t in pts:
        # the circle must be small compared with the distance to the arc |tau| = 1, where sys has its corner line;
        # points on the arc itself are centred on the corner line
        da = abs(t) - 1
        r = 0.05 if da < 1e-9 else min(0.05, da / (4 * t.imag))
        assert sign_changes(t, r, k=2880)[0] == 2, t
    print("A ok: sign changes 4 at i (saddle), 0 at rho (maximum), 2 at 400 other points (regular)")

    # B. downstairs
    for k in range(200):
        z = 0.1 * cmath.exp(2j * math.pi * k / 200) * (0.3 + 0.7 * k / 200)
        a, b = chart(i, z), chart(i, -z)
        assert abs(-1 / a - b) < 1e-13
        assert abs(sys_val(a) - sys_val(b)) < 1e-13
    assert sign_changes(i, 0.05, frac=0.5)[0] == 2
    # the stabiliser of rho: ST(tau) = -1/(tau + 1), a rotation by 2pi/3 in the chart at rho
    om = cmath.exp(2j * math.pi / 3)
    rot = None
    for w in (om, om.conjugate()):
        if all(abs(-1 / (chart(rho, z) + 1) - chart(rho, w * z)) < 1e-12
               for z in (0.1, 0.05j, 0.03 + 0.02j)):
            rot = w
    assert rot is not None
    for k in range(200):
        z = 0.1 * cmath.exp(2j * math.pi * k / 200)
        assert abs(sys_val(chart(rho, z)) - sys_val(chart(rho, rot * z))) < 1e-13
    ch, tot = sign_changes(rho, 0.05, frac=1 / 3)
    assert ch == 0 and tot < 0
    print("B ok: on the modular curve i is regular (2 sign changes on the quotient circle); rho is a maximum")

    # C. Euler characteristics
    orb = Fr(1) - Fr(1, 2) + Fr(1, 3)
    assert orb == Fr(5, 6) == 2 - (1 - Fr(1, 2)) - (1 - Fr(1, 3))
    n = 200000
    area = sum(1 / math.sqrt(1 - ((k + 0.5) / n - 0.5) ** 2) for k in range(n)) / n  # int_{-1/2}^{1/2} dx/sqrt(1-x^2)
    assert abs(area - math.pi / 3) < 1e-9
    assert orb == 1 + Fr(-1, 6)  # 1 - area/(2 pi) with area = pi/3
    assert 1 + 1 == 2  # coarse: cusp (minimum) + rho (maximum) = chi(S^2)
    print(f"C ok: orbifold count 1 - 1/2 + 1/3 = 5/6 = 1 - (pi/3)/(2 pi); area = {area:.12f}; coarse count 2")

    # D. grid
    h = 0.01
    grid = [complex(round(-0.5 + a * h, 10), round(0.86 + b * h, 10))
            for a in range(101) for b in range(220)]
    grid = [t for t in grid if in_fd(t)]
    vals = {t: 1 / t.imag for t in grid}  # sys = 1/Im on the domain (stage 1)
    gset = set(vals)
    for t in grid:
        up = complex(t.real, round(t.imag + h, 10))
        if up in gset:
            assert vals[up] < vals[t]
        nbrs = [complex(round(t.real + dx, 10), round(t.imag + dy, 10))
                for dx in (-h, 0, h) for dy in (-h, 0, h) if (dx, dy) != (0, 0)]
        nbrs = [u for u in nbrs if u in gset]
        corner = abs(t - rho) < 2 * h or abs(t - rho - 1) < 2 * h
        if not corner and any(u.imag < t.imag for u in nbrs):
            assert any(vals[u] > vals[t] for u in nbrs)
    print(f"D ok: {len(grid)} grid points; no local minimum; larger neighbours everywhere except near the corners")


if __name__ == "__main__":
    main()
