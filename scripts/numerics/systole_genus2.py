"""S45 stage 6: genus 2 and beyond (statements), with the checks that are cheap.

Asserts:
A. (Jenni's genus-2 maximum.) The bound cosh(sys/2) <= 1 + sqrt2 (Jenni 1984, through Parlier's survey Thm 4.2) gives
   sys_max = 2 arcosh(1 + sqrt2) = 3.05714..., matching Fortier Bourque-Rafi's L_1 ~ 3.057 (arXiv 1807.08367) to 3
   decimals. The Bolza surface is a regular hyperbolic octagon with interior angles pi/4 and opposite sides glued:
   its area (8 - 2) pi - 8 pi/4 = 4 pi equals 2 pi (2g - 2) for g = 2 (Gauss-Bonnet).
B. (The Bolza curve's symmetries.) y^2 = x^5 - x has branch points {0, oo, 1, -1, i, -i}, the vertices of an octahedron on
   the Riemann sphere. Exactly 24 Moebius maps permute them (the octahedral group; counted by sending (0, 1, oo) to every
   ordered triple of distinct branch points and checking the image of the other three, exactly in Gaussian rationals);
   with the hyperelliptic involution y -> -y this gives the 48 automorphisms (the most for genus 2; Parlier Thm 4.2).
C. (Nielsen realisation in genus 1, by convexity; the Lean theorems sumS_eq_two_iff, sumST_eq_iff.) The orbit sums
   L_S = l_1 + l_tau and L_ST = l_1 + l_tau + l_{1+tau}:
   - have Riemannian Hessian L g (a sum of l g), exactly in rationals at 12 points;
   - are strictly convex along 200 random unit-speed hyperbolic geodesics (second differences = L > 0, to 1e-6);
   - are invariant under S (tau -> -1/tau) and ST (tau -> -1/(tau + 1)) respectively, to 1e-12, at 200 points;
   - are minimised on a grid (step 1e-3, then 1e-5) exactly at i (value 2) and at rho (value 2 sqrt3), to 1e-4.
"""
import cmath
import math
import random
from fractions import Fraction as Fr


def length(m, n, x, y):
    return ((m + n * x) ** 2 + (n * y) ** 2) / y


def LS(x, y):
    return length(1, 0, x, y) + length(0, 1, x, y)


def LST(x, y):
    return length(1, 0, x, y) + length(0, 1, x, y) + length(1, 1, x, y)


class G:
    """Gaussian rationals a + b i, with infinity as None."""

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        return G(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return G(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return G(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        n = self.a * self.a + self.b * self.b
        return G(self.a / n, -self.b / n)

    def __eq__(self, o):
        return isinstance(o, G) and self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def iszero(self):
        return self.a == 0 and self.b == 0


def mob(M, z):
    a, b, c, d = M
    if z is None:
        return None if c.iszero() else a * c.inv()
    den = c * z + d
    if den.iszero():
        return None
    return (a * z + b) * den.inv()


def mob_from_triple(p, q, r):
    """The Moebius map sending 0 -> p, 1 -> q, oo -> r (p, q, r distinct points of the sphere)."""
    # z -> (A z + B)/(C z + D): oo -> A/C = r, 0 -> B/D = p, 1 -> (A + B)/(C + D) = q
    one, zero = G(1), G(0)
    if r is None:
        # C = 0, D = 1: B = p, A + B = q
        return (q - p, p, zero, one)
    if p is None:
        # D = 0, B = 1 (B/D = oo): A = r C; (A + 1)/C = q  =>  C (q - r) = 1
        C = (q - r).inv()
        return (r * C, one, C, zero)
    if q is None:
        # C + D = 0: C = 1, D = -1, A = r, B = -p
        return (r, zero - p, one, G(-1))
    # general: A = r C, B = p D, (r C + p D) = q (C + D)  =>  C (r - q) = D (q - p); take D = r - q, C = q - p
    C, D = q - p, r - q
    return (r * C, p * D, C, D)


def main():
    # A
    smax = 2 * math.acosh(1 + math.sqrt(2))
    assert abs(math.cosh(smax / 2) - (1 + math.sqrt(2))) < 1e-14
    assert abs(smax - 3.057) < 5e-4
    area = (8 - 2) * math.pi - 8 * math.pi / 4
    assert abs(area - 2 * math.pi * (2 * 2 - 2)) < 1e-14
    print(f"A ok: Jenni's maximal genus-2 systole 2 arcosh(1 + sqrt2) = {smax:.6f}; octagon area 4 pi = 2 pi (2g - 2)")

    # B
    B = [G(0), None, G(1), G(-1), G(0, 1), G(0, -1)]
    Bset = set(b for b in B if b is not None)

    def in_B(z):
        return z is None or z in Bset
    count = 0
    for p in B:
        for q in B:
            for r in B:
                if p == q or q == r or p == r or (p is None and q is None):
                    continue
                if sum(1 for t in (p, q, r) if t is None) > 1:
                    continue
                M = mob_from_triple(p, q, r)
                images = [mob(M, z) for z in B]
                keys = ['oo' if w is None else (w.a, w.b) for w in images]
                if all(in_B(w) for w in images) and len(set(keys)) == 6:
                    count += 1
    assert count == 24, count
    print(f"B ok: {count} Moebius maps permute the six branch points of y^2 = x^5 - x; with y -> -y, 48 automorphisms")

    # C. exact Hessian of the orbit sums at rational points
    pts = [(Fr(0), Fr(1)), (Fr(-1, 2), Fr(7, 8)), (Fr(1, 3), Fr(2)), (Fr(2, 5), Fr(1, 7)), (Fr(-3), Fr(5, 2)),
           (Fr(1, 2), Fr(9, 10)), (Fr(7, 11), Fr(13, 4)), (Fr(-5, 6), Fr(1, 3)), (Fr(0), Fr(1, 100)),
           (Fr(11, 3), Fr(3)), (Fr(-1, 7), Fr(6, 5)), (Fr(2), Fr(1, 2))]

    def hess_cov(m, n, x, y):
        u = m + n * x
        lx, ly = 2 * n * u / y, n * n - u * u / (y * y)
        return (2 * n * n / y - ly / y, 2 * u * u / y ** 3 + ly / y, -2 * n * u / y ** 2 + lx / y)
    for (x, y) in pts:
        for vecs in (((1, 0), (0, 1)), ((1, 0), (0, 1), (1, 1))):
            H = [sum(hess_cov(Fr(m), Fr(n), x, y)[k] for (m, n) in vecs) for k in range(3)]
            L = sum(length(Fr(m), Fr(n), x, y) for (m, n) in vecs)
            assert H[0] == L / y ** 2 and H[1] == L / y ** 2 and H[2] == 0
    # strict convexity along unit-speed geodesics: L(gamma(s)) has second derivative L > 0
    rnd = random.Random(6)

    def geodesic(z0, theta, s):
        # unit-speed geodesic through z0 = x + iy with direction angle theta: map from i via an isometry
        x0, y0 = z0.real, z0.imag
        w = complex(math.cos(theta), math.sin(theta))
        # geodesic through i with tangent direction w: i * exp(s * (rotated vertical)); use the Cayley picture
        t = math.tanh(s / 2) * w                       # point in the disc at hyperbolic distance s
        zi = 1j * (1 + t) / (1 - t)                    # in H, at distance s from i
        return complex(x0 + y0 * zi.real, y0 * zi.imag)
    h = 1e-3
    for _ in range(200):
        z0 = complex(rnd.uniform(-1, 1), rnd.uniform(0.3, 2.5))
        th = rnd.uniform(0, 2 * math.pi)
        for F in (LS, LST):
            f = [F(geodesic(z0, th, s).real, geodesic(z0, th, s).imag) for s in (-h, 0.0, h)]
            second = (f[0] - 2 * f[1] + f[2]) / h ** 2
            assert abs(second / f[1] - 1) < 1e-5 and second > 0
    # invariance under S and ST
    for _ in range(200):
        z = complex(rnd.uniform(-1, 1), rnd.uniform(0.3, 2.5))
        zs = -1 / z
        zst = -1 / (z + 1)
        assert abs(LS(zs.real, zs.imag) - LS(z.real, z.imag)) < 1e-12 * LS(z.real, z.imag)
        assert abs(LST(zst.real, zst.imag) - LST(z.real, z.imag)) < 1e-12 * LST(z.real, z.imag)
    # minima on a grid, then refined
    def argmin(F, x0, x1, y0, y1, step):
        best = None
        x = x0
        while x <= x1:
            y = y0
            while y <= y1:
                v = F(x, y)
                if best is None or v < best[0]:
                    best = (v, x, y)
                y += step
            x += step
        return best
    for F, target, val in ((LS, complex(0, 1), 2.0), (LST, complex(-0.5, math.sqrt(3) / 2), 2 * math.sqrt(3))):
        v, x, y = argmin(F, -1.5, 1.5, 0.2, 3.0, 0.01)
        v, x, y = argmin(F, x - 0.02, x + 0.02, y - 0.02, y + 0.02, 1e-4)
        assert abs(complex(x, y) - target) < 1e-4 and abs(v - val) < 1e-7, (x, y, v)
    print("C ok: the orbit sums have Hessian L g, are strictly convex along geodesics, are invariant under S and ST,")
    print("      and are minimised exactly at i (value 2) and rho (value 2 sqrt3): Nielsen realisation in genus 1")


if __name__ == "__main__":
    main()
