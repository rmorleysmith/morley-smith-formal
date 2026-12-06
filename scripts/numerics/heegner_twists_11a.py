r"""S48 stage 1(a): four Heegner points on 11a1, exactly: traces, minus parts, points on the twists, certificates.

E: y^2 + y = x^3 - x^2 - 10x - 20 (Cremona 11a1). Of the nine Heegner numbers 1, 2, 3, 7, 11, 19, 43, 67, 163, the prime
11 splits in Q(sqrt(-d)) exactly for d = 2, 7, 19, 43. For each, K = Q(sqrt(D)), D = -7, -8, -19, -43, has class number
one, and the Heegner point P_D = phi(tau_D) lies in E(K) (heegner_points_11a.py identifies it to 60 digits):
    P_-7  = ((1 - s)/2, -2 - 2s),   s = sqrt(-7);      P_-8  = (-3 + s, 3 + 3s),      s = sqrt(-2);
    P_-19 = (-7 + 2s, 37 + 2s),     s = sqrt(-19);     P_-43 = (53 + 4s, -347 - 44s), s = sqrt(-43).

Objects. E(K) is a group; complex conjugation c acts on it; E(Q) is the fixed part, with torsion Z/5 = <(5, 5)>.
The trace T = P + c(P) lies in E(Q). The minus part Q = P - c(P) satisfies c(Q) = -Q, so Q = (x, -1/2 + t sqrt(D))
with x, t rational, and (x, t) is a rational point of the twisted curve D t^2 = x^3 - x^2 - 10x - 79/4. In the integral
model W_D: V^2 = U^3 - 4D U^2 - 160 D^2 U - 1264 D^3 (the quadratic twist of E by D) the point is (U, V) = (4Dx, 8D^2 t).
Since 2P = T + Q and 5T = 0, P has infinite order iff Q has.

Asserts (exact: fractions and integers only, standard library):
A. 11 splits in Q(sqrt(-d)) exactly for d = 2, 7, 19, 43 among the Heegner numbers (Kronecker symbol of the field
   discriminant).
B. Each P_D satisfies the equation of E in Q(sqrt(D)).
C. The trace: P + c(P) = (16, -61) = 2 (5, 5) for all four D (matching 2 Re z = k Omega/5 with k = 1 mod 5 in
   heegner_points_11a.py, since z = Omega/5 is (16, -61)).
D. The minus part Q = P - c(P) = (x, -1/2 + t sqrt(D)) with x, t rational; D t^2 = x^3 - x^2 - 10x - 79/4; the point
   (U, V) = (4Dx, 8 D^2 t) lies on W_D. Values printed.
E. Sanity: n Q != O for 1 <= n <= 12 (exact arithmetic in K).
F. **Certificates of infinite order** for (U, V) on W_D over Q, in the form TauCeti's
   `not_isOfFinAddOrder_of_coprime` uses: two primes p, q of good reduction for the model (p, q not dividing its
   discriminant or the denominators) such that the reductions have orders n_p, n_q with gcd(p n_p, q n_q) = 1.
   (If the point were torsion of order N > 1, a prime l | N would divide p n_p and q n_q: reduction mod p is injective
   on torsion prime to p.) So each (U, V), hence each Q and each P_D, has infinite order.
G. The same certificate for P_D itself at primes p split in K (p != 2, 11), with sqrt(D) mapped to a root mod p.

I. Point counts: #W_D(F_p) = p + 1 - chi_D(p) a_p for p = 3, 5, 7, 13 (where the model is good), with a_p = -1, 1, -2, 4
   the coefficients of eta(z)^2 eta(11z)^2. So the orders in the certificates divide numbers read off the form: for
   D = -7, #W(F_3) = 3 and #W(F_5) = 7, and the point generates both groups.
H. At the bad prime 11: 11^2 divides the numerator of V, and (U, V) reduces to the singular point of W_D mod 11
   (V = 0 and U a double root of the cubic), for all four D.

Record: docs/batches/S48-progress.md, "Stage 1(a)".
"""
from fractions import Fraction as Fr
from math import gcd, isqrt


class QD:
    """a + b s with s^2 = m, a, b rational."""
    __slots__ = ("a", "b", "m")

    def __init__(self, a, b, m):
        self.a, self.b, self.m = Fr(a), Fr(b), m

    def _c(self, o):
        return o if isinstance(o, QD) else QD(o, 0, self.m)

    def __add__(self, o):
        o = self._c(o)
        return QD(self.a + o.a, self.b + o.b, self.m)
    __radd__ = __add__

    def __neg__(self):
        return QD(-self.a, -self.b, self.m)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return QD(self.a * o.a + self.m * self.b * o.b, self.a * o.b + self.b * o.a, self.m)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - self.m * self.b * self.b
        return QD(self.a / n, -self.b / n, self.m)

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def __eq__(self, o):
        o = self._c(o)
        return self.a == o.a and self.b == o.b

    def conj(self):
        return QD(self.a, -self.b, self.m)

    def __repr__(self):
        return f"({self.a} + {self.b} s)"


class Fp:
    __slots__ = ("v", "p")

    def __init__(self, v, p):
        self.v, self.p = v % p, p

    def _c(self, o):
        return o if isinstance(o, Fp) else Fp(o, self.p)

    def __add__(self, o):
        return Fp(self.v + self._c(o).v, self.p)
    __radd__ = __add__

    def __neg__(self):
        return Fp(-self.v, self.p)

    def __sub__(self, o):
        return Fp(self.v - self._c(o).v, self.p)

    def __rsub__(self, o):
        return Fp(self._c(o).v - self.v, self.p)

    def __mul__(self, o):
        return Fp(self.v * self._c(o).v, self.p)
    __rmul__ = __mul__

    def __truediv__(self, o):
        return Fp(self.v * pow(self._c(o).v, -1, self.p), self.p)

    def __eq__(self, o):
        return self.v == self._c(o).v


def add(P, Q, cf):
    """Group law on y^2 + a3 y = x^3 + a2 x^2 + a4 x + a6; None is the point at infinity."""
    a2, a4, a6, a3 = cf
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1) - a3)


def neg(P, cf):
    return None if P is None else (P[0], -P[1] - cf[3])


def mul(n, P, cf):
    R = None
    for _ in range(n):
        R = add(R, P, cf)
    return R


def on_curve(P, cf):
    a2, a4, a6, a3 = cf
    x, y = P
    return y * y + a3 * y == x * x * x + a2 * x * x + a4 * x + a6


def order(P, cf, bound):
    R, n = P, 1
    while R is not None:
        R = add(R, P, cf)
        n += 1
        assert n <= bound
    return n


def kron_disc(d, p):
    """Kronecker symbol (d/p) for an odd prime p."""
    r = pow(d % p, (p - 1) // 2, p)
    return 0 if d % p == 0 else (1 if r == 1 else -1)


E = (-1, -10, -20, 1)
POINTS = {-7: (7, (Fr(1, 2), Fr(-1, 2)), (-2, -2)),          # D: (m, x, y), s = sqrt(-m)
          -8: (2, (-3, 1), (3, 3)),
          -19: (19, (-7, 2), (37, 2)),
          -43: (43, (53, 4), (-347, -44))}
SMALL_PRIMES = [p for p in range(3, 200) if all(p % q for q in range(2, isqrt(p) + 1))]


def run():
    print("S48 stage 1(a): Heegner points on 11a1 over the class-number-one fields in which 11 splits\n")
    # A. the fields
    heegner = [1, 2, 3, 7, 11, 19, 43, 67, 163]
    disc = {d: (-d if d % 4 == 3 else -4 * d) for d in heegner}
    split = [d for d in heegner if kron_disc(disc[d], 11) == 1]
    assert split == [2, 7, 19, 43] and [disc[d] for d in split] == [-8, -7, -19, -43]
    print("A. among the Heegner numbers, 11 splits for d =", split, "(discriminants -8, -7, -19, -43)")
    T16 = (Fr(16), Fr(-61))
    P5 = (Fr(5), Fr(5))
    assert on_curve(P5, E) and order(P5, E, 6) == 5 and mul(2, P5, E) == T16
    for D, (m, xc, yc) in POINTS.items():
        P = (QD(xc[0], xc[1], -m), QD(yc[0], yc[1], -m))
        Pb = (P[0].conj(), P[1].conj())
        # B.
        assert on_curve(P, E) and on_curve(Pb, E)
        # C. trace
        T = add(P, Pb, E)
        assert T[0] == 16 and T[1] == -61, (D, T)
        # D. minus part
        Q = add(P, neg(Pb, E), E)
        x, y = Q
        assert x.b == 0 and y.a == Fr(-1, 2), (D, Q)
        xq, t = x.a, y.b                                   # y = -1/2 + t s with s^2 = -m
        # in terms of sqrt(D): D = -m (m = 7, 19, 43) or D = -8 = 4 * (-2): sqrt(D) = 2 s
        tD = t if D == -m else t / 2
        assert D * tD * tD == xq ** 3 - xq ** 2 - 10 * xq - Fr(79, 4)
        U, V = 4 * D * xq, 8 * D * D * tD
        W = (-4 * D, -160 * D * D, -1264 * D ** 3, 0)
        assert on_curve((U, V), W)
        integral = U.denominator == 1 and V.denominator == 1
        # E. sanity
        R = None
        for n in range(1, 13):
            R = add(R, Q, E)
            assert R is not None, (D, n)
        # F. certificate on the twist over Q
        a2, a4, a6, _ = W
        b2, b4, b6 = 4 * a2, 2 * a4, 4 * a6
        b8 = 4 * a2 * a6 - a4 * a4
        Delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
        assert Delta != 0
        data = []
        for p in SMALL_PRIMES:
            if Delta % p == 0 or U.denominator % p == 0 or V.denominator % p == 0:
                continue
            Wp = tuple(Fp(c, p) for c in W)
            Up = Fp(U.numerator, p) / Fp(U.denominator, p)
            Vp = Fp(V.numerator, p) / Fp(V.denominator, p)
            assert on_curve((Up, Vp), Wp)
            data.append((p, order((Up, Vp), Wp, p + 2 + 2 * isqrt(p) + 2)))
        cert = next(((p, n, q, k) for i, (p, n) in enumerate(data) for (q, k) in data[i + 1:]
                     if gcd(p * n, q * k) == 1), None)
        assert cert is not None, D
        # G. certificate for P itself at split primes
        dataK = []
        for p in SMALL_PRIMES:
            if p == 11 or kron_disc(-m, p) != 1:
                continue
            r = next(r for r in range(1, p) if (r * r + m) % p == 0)
            Ep = tuple(Fp(c, p) for c in E)

            def red(z):
                return Fp(z.a.numerator, p) / Fp(z.a.denominator, p) + Fp(r, p) * Fp(z.b.numerator, p) / Fp(z.b.denominator, p)
            Pp = (red(P[0]), red(P[1]))
            assert on_curve(Pp, Ep)
            dataK.append((p, order(Pp, Ep, p + 2 + 2 * isqrt(p) + 2)))
        certK = next(((p, n, q, k) for i, (p, n) in enumerate(dataK) for (q, k) in dataK[i + 1:]
                      if gcd(p * n, q * k) == 1), None)
        # I. point counts on the twist: #W_D(F_p) = p + 1 - chi_D(p) a_p(f), a_p from eta(z)^2 eta(11z)^2
        for pp, ap in ((3, -1), (5, 1), (7, -2), (13, 4)):
            if Delta % pp == 0:
                continue
            cnt = 1 + sum(1 for u in range(pp) for w in range(pp)
                          if (w * w - (u ** 3 + a2 * u * u + a4 * u + a6)) % pp == 0)
            assert cnt == pp + 1 - kron_disc(D, pp) * ap, (D, pp, cnt)
        # H. at the bad prime 11 the twist point reduces to the singular point (the node) of W_D mod 11
        U11 = Fp(U.numerator, 11) / Fp(U.denominator, 11)
        V11 = Fp(V.numerator, 11) / Fp(V.denominator, 11)
        f = U11 * U11 * U11 + a2 * U11 * U11 + a4 * U11 + a6
        df = 3 * U11 * U11 + 2 * a2 * U11 + a4
        assert V11 == 0 and f == 0 and df == 0, D
        assert V.numerator % 121 == 0
        print(f"D = {D}: P = ({xc[0]} + {xc[1]} s, {yc[0]} + {yc[1]} s), s = sqrt(-{m}); on E; trace (16, -61)")
        print(f"   minus part Q = ({xq}, -1/2 + {tD} sqrt({D})); twist point (U, V) = ({U}, {V}) on"
              f" V^2 = U^3 + {W[0]} U^2 + {W[1]} U + {W[2]}; integral: {integral}")
        print(f"   orders mod p on the twist: {data[:8]}")
        print(f"   certificate on the twist: p = {cert[0]} (order {cert[1]}), q = {cert[2]} (order {cert[3]});"
              f" for P over K at split primes: {certK}; orders {dataK[:6]}")
        assert certK is not None, D
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
