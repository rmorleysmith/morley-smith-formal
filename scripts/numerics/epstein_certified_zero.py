"""S42 stage 2(b): certified zeros of Z = zeta L(chi_-20) + L(chi_-4) L(chi_5) off the critical line.

Z(s) = A(s) + B(s), A = zeta(s) L(s, chi_-20), B = L(s, chi_-4) L(s, chi_5): the Epstein zeta function of
x^2 + 5y^2 (stage 2). Every quantity is a complex *ball* (centre, radius) in decimal arithmetic with 45
digits. Python's decimal +, -, *, /, exp and ln are correctly rounded (documented), so each operation
adds at most one unit in the last place, and the code adds at least that to the radius; radii are
computed with rounding towards +infinity. The result of every evaluation is a ball that contains the
true value.

Evaluation. With H_r(s) = sum_{m >= 0} (20m + r)^{-s} (r = 1..20), zeta = sum_r H_r and
L(s, chi) = sum_r chi(r) H_r. Euler-Maclaurin (DLMF 2.10.1, taken to infinity; analytic continuation in
s for Re s > 1 - 2K) for f(x) = (20x + r)^{-s}, X = 20N + r:
  H_r(s) = sum_{m<N} (20m+r)^{-s} + X^{1-s}/(20(s-1)) + X^{-s}/2
           + sum_{k=1}^{K-1} B_{2k}/(2k)! 20^{2k-1} (s)_{2k-1} X^{-s-2k+1} + R,
  |R| <= 2|B_{2K}|/(2K)! 20^{2K} |(s)_{2K}| X^{1-sigma-2K} / (20 (sigma + 2K - 1))
(|B_{2K} - B~_{2K}(x)| <= 2|B_{2K}|: the Fourier series
B~_{2K}(x) = (-1)^{K+1} 2 (2K)!/(2 pi)^{2K} sum_k cos(2 pi k x)/k^{2K} has its largest absolute value |B_{2K}| at x = 0; |f^{(2K)}(x)| =
20^{2K}|(s)_{2K}|(20x+r)^{-sigma-2K}). e^{i theta} is computed by a Taylor series at theta/2^k with a
remainder bound, then squared k times.

Certification (Rouche). For a centre s0 and radii rho < R0: let M_F >= sup |Z| on the closed disc
|w - s0| <= R0 (a crude bound: every term of the Euler-Maclaurin formula bounded by its absolute value
at sigma_min = Re s0 - R0, |w| <= |s0| + R0, |w - 1| >= |s0 - 1| - R0). Cauchy's estimates give, for
|s - s0| <= rho: |Z''(s)| <= 2 R0 M_F / (R0 - rho)^3 =: M2, and for the central difference
Dh = (Z(s0 + h) - Z(s0 - h))/(2h): |Z'(s0) - Dh| <= h^2 M3 / 6 with M3 = 6 R0 M_F / (R0 - h)^4. If
  |Z(s0)| + M2 rho^2 / 2 < (|Dh| - h^2 M3 / 6) rho,
then Z - Z'(s0)(s - s0) is smaller than Z'(s0)(s - s0) on the circle |s - s0| = rho, so Z has exactly
one zero in the open disc |s - s0| < rho (Rouche). With Re s0 - rho > 1/2 that zero is off the line.

Asserts:
0. Checks of the ball evaluator: zeta(2) contains pi^2/6 and L(3, chi_-4) contains pi^3/32
   (pi from Machin's formula in the same arithmetic); three choices of (N, K) give overlapping balls at
   a point of the strip, the coarse one (radius ~1e-23) within its bound of the fine ones; radii of the
   working choice (50, 16) below 1e-25.
1. Each of the 13 zeros with Re s > 1/2 and Im s <= 100 found in stage 2 (refined by Newton steps on
   ball centres) is certified: one zero of Z in a disc of radius rho = 1e-6 around s0, inside Re s > 1/2.
"""
import math
import sys
from decimal import Decimal as Dec, getcontext, localcontext, Context, ROUND_CEILING
from fractions import Fraction

PREC = 45
getcontext().prec = PREC
UP = Context(prec=PREC, rounding=ROUND_CEILING)
EPS = Dec(10) ** (2 - PREC)          # > 1 ulp relative, for any correctly rounded result
ZERO = Dec(0)


class Ball:
    """Complex ball: centre re + i im, radius r (an upper bound for the distance to the true value)."""
    __slots__ = ("re", "im", "r")

    def __init__(self, re, im=ZERO, r=ZERO):
        self.re, self.im, self.r = Dec(re), Dec(im), Dec(r)

    def size(self):                  # >= |centre|
        return abs(self.re) + abs(self.im)

    def __add__(self, o):
        re, im = self.re + o.re, self.im + o.im
        with localcontext(UP):
            r = self.r + o.r + (abs(re) + abs(im)) * EPS
        return Ball(re, im, r)

    def __sub__(self, o):
        return self + o.neg()

    def neg(self):
        return Ball(-self.re, -self.im, self.r)

    def __mul__(self, o):
        a, b, c, d = self.re, self.im, o.re, o.im
        re, im = a * c - b * d, a * d + b * c
        with localcontext(UP):
            r = (self.size() * o.r + o.size() * self.r + self.r * o.r
                 + 3 * self.size() * o.size() * EPS + (abs(re) + abs(im)) * EPS)
        return Ball(re, im, r)

    def scale(self, x):
        """Multiply by a real Decimal x (exact input)."""
        re, im = self.re * x, self.im * x
        with localcontext(UP):
            r = self.r * abs(x) + (abs(re) + abs(im)) * EPS
        return Ball(re, im, r)

    def lower_abs(self):             # a lower bound for |value|
        with localcontext(Context(prec=PREC, rounding="ROUND_FLOOR")):
            m = (self.re * self.re + self.im * self.im).sqrt()
            return m * (1 - EPS) - self.r

    def upper_abs(self):             # an upper bound for |value|
        with localcontext(UP):
            return self.size() + self.r


def ball_q(q):
    """A rational number as a ball."""
    x = Dec(q.numerator) / Dec(q.denominator)
    with localcontext(UP):
        return Ball(x, ZERO, abs(x) * EPS)


def inv_exact(re, im):
    """1/(re + i im) for an exact centre."""
    n = re * re + im * im
    a, b = re / n, -im / n
    with localcontext(UP):
        r = (abs(a) + abs(b)) * 6 * EPS
    return Ball(a, b, r)


def expi(theta, rtheta):
    """e^{i theta} for a real ball (theta, rtheta)."""
    k = 0
    phi = theta
    while abs(phi) > Dec("0.25"):
        phi /= 2                      # exact in decimal? not always: account below
        k += 1
    # phi = theta / 2^k up to rounding; the rounding is absorbed by rtheta' below
    with localcontext(UP):
        rphi = abs(phi) * EPS * (k + 1)
    term, total = Ball(1), Ball(1)
    J = 40
    for j in range(1, J):
        term = term * Ball(ZERO, phi)
        tre, tim = term.re / j, term.im / j
        with localcontext(UP):
            tr = term.r / j + (abs(tre) + abs(tim)) * EPS
        term = Ball(tre, tim, tr)
        total = total + term
    with localcontext(UP):
        rem = 2 * abs(phi) ** J / math.factorial(J)
        total = Ball(total.re, total.im, total.r + Dec(rem) + rphi)
    for _ in range(k):
        total = total * total
    with localcontext(UP):
        total = Ball(total.re, total.im, total.r + rtheta)   # |e^{ia} - e^{ib}| <= |a - b|
    return total


LN = {}


def ln_ball(n):
    if n not in LN:
        v = Dec(n).ln()
        LN[n] = (v, abs(v) * EPS)
    return LN[n]


def npow(n, s_re, s_im):
    """n^{-s} for an integer n >= 1 and an exact s."""
    L, rL = ln_ball(n)
    x = -s_re * L
    with localcontext(UP):
        rx = abs(s_re) * rL + abs(x) * EPS
    m = x.exp()
    with localcontext(UP):
        rm = m * (2 * rx + EPS)                     # e^{x +- rx} within m (1 +- 2 rx) for rx < 1/2
    th = -s_im * L
    with localcontext(UP):
        rth = abs(s_im) * rL + abs(th) * EPS
    ph = expi(th, rth)
    return Ball(m, ZERO, rm) * ph


def bernoulli(m):
    B = [Fraction(0)] * (m + 1)
    B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(math.comb(n + 1, k)) * B[k] for k in range(n)) / (n + 1)
    return B


BERN = bernoulli(80)


def H(r, s_re, s_im, N, K):
    """Ball for H_r(s) = sum_{m >= 0} (20m + r)^{-s}."""
    tot = Ball(0)
    for m in range(N):
        tot = tot + npow(20 * m + r, s_re, s_im)
    X = 20 * N + r
    XS = npow(X, s_re, s_im)                              # X^{-s}
    # X^{1-s}/(20(s-1))
    tot = tot + (XS.scale(Dec(X)) * inv_exact(s_re - 1, s_im)).scale(Dec(1) / Dec(20))
    tot = tot + XS.scale(Dec("0.5"))
    poch = Ball(s_re, s_im)                               # (s)_1
    j = 1
    for k in range(1, K):
        while j < 2 * k - 1:
            poch = poch * Ball(s_re + j, s_im)
            j += 1
        c = ball_q(BERN[2 * k] / math.factorial(2 * k) * Fraction(20) ** (2 * k - 1)
                   / Fraction(X) ** (2 * k - 1))
        tot = tot + c * poch * XS
    # remainder bound
    with localcontext(UP):
        pa = Dec(1)
        for j2 in range(2 * K):
            pa *= abs(s_re + j2) + abs(s_im)
        q = Fraction(2 * abs(BERN[2 * K])) / math.factorial(2 * K) * Fraction(20) ** (2 * K - 1)
        R = (Dec(q.numerator) / Dec(q.denominator)) * pa
        R = R * (Dec(X) ** (1 - 2 * K)) * (-(s_re) * Dec(X).ln()).exp() * (1 + 10 * EPS)
        R = R / (s_re + 2 * K - 1) * (1 + EPS)
    with localcontext(UP):
        rr = tot.r + R
    return Ball(tot.re, tot.im, rr)


def chi_m4(r):
    return 0 if r % 2 == 0 else (1 if r % 4 == 1 else -1)


def chi_5(r):
    return {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[r % 5]


def Zball(s_re, s_im, N=50, K=16):
    Hs = [H(r, s_re, s_im, N, K) for r in range(1, 21)]
    def comb(ch):
        t = Ball(0)
        for r, h in zip(range(1, 21), Hs):
            c = ch(r)
            if c == 1:
                t = t + h
            elif c == -1:
                t = t - h
        return t
    zeta = comb(lambda r: 1)
    L20 = comb(lambda r: chi_m4(r) * chi_5(r))
    L4 = comb(chi_m4)
    L5 = comb(chi_5)
    return zeta * L20 + L4 * L5, zeta, L4


def crude_sup(s_re, s_im, R0, N=50, K=16):
    """An upper bound for |Z(w)| on the closed disc |w - s| <= R0 (Re w >= s_re - R0 > 0)."""
    with localcontext(UP):
        smin = s_re - R0
        wmax = (s_re * s_re + s_im * s_im).sqrt() + R0
        dmin = ((s_re - 1) ** 2 + s_im ** 2).sqrt() * (1 - EPS) - R0
        total = Dec(0)
        for r in range(1, 21):
            h = Dec(0)
            for m in range(N):
                h += (-smin * Dec(20 * m + r).ln()).exp()
            X = Dec(20 * N + r)
            XS = (-smin * X.ln()).exp()
            h += X * XS / (20 * dmin) + XS / 2
            pa = wmax
            for k in range(1, K):
                pa_k = Dec(1)
                for j in range(2 * k - 1):
                    pa_k *= wmax + j
                q = abs(BERN[2 * k]) / math.factorial(2 * k) * Fraction(20) ** (2 * k - 1)
                h += Dec(q.numerator) / Dec(q.denominator) * pa_k * XS / X ** (2 * k - 1)
            pa = Dec(1)
            for j in range(2 * K):
                pa *= wmax + j
            q = Fraction(2 * abs(BERN[2 * K])) / math.factorial(2 * K) * Fraction(20) ** (2 * K - 1)
            h += Dec(q.numerator) / Dec(q.denominator) * pa * X * XS / X ** (2 * K) / (smin + 2 * K - 1)
            total += h * (1 + 1000 * EPS)
        return 2 * total * total * (1 + 1000 * EPS)


def machin_pi():
    def arctan_inv(x):
        x = Dec(x)
        tot, term, n, sign = Dec(0), 1 / x, 1, 1
        x2 = x * x
        while term > Dec(10) ** (-PREC - 5):
            tot += sign * term / n
            term /= x2
            n += 2
            sign = -sign
        return tot
    return 16 * arctan_inv(5) - 4 * arctan_inv(239)


def contains(ball, re, im=ZERO, slack=Dec(10) ** -40):
    return abs(ball.re - re) + abs(ball.im - im) <= ball.r + slack


def main():
    # 0. checks of the evaluator
    pi = machin_pi()
    H2 = [H(r, Dec(2), ZERO, 30, 12) for r in range(1, 21)]
    zeta2 = Ball(0)
    for h in H2:
        zeta2 = zeta2 + h
    assert contains(zeta2, pi * pi / 6), (zeta2.re, pi * pi / 6, zeta2.r)
    assert zeta2.r < Dec(10) ** -30
    H3 = [H(r, Dec(3), ZERO, 30, 12) for r in range(1, 21)]
    L3 = Ball(0)
    for r, h in zip(range(1, 21), H3):
        L3 = L3 + h if chi_m4(r) == 1 else (L3 - h if chi_m4(r) == -1 else L3)
    assert contains(L3, pi ** 3 / 32), (L3.re, pi ** 3 / 32)
    a, _, _ = Zball(Dec("0.7"), Dec("20.5"), N=50, K=16)
    b, _, _ = Zball(Dec("0.7"), Dec("20.5"), N=70, K=20)
    c, _, _ = Zball(Dec("0.7"), Dec("20.5"), N=50, K=12)
    for u in (a, c):
        with localcontext(UP):
            gap = abs(u.re - b.re) + abs(u.im - b.im)
        assert gap <= u.r + b.r, (gap, u.r, b.r)
    assert a.r < Dec(10) ** -25 and b.r < Dec(10) ** -25
    print("0. zeta(2) = pi^2/6, L(3, chi_-4) = pi^3/32 inside their balls; (N, K) = (50, 16), (70, 20),"
          " (50, 12) agree at 0.7 + 20.5i (radii %.1e, %.1e, %.1e)" % (a.r, b.r, c.r))

    # 1. the 13 zeros of stage 2
    approx = [(0.932970, 15.668250), (0.937667, 29.983395), (0.696927, 36.374064),
              (0.823187, 44.000113), (0.634908, 46.758409), (0.597437, 52.743266),
              (0.811172, 58.507737), (0.799778, 61.140256), (0.724850, 64.991945),
              (0.845467, 75.340005), (0.807718, 79.419545), (0.907993, 89.559828),
              (0.850281, 96.107171)]
    rho = Dec("1e-6")
    hstep = Dec("1e-4")
    R0 = Dec("0.1")
    certified = []
    for (x0, y0) in approx:
        sr, si = Dec(repr(x0)), Dec(repr(y0))
        # Newton on ball centres (not part of the certificate)
        for _ in range(3):
            f0, _, _ = Zball(sr, si)
            fp, _, _ = Zball(sr + hstep, si)
            fm, _, _ = Zball(sr - hstep, si)
            dr = (fp.re - fm.re) / (2 * hstep)
            di = (fp.im - fm.im) / (2 * hstep)
            den = dr * dr + di * di
            # (f0)/(D): complex division
            qr = (f0.re * dr + f0.im * di) / den
            qi = (f0.im * dr - f0.re * di) / den
            sr, si = sr - qr, si - qi
            sr, si = +sr.quantize(Dec("1e-30")), +si.quantize(Dec("1e-30"))
        # certificate
        f0, _, _ = Zball(sr, si)
        fp, _, _ = Zball(sr + hstep, si)
        fm, _, _ = Zball(sr - hstep, si)
        Dh = (fp - fm).scale(Dec(1) / (2 * hstep))
        MF = crude_sup(sr, si, R0)
        with localcontext(UP):
            M2 = 2 * R0 * MF / (R0 - rho) ** 3
            M3 = 6 * R0 * MF / (R0 - hstep) ** 4
            lhs = f0.upper_abs() + M2 * rho * rho / 2
            derr = hstep * hstep * M3 / 6
        with localcontext(Context(prec=PREC, rounding="ROUND_FLOOR")):
            rhs = (Dh.lower_abs() - derr) * rho
        ok = lhs < rhs and sr - rho > Dec("0.5")
        assert ok, (x0, y0, lhs, rhs)
        certified.append((sr, si, f0.upper_abs(), Dh.lower_abs() - derr, MF, lhs, rhs))
    print("1. %d zeros of Z certified (one zero in |s - s0| < 1e-6, Re s0 - 1e-6 > 1/2):" % len(certified))
    for sr, si, f0, d, MF, lhs, rhs in certified:
        print("   s0 = %s + %si   |Z(s0)| <= %.1e, |Z'(s0)| >= %.3f, sup|Z| <= %.0f, %.2e < %.2e"
              % (str(sr)[:22], str(si)[:22], f0, d, MF, lhs, rhs))
    print("all assertions passed")


if __name__ == "__main__":
    main()
