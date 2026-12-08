"""Witness for tau-track/TauTrack/Szpiro/MontgomeryLattice.lean.

Theta(tau, t) = sum_{(c, d) in Z^2} exp(-pi t Q_tau(c, d)),  Q_tau(c, d) = (c x + d)^2 / y + c^2 y
(the corpus's epsteinTheta), tau = x + i y, rho = -1/2 + i sqrt(3)/2, a = 2 pi t / sqrt 3.

1. The lattice inequality at rho (epsteinTheta_sub_rho_ge) on a grid of tau and t >= 1:
     Theta_tau(t) - Theta_rho(t) >= sum over the six units of (e^{-pi t Q_tau} - e^{-a})
       - pi t (4/y) ((y - sqrt3/2)^2 + (x + 1/2)^2) e^{-9a/4} Theta_rho(t/4).
2. The constants of the six-term reduction: Theta_rho(t/4) <= 21/5, e^{-9a/4} <= e^{-a}/32.
3. Montgomery's second step: line_ineq on a grid in (l, p).
4. The cusp from Im tau >= 131/100: p >= 1.228, 1 + p + p^2/2 + p^3/6 >= 3.2625 = (6 + 2.1/4)/2,
   and Theta_rho(t) <= 1 + 2 e^{-pi t / y} on a grid.
5. The algebra of the six-term inequality: with b_1 = 1/y - c, b_2 = x^2/y + y - c,
   b_3 = (1 - x)^2/y + y - c (c = 2/sqrt 3) and s = b_1 + b_2 + b_3,
   sum b_i^2 = s^2/2 + c s and ((y - sqrt3/2)^2 + (x - 1/2)^2)/y = s/2 = sqrt3 (cosh d - 1),
   d the hyperbolic distance to rho + 1; the constant (1/2 - 7 pi/120) pi c >= 2263/2000;
   sixTerm_one_near on a grid of {b_3 <= 7/20}.
6. Convexity in t (sixTerm_of_one): right side over left side increases with t.
7. The named input SixTermFar: smallest ratio of the two sides on a grid (1.457, at tau = i), and
   a cover of its domain by boxes on each of which Taylor lower bounds for exp at the corners
   beat the quadratic.
Assertions are inequalities only.
"""
import mpmath as mp
import numpy as np

mp.mp.dps = 30
R = 10                                   # |c|, |d| <= R: the tail is below exp(-pi * 100 * 0.86)
SQ3 = mp.sqrt(3)
C = 2 / SQ3                              # the hexagonal minimum of Q
X0, Y0 = -mp.mpf(1) / 2, SQ3 / 2         # rho
UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]


def Q(x, y, c, d):
    return (c * x + d) ** 2 / y + c * c * y


def theta(x, y, t):
    tot = mp.mpf(1)
    for c in range(-R, R + 1):
        for d in range(-R, R + 1):
            if c or d:
                tot += mp.exp(-mp.pi * t * Q(x, y, c, d))
    return tot


# --- 1. the lattice inequality at rho --------------------------------------------------------
worst1 = mp.inf
for x in [mp.mpf(v) for v in ("-0.5", "-0.45", "-0.3", "-0.1", "0", "0.25")]:
    for y in [mp.mpf(v) for v in ("0.87", "0.95", "1.1", "1.3", "1.6", "2.2")]:
        for t in [mp.mpf(v) for v in ("1", "1.4", "2.5")]:
            a = 2 * mp.pi * t / SQ3
            six = sum(mp.exp(-mp.pi * t * Q(x, y, c, d)) - mp.exp(-a) for c, d in UNITS)
            rem = (mp.pi * t * 4 / y * ((y - Y0) ** 2 + (x - X0) ** 2) * mp.exp(-mp.mpf(9) / 4 * a)
                   * theta(X0, Y0, t / 4))
            gap = theta(x, y, t) - theta(X0, Y0, t) - (six - rem)
            assert gap >= 0, (x, y, t, gap)
            worst1 = min(worst1, gap)
print("1. lattice inequality at rho: holds on the grid, smallest slack", mp.nstr(worst1, 6))

# --- 2. the constants of the six-term reduction ----------------------------------------------
th_quarter = theta(X0, Y0, mp.mpf(1) / 4)
assert th_quarter <= mp.mpf(21) / 5
a1 = 2 * mp.pi / SQ3
assert mp.exp(-mp.mpf(9) / 4 * a1) <= mp.exp(-a1) / 32
print("2. Theta_rho(1/4) =", mp.nstr(th_quarter, 8), "<= 21/5;  e^{-9a/4} <= e^{-a}/32 at t = 1")

# --- 3. the line Re tau = 1/2 ------------------------------------------------------------------
cnt3 = 0
for l in np.linspace(0.5, 1.05, 56):
    for p in np.linspace(0, 25, 501):
        l_, p_ = mp.mpf(l), mp.mpf(p)
        if 2 * mp.pi / SQ3 * (l_ - mp.mpf(1) / 2) <= p_ * (l_ + mp.mpf(1) / 4):
            lhs = mp.mpf(21) / 40 * (l_ - mp.mpf(1) / 2) * p_
            rhs = 2 * mp.exp(p_) + 4 * mp.exp(-l_ * p_) - 6
            assert lhs <= rhs, (l, p)
            cnt3 += 1
print("3. line_ineq holds at", cnt3, "grid points")

# --- 4. the cusp from Im tau >= 131/100 ----------------------------------------------------------
assert 2 / SQ3 - mp.mpf(100) / 131 >= mp.mpf("0.3912")
assert mp.mpf("0.3912") * mp.mpf("3.14") >= mp.mpf("1.228")
p0 = mp.mpf("1.228")
assert 1 + p0 + p0 ** 2 / 2 + p0 ** 3 / 6 >= mp.mpf("3.2625")
for y in [mp.mpf(v) for v in ("1.31", "1.4", "1.7", "2.5")]:
    for t in [mp.mpf(v) for v in ("1", "1.5", "3")]:
        assert theta(X0, Y0, t) <= 1 + 2 * mp.exp(-mp.pi * t / y)
print("4. cusp constants: P3(1.228) =", mp.nstr(1 + p0 + p0 ** 2 / 2 + p0 ** 3 / 6, 6),
      ">= 3.2625")


# --- 5. the algebra of the six-term inequality -------------------------------------------------
def bs(x, y):
    return [1 / y - C, x * x / y + y - C, (1 - x) ** 2 / y + y - C]


def lhs_rhs(x, y, t):
    b = bs(x, y)
    lhs = mp.mpf(21) / 40 * (mp.pi * t / y) * ((y - SQ3 / 2) ** 2 + (x - mp.mpf(1) / 2) ** 2)
    rhs = 2 * sum(mp.exp(-mp.pi * t * bi) for bi in b) - 6
    return lhs, rhs


rng = np.random.default_rng(1)
for _ in range(50):
    x, y = mp.mpf(rng.uniform(0, 0.5)), mp.mpf(rng.uniform(0.87, 1.31))
    b = bs(x, y)
    s = sum(b)
    assert abs(sum(bi ** 2 for bi in b) - (s ** 2 / 2 + C * s)) < mp.mpf(10) ** -25
    q = ((y - SQ3 / 2) ** 2 + (x - mp.mpf(1) / 2) ** 2) / y
    assert abs(q - s / 2) < mp.mpf(10) ** -25
    cosh_d = 1 + ((x - mp.mpf(1) / 2) ** 2 + (y - SQ3 / 2) ** 2) / (2 * y * SQ3 / 2)
    assert abs(q - SQ3 * (cosh_d - 1)) < mp.mpf(10) ** -25
lam = (mp.mpf(1) / 2 - 7 * mp.pi / 120) * mp.pi * C
assert lam >= mp.mpf(2263) / 2000
cnt5 = 0
for x in np.linspace(0, 0.5, 41):
    for y in np.linspace(0.8661, 1.3099, 41):
        x_, y_ = mp.mpf(x), mp.mpf(y)
        if bs(x_, y_)[2] <= mp.mpf(7) / 20 and y_ >= SQ3 / 2:
            lhs, rhs = lhs_rhs(x_, y_, 1)
            assert lhs <= rhs
            cnt5 += 1
print("5. identities hold; lambda_0 pi c =", mp.nstr(lam, 6), ">= 1.1315; near rho + 1:", cnt5,
      "points")

# --- 6. convexity in t ----------------------------------------------------------------------
for x, y in [(0, 1), (0.1, 1.05), (0.3, 0.97), (0.45, 1.2), (0.2, 1.3)]:
    x_, y_ = mp.mpf(x), mp.mpf(y)
    prev = None
    for t in [mp.mpf(1) + k / mp.mpf(4) for k in range(13)]:
        lhs, rhs = lhs_rhs(x_, y_, t)
        r = rhs / lhs
        if prev is not None:
            assert r >= prev
        prev = r
print("6. right side / left side increases with t at the sample points")

# --- 7. the named input SixTermFar -------------------------------------------------------------
xs = np.linspace(0, 0.5, 501)
ys = np.linspace(np.sqrt(3) / 2, 1.31, 501)
Xg, Yg = np.meshgrid(xs, ys)
cf = 2 / np.sqrt(3)
B1 = 1 / Yg - cf
B2 = Xg ** 2 / Yg + Yg - cf
B3 = (1 - Xg) ** 2 / Yg + Yg - cf
dom = (Xg ** 2 + Yg ** 2 >= 1) & (B3 > 0.35)
L = 21 / 40 * (np.pi / Yg) * ((Yg - np.sqrt(3) / 2) ** 2 + (Xg - 0.5) ** 2)
Rr = 2 * (np.exp(-np.pi * B1) + np.exp(-np.pi * B2) + np.exp(-np.pi * B3)) - 6
ratio = np.where(dom, Rr / np.where(dom, L, 1), np.inf)
k = np.argmin(ratio)
assert ratio.flat[k] >= 1.45
assert abs(Xg.flat[k]) < 0.01 and abs(Yg.flat[k] - 1) < 0.01
print("7a. SixTermFar: smallest ratio", round(float(ratio.flat[k]), 4), "at x =",
      round(float(Xg.flat[k]), 4), ", y =", round(float(Yg.flat[k]), 4))


def P(w, n):
    s, f = mp.mpf(0), mp.mpf(1)
    for j in range(n + 1):
        if j:
            f *= j
        s += w ** j / f
    return s


def exp_lb(w):
    """A lower bound for e^w: odd Taylor polynomials, and (P_3(w/4))^4 when P_3(w/4) >= 0."""
    q = P(w / 4, 3)
    return max(P(w, 5), q ** 4 if q >= 0 else mp.mpf(0))


def b3(x, y):
    return (1 - x) ** 2 / y + y - C


def s_of(x, y):
    return 2 * ((1 - x + x * x + y * y) / y - SQ3)


TH = mp.mpf(7) / 20


def y_low(x1, y0):
    return max(y0, mp.sqrt(max(0, 1 - x1 * x1)))     # the arc x^2 + y^2 >= 1


def box_status(x0, x1, y0, y1):
    """'empty', 'near' (inside b_3 <= 7/20), 'ok' (certified by corner bounds) or 'split'."""
    ye = y_low(x1, y0)
    if ye > y1:
        return "empty"
    b3max = max(b3(x0, ye), b3(x0, y1))       # b_3 decreases in x and is convex in y
    if b3max <= TH:
        return "near"
    w1 = mp.pi * (C - 1 / ye)                 # increases in y
    w2 = -mp.pi * (x1 ** 2 / y1 + y1 - C)     # b_2 increases in x and in y
    w3 = -mp.pi * b3max
    lmax = mp.mpf(21) / 80 * mp.pi * max(s_of(x0, ye), s_of(x0, y1))
    rmin = 2 * (exp_lb(w1) + exp_lb(w2) + exp_lb(w3) - 3)
    return "ok" if rmin >= lmax else "split"


boxes = []


def cover(x0, x1, y0, y1, depth):
    st = box_status(x0, x1, y0, y1)
    if st == "ok":
        boxes.append((x0, x1, y0, y1))
    if st != "split":
        return
    assert depth <= 14, (x0, x1, y0, y1)
    if x1 - x0 > y1 - y0:
        m = (x0 + x1) / 2
        cover(x0, m, y0, y1, depth + 1)
        cover(m, x1, y0, y1, depth + 1)
    else:
        m = (y0 + y1) / 2
        cover(x0, x1, y0, m, depth + 1)
        cover(x0, x1, m, y1, depth + 1)


cover(mp.mpf(0), mp.mpf(1) / 2, mp.mpf("0.86"), mp.mpf("1.31"), 0)
assert len(boxes) <= 100
print("7b. SixTermFar: the domain is covered by", len(boxes), "certified boxes")
