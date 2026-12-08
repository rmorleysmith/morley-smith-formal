"""Witness for tau-track/TauTrack/Szpiro/Montgomery.lean.

Theta(tau, t) = sum_{(c, d) in Z^2} exp(-pi t |c tau + d|^2 / y)  (the corpus's epsteinTheta).

1. The constants of the proved cusp case (epsteinTheta_rho_le_of_one_le):
     Theta_rho(t) <= 1 + 6 e^{-a} + e^{-3a/2} Theta_rho(t/2),  a = 2 pi t / sqrt 3,
     Theta_rho(2) <= 21/20,  and  1 + 6 e^{-a} + (21/10) e^{-3a/2} <= 1 + 2 e^{-2 pi t/3}  (t >= 1).
2. The named input MontgomeryCompact: Theta_rho(t) <= Theta_tau(t) for tau = x + iy with
   0 <= x <= 1/2, |tau| >= 1, y < 3/2 and t >= 1 (Montgomery 1988), on a grid, together with the
   strict inequality away from rho and the second-order behaviour at rho.
3. Montgomery's two steps, the finer named inputs ThetaReToHalf (x-monotonicity toward
   Re tau = 1/2) and ThetaHalfLineMinimal (y-monotonicity on Re tau = 1/2), on a grid.
Assertions are inequalities only (interval or margin statements).
"""
import mpmath as mp

mp.mp.dps = 40
R = 14                                   # |c|, |d| <= R: the tail is below exp(-pi * 196 / 1.5)
SQ3 = mp.sqrt(3)
RHO = mp.mpc(mp.mpf(1) / 2, SQ3 / 2)     # rho + 1, the corner of the fundamental domain at x = 1/2


def theta_m1(tau, t):
    """Theta(tau, t) - 1, summed over (c, d) != 0 (no cancellation against the term 1)."""
    x, y = mp.re(tau), mp.im(tau)
    tot = mp.mpf(0)
    for c in range(-R, R + 1):
        for d in range(-R, R + 1):
            if c or d:
                q = ((c * x + d) ** 2) / y + c * c * y
                tot += mp.exp(-mp.pi * t * q)
    return tot


def theta(tau, t):
    return 1 + theta_m1(tau, t)


# --- 1. the constants of the cusp case ---------------------------------------------------------
th2 = theta(RHO, 2)
print("Theta_rho(1) =", mp.nstr(theta(RHO, 1), 20), " Theta_rho(2) =", mp.nstr(th2, 20))
assert th2 <= mp.mpf(21) / 20
for t in [mp.mpf(v) for v in ("0.5", "1", "1.5", "2", "3", "5", "10")]:
    a = 2 * mp.pi * t / SQ3
    lhs = theta_m1(RHO, t)
    rhs = 6 * mp.exp(-a) + mp.exp(-3 * a / 2) * theta(RHO, t / 2)
    assert lhs <= rhs
for t in [1 + mp.mpf(k) / 4 for k in range(0, 80)]:
    a = 2 * mp.pi * t / SQ3
    bound = 6 * mp.exp(-a) + mp.mpf(21) / 10 * mp.exp(-3 * a / 2)
    assert bound <= 2 * mp.exp(-2 * mp.pi * t / 3)
    assert theta_m1(RHO, t) <= bound
print("cusp constants: checked for t in [1, 20.75]")
# the margin at t = 1, where it is smallest
a1 = 2 * mp.pi / SQ3
print("t = 1: 6e^{-a} + 2.1 e^{-3a/2} =", mp.nstr(6 * mp.exp(-a1) + 2.1 * mp.exp(-1.5 * a1), 10),
      " vs 2e^{-2pi/3} =", mp.nstr(2 * mp.exp(-2 * mp.pi / 3), 10))

# --- 2. the compact region --------------------------------------------------------------------
mp.mp.dps = 30
T_VALUES = [mp.mpf(v) for v in ("1", "1.1", "1.3", "1.6", "2", "2.5", "3.2", "4", "5", "6.5", "8",
                                "11", "15", "20", "30")]
rho_vals = {t: theta_m1(RHO, t) for t in T_VALUES}
worst_rel = mp.inf
count = 0
for i in range(0, 21):
    x = mp.mpf(i) / 40                   # 0 <= x <= 1/2
    y_low = mp.sqrt(1 - x * x)
    for yy in (0, mp.mpf("0.001"), mp.mpf("0.01"), mp.mpf("0.03"), mp.mpf("0.07"),
               mp.mpf("0.12"), mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.45"), mp.mpf("0.6")):
        y = y_low + yy
        if y >= mp.mpf(3) / 2:
            continue
        tau = mp.mpc(x, y)
        dist = abs(tau - RHO)
        for t in T_VALUES:
            diff = theta_m1(tau, t) - rho_vals[t]
            count += 1
            assert diff > -mp.mpf(10) ** -25 * rho_vals[t], (x, y, t, diff)
            if dist > mp.mpf("0.01"):
                rel = diff / rho_vals[t]
                worst_rel = min(worst_rel, rel)
                assert diff > 0, (x, y, t, diff)
print("compact region:", count, "points; min (Theta_tau - Theta_rho)/(Theta_rho - 1)",
      "away from rho:", mp.nstr(worst_rel, 8))
assert worst_rel > 0

# second order at rho: Theta(rho + h e^{i phi}) - Theta(rho) ~ C h^2 with C > 0, inside the domain
for t in (mp.mpf(1), mp.mpf(3), mp.mpf(10)):
    for phi in (mp.pi * k / 12 for k in range(7, 12)):   # directions pointing into the domain
        h = mp.mpf("1e-4")
        tau = RHO + h * mp.exp(1j * phi)
        if abs(tau) < 1:
            continue
        diff = theta_m1(tau, t) - rho_vals.get(t, theta_m1(RHO, t))
        assert diff > 0
print("second-order positivity at rho: checked")

# --- 3. Montgomery's two steps (ThetaReToHalf, ThetaHalfLineMinimal) ---------------------------
#   M1: Theta(x + iy) is nonincreasing in 0 <= x <= 1/2, hence >= Theta(1/2 + iy);
#   M2: Theta(1/2 + iy) is nondecreasing in y >= sqrt 3/2, hence >= Theta(rho + 1).
TOL = mp.mpf(10) ** -20
YS = [SQ3 / 2 + mp.mpf(k) / 50 for k in range(0, 32)]          # sqrt3/2 <= y < 3/2
TS = [mp.mpf(v) for v in ("1", "1.5", "2", "3", "4", "6", "9", "14", "20", "30")]
steps = 0
for t in TS:
    base = rho_vals.get(t, theta_m1(RHO, t))
    prev_line = None
    for y in YS:
        line = theta_m1(mp.mpc(mp.mpf(1) / 2, y), t)
        assert line >= base * (1 - TOL)                          # M2 at (y, t)
        if prev_line is not None:
            assert line >= prev_line * (1 - TOL)                  # y-monotone on the line
        prev_line = line
        prev = None
        for i in range(0, 21):
            v = theta_m1(mp.mpc(mp.mpf(i) / 40, y), t)
            steps += 1
            assert v >= line * (1 - TOL)                          # M1 at (x, y, t)
            if prev is not None:
                assert v <= prev * (1 + TOL)                      # x-monotone
            prev = v
print("Montgomery's two steps:", steps, "grid points, x- and y-monotonicity checked")
print("all checks passed")
