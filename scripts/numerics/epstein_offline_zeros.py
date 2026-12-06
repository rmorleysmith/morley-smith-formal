"""S42 stage 2: symmetry is not stability. Zeros of the Epstein zeta function of x^2 + 5y^2.

  Z(s) = sum' (x^2 + 5y^2)^-s = A(s) + B(s),
  A(s) = zeta(s) L(s, chi_-20)   (the Dedekind zeta function of Q(sqrt -5)),
  B(s) = L(s, chi_-4) L(s, chi_5) (the L-function of the genus character).

A, B and Z have the same functional equation: xi_F(s) = (sqrt 5 / pi)^s Gamma(s) F(s) is invariant
under s -> 1 - s. A and B are products of Dirichlet L-functions, so all their zeros in the strip lie
on Re s = 1/2 (the Riemann hypothesis for Dirichlet L-functions; formal proof certified 21 Nov 2026).
Their sum has no Euler product.

Floating point (double precision), standard library, about half a minute. Asserts:
0. The evaluator: zeta(2), Catalan's constant, the first zero of zeta, the Dirichlet series of Z at
   Re s = 4, and the functional equation of Z at five points of the strip (relative error < 1e-10).
1. On the line: with theta(t) = Im log Gamma(1/2 + it) + t log(sqrt 5 / pi), the functions
   e^{i theta} F(1/2 + it) are real (imaginary part < 1e-9). Sign changes for 0.05 <= t <= 100:
   A 105, B 104, Z 79.
2. Argument principle on the rectangle [-1, 2] x [0.05, 100]: zeros of A, B, Z = 105, 104, 105.
   So A and B have all their zeros on the line there, and Z has 26 zeros off it.
3. Those 26 zeros: 13 with Re s > 1/2 found by Newton's method, and their mirror images 1 - conj(s).
   Each of the 13 is enclosed by a circle on which Z has winding number 1 and stays away from 0 (the
   smallest |Z| on 48 sample points is at least 4 times the largest jump between neighbours). This is
   a floating-point enclosure with margins, not interval arithmetic.
4. No zero of Z with Re s >= 1 and 0.05 <= t <= 100 (argument principle on [1, 2] x [0.05, 100]).
"""
import cmath
import math
from fractions import Fraction

# ---------------------------------------------------------------- the evaluator
def bernoulli(m):
    B = [Fraction(0)] * (m + 1); B[0] = Fraction(1)
    for n in range(1, m + 1):
        B[n] = -sum(Fraction(math.comb(n + 1, k)) * B[k] for k in range(n)) / (n + 1)
    return B
MB, Q, NT = 24, 20, 40
_B = bernoulli(2 * MB)
COEF = [float(_B[2 * k] / math.factorial(2 * k)) for k in range(MB + 1)]
LOGS = {n: math.log(n) for n in range(1, Q * (NT + 1) + 1)}

def classes(s):
    """H_r(s) = sum_{m >= 0} (20 m + r)^-s for r = 1..20, by Euler-Maclaurin summation."""
    H = [0j] * (Q + 1)
    qs = cmath.exp(-s * math.log(Q))
    for r in range(1, Q + 1):
        tot = 0j
        for m in range(NT):
            tot += cmath.exp(-s * LOGS[Q * m + r])
        x = NT + r / Q
        xs = cmath.exp(-s * math.log(x))
        tail = xs * x / (s - 1) + xs / 2
        poch, xpow = s, xs / x
        for k in range(1, MB + 1):
            tail += COEF[k] * poch * xpow
            poch *= (s + 2 * k - 1) * (s + 2 * k); xpow /= x * x
        H[r] = tot + qs * tail
    return H

def chi_m4(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
def chi_5(n): return (0, 1, -1, -1, 1)[n % 5]
C4 = [chi_m4(r) for r in range(Q + 1)]
C5 = [chi_5(r) for r in range(Q + 1)]
C20 = [a * b for a, b in zip(C4, C5)]

def parts(s):
    """zeta(s), L(s, chi_-20), L(s, chi_-4), L(s, chi_5)."""
    H = classes(s)
    rng = range(1, Q + 1)
    return (sum(H[1:]), sum(C20[r] * H[r] for r in rng), sum(C4[r] * H[r] for r in rng),
            sum(C5[r] * H[r] for r in rng))

def AB(s):
    z, l20, l4, l5 = parts(s)
    return z * l20, l4 * l5

def Z(s):
    a, b = AB(s)
    return a + b

def loggamma(z):
    n, acc = 0, 0j
    while (z + n).real < 20:
        acc += cmath.log(z + n); n += 1
    w = z + n
    st = (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2 * math.pi)
    w2, t = w * w, 1 / w
    for c in (1 / 12, -1 / 360, 1 / 1260, -1 / 1680, 1 / 1188, -691 / 360360, 1 / 156):
        st += c * t; t /= w2
    return st - acc

LG = math.log(math.sqrt(5) / math.pi)
T0, T1 = 0.05, 100.0

# ---------------------------------------------------------------- 0. checks of the evaluator
z, l20, l4, l5 = parts(2 + 0j)
assert abs(z - math.pi ** 2 / 6) < 1e-12 and abs(l4 - 0.915965594177219015) < 1e-12
assert abs(parts(complex(0.5, 14.134725141734693790))[0]) < 1e-12
r0 = [0] * 4001
for x in range(-64, 65):
    for y in range(-29, 30):
        n = x * x + 5 * y * y
        if 0 < n <= 4000:
            r0[n] += 1
for s in (4 + 0j, 4 + 37.3j, 4 + 99j):
    direct = sum(r0[n] * cmath.exp(-s * math.log(n)) for n in range(1, 4001))
    assert abs(Z(s) - direct) < 1e-9, (s, Z(s), direct)
fe_err = 0.0
for s in (0.3 + 7j, 0.8 + 33.3j, 1.3 + 71j, -0.4 + 99.5j, 0.5 + 50j):
    lhs = Z(1 - s) / Z(s)
    rhs = cmath.exp((2 * s - 1) * LG + loggamma(s) - loggamma(1 - s))
    fe_err = max(fe_err, abs(lhs / rhs - 1))
assert fe_err < 1e-10, fe_err
print(f"0. evaluator: zeta(2), Catalan, first zero of zeta, Dirichlet series at Re s = 4; "
      f"functional equation of Z to {fe_err:.0e}")

# ---------------------------------------------------------------- 1. zeros on the line
STEP = 0.005
ts = [STEP * k for k in range(round(T0 / STEP), round(T1 / STEP) + 1)]
HA, HB, HZ = [], [], []
max_im = 0.0
for t in ts:
    s = complex(0.5, t)
    ph = cmath.exp(1j * (loggamma(s).imag + t * LG))
    a, b = AB(s)
    a, b = ph * a, ph * b
    max_im = max(max_im, abs(a.imag), abs(b.imag))
    HA.append(a.real); HB.append(b.real); HZ.append(a.real + b.real)
assert max_im < 1e-9, max_im
def sign_changes(v): return [i for i in range(len(v) - 1) if v[i] * v[i + 1] < 0]
on_line = {name: sign_changes(v) for name, v in (("A", HA), ("B", HB), ("Z", HZ))}
counts_line = {k: len(v) for k, v in on_line.items()}
assert counts_line == {"A": 105, "B": 104, "Z": 79}, counts_line
print(f"1. sign changes on Re s = 1/2, {T0} <= t <= {T1}: A {counts_line['A']}, B {counts_line['B']}, "
      f"Z {counts_line['Z']}")

# ---------------------------------------------------------------- 2. argument principle
def rectangle(sa, sb, ta, tb, h=0.004):
    pts = []
    n = max(2, int((sb - sa) / h)); pts += [complex(sa + (sb - sa) * k / n, ta) for k in range(n)]
    n = max(2, int((tb - ta) / h)); pts += [complex(sb, ta + (tb - ta) * k / n) for k in range(n)]
    n = max(2, int((sb - sa) / h)); pts += [complex(sb - (sb - sa) * k / n, tb) for k in range(n)]
    n = max(2, int((tb - ta) / h)); pts += [complex(sa, tb - (tb - ta) * k / n) for k in range(n)]
    pts.append(pts[0])
    return pts

def windings(pts):
    """Winding numbers of A, B, Z along a closed polygon, and the largest phase step."""
    wa = wb = wz = worst = 0.0
    pa, pb = AB(pts[0])
    for p in pts[1:]:
        a, b = AB(p)
        da, db, dz = cmath.phase(a / pa), cmath.phase(b / pb), cmath.phase((a + b) / (pa + pb))
        worst = max(worst, abs(da), abs(db), abs(dz))
        wa += da; wb += db; wz += dz
        pa, pb = a, b
    tau = 2 * math.pi
    return wa / tau, wb / tau, wz / tau, worst

wa, wb, wz, worst = windings(rectangle(-1.0, 2.0, T0, T1))
assert worst < 0.5, worst                                # phase steps far below pi
assert max(abs(wa - 105), abs(wb - 104), abs(wz - 105)) < 1e-6, (wa, wb, wz)
print(f"2. zeros in [-1, 2] x [{T0}, {T1}] by the argument principle: A {round(wa)}, B {round(wb)}, "
      f"Z {round(wz)} (largest phase step {worst:.2f})")

# ---------------------------------------------------------------- 3. the zeros of Z off the line
def newton(s):
    for _ in range(25):
        f, h = Z(s), 1e-6
        d = (Z(s + h) - Z(s - h)) / (2 * h)
        if d == 0:
            return None
        step = f / d
        if abs(step) > 0.3:
            step *= 0.3 / abs(step)
        s -= step
        if abs(step) < 1e-13:
            break
    return s if abs(Z(s)) < 1e-10 else None

right = []
for ti in range(1, 401):
    for sg in (0.7, 0.9):
        r = newton(complex(sg, 0.25 * ti))
        if r is None or not (T0 < r.imag <= T1) or not (0.5 + 1e-6 < r.real < 2):
            continue
        if all(abs(r - q) > 1e-6 for q in right):
            right.append(r)
right.sort(key=lambda w: w.imag)
assert len(right) == 13, len(right)
worst_ratio = float("inf")
for r in right:
    mirror = complex(1 - r.real, r.imag)
    assert abs(Z(mirror)) < 1e-9, (r, abs(Z(mirror)))    # 1 - conj(s) is a zero as well
    rho = min(0.02, (r.real - 0.5) / 4)
    vals = [Z(r + rho * cmath.exp(2j * math.pi * k / 48)) for k in range(49)]
    wind = sum(cmath.phase(vals[k + 1] / vals[k]) for k in range(48)) / (2 * math.pi)
    smallest = min(abs(v) for v in vals)
    jump = max(abs(vals[k + 1] - vals[k]) for k in range(48))
    assert abs(wind - 1) < 1e-9 and smallest >= 4 * jump, (r, wind, smallest, jump)
    worst_ratio = min(worst_ratio, smallest / jump)
off = 2 * len(right)
assert counts_line["Z"] + off == round(wz) == 105
first = right[0]
assert abs(first - complex(0.9329696975, 15.6682495313)) < 1e-8
print(f"3. zeros of Z off the line: {off} (13 pairs s, 1 - conj s); on the line {counts_line['Z']}; "
      f"total {counts_line['Z'] + off}; proportion on the line {counts_line['Z'] / 105:.3f}")
print(f"   circles: winding number 1, min |Z| / max jump >= {worst_ratio:.1f}")
print("   zeros with Re s > 1/2:")
for r in right:
    print(f"     {r.real:.10f} + {r.imag:.10f} i")

# ---------------------------------------------------------------- 4. nothing to the right of Re s = 1
_, _, wz1, worst1 = windings(rectangle(1.0, 2.0, T0, T1))
assert worst1 < 0.5 and abs(wz1) < 1e-6, (wz1, worst1)
assert max(r.real for r in right) < 0.94
print(f"4. no zero of Z with Re s >= 1, {T0} <= t <= {T1}; the largest real part is "
      f"{max(r.real for r in right):.6f}")
print("all stage 2 assertions passed")
