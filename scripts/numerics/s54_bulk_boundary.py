"""S54, bulk and boundary: a zero of a modular form leaving through the cusp.

The family F_lam = E4^3 - lam*E6^2 of weight 12 (lam real, 0 <= lam <= 1).
  lam = 0 : E4^3, a triple zero at rho, order 0 at the cusp.
  0 < lam < 1 : one simple zero, on the line Re(tau) = 1/2, where j = 1728*lam/(lam - 1).
  lam = 1 : 1728*Delta = 1728*eta^24, no zero in the upper half-plane, order 1 at the cusp.

Checks (asserted):
  1. the zero found from j is a zero of F_lam (q-series of E4, E6 computed here);
  2. its image under the Cayley transform w = (tau - i)/(tau + i) tends to the boundary point w = 1;
  3. the valence formula as a contour integral: (1/2 pi i) * integral of F'/F over the boundary of the
     fundamental domain {0 <= Re <= 1, |tau| >= 1, |tau - 1| >= 1, Im <= T} equals the number of zeros
     inside; the two arcs always contribute k/12 = 1 and the top edge contributes -(order at the cusp).
Writes docs/figures/s54_bulk_boundary.svg.  Calibration: these are classical facts.
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, findroot, kleinj, log, cos, sin
import os

mp.dps = 30
NT = 80

def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)

S3 = [sigma(3, n) for n in range(1, NT)]
S5 = [sigma(5, n) for n in range(1, NT)]

def E4E6(tau, deriv=False):
    q = exp(2j * pi * tau)
    e4 = 1 + 240 * sum(S3[n - 1] * q ** n for n in range(1, NT))
    e6 = 1 - 504 * sum(S5[n - 1] * q ** n for n in range(1, NT))
    if not deriv:
        return e4, e6
    d4 = 2j * pi * 240 * sum(n * S3[n - 1] * q ** n for n in range(1, NT))
    d6 = -2j * pi * 504 * sum(n * S5[n - 1] * q ** n for n in range(1, NT))
    return e4, e6, d4, d6

def F(lam, tau):
    e4, e6 = E4E6(tau)
    return e4 ** 3 - lam * e6 ** 2

def dlogF(lam, tau):
    e4, e6, d4, d6 = E4E6(tau, True)
    return (3 * e4 ** 2 * d4 - 2 * lam * e6 * d6) / (e4 ** 3 - lam * e6 ** 2)

def zero_of(lam):
    """The zero of F_lam on Re(tau) = 1/2: J(1/2 + it) = lam/(lam - 1), J = j/1728."""
    target = lam / (lam - 1)
    f = lambda t: kleinj(mpc(0.5, t)).real - target
    lo, hi = sqrt(3) / 2, mpf(1)
    while f(hi) > 0:
        hi *= 1.3
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return mpc(0.5, (lo + hi) / 2)

def cayley(tau):
    return (tau - 1j) / (tau + 1j)

# 1, 2: the path of the zero
lams = [mpf(x) / 100 for x in (1, 5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95, 99)] + [mpf(999) / 1000]
path = []
for lam in lams:
    tau = zero_of(lam)
    assert abs(F(lam, tau)) < mpf(10) ** (-12) * abs(E4E6(tau)[1]) ** 2 + mpf(10) ** (-10), (lam, F(lam, tau))
    w = cayley(tau)
    assert abs(w) < 1
    path.append((lam, tau, w))
heights = [p[1].imag for p in path]
assert all(heights[i] < heights[i + 1] for i in range(len(heights) - 1))
assert abs(path[-1][2] - 1) < abs(path[0][2] - 1)
print("zero of F_lam on Re = 1/2:")
for lam, tau, w in path:
    print(f"  lam = {float(lam):6.3f}   Im tau = {float(tau.imag):8.5f}   |w| = {float(abs(w)):.6f}")

# 3: the valence formula as a contour integral
T = mpf(3)
def contour_parts(lam):
    g = lambda tau: dlogF(lam, tau) / (2j * pi)
    # bottom: arc |tau| = 1 from i (angle pi/2) down to e^{i pi/3}, then arc |tau - 1| = 1 from e^{i pi/3} to 1 + i
    arc1 = quad(lambda th: g(exp(1j * th)) * 1j * exp(1j * th), [pi / 2, pi / 3])
    arc2 = quad(lambda th: g(1 + exp(1j * th)) * 1j * exp(1j * th), [2 * pi / 3, pi / 2])
    up = quad(lambda t: g(mpc(1, t)) * 1j, [1, T])
    top = quad(lambda x: g(mpc(x, T)), [1, 0])
    down = quad(lambda t: g(mpc(0, t)) * 1j, [T, 1])
    return arc1 + arc2, up + down, top

print("valence formula, weight 12 (k/12 = 1):")
for lam, inside, cusp in ((mpf(1) / 2, 1, 0), (mpf(9) / 10, 1, 0), (mpf(1), 0, 1)):
    arcs, sides, top = contour_parts(lam)
    total = arcs + sides + top
    print(f"  lam = {float(lam):4.2f}: arcs = {float(arcs.real):+.6f}, sides = {float(sides.real):+.6f}, "
          f"top = {float(top.real):+.6f}, total = {float(total.real):+.6f}")
    assert abs(total - inside) < mpf(10) ** (-8), (lam, total)
    assert abs(top + cusp) < mpf(10) ** (-6), (lam, top)
    assert abs(sides) < mpf(10) ** (-8)
    assert abs(arcs - 1) < mpf(10) ** (-6)
print("  zeros inside + order at the cusp = 1 in every case")

# figure
def svg():
    W, H, R = 760, 380, 150
    cx, cy = 190, 190
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="sans-serif" font-size="12">',
           f'<rect width="{W}" height="{H}" fill="white"/>',
           f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="#f4f6fb" stroke="#223" stroke-width="1.5"/>',
           f'<text x="{cx - R}" y="22" font-size="13">The zero of E4^3 - lam E6^2 in the disc (Cayley transform)</text>']
    pts = [(cx + float(w.real) * R, cy - float(w.imag) * R) for _, _, w in path]
    w0 = cayley(mpc(0.5, sqrt(3) / 2))
    p0 = (cx + float(w0.real) * R, cy - float(w0.imag) * R)
    tail = [cayley(mpc(0.5, t)) for t in (2.6, 3, 3.5, 4, 5, 6, 8, 11, 16, 25, 40, 80, 200, 1000)]
    tailp = [(cx + float(w.real) * R, cy - float(w.imag) * R) for w in tail]
    allp = [p0] + pts + tailp + [(cx + R, cy)]
    out.append('<polyline fill="none" stroke="#c0392b" stroke-width="2" points="' +
               " ".join(f"{x:.1f},{y:.1f}" for x, y in allp) + '"/>')
    for (lam, _, _), (x, y) in zip(path, pts):
        if float(lam) in (0.1, 0.5, 0.9, 0.99):
            out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.5" fill="#c0392b"/>')
            out.append(f'<text x="{x + 6:.1f}" y="{y - 6:.1f}">lam = {float(lam):g}</text>')
    out.append(f'<circle cx="{p0[0]:.1f}" cy="{p0[1]:.1f}" r="5" fill="#223"/>')
    out.append(f'<text x="{p0[0] - 110:.1f}" y="{p0[1] + 4:.1f}">lam = 0: triple zero (rho)</text>')
    out.append(f'<circle cx="{cx + R}" cy="{cy}" r="5" fill="#1f77b4"/>')
    out.append(f'<text x="{cx + R - 96}" y="{cy + 22}">cusp: lam = 1, eta^24</text>')
    wi = cayley(mpc(0, 1))
    out.append(f'<circle cx="{cx + float(wi.real) * R:.1f}" cy="{cy - float(wi.imag) * R:.1f}" r="3" fill="#555"/>')
    out.append(f'<text x="{cx + 6}" y="{cy + 14}">i</text>')
    # right panel: where the weight 12 sits
    x0, y0, w, h = 430, 60, 290, 230
    out.append(f'<text x="{x0}" y="22" font-size="13">Bulk + boundary = k/12 = 1</text>')
    out.append(f'<line x1="{x0}" y1="{y0 + h}" x2="{x0 + w}" y2="{y0 + h}" stroke="#223"/>')
    out.append(f'<line x1="{x0}" y1="{y0}" x2="{x0}" y2="{y0 + h}" stroke="#223"/>')
    out.append(f'<text x="{x0 + w - 20}" y="{y0 + h + 16}">lam</text>')
    out.append(f'<text x="{x0 - 14}" y="{y0 + 4}">1</text><text x="{x0 - 14}" y="{y0 + h + 4}">0</text>')
    out.append(f'<text x="{x0 - 4}" y="{y0 + h + 16}">0</text><text x="{x0 + w - 44}" y="{y0 + h + 16}">1</text>')
    xe = x0 + w - 40
    out.append(f'<line x1="{x0}" y1="{y0}" x2="{xe}" y2="{y0}" stroke="#c0392b" stroke-width="3"/>')
    out.append(f'<circle cx="{xe}" cy="{y0 + h}" r="4" fill="#c0392b"/>')
    out.append(f'<text x="{x0 + 20}" y="{y0 - 8}" fill="#c0392b">zeros in the bulk (weighted)</text>')
    out.append(f'<line x1="{x0}" y1="{y0 + h}" x2="{xe}" y2="{y0 + h}" stroke="#1f77b4" stroke-width="3"/>')
    out.append(f'<circle cx="{xe}" cy="{y0}" r="4" fill="#1f77b4"/>')
    out.append(f'<text x="{x0 + 20}" y="{y0 + h - 8}" fill="#1f77b4">order at the cusp</text>')
    out.append(f'<text x="{x0}" y="{y0 + h + 44}">At lam = 1 the zero has left through the cusp:</text>')
    out.append(f'<text x="{x0}" y="{y0 + h + 60}">the form is 1728 eta^24, all of it on the boundary.</text>')
    out.append('</svg>')
    return "\n".join(out)

here = os.path.dirname(os.path.abspath(__file__))
fig = os.path.join(here, "..", "..", "docs", "figures", "s54_bulk_boundary.svg")
with open(fig, "w") as fh:
    fh.write(svg())
print("figure written: docs/figures/s54_bulk_boundary.svg")
print("ALL CHECKS PASSED")
