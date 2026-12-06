r"""Points of 11a1 as extension classes: coordinates in R^2/Z^2 (S48 stage 5(a), 26 Nov 2026). Needs mpmath.

E = C/Lambda, Lambda = Z Omega + Z omega2 (heegner_points_11a.py). A point z mod Lambda is the class of the extension
E_z of Z by Lambda (period map (h, n) -> h - n z; TauTrack/MixedHodge/PointExtension.lean). Writing z = a Omega + b omega2
with a, b real, the class is (a, b) in R^2/Z^2: split iff a, b integers, of finite order iff a, b rational.

Asserts (50 digits):
A. The cusp class: phi(0) = 2 phi(i/sqrt 11) = L(f, 1) = Omega/5 (W_11 f = -f), so (a, b) = (1/5, 0); n z is a
   period iff 5 | n, for n = 1..25 (Lean: cusp_extension_split_iff, addOrderOf_extClass_cusp).
B. The Heegner classes z_D, D = -7, -8, -19, -43: 5 (2a + b) is an integer (z + conj z is 5-torsion: the trace),
   and no multiple n z_D, n = 1..2000, is a period (distance of n b from Z stays above 1e-7). Infinite order for
   every n: Lean (not_isOfFinAddOrder_twistPoint_*) with the script-level link (HU) of stage 1.
C. The Baer sum is the sum of points: the point of z_{-7} + z_{-8} is the chord sum of the two points on E, and the
   point of 2 z_{-7} is the tangent double (to 1e-40).
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr
mp.dps = 50
N = 420
P = [0]*(N+1); P[0] = 1
for m in range(1, N+1):
    for step in (m, 11*m):
        if step > N: continue
        for _ in range(2):
            for i in range(N, step-1, -1):
                P[i] -= P[i-step]
a = [0] + P[:N]
assert a[1:8] == [1, -2, -1, 2, 1, 2, -2]
def phi(tau):
    q = exp(2j*pi*tau); s = mpc(0); qn = mpc(1)
    for n in range(1, N+1):
        qn *= q; s += a[n]*qn/n
    return s
tiny = mpf(10)**-40
z0 = 2*phi(mpc(0, 1)/sqrt(11))                       # phi(0), by W_11
Om = 5*z0.real
assert abs(z0.imag) < tiny and abs(Om - mpf("1.26920930427955")) < mpf(10)**-13
g = (3, 1, 11, 4)                                     # an element of Gamma_0(11) whose period completes a basis
w2 = phi(mpc(g[0], 1)/g[2]) - phi(mpc(-g[3], 1)/g[2])
if w2.imag < 0: w2 = -w2
w2 = mpc(w2.real - Om*mp.floor(w2.real/Om), w2.imag)
assert abs(w2.real - Om/2) < tiny and abs(w2.imag - mpf("1.45881661693850")) < mpf(10)**-13
def coords(z):
    b = z.imag/w2.imag
    return (z.real - b*w2.real)/Om, b
def dist(x):
    return abs(x - mp.nint(x))
# A. the cusp class
a0, b0 = coords(z0)
assert abs(a0 - mpf(1)/5) < tiny and abs(b0) < tiny
for n in range(1, 26):
    assert (dist(n*a0) < tiny and dist(n*b0) < tiny) == (n % 5 == 0)
print("A. cusp class: (a, b) = (1/5, 0); n z is a period iff 5 | n (n <= 25)")
# B. the Heegner classes
Z = {}
for (D, bb, aa) in [(-7, 9, 11), (-8, 6, 11), (-19, 5, 11), (-43, 1, 11)]:
    z = phi(mpc(-bb, sqrt(-D))/(2*aa)); Z[D] = z
    aD, bD = coords(z)
    k = 5*(2*aD + bD)
    assert dist(k) < tiny
    low = min(max(dist(n*aD), dist(n*bD)) for n in range(1, 2001))
    assert low > mpf(10)**-7, (D, low)
    print("B. D = %d: z = %s, (a, b) = (%s, %s) mod 1; 5(2a + b) = %d; min distance to a period, n <= 2000: %s"
          % (D, nstr(z, 12), nstr(aD - mp.floor(aD), 15), nstr(bD - mp.floor(bD), 15), int(mp.nint(k)), nstr(low, 3)))
# C. Baer sum = sum of points
tauL = w2/Om; qL = exp(2j*pi*tauL)
def point(z):
    n2 = mp.floor(z.imag/w2.imag + mpf(1)/2); z = z - n2*w2
    u = exp(2j*pi*z/Om); c = 2j*pi/Om
    s = mpf(1)/12 + u/(1-u)**2; d = u*(1+u)/(1-u)**3
    qn = mpc(1)
    for n in range(1, 30):
        qn *= qL
        s += qn*u/(1-qn*u)**2 + (qn/u)/(1-qn/u)**2 - 2*qn/(1-qn)**2
        d += qn*u*(1+qn*u)/(1-qn*u)**3 - (qn/u)*(1+qn/u)/(1-qn/u)**3
    return c**2*s + mpf(1)/3, (c**3*d - 1)/2
def chord(p1, p2):
    (x1, y1), (x2, y2) = p1, p2
    if abs(x1 - x2) < tiny:
        lam = (3*x1*x1 - 2*x1 - 10)/(2*y1 + 1)
    else:
        lam = (y2 - y1)/(x2 - x1)
    x3 = lam*lam + 1 - x1 - x2
    return x3, -lam*(x3 - x1) - y1 - 1
p7, p8 = point(Z[-7]), point(Z[-8])
s1, s2 = point(Z[-7] + Z[-8]), chord(p7, p8)
assert abs(s1[0] - s2[0]) < tiny and abs(s1[1] - s2[1]) < tiny
d1, d2 = point(2*Z[-7]), chord(p7, p7)
assert abs(d1[0] - d2[0]) < tiny and abs(d1[1] - d2[1]) < tiny
print("C. point(z_-7 + z_-8) = P_-7 + P_-8 = (%s, %s); point(2 z_-7) = 2 P_-7" % (nstr(s1[0], 12), nstr(s1[1], 12)))
print("\nall assertions passed")
