r"""Heegner points on 11a1 from our own level-11 form (probe for the unpublished plan of S48, 26 Nov 2026). Needs mpmath.

E: y^2 + y = x^3 - x^2 - 10x - 20 (Cremona 11a1 = LMFDB 11.a2 = X_0(11)), f = eta(z)^2 eta(11z)^2 = sum a_n q^n.
The modular parametrisation is the Abel-Jacobi map of S36(d): phi(tau) = 2 pi i int_{i oo}^{tau} f = sum (a_n/n) q^n,
with values in C/Lambda_f. A Heegner point is phi at a CM point tau = (-b + sqrt(D))/(2a), 11 | a, b^2 - 4ac = D.

Asserts (70 digits, mpmath; the last block exact, integers only):
A. The periods phi(g tau0) - phi(tau0) of seven elements g of Gamma_0(11) lie in Z Omega + Z omega2, with
   Omega = 5 L(f, 1) = 1.26920930427955... (S35(f, g)) and omega2 = Omega/2 + 1.45881661693850... i.
B. Uniformisation check: with x = wp(z) + 1/3, y = (wp'(z) - 1)/2 (b_2 = -4, a_3 = 1), z = Omega/5 gives the torsion
   point (16, -61) = 2 (5, 5) of S35(b). (Manin constant 1 is used: Lambda_E = Lambda_f, [source, S].)
C. Heegner points for D = -7, -8, -19, -43 (class number 1; 11 splits in each field; -43 added in S48 stage 1(a)):
   the values are, to 60 digits,
       D = -7:  ((1 - sqrt(-7))/2, -2 - 2 sqrt(-7)),
       D = -8:  (-3 + sqrt(-2), 3 + 3 sqrt(-2)),
       D = -19: (-7 + 2 sqrt(-19), 37 + 2 sqrt(-19)),
       D = -43: (53 + 4 sqrt(-43), -347 - 44 sqrt(-43)).
   2 Re z is a multiple of Omega/5 (the trace to Q is torsion), and Im z / Im omega2 is printed (not a small rational).
D. **Exact**: each of the four points satisfies the equation of E in Z[sqrt(D)] (integer arithmetic on pairs).

Not asserted: that the points have infinite order (expected: L(E, 1) != 0 and the sign of E over K is -1), and
heights (Gross-Zagier). Record: the unpublished plan of S48 section 3; docs/NUMERICS.md.
"""
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, exp, pi, sqrt, pslq, nstr
mp.dps = 70
N = 900
# a_n of f = eta(z)^2 eta(11z)^2 = q prod (1-q^n)^2 (1-q^11n)^2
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
def per(g):
    A, B, C, D = g
    t0 = mpc(-D, 1)/C
    return phi(mpc(A, 1)/C) - phi(t0)
gs = [(6,1,11,2), (7,5,11,8), (8,5,11,7), (4,1,11,3), (3,1,11,4), (2,1,11,6), (10,-1,11,-1)]
ws = [per(g) for g in gs]
L1 = 2*sum(a[n]/mpf(n)*exp(-2*pi*n/sqrt(11)) for n in range(1, N+1))
Om = 5*L1
print("L(f,1) =", nstr(L1, 20), " Omega = 5L =", nstr(Om, 20))
ims = sorted(abs(w.imag) for w in ws if abs(w.imag) > 1e-20)
y0 = ims[0]
w2 = [w for w in ws if abs(abs(w.imag) - y0) < 1e-30][0]
if w2.imag < 0: w2 = -w2
w2 = mpc(w2.real - Om*mp.floor(w2.real/Om), w2.imag)
for w in ws:
    n2 = w.imag/w2.imag; n1 = (w.real - n2*w2.real)/Om
    assert abs(n2 - mp.nint(n2)) < 1e-40 and abs(n1 - mp.nint(n1)) < 1e-40, (n1, n2)
assert abs(w2.real/Om - mpf(1)/2) < mpf(10)**-60
print("A. seven periods lie in Z Omega + Z omega2, omega2 = Omega/2 + %s i" % nstr(w2.imag, 18))
tauL = w2/Om; qL = exp(2j*pi*tauL)
def wp(z):
    # reduce z mod lattice into the strip
    n2 = mp.floor(z.imag/w2.imag + mpf(1)/2); z = z - n2*w2
    u = exp(2j*pi*z/Om); c = (2j*pi/Om)
    s = mpf(1)/12 + u/(1-u)**2; d = u*(1+u)/(1-u)**3
    qn = mpc(1)
    for n in range(1, 40):
        qn *= qL
        s += qn*u/(1-qn*u)**2 + (qn/u)/(1-qn/u)**2 - 2*qn/(1-qn)**2
        d += qn*u*(1+qn*u)/(1-qn*u)**3 - (qn/u)*(1+qn/u)/(1-qn/u)**3
    return c**2*s, c**3*d
def point(z):
    p, dp = wp(z)
    return p + mpf(1)/3, (dp - 1)/2
x5, y5 = point(mpc(Om/5))
assert abs(x5 - 16) < mpf(10)**-60 and abs(y5 + 61) < mpf(10)**-60
print("B. z = Omega/5 gives (16, -61) = 2(5, 5)")
EXPECT = {-7: ((Fr(1, 2), Fr(-1, 2)), (Fr(-2), Fr(-2)), 7),      # (re, coefficient of sqrt(-m)), m
          -8: ((Fr(-3), Fr(1)), (Fr(3), Fr(3)), 2),
          -19: ((Fr(-7), Fr(2)), (Fr(37), Fr(2)), 19),
          -43: ((Fr(53), Fr(4)), (Fr(-347), Fr(-44)), 43)}
for (D, bb, aa) in [(-7, 9, 11), (-8, 6, 11), (-19, 5, 11), (-43, 1, 11)]:
    assert (bb*bb - D) % (4*aa) == 0
    tau = mpc(-bb, sqrt(-D))/(2*aa)
    z = phi(tau)
    x, y = point(z)
    (xr, xi), (yr, yi), m = EXPECT[D]
    r = sqrt(m)
    assert abs(x - mpc(mpf(xr.numerator)/xr.denominator, r*xi.numerator/xi.denominator)) < mpf(10)**-60, (D, x)
    assert abs(y - mpc(mpf(yr.numerator)/yr.denominator, r*yi.numerator/yi.denominator)) < mpf(10)**-60, (D, y)
    k = 2*z.real/(Om/5)
    assert abs(k - mp.nint(k)) < mpf(10)**-60
    print("C. D = %d, tau = (%d + sqrt(%d))/%d: x = %s + %s sqrt(-%d), y = %s + %s sqrt(-%d); 2 Re z = %d Omega/5;"
          " Im z / Im omega2 = %s" % (D, -bb, D, 2*aa, xr, xi, m, yr, yi, m, int(mp.nint(k)), nstr(z.imag/w2.imag, 18)))
    # D. exact check in Q(sqrt(-m)): pairs (u, v) = u + v s, s^2 = -m
    def mul(p, q):
        return (p[0]*q[0] - m*p[1]*q[1], p[0]*q[1] + p[1]*q[0])
    X, Y = (xr, xi), (yr, yi)
    X2 = mul(X, X); X3 = mul(X2, X); Y2 = mul(Y, Y)
    lhs = (Y2[0] + Y[0], Y2[1] + Y[1])
    rhs = (X3[0] - X2[0] - 10*X[0] - 20, X3[1] - X2[1] - 10*X[1])
    assert lhs == rhs, (D, lhs, rhs)
print("D. all four points satisfy y^2 + y = x^3 - x^2 - 10x - 20 exactly")
print("\nall assertions passed")
