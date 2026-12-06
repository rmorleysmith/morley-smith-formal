r"""u(z) = (eta(z)/eta(11z))^12 on X_0(11): the numbers for S48 stage 7(b) (26 Nov 2026). Standard library.

The theorems are Lean (TauTrack/EtaQuotients/Level11Function.lean). This script records the numbers quoted in
docs/batches/S48-progress.md. u(z) = q^-5 prod ((1 - q^n)/(1 - q^{11n}))^12, q = exp(2 pi i z).

Asserts:
A. (exact) q^5 u = 1 - 12q + 54q^2 - 88q^3 - 99q^4 + 540q^5 - 418q^6 - 648q^7 + 594q^8 + 836q^9 + 1056q^10
   - 4092q^11 + ... : integer coefficients, constant term 1; they agree with those of prod (1 - q^n)^12 up to q^10
   and differ at q^11 (by 12).
B. (double precision, relative error below 1e-9) invariance under Gamma_0(11): u(g z) = u(z) for
   g = [[1, 0], [11, 1]], [[3, 1], [11, 4]], [[5, -1], [11, -2]], [[10, 1], [-11, -1]] at three points z.
C. (the same precision) the Fricke relation u(-1/(11z)) u(z) = 11^6 = 1771561 at three points; at the fixed point
   z = i/sqrt(11): u = 11^3 = 1331.
"""
import cmath
import math

N = 40
def euler_power(e, step, n):
    c = [0] * (n + 1); c[0] = 1
    for m in range(step, n + 1, step):
        for _ in range(e):
            for i in range(n, m - 1, -1):
                c[i] -= c[i - m]
    return c
def mul(a, b, n):
    out = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(n + 1 - i):
                out[i + j] += x * b[j]
    return out
def inverse(a, n):
    assert a[0] == 1
    out = [0] * (n + 1); out[0] = 1
    for k in range(1, n + 1):
        out[k] = -sum(a[j] * out[k - j] for j in range(1, k + 1))
    return out
P12 = euler_power(12, 1, N)
Q12 = inverse(euler_power(12, 11, N), N)
U = mul(P12, Q12, N)
assert U[:12] == [1, -12, 54, -88, -99, 540, -418, -648, 594, 836, 1056, -4092]
assert U[:11] == P12[:11] and U[11] - P12[11] == 12
print("A. q^5 u = 1 - 12q + 54q^2 - 88q^3 - 99q^4 + 540q^5 - 418q^6 - 648q^7 + 594q^8 + 836q^9 + 1056q^10 - 4092q^11 + ...")

def u(z, terms=4000):
    q = cmath.exp(2j * math.pi * z)
    log = 0j
    qn = 1 + 0j
    for n in range(1, terms + 1):
        qn *= q
        if abs(qn) < 1e-18:
            break
        log += 12 * cmath.log(1 - qn)
    q11 = q ** 11
    qn = 1 + 0j
    for n in range(1, terms + 1):
        qn *= q11
        if abs(qn) < 1e-18:
            break
        log -= 12 * cmath.log(1 - qn)
    return cmath.exp(log) / q ** 5

pts = [0.13 + 0.41j, -0.37 + 0.29j, 0.05 + 0.33j]
for (a, b, c, d) in [(1, 0, 11, 1), (3, 1, 11, 4), (5, -1, 11, -2), (10, 1, -11, -1)]:
    assert a * d - b * c == 1 and c % 11 == 0
    for z in pts:
        w = (a * z + b) / (c * z + d)
        assert abs(u(w) / u(z) - 1) < 1e-9, (a, b, c, d, z, u(w), u(z))
print("B. u(g z) = u(z) for four elements of Gamma_0(11) at three points (relative error < 1e-9)")
for z in pts:
    assert abs(u(-1 / (11 * z)) * u(z) / 11 ** 6 - 1) < 1e-9
z0 = 1j / math.sqrt(11)
assert abs(u(z0) / 1331 - 1) < 1e-9
print("C. u(-1/(11z)) u(z) = 11^6 = 1771561 at three points; u(i/sqrt 11) = 1331")
print("\nall assertions passed")
