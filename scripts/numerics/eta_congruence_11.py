r"""tau(n) = a_n (mod 11): the worked numbers for S48 stage 7(a) (26 Nov 2026). Standard library, exact.

Delta = q prod (1 - q^n)^24 = sum tau(n) q^n;  f = q prod (1 - q^n)^2 (1 - q^{11n})^2 = sum a_n q^n (the newform of
level 11). The theorem is Lean (TauTrack/EtaQuotients/Congruence11.lean: ramanujanTau_modEq_newform11); this script records
the numbers quoted in docs/batches/S48-progress.md.

Asserts:
A. tau(1..12) = 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944;
   a_1..a_12 = 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2.
B. tau(n) = a_n (mod 11) for n <= 3000.
C. The quotients (tau(p) - a_p)/11 for p = 2, 3, 5, 7, 11: -2, 23, 439, -1522, 48601.
D. Not modulo 121: tau(2) - a_2 = -22.
"""
N = 3000

def euler_power(e, step, n):
    """coefficients of prod_{m >= 1} (1 - q^{step m})^e up to q^n"""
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
            for j in range(0, n + 1 - i):
                out[i + j] += x * b[j]
    return out

P24 = euler_power(24, 1, N)
tau = [0] + P24[:N]
f = [0] + mul(euler_power(2, 1, N), euler_power(2, 11, N), N)[:N]
assert tau[1:13] == [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944]
assert f[1:13] == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2]
assert all((tau[n] - f[n]) % 11 == 0 for n in range(N + 1))
assert [(tau[p] - f[p]) // 11 for p in (2, 3, 5, 7, 11)] == [-2, 23, 439, -1522, 48601]
assert (tau[2] - f[2]) % 121 != 0
print("A. tau(1..12) and a_1..a_12 as stated")
print("B. tau(n) = a_n (mod 11) for n <= %d" % N)
print("C. (tau(p) - a_p)/11 = -2, 23, 439, -1522, 48601 for p = 2, 3, 5, 7, 11")
print("D. tau(2) - a_2 = -22: the congruence does not hold modulo 121")
print("\nall assertions passed")
