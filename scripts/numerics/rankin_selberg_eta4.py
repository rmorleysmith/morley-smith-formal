"""S41 stage 7: the Rankin-Selberg identity for f = eta(4z)^6 (weight 3, level 16, character chi_-4).

Asserts, as exact Dirichlet coefficients for n <= N:
  1. local: sum_m a_{p^m}^2 X^m * det(1 - X Frob_p | T (x) T) = 1 - p^4 X^2 at every odd p (to the
     available degree), with a_{p^m} read off eta(4z)^6 itself (not from the Hecke recursion);
  2. global: sum a_n^2 n^-s * zeta^(2)(2s - 4) = L(T (x) T, s), the Euler product of the local factors
     1 / det(1 - p^-s Frob_p | T (x) T) over odd p (the factor at 2 is 1: a_{2^m} = 0 for m >= 1);
  3. and = L(psi^2, s) zeta^(2)(s - 2) L(chi_-4, s - 2), with psi the Hecke character of stage 3
     (coefficients (1/4) sum_{N alpha = n} psi(alpha)^2).
zeta^(2) is zeta with the Euler factor at 2 removed. The pole of zeta^(2)(s - 2) at s = 3 is the
Rankin-Selberg pole: the residue of sum a_n^2 n^-s at s = 3 is L(psi^2, 3) L(chi_-4, 1) (1/2) / zeta^(2)(2)
= L(psi^2, 3)/pi, a positive multiple of the Petersson norm <f, f> (not computed here).
"""
N = 8000
M = N // 4
e = [0] * (M + 1); e[0] = 1                        # eta(4z)^6 = q prod (1 - q^{4n})^6
for _ in range(6):
    for n in range(1, M + 1):
        for i in range(M, n - 1, -1):
            e[i] -= e[i - n]
a = [0] * (N + 1)
for n in range(1, N + 1):
    if n % 4 == 1:
        a[n] = e[(n - 1) // 4]

def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
primes = [p for p in range(3, N + 1) if is_prime(p)]
def chi(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)

def pmul(f, g, deg):
    h = [0] * (deg + 1)
    for i, x in enumerate(f[:deg + 1]):
        if x:
            for j, y in enumerate(g[:deg + 1 - i]):
                h[i + j] += x * y
    return h

def tensor_poly(ap, d):                            # (1 - (a^2 - 2d)X + d^2 X^2)(1 - dX)^2
    return pmul([1, -(ap * ap - 2 * d), d * d], pmul([1, -d], [1, -d], 2), 4)

# 1. local identity
checked = 0
for p in primes:
    deg = 0
    while p ** (deg + 1) <= N: deg += 1
    if deg < 1: continue
    series = [a[p ** m] ** 2 for m in range(deg + 1)]
    lhs = pmul(series, tensor_poly(a[p], chi(p) * p * p), deg)
    rhs = ([1, 0, -p ** 4] + [0] * deg)[:deg + 1]
    assert lhs == rhs, (p, lhs, rhs)
    checked += 1
print(f"local Rankin-Selberg identity at {checked} odd primes p with p <= {N} (degree up to log_p {N})")

# 2. global: L(T (x) T, s) coefficients, multiplicative from the inverses of the local factors
def inverse_series(poly, deg):
    inv = [0] * (deg + 1); inv[0] = 1
    for n in range(1, deg + 1):
        inv[n] = -sum(poly[k] * inv[n - k] for k in range(1, min(n, len(poly) - 1) + 1))
    return inv
ell = [0] * (N + 1); ell[1] = 1
local = {}
for p in primes:
    deg = 0
    while p ** (deg + 1) <= N: deg += 1
    local[p] = inverse_series(tensor_poly(a[p], chi(p) * p * p), deg)
for n in range(2, N + 1):
    m, val, ok = n, 1, True
    if m % 2 == 0:
        ok = False                                  # factor at 2 is 1: ell_n = 0 for even n
    else:
        for p in primes:
            if p * p > m: break
            k = 0
            while m % p == 0: m //= p; k += 1
            if k: val *= local[p][k]
        if m > 1: val *= local[m][1]
    ell[n] = val if ok else 0

z = [0] * (N + 1)                                   # zeta^(2)(2s - 4): z_{m^2} = m^4, m odd
for m in range(1, int(N ** 0.5) + 1, 2):
    z[m * m] = m ** 4
conv = [0] * (N + 1)
for i in range(1, N + 1):
    if a[i]:
        for j in range(1, N // i + 1):
            if z[j]: conv[i * j] += a[i] ** 2 * z[j]
assert conv == ell, next(n for n in range(N + 1) if conv[n] != ell[n])
print(f"sum a_n^2 n^-s * zeta^(2)(2s-4) = L(T(x)T, s): all coefficients n <= {N} agree")

# 3. = L(psi^2, s) zeta^(2)(s - 2) L(chi_-4, s - 2)
def psi(x, y):
    if (x + y) % 2 == 0: return 0
    s = 1 if y % 2 == 0 else -1
    return complex(s * (x * x - y * y), s * 2 * x * y)
c2 = [0j] * (N + 1)
r = int(N ** 0.5) + 1
for x in range(-r, r + 1):
    for y in range(-r, r + 1):
        n = x * x + y * y
        if 0 < n <= N:
            c2[n] += psi(x, y) ** 2
c2 = [v / 4 for v in c2]
assert all(v.imag == 0 and v.real == int(v.real) for v in c2)
c2 = [int(v.real) for v in c2]
zeta_s2 = [0] + [n * n if n % 2 else 0 for n in range(1, N + 1)]     # zeta^(2)(s - 2)
chi_s2 = [0] + [chi(n) * n * n for n in range(1, N + 1)]              # L(chi_-4, s - 2)
def dconv(f, g):
    h = [0] * (N + 1)
    for i in range(1, N + 1):
        if f[i]:
            for j in range(1, N // i + 1):
                if g[j]: h[i * j] += f[i] * g[j]
    return h
prod = dconv(dconv(c2, zeta_s2), chi_s2)
assert prod == ell, next(n for n in range(N + 1) if prod[n] != ell[n])
print(f"L(T(x)T, s) = L(psi^2, s) zeta^(2)(s-2) L(chi_-4, s-2): all coefficients n <= {N} agree")
