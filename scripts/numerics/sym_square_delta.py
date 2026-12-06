"""Check of RankinSelberg/SymSquare.lean for Delta (k = 12): the arithmetic function
symSq = (tau^2) * (mu(n) n^11) * (m^2 -> m^22) has Euler factor 1/((1-(tau(p)^2-2p^11)X+p^22X^2)(1-p^11X)),
so Sym(p) = tau(p)^2 - p^11 = tau(p^2), and it is multiplicative."""
from math import gcd, isqrt
N = 400
# tau via eta^24 (as in rankin_selberg_residue.py)
p = [0] * (N + 1)
for m in range(-40, 41):
    e = m * (3 * m - 1) // 2
    if 0 <= e <= N:
        p[e] += (-1) ** abs(m)
nz = [(j, p[j]) for j in range(1, N + 1) if p[j]]
c = [0] * (N + 1); c[0] = 1
for n in range(1, N + 1):
    c[n] = sum((25 * j - n) * pj * c[n - j] for j, pj in nz if j <= n) // n
tau = [0] + c[:N]
def mu(n):
    r, m, d = 1, n, 2
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0: return 0
            r = -r
        d += 1
    return -r if m > 1 else r
A = [0] + [tau[n] ** 2 for n in range(1, N + 1)]
M = [0] + [mu(n) * n ** 11 for n in range(1, N + 1)]
G = [0] * (N + 1)
for m in range(1, isqrt(N) + 1): G[m * m] = m ** 22
def conv(f, g):
    h = [0] * (N + 1)
    for a in range(1, N + 1):
        if f[a]:
            for b in range(1, N // a + 1): h[a * b] += f[a] * g[b]
    return h
S = conv(conv(A, M), G)
for q in (2, 3, 5, 7, 11, 13):
    print(f"Sym({q}) = {S[q]},  tau({q}^2) = {tau[q*q]},  equal: {S[q] == tau[q*q]}")
bad = [(m, n) for m in range(2, 21) for n in range(2, 21) if m * n <= N and gcd(m, n) == 1 and S[m*n] != S[m]*S[n]]
print("multiplicative on coprime pairs up to 20x20:", not bad)
# Euler factor at p = 2 to order 8: coefficients of 1/((1-(a^2-2q)X+q^2X^2)(1-qX))
a, q = tau[2], 2 ** 11
D = [1, -(a*a - 2*q) - q, q*q + (a*a - 2*q)*q, -q**3]
inv = [0] * 9; inv[0] = 1
for r in range(1, 9):
    inv[r] = -sum(D[i] * inv[r - i] for i in range(1, 4) if r - i >= 0)
print("Euler factor at 2 matches Sym(2^r), r <= 8:", all(inv[r] == S[2 ** r] for r in range(9)))
