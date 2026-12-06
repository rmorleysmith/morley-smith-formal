#!/usr/bin/env python3
"""S56, the ladder at i: rungs 3 and 4 (asserting; plain integers).

Lattice points alpha = -m + 2k i, m = 2k - 1 (mod 4), norm N = m^2 + 4k^2.
rung4(j, N) = sum over the fibre of alpha^j + conj(alpha)^j.

(R3)  rung4(3, N) = 2 [q^N] eta32 * Eis2(q^4),
      Eis2 = 1 + 24 sum (sigma(n) - 2 sigma(n/2)) y^n.
(B4)  rung4(4, N) = 2 [q^N] q * (Psi^2 + 16 Psi DPsi + 96 (DPsi)^2 - 32 Psi D^2 Psi)(q^4),
      Psi = sum_{n>=0} w^{n(n+1)/2}, D = w d/dw.
(PSI) Psi * P(w) = P(w^2)^2.
(R4)  9 (Psi^2 + 16 Psi DPsi + 96 (DPsi)^2 - 32 Psi D^2 Psi)
        = Psi^2 * (2 Eis2^2 + 8 E4(w^2) - E4(w)),  E4 = 1 + 240 sum sigma_3(n) w^n.
(J8)  2 Eis2^2 + 8 E4(w^2) - E4(w) = 9 P(w)^16 / P(w^2)^8   (Jacobi's eight squares; not in Lean).
"""
B = 400

def mul(f, g, B=B):
    h = [0] * B
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if i + j >= B: break
                h[i + j] += a * b
    return h
def add(*fs): return [sum(t) for t in zip(*fs)]
def sc(c, f): return [c * a for a in f]
def expand(k, f, B=B):
    h = [0] * B
    for i, a in enumerate(f):
        if k * i < B: h[k * i] = a
    return h
def D(f): return [i * a for i, a in enumerate(f)]
def shift(f, B=B): return [0] + f[:B - 1]
def powr(f, n):
    r = [1] + [0] * (B - 1)
    for _ in range(n): r = mul(r, f)
    return r
def sig(n, k=1): return sum(d ** k for d in range(1, n + 1) if n % d == 0)

P = [0] * B
k = 0
while True:
    done = True
    for kk in (k, -k):
        e = kk * (3 * kk - 1) // 2
        if e < B:
            P[e] += (-1) ** (kk % 2) if (kk != 0 or k == 0) else 0
            done = False
    if k == 0: P[0] = 1
    if done: break
    k += 1
one = [1] + [0] * (B - 1)
S = [0] + [sig(n) for n in range(1, B)]
S3 = [0] + [sig(n, 3) for n in range(1, B)]

def tr(j, m, kk):
    a = complex(0, 0)
    # exact Gaussian integer power
    x, y = -m, 2 * kk
    re, im = 1, 0
    for _ in range(j): re, im = re * x - im * y, re * y + im * x
    return 2 * re
def rung4(j, N):
    t = 0
    M = int(N ** 0.5) + 2
    for m in range(-M, M + 1):
        for kk in range(-M, M + 1):
            if m * m + 4 * kk * kk == N and (m + 1 - 2 * kk) % 4 == 0:
                t += tr(j, m, kk)
    return t

eta32 = shift(mul(powr(expand(4, P), 2), powr(expand(8, P), 2)))
for N in range(B): assert rung4(1, N) == 2 * eta32[N], N

eis2 = add(one, sc(24, add(S, sc(-2, expand(2, S)))))
G3 = mul(eta32, expand(4, eis2))
for N in range(B): assert rung4(3, N) == 2 * G3[N], (N, rung4(3, N), G3[N])
print("(R3) ok")

Psi = [0] * B
n = 0
while n * (n + 1) // 2 < B:
    Psi[n * (n + 1) // 2] = 1; n += 1
assert mul(Psi, P) == powr(expand(2, P), 2); print("(PSI) ok")
DP, DDP = D(Psi), D(D(Psi))
br = add(mul(Psi, Psi), sc(16, mul(Psi, DP)), sc(96, mul(DP, DP)), sc(-32, mul(Psi, DDP)))
G4 = shift(expand(4, br))
for N in range(B): assert rung4(4, N) == 2 * G4[N], (N, rung4(4, N), G4[N])
print("(B4) ok")

E4 = add(one, sc(240, S3))
W = add(sc(2, mul(eis2, eis2)), sc(8, expand(2, E4)), sc(-1, E4))
assert sc(9, br) == mul(mul(Psi, Psi), W); print("(R4) ok")
assert mul(W, powr(expand(2, P), 8)) == sc(9, powr(P, 16)); print("(J8) ok")
print("all ok")
