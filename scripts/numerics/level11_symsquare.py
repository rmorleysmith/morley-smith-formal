"""Run with a Python that has numpy (scripts/requirements.txt).

L(Sym^2 f, 2) for f = eta(z)^2 eta(11z)^2 (11a1), checked against 8 pi^3 <f,f>/11.

The Lean statement (RankinSelberg/SymSquare11.lean) is
  L(Sym^2 f, s) = D(s) L(chi_0, 2s-2) / L(chi_0, s-1),  D(s) = sum a_n^2 n^-s,
with chi_0 the trivial character mod 11, whose Euler factors are
  p != 11: 1/((1 - alpha^2 X)(1 - p X)(1 - beta^2 X)),   p = 11: 1/(1 - X),   X = p^-s,
and L(Sym^2 f, s) -> 8 pi^3 <f,f>_{Gamma0(11)} / 11 as s -> 2+.
Here: partial Euler products at s = 2 up to several bounds X.
"""
import numpy as np
from math import pi, log

N = 2_000_000
# pentagonal series P(q) = prod (1 - q^n)
P = np.zeros(N + 1)
k = 0
while True:
    done = True
    for kk in (k, -k) if k else (0,):
        m = kk * (3 * kk - 1) // 2
        if m <= N:
            P[m] = (-1) ** (kk % 2)
            done = False
    if done and k > 0:
        break
    k += 1

def conv(a, b, n):
    L = 1
    while L < 2 * (n + 1):
        L *= 2
    fa = np.fft.rfft(a[: n + 1], L)
    fb = np.fft.rfft(b[: n + 1], L)
    return np.rint(np.fft.irfft(fa * fb, L)[: n + 1])

P2 = conv(P, P, N)
E = np.zeros(N + 1)
E[:: 11] = P2[: N // 11 + 1]          # P(q^11)^2
A = conv(P2, E, N)                      # prod (1-q^n)^2 (1-q^11n)^2
a = np.zeros(N + 2)
a[1:] = A[: N + 1]                       # a_n = coeff of q^n in q * A
assert list(a[1:12].astype(int)) == [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1]
print("a_11 =", int(a[11]))

# primes
sieve = np.ones(N + 1, dtype=bool)
sieve[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i :: i] = False
primes = np.nonzero(sieve)[0]

pet = 0.0469001478735  # <f,f>_{Gamma0(11)}, scripts/numerics/level11_petersson.py
target = 8 * pi ** 3 * pet / 11
print("8 pi^3 <f,f>/11 =", target)

s = 2.0
logL = 0.0
checkpoints = {10_000, 100_000, 1_000_000, N}
for p in primes:
    X = float(p) ** (-s)
    if p == 11:
        logL -= log(1 - X)
    else:
        ap = a[p]
        logL -= log(1 - (ap * ap - 2 * p) * X + p * p * X * X) + log(1 - p * X)
    if p in checkpoints or p == primes[-1]:
        pass
    for c in list(checkpoints):
        if p <= c < (primes[np.searchsorted(primes, p) + 1] if p != primes[-1] else c + 1):
            print(f"Euler product to {c:>8}: {np.exp(logL):.6f}   ratio to target {np.exp(logL)/target:.6f}")
            checkpoints.discard(c)
naive = target * (1 + 11 / 121)
print("naive bad factor (1 + 11X)/(1 - X) would give", naive)
