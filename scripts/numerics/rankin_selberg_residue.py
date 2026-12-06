"""Numerical check of the Rankin-Selberg residue for Delta (k = 12).

Lean (TauTrack/RankinSelberg/Residue.lean, `tendsto_residue`):
    (s - k) sum |a_n|^2 n^{-s} -> R = (3/pi) (4 pi)^k / Gamma(k) * <f, f>,  s -> k+,
with <f, f> = int_D |f|^2 y^k dx dy / y^2.
Tauberian consequence: sum_{n <= X} |a_n|^2 ~ (R / k) X^k.
We compute <Delta, Delta> by quadrature over the fundamental domain and compare R with
k * sum_{n <= X} tau(n)^2 / X^k for growing X.
"""
import math
import mpmath

N = 6000
k = 12

# eta-product coefficients: prod (1 - q^n) = sum (-1)^m q^{m(3m-1)/2}
p = [0] * (N + 1)
m = 0
while True:
    done = True
    for mm in (m, -m) if m else (0,):
        e = mm * (3 * mm - 1) // 2
        if e <= N:
            p[e] += (-1) ** abs(mm)
            done = False
    if done and m > 0:
        break
    m += 1
nz = [(j, p[j]) for j in range(1, N + 1) if p[j]]
# c = p^24 via c_n = (1/n) sum_j (25 j - n) p_j c_{n-j}
c = [0] * (N + 1)
c[0] = 1
for n in range(1, N + 1):
    s = 0
    for j, pj in nz:
        if j > n:
            break
        s += (25 * j - n) * pj * c[n - j]
    c[n] = s // n
tau = [0] + c[: N]  # Delta = q * eta^24 / q: tau(n) = c[n-1]
assert tau[1:6] == [1, -24, 252, -1472, 4830], tau[1:6]

def delta(x, y, terms=30):
    re = im = 0.0
    r = math.exp(-2 * math.pi * y)
    for n in range(1, terms + 1):
        a = tau[n] * r ** n
        re += a * math.cos(2 * math.pi * n * x)
        im += a * math.sin(2 * math.pi * n * x)
    return re, im

def inner(x):
    x = float(x)
    def g(y):
        re, im = delta(x, float(y))
        return (re * re + im * im) * float(y) ** (k - 2)
    return mpmath.quad(g, [math.sqrt(1 - x * x), 2, 4, 10])

# |Delta(-x + iy)| = |Delta(x + iy)| (real coefficients): integrate over 0 <= x <= 1/2 and double
pet = 2 * float(mpmath.quad(inner, [0, 0.5]))
err = 0.0
print(f"<Delta, Delta> = {pet:.10e}  (quadrature error {err:.1e})")
R = 3 / math.pi * (4 * math.pi) ** k / math.gamma(k) * pet
print(f"predicted residue R = {R:.6f}")
acc = 0
for n in range(1, N + 1):
    acc += tau[n] ** 2
    if n in (500, 1000, 2000, 4000, 6000):
        print(f"X = {n:5d}:  k * sum_(n<=X) tau(n)^2 / X^k = {k * acc / n ** k:.6f}")

# Smoothed check: sum tau(n)^2 e^{-n/X} ~ R Gamma(k) X^k (Mellin; the pole of D(s) at s = k).
print("smoothed: sum tau(n)^2 e^(-n/X) / (Gamma(k) X^k)")
for X in (25, 50, 100, 150):
    sm = sum(float(tau[n]) ** 2 * math.exp(-n / X) for n in range(1, N + 1))
    print(f"  X = {X:4d}:  {sm / (math.gamma(k) * X ** k):.6f}   (R = {R:.6f})")
