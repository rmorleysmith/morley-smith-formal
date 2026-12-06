"""Is θ_B² (B = x² + xy + 3y², discriminant −11) in span(Ẽ, f) with the 691-style identity?
Ẽ = 1 + (12/5) Σ σ*(n) qⁿ (σ* = divisor sum over d ∤ 11... d with 11 ∤ d), f = q∏(1−qⁿ)²(1−q¹¹ⁿ)².
Test: 5 θ² = 5 Ẽ + (5 r₁ − 12) f coefficientwise, i.e. 5 rₙ = 12 σ*(n) + (5 r₁ − 12) aₙ."""
N = 400
import math
B = [0] * N
R = int(math.isqrt(4 * N)) + 2
for x in range(-R, R + 1):
    for y in range(-R, R + 1):
        v = x * x + x * y + 3 * y * y
        if v < N:
            B[v] += 1
T = [sum(B[i] * B[n - i] for i in range(n + 1)) for n in range(N)]
def eulerpow(n, e, s=1):
    sig = [0] * n
    for d in range(s, n, s):
        for k in range(d, n, d):
            sig[k] += d
    c = [1] + [0] * (n - 1)
    for m in range(1, n):
        c[m] = (-e * sum(sig[k] * c[m - k] for k in range(1, m + 1))) // m
    return c
A, C = eulerpow(N, 2), eulerpow(N, 2, 11)
f = [0] + [sum(A[i] * C[n - i] for i in range(n + 1)) for n in range(N - 1)]
sstar = [0] + [sum(d for d in range(1, n + 1) if n % d == 0 and d % 11) for n in range(1, N)]
print("theta_B coefficients:", B[:12])
print("theta_B^2:", T[:12])
r1 = T[1]
ok = all(5 * T[n] == 12 * sstar[n] + (5 * r1 - 12) * f[n] for n in range(1, N)) and T[0] == 1
print("5θ² = 5Ẽ + (5r₁ − 12) f for n < %d:" % N, ok, " r₁ =", r1, " 5r₁ − 12 =", 5 * r1 - 12)
print("a_n ≡ σ*(n) (mod 5) for n < %d:" % N, all((f[n] - sstar[n]) % 5 == 0 for n in range(1, N)))
