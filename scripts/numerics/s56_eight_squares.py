#!/usr/bin/env python3
"""S56: the classical eight-square form at i (asserting; plain integers).

S = sum sigma(n) x^n, T = sum sigma_3(n) x^n, E2 = 1 + 24(S - 2S(x^2)) (eisTwo),
E4 = 1 + 240 T (eisFour), theta = sum (-1)^k x^{k^2}, phi = sum x^{k^2}.

(A)   E4 - 16 E4(x^4) = 5 (m1^2 - 4 m2^2),  m1 = E2, m2 = E2(x^2)
(i)   E4 - 8 E4(x^2) = 2 m1^2 - 9 theta^8 = m1^2 + 8 m1 m2 - 16 m2^2
(G)   G = 5 m1^2 - 4 E4(x^2) - E4 satisfies G = 4 G(x^2); G = 0
(J8)  theta^8 = 1 - 16 T + 256 T(x^2)
(C8)  [x^n] theta^8 = 16 sum_{d | n} (-1)^d d^3   (n >= 1)
(S3)  T(-x) = -T + 18 T(x^2) - 16 T(x^4)
(P8)  phi^8 = 1 + 16 T - 32 T(x^2) + 256 T(x^4);  [x^n] = 16 sum_{d|n} (-1)^{n+d} d^3
"""
N = 240
def mul(a, b):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= N: break
                if y: c[i + j] += x * y
    return c
def add(*ts):
    c = [0] * N
    for k, a in ts:
        for i in range(N): c[i] += k * a[i]
    return c
def ex(a, k):
    c = [0] * N
    for i in range(0, N, k):
        if i // k < N: c[i] = a[i // k]
    return c
def pw(a, n):
    r = [1] + [0] * (N - 1)
    for _ in range(n): r = mul(r, a)
    return r
one = [1] + [0] * (N - 1)
sig = lambda n, k: sum(d ** k for d in range(1, n + 1) if n % d == 0)
S = [0] + [sig(n, 1) for n in range(1, N)]
T = [0] + [sig(n, 3) for n in range(1, N)]
theta = [0] * N; phi = [0] * N
for k in range(-20, 21):
    if k * k < N:
        theta[k * k] += (-1) ** k; phi[k * k] += 1
m1 = add((1, one), (24, S), (-48, ex(S, 2)))
m2 = ex(m1, 2)
X1 = add((1, one), (240, T)); X2 = ex(X1, 2); X4 = ex(X1, 4)
# (A)
assert add((1, X1), (-16, X4)) == add((5, mul(m1, m1)), (-20, mul(m2, m2))), "A"
# (i)
t8 = pw(theta, 8)
assert add((1, X1), (-8, X2)) == add((2, mul(m1, m1)), (-9, t8)), "i"
assert add((1, X1), (-8, X2)) == add((1, mul(m1, m1)), (8, mul(m1, m2)), (-16, mul(m2, m2))), "i'"
# (G)
G = add((5, mul(m1, m1)), (-4, X2), (-1, X1))
assert G == [4 * v for v in ex(G, 2)] and all(v == 0 for v in G), "G"
# (J8)
assert t8 == add((1, one), (-16, T), (256, ex(T, 2))), "J8"
# (C8)
for n in range(1, N):
    assert t8[n] == 16 * sum((-1) ** d * d ** 3 for d in range(1, n + 1) if n % d == 0), "C8"
# (S3)
Tm = [(-1) ** n * T[n] for n in range(N)]
assert Tm == add((-1, T), (18, ex(T, 2)), (-16, ex(T, 4))), "S3"
# (P8)
p8 = pw(phi, 8)
assert p8 == add((1, one), (16, T), (-32, ex(T, 2)), (256, ex(T, 4))), "P8"
for n in range(1, N):
    assert p8[n] == 16 * sum((-1) ** (n + d) * d ** 3 for d in range(1, n + 1) if n % d == 0), "P8c"
# the differentiated four-square identity used for (A)
D = lambda a: [i * v for i, v in enumerate(a)]
U = pw(phi, 4)
assert U == add((1, one), (8, S), (-32, ex(S, 4)))
assert D(phi) == mul(phi, add((2, S), (-10, ex(S, 2)), (8, ex(S, 4))))
assert [6 * v for v in D(S)] == add((1, S), (-12, mul(S, S)), (5, T))
print("s56_eight_squares: all checks pass")
