#!/usr/bin/env python3
"""S56 stage 1(c), k = 4, and the closed forms at i.  Asserting script.

At rho (x = q^3, P = prod(1 - x^n), P3 = P(x^3), a = Theta_hex(x), theta = x d/dx):

 (E)  theta P = -P * sum sigma(N) x^N                         [Lean: thetaD_pent]
 (L2) P * (L^2 - G') = sum_k (-1)^k k^2 x^{k(3k-1)/2},
      L = sum chi_{-3}(n) x^n/(1 - x^n), G' = sum_{3 not| n} x^n/(1 - x^n)^2
                                                              [Lean: pent_mul_lamSq]
 (G') G' = sigma-series(x) - sigma-series(x^3)                [Lean: lamTwo_eq]
 (I)  P P3 a^2 = P P3 + 12 (P theta P3 - P3 theta P)          [Lean: pent_hex_sq]
 (H)  2(phi theta phi3 - theta phi phi3) + x(2(psi theta psi3 - theta psi psi3) + psi psi3) = 0
                                                              [Lean: hex_harmonic]
 (R4) sum over alpha in 1 + 3Z[omega], N(alpha) = 3n + 1, of alpha^4 + conj
        = -sum X'Y'(X'^2 - 3Y'^2),  X' = (A + 9B)/2, Y' = (A - 3B)/2
        = 2 [x^n] P^2 P3^2 a^3                                [Lean: rung_four]

At i (y = q^4, F_k = q * G_k(y), u = phi(y)^2, v = phi(-y)^2, base = psi(y)^2 phi(-y)^2
      = P(y)^2 P(y^2)^2):

 (i)  G_1 .. G_8 as base times a polynomial in u^2 and v     [script only, except G_1, G_2]
"""
import math

M = 200


def mul(a, b):
    c = [0] * len(a)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= len(a):
                    break
                c[i + j] += x * y
    return c


def add(*s):
    return [sum(t) for t in zip(*s)]


def sc(k, a):
    return [k * x for x in a]


def th(a):
    return [i * x for i, x in enumerate(a)]


def ex(k, a):
    c = [0] * len(a)
    for i, x in enumerate(a):
        if k * i < len(a):
            c[k * i] = x
    return c


def sh(k, a):
    return [0] * k + a[: len(a) - k]


def pw(a, n):
    r = [1] + [0] * (len(a) - 1)
    for _ in range(n):
        r = mul(r, a)
    return r


def ser(e, w, R=60, n=M):
    c = [0] * n
    for k in range(-R, R + 1):
        if 0 <= e(k) < n:
            c[e(k)] += w(k)
    return c


def sg(k):
    return (-1) ** (k % 2)


def pen(k):
    return k * (3 * k - 1) // 2


def tr(k, A, N):
    if k == 0:
        return 2
    t0, t1 = 2, A
    for _ in range(k - 1):
        t0, t1 = t1, A * t1 - N * t0
    return t1


divs = lambda N: [d for d in range(1, N + 1) if N % d == 0]
chi3 = lambda d: 1 if d % 3 == 1 else (-1 if d % 3 == 2 else 0)

P = ser(pen, sg)
P3 = ex(3, P)
phi = ser(lambda t: t * t, lambda t: 1)
psi = ser(lambda u: u * (u + 1), lambda u: 1)
a = add(mul(phi, ex(3, phi)), sh(1, mul(psi, ex(3, psi))))
sigma = [0] + [sum(divs(N)) for N in range(1, M)]
L = [0] + [sum(chi3(d) for d in divs(N)) for N in range(1, M)]
Gp = [0] + [sum(N // d for d in divs(N) if d % 3) for N in range(1, M)]
B = lambda f, g: add(mul(f, th(g)), sc(-1, mul(th(f), g)))

assert th(P) == sc(-1, mul(P, sigma)), "(E)"
assert mul(P, add(mul(L, L), sc(-1, Gp))) == ser(pen, lambda k: sg(k) * k * k), "(L2)"
assert Gp == add(sigma, sc(-1, ex(3, sigma))), "(G')"
assert mul(mul(P, P3), mul(a, a)) == add(mul(P, P3), sc(12, B(P, P3))), "(I)"
H = add(sc(2, B(phi, ex(3, phi))), sh(1, sc(2, B(psi, ex(3, psi)))), sh(1, mul(psi, ex(3, psi))))
assert H == [0] * M, "(H)"
print("(E), (L2), (G'), (I), (H): the identities behind the fourth rung, to x^%d" % M)


def fibre27(N):
    out = []
    for b in range(-40, 41):
        r = 4 * N - 27 * b * b
        if r < 0:
            continue
        s = math.isqrt(r)
        if s * s == r:
            out += [(A, b) for A in {s, -s} if A % 3 == 2]
    return out


target = mul(mul(mul(P, P), mul(P3, P3)), pw(a, 3))
for n in range(80):
    N = 3 * n + 1
    f = fibre27(N)
    r4 = sum(tr(4, A, N) for A, b in f)
    w = sum(((A + 9 * b) // 2) * ((A - 3 * b) // 2) * (((A + 9 * b) // 2) ** 2 - 3 * ((A - 3 * b) // 2) ** 2)
            for A, b in f)
    assert r4 == -w == 2 * target[n], "(R4)"
print("(R4): the fourth rung at rho is the curve times a^3, N < 240")

# ---- at i ----
MI = 60
phiI = ser(lambda t: t * t, lambda t: 1, n=MI)
phim = ser(lambda t: t * t, sg, n=MI)
psiI = [0] * MI
for n in range(40):
    if n * (n + 1) // 2 < MI:
        psiI[n * (n + 1) // 2] += 1
u, v = pw(phiI, 2), pw(phim, 2)
base = mul(pw(psiI, 2), v)


def G(k):
    out = [0] * MI
    for n in range(MI):
        N, tot = 4 * n + 1, 0
        for kk in range(-40, 41):
            r = N - 4 * kk * kk
            if r < 0:
                continue
            s = math.isqrt(r)
            if s * s == r:
                tot += sum(tr(k, -2 * m, N) for m in {s, -s} if (m + 1 - 2 * kk) % 4 == 0)
        out[n] = tot // 2
    return out


# coefficients c[i] of base * u^{2i} * v^{k-1-2i}
FORMS = {1: [1], 2: [1], 3: [-1, 2], 4: [1], 5: [1, 4, -4], 6: [1, -16, 16],
         7: [-1, -2, 12, -8], 8: [1, 64, -64]}
for k, cs in FORMS.items():
    poly = [0] * MI
    for i, c in enumerate(cs):
        poly = add(poly, sc(c, mul(pw(u, 2 * i), pw(v, k - 1 - 2 * i))))
    assert G(k) == mul(base, poly), "(i) k = %d" % k
print("(i): at i, G_1 .. G_8 = base times polynomials in phi(y)^4 and phi(-y)^2, to y^%d" % MI)
