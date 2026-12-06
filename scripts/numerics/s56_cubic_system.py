#!/usr/bin/env python3
"""S56: the cubic system at rho (Borwein-Borwein-Garvan cubic theta functions), exact integers.

Notation, all power series in x:  P = prod (1 - x^n),  P3 = P(x^3),  P9 = P(x^9),
a = sum over Z[omega] of x^{N} (thetaHex),  A = a(x^3),  S = sum sigma(n) x^n,  e = 1 - 24 S,
E4 = 1 + 240 sum sigma_3(n) x^n,  theta = x d/dx.
b = P^3/P3,  c^3 = 27 x P3^9/P^3,  C = c(x^3) = 3 x P9^3/P3.   Denominators are cleared throughout.

Checks (the statements of tau-track/TauTrack/LatticeLadder/CubicSystem.lean):
 (D)   P^3 = P3*A - 3x*P9^3                                  (pent_cube_dissect, input)
 (N)   norm: p0^3 + p1^3 + p2^3 - 3 p0 p1 p2 = P3^4/P9, p_j the parts of P by exponent mod 3
 (C1)  a^3 P^3 P3^3 = P^12 + 27 x P3^12
 (Q)   (P3 A)^2 + (P3 A)(3x P9^3) + (3x P9^3)^2 times P^3 P9^3 = P3^12
 (C3)  a P3 = A P3 + 6 x P9^3
 (H)   P P3 a^2 = P P3 + 12 (P theta P3 - P3 theta P)        (pent_hex_sq, input)
 (Da)  12 theta(a) P3^3 = a e P3^3 + 3 a^3 P3^3 - 4 P^9
 (R)   6 theta S = S - 12 S^2 + 5 S3                         (ramanujan_sigma, input)
 (C2') (E4 - 9 E4(x^3)) P3^3 = 8 a^4 P3^3 - 16 a P^9
 (C2)  E4 P3^3 = a (9 a^3 P3^3 - 8 P^9)
 (C2'')9 E4(x^3) P3^3 = a (a^3 P3^3 + 8 P^9)
 (F5)  (9 E4(x^3) - E4) P3^3 = 8 a (2 P^9 - a^3 P3^3)
 (L)   theta(x P3^12) P^12 - x P3^12 theta(P^12) = a^2 x P3^12 P^12
"""
n = 120

def mul(a, b):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j in range(n - i):
                y = b[j]
                if y:
                    c[i + j] += x * y
    return c

def pw(a, k):
    r = [1] + [0] * (n - 1)
    for _ in range(k):
        r = mul(r, a)
    return r

def add(*ss): return [sum(t) for t in zip(*ss)]
def sc(k, a): return [k * x for x in a]
def sub(a, b): return [x - y for x, y in zip(a, b)]
def ex(a, k):
    r = [0] * n
    for i, x in enumerate(a):
        if k * i < n: r[k * i] = x
    return r
def sh(a, k=1): return [0] * k + a[:n - k]
def th(a): return [i * x for i, x in enumerate(a)]
one = [1] + [0] * (n - 1)

P = one[:]
for m in range(1, n):
    f = one[:]; f[m] = -1 if m < n else 0
    P = mul(P, f)
a = [0] * n
for u in range(-40, 41):
    for v in range(-40, 41):
        N = u * u + u * v + v * v
        if N < n: a[N] += 1
sig = lambda m, k=1: sum(d ** k for d in range(1, m + 1) if m % d == 0)
S = [0] + [sig(m) for m in range(1, n)]
S3 = [0] + [sig(m, 3) for m in range(1, n)]
e = sub(one, sc(24, S))
E4 = add(one, sc(240, S3))
P3, P9, A = ex(P, 3), ex(P, 9), ex(a, 3)
a3 = pw(a, 3); P3c = pw(P3, 3); P9c = pw(P9, 3); Pn = pw(P, 9)

assert pw(P, 3) == sub(mul(P3, A), sc(3, sh(P9c))); print("(D) ok")
p = [[x if i % 3 == j else 0 for i, x in enumerate(P)] for j in range(3)]
norm = sub(add(pw(p[0], 3), pw(p[1], 3), pw(p[2], 3)), sc(3, mul(mul(p[0], p[1]), p[2])))
assert mul(norm, P9) == pw(P3, 4); print("(N) ok")
assert mul(mul(a3, pw(P, 3)), P3c) == add(pw(P, 12), sc(27, sh(pw(P3, 12)))); print("(C1) ok")
U, V = mul(P3, A), sc(3, sh(P9c))
assert mul(mul(add(mul(U, U), mul(U, V), mul(V, V)), pw(P, 3)), P9c) == pw(P3, 12); print("(Q) ok")
assert mul(a, P3) == add(mul(A, P3), sc(6, sh(P9c))); print("(C3) ok")
assert mul(mul(P, P3), mul(a, a)) == add(mul(P, P3), sc(12, sub(mul(P, th(P3)), mul(P3, th(P))))); print("(H) ok")
assert sc(12, mul(th(a), P3c)) == sub(add(mul(mul(a, e), P3c), sc(3, mul(a3, P3c))), sc(4, Pn)); print("(Da) ok")
assert sc(6, th(S)) == add(sub(S, sc(12, mul(S, S))), sc(5, S3)); print("(R) ok")
assert mul(sub(E4, sc(9, ex(E4, 3))), P3c) == sub(sc(8, mul(mul(a3, a), P3c)), sc(16, mul(a, Pn))); print("(C2') ok")
assert mul(E4, P3c) == mul(a, sub(sc(9, mul(a3, P3c)), sc(8, Pn))); print("(C2) ok")
assert sc(9, mul(ex(E4, 3), P3c)) == mul(a, add(mul(a3, P3c), sc(8, Pn))); print("(C2'') ok")
assert mul(sub(sc(9, ex(E4, 3)), E4), P3c) == sc(8, mul(a, sub(sc(2, Pn), mul(a3, P3c)))); print("(F5) ok")
w, P12 = sh(pw(P3, 12)), pw(P, 12)
assert sub(mul(th(w), P12), mul(w, th(P12))) == mul(mul(a, a), mul(w, P12)); print("(L) ok")
print("s56_cubic_system: all checks pass")
