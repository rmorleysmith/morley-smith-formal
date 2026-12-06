#!/usr/bin/env python3
"""S56, rungs 5 and 6 of the ladder at rho: what is checked here (exact integers, asserting).

x = q^3.  P = prod(1 - x^n), P3 = P(x^3), P9 = P(x^9), a = Theta_hex(x), a3 = a(x^3),
b = P^3/P3, c' = P3^3/P, S = sum sigma(n) x^n, S3 = sum sigma_3(n) x^n, theta = x d/dx.
R_k[n] = rung k (3n+1) = sum over (A,B), A^2+27B^2 = 4(3n+1), A = 2 mod 3, of alpha^k + conj.

 (1) R_k = 2 c' * (1, b, ab, b^3, a^3 b, ab(2b^3-a^3), b^3(3a^3-2b^3)), k = 0..6.
 (2) Eisenstein forms: R_5 = 2 P^2 P3^2 (1 - 30 S3 + 270 S3(x^3));
     R_6 = 2 P^8 (b^3 + 3c^3), b^3 = 1 - 9 sum(sum_{d|N} chi(d) d^2) x^N,
     c^3 = 27 sum(sum_{d|N} chi(N/d) d^2) x^N.
 (3) rung 5 on the two planes of rung 1 (the Lean statement `rung_five_planes`) and as a series Q5
     in A1, A2, phi(x^9), psi(x^9) and their theta-derivatives.
 (4) Leibniz with A1 = P^2 psi/2, A2 = P^2 phi:  Q5 = 9 theta^2(P^2) S0 + theta(P^2) S1 + P^2 S2,
     S0 = 2 P3^2,  S1 = P3^2 (27 a3^2 - 15) - 72 theta(P3^2) + 486 x^2 P9^6,
     S2 = explicit in P3, a3, theta(x^2 P9^6) (below).
 (5) b = a(x^3) - c(x^3):  P^3 = P3 a3 - 3 x P9^3.   (Jacobi's series sorted mod 3.)
 (6) rung 6 over all six units: T = sum over Z[omega] of beta^6 q^N(beta) = 6 q a(q) P(q)^6 P(q^3)^6
     and 6 F_6(q) = T(q) + 27 T(q^3).
"""
T = 34
def mul(f, g):
    h = [0]*T
    for i, u in enumerate(f):
        if u:
            for j in range(T-i):
                if g[j]: h[i+j] += u*g[j]
    return h
def add(*fs): return [sum(v) for v in zip(*fs)]
def sc(c, f): return [c*u for u in f]
def th(f): return [i*u for i, u in enumerate(f)]
def ex(k, f):
    h = [0]*T
    for i in range(0, T, k):
        if i//k < T: h[i] = f[i//k]
    return h
def sh(k, f): return [0]*k + f[:T-k]
def inv(f):
    assert f[0] == 1
    g = [0]*T; g[0] = 1
    for n in range(1, T): g[n] = -sum(f[k]*g[n-k] for k in range(1, n+1))
    return g
def pw(f, n):
    r = [1]+[0]*(T-1)
    for _ in range(n): r = mul(r, f)
    return r
def ser(e, w, rng=60):
    h = [0]*T
    for m in range(-rng, rng+1):
        if 0 <= e(m) < T: h[e(m)] += w(m)
    return h
one = [1]+[0]*(T-1)
P = ser(lambda c: c*(3*c-1)//2, lambda c: (-1)**(c % 2))
P3, P9 = ex(3, P), ex(9, P)
phi = ser(lambda t: t*t, lambda t: 1); psi = ser(lambda u: u*(u+1), lambda u: 1)
A1 = ser(lambda m: 3*m*m+2*m, lambda m: 3*m+1); A2 = ser(lambda m: 3*m*m+m, lambda m: 6*m+1)
a = add(mul(phi, ex(3, phi)), sh(1, mul(psi, ex(3, psi)))); a3 = ex(3, a)
b = mul(pw(P, 3), inv(P3)); cp = mul(pw(P3, 3), inv(P))
def sig(n, k): return sum(d**k for d in range(1, n+1) if n % d == 0)
S = [0]+[sig(n, 1) for n in range(1, T)]; S3 = [0]+[sig(n, 3) for n in range(1, T)]
chi = lambda d: (0, 1, -1)[d % 3]

def tr(k, A, N):
    t0, t1 = 2, A
    for _ in range(k): t0, t1 = t1, A*t1 - N*t0
    return t0
def rung(k, N):
    s = 0
    for A in range(-int((4*N)**.5)-1, int((4*N)**.5)+2):
        if A % 3 != 2: continue
        r = 4*N - A*A
        if r < 0 or r % 27: continue
        B = int(round((r//27)**.5))
        if B*B*27 != r: continue
        s += tr(k, A, N)*(1 if B == 0 else 2)
    return s
R = [[rung(k, 3*n+1) for n in range(T)] for k in range(7)]
for k in range(7):
    for N in range(3*T):
        if N % 3 != 1: assert rung(k, N) == 0

# (1)
a2, a3p, b3 = mul(a, a), pw(a, 3), pw(b, 3)
polys = [one, b, mul(a, b), b3, mul(a3p, b), mul(mul(a, b), add(sc(2, b3), sc(-1, a3p))),
         mul(b3, add(sc(3, a3p), sc(-2, b3)))]
for k in range(7): assert R[k] == sc(2, mul(cp, polys[k])), k
# (2)
F1 = mul(pw(P, 2), pw(P3, 2))
E = add(one, sc(-30, S3), sc(270, ex(3, S3)))
assert R[5] == sc(2, mul(F1, E))
b3L = add(one, sc(-9, [0]+[sum(chi(d)*d*d for d in range(1, n+1) if n % d == 0) for n in range(1, T)]))
c3L = sc(27, [0]+[sum(chi(n//d)*d*d for d in range(1, n+1) if n % d == 0) for n in range(1, T)])
assert b3L == b3 and c3L == sc(27, sh(1, mul(pw(P3, 9), inv(pw(P, 3)))))
assert add(b3L, c3L) == a3p                                   # a^3 = b^3 + c^3
assert R[6] == sc(2, mul(pw(P, 8), add(b3L, sc(3, c3L))))
# Eisenstein: E4 = a(9a^3 - 8b^3), E4(x^3) = a(a^3 + 8b^3)/9
E4 = add(one, sc(240, S3))
assert E4 == mul(a, add(sc(9, a3p), sc(-8, b3))) and sc(9, ex(3, E4)) == mul(a, add(a3p, sc(8, b3)))

# (3) the two planes
a1e = lambda m: 3*m*m+2*m; a2e = lambda m: 3*m*m+m; ob = lambda u: u*(u+1)
for n in range(T):
    s = 0
    for m in range(-12, 13):
        for t in range(-12, 13):
            e1, e2 = a1e(m), 9*t*t
            if e1+e2 == n:
                s += 2*(3*m+1)*(9*e1*e1 + 6*e1 + 1 - 90*e1*e2 - 30*e2 + 45*e2*e2)
            e1, e2 = a2e(m), 9*ob(t)
            if e1+e2+2 == n:
                s -= (6*m+1)*(9*e1*e1 - 90*e1*e2 + 45*e2*e2 - 201*e1 + 195*e2 + 211)
    assert s == R[5][n], n
ph9, ps9 = ex(9, phi), ex(9, psi)
def La(f, g): return add(mul(add(sc(9, th(th(f))), sc(6, th(f)), f), g),
                         sc(-1, mul(add(sc(90, th(f)), sc(30, f)), th(g))), sc(45, mul(f, th(th(g)))))
def Lb(f, g): return add(mul(add(sc(9, th(th(f))), sc(-201, th(f)), sc(211, f)), g),
                         mul(add(sc(-90, th(f)), sc(195, f)), th(g)), sc(45, mul(f, th(th(g)))))
Q5 = add(sc(2, La(A1, ph9)), sc(-1, sh(2, Lb(A2, ps9))))
assert Q5 == R[5]
# (4) Leibniz
assert sc(2, A1) == mul(pw(P, 2), psi) and A2 == mul(pw(P, 2), phi)
P2 = pw(P, 2); P3s = pw(P3, 2)
S0 = add(mul(psi, ph9), sc(-1, sh(2, mul(phi, ps9))))
S1 = add(sc(6, mul(add(sc(3, th(psi)), psi), ph9)), sc(-90, mul(psi, th(ph9))),
         sc(-1, sh(2, add(sc(18, mul(th(phi), ps9)), sc(-201, mul(phi, ps9)), sc(-90, mul(phi, th(ps9)))))))
S2 = add(La(psi, ph9), sc(-1, sh(2, Lb(phi, ps9))))
assert Q5 == add(sc(9, mul(th(th(P2)), S0)), mul(th(P2), S1), mul(P2, S2))
assert S0 == sc(2, P3s)
# the points with 3 | U (plane a) and 3 | t (plane b) are not on the lattice of P3^2; they are the
# plane of the Wronskian at x^9 (phi psi + 4(phi theta psi - theta phi psi) = 2P^6), and survive
# with the antisymmetric part of the weight:  W = x^2 P9^6
W = sh(2, pw(P9, 6))
assert S1 == add(mul(P3s, add(sc(27, mul(a3, a3)), sc(-15, one))), sc(-72, th(P3s)), sc(486, W))
# pentagonal moments in x^3: m_j = sum (-1)^c (6c-1)^j x^{3 pen c}; (6c-1)^2 = 24 pen + 1 -> 8 theta + 1
D = lambda f: add(sc(8, th(f)), f)
m0 = P3; m1 = sc(-1, mul(P3, a3)); m2 = D(m0); m3 = D(m1); m4 = D(m2)
assert m1 == ser(lambda c: 3*c*(3*c-1)//2, lambda c: (-1)**(c % 2)*(6*c-1))
# 8*S2 = sum sg [ -(9/4)s^2 - 9 s pi + 36 pi^2 - 6 s + 18 pi + 1 ],  s = p^2+r^2, pi = pr
lhs = sc(32, S2)
rhs = add(sc(-9, add(sc(2, mul(m4, m0)), sc(2, mul(m2, m2)))), sc(-36, sc(2, mul(m3, m1))),
          sc(144, mul(m2, m2)), sc(-24, sc(2, mul(m2, m0))), sc(72, mul(m1, m1)), sc(4, mul(m0, m0)))
assert lhs == add(rhs, sc(-32*162, th(W)))
# (5)
assert pw(P, 3) == add(mul(P3, a3), sc(-3, sh(1, pw(P9, 3))))
# (6) rung 6 over the six units, in q
Tq = 3*T
def mulq(f, g):
    h = [0]*Tq
    for i, u in enumerate(f):
        if u:
            for j in range(Tq-i):
                if g[j]: h[i+j] += u*g[j]
    return h
Tser = [0]*Tq
for X in range(-40, 41):
    for Y in range(-40, 41):
        if (X-Y) % 2 == 0 and (X*X+3*Y*Y)//4 < Tq:
            w = X**6 - 45*X**4*Y**2 + 135*X**2*Y**4 - 27*Y**6
            assert w % 32 == 0
            Tser[(X*X+3*Y*Y)//4] += w//64          # beta^6 (real part; the sum is real)
Pq = [0]*Tq
for c in range(-20, 21):
    e = c*(3*c-1)//2
    if e < Tq: Pq[e] += (-1)**(c % 2)
Pq3 = [Pq[i//3] if i % 3 == 0 else 0 for i in range(Tq)]
aq = [0]*Tq
for X in range(-40, 41):
    for Y in range(-40, 41):
        if (X-Y) % 2 == 0 and (X*X+3*Y*Y)//4 < Tq: aq[(X*X+3*Y*Y)//4] += 1
prod = aq
for _ in range(6): prod = mulq(mulq(prod, Pq), Pq3)
assert Tser == [0]+[6*u for u in prod[:Tq-1]]
T3 = [Tser[i//3] if i % 3 == 0 else 0 for i in range(Tq)]
for N in range(Tq):
    assert 6*rung(6, N) == 2*(Tser[N] + 27*T3[N]), N
print("s56_rung_56: all checks pass")
