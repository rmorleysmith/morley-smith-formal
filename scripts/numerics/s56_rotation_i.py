#!/usr/bin/env python3
"""S56: the ladder at i in two coordinate systems 45 degrees apart.

Lattice points: alpha = -m + 2k i, m = 2k - 1 (mod 4), norm N = m^2 + 4k^2 = 4n + 1.
First system (Ladder32High): beta = (1+i)*conj(alpha)*unit, plane of Psi^2.
Second system (this script, LatticeLadder/AtIEtaForm.lean): x = -m odd, y = 2k even; with
F = psi(w^2) = sum_k w^{2k(2k-1)}, B = phi(w) = sum_t w^{t^2}, the plane {2k(2k-1) + t^2 = n}
maps onto the fibre of 4n+1 by (k, t) -> (m, t), m = 4k-1 (t even), 1-4k (t odd), once each.

Checks (exact integers, series in w to W terms):
 (P2)  the plane bijection, with weights: rungs 0, 2, 4 as brackets of (F, B)
 (R0)  F*B = Psi^2
 (MUL) G4*G0 = G2^2 (series in q)
 (J4)  phi(-w)^4 = 1 - 8S + 48S(w^2) - 64S(w^4)            (Jacobi, four squares)
 (ODE) theta(1 + 8S - 32S(w^2)) = (1 + 8S(w^2) - 32S(w^4)) * (8S - 40S(w^2) + 32S(w^4))
 (B8)  psiBracket = Psi^2 * phi(-w)^8
 (J8)  9 phi(-w)^8 = 2 E^2 + 8 E4(w^2) - E4(w)               (Jacobi, eight squares)
 (ETA) rung 4 = 2 [q^N] eta32 * phi(-q^4)^6
 (E3)  eisTwo = 2 phi(w)^4 - phi(-w)^4
"""
W = 120

def mul(a, b, n=W):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= n:
                    break
                if y:
                    c[i + j] += x * y
    return c

def add(*xs):
    return [sum(t) for t in zip(*xs)]

def sc(c, a):
    return [c * x for x in a]

def D(a):
    return [i * x for i, x in enumerate(a)]

def power(a, k, n=W):
    r = [1] + [0] * (n - 1)
    for _ in range(k):
        r = mul(r, a, n)
    return r

def expand(a, d, n=W):
    r = [0] * n
    for i, x in enumerate(a):
        if d * i < n:
            r[d * i] = x
    return r

def sig(n, k=1):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)

one = [1] + [0] * (W - 1)
S = [0] + [sig(n) for n in range(1, W)]
S3 = [0] + [sig(n, 3) for n in range(1, W)]
S2, S4 = expand(S, 2), expand(S, 4)

P = [0] * W
for k in range(-20, 21):
    e = k * (3 * k - 1) // 2
    if e < W:
        P[e] += (-1) ** k
P2 = expand(P, 2)

Psi = [0] * W      # sum_k w^{k(2k-1)}
for k in range(-20, 21):
    e = k * (2 * k - 1)
    if e < W:
        Psi[e] += 1
F = expand(Psi, 2)
B = [0] * W        # phi
th = [0] * W       # thetaS = phi(-w)
for t in range(-20, 21):
    if t * t < W:
        B[t * t] += 1
        th[t * t] += (-1) ** t

# rungs from the lattice, N = 4n + 1
def rung_w(k):
    r = [0] * W
    for m in range(-61, 62, 2):
        for kk in range(-31, 32):
            N = m * m + 4 * kk * kk
            if (N - 1) % 4 == 0 and (N - 1) // 4 < W and (m + 1 - 2 * kk) % 4 == 0:
                z = complex(-m, 2 * kk) ** k
                r[(N - 1) // 4] += 2 * round(z.real)
    return r

R0, R2, R4 = rung_w(0), rung_w(2), rung_w(4)

# (P2) brackets of the second system
br0 = mul(F, B)
br2 = add(sc(2, mul(add(sc(4, D(F)), F), B)), sc(-8, mul(F, D(B))))
uF = add(sc(16, D(D(F))), sc(8, D(F)), F)                  # (4 theta + 1)^2 F
br4 = add(sc(2, mul(uF, B)), sc(-48, mul(add(sc(4, D(F)), F), D(B))), sc(32, mul(F, D(D(B)))))
assert R0 == sc(2, br0), "(P2) rung 0"
assert R2 == br2, "(P2) rung 2"
assert R4 == br4, "(P2) rung 4"
print("(P2) ok")

assert br0 == mul(Psi, Psi), "(R0)"
print("(R0) ok")

# (MUL): in w, R4 * R0 = R2^2  (the factors q cancel)
assert mul(R4, R0) == mul(R2, R2), "(MUL)"
print("(MUL) ok")

th4 = power(th, 4)
J4 = add(one, sc(-8, S), sc(48, S2), sc(-64, S4))
assert th4 == J4, "(J4)"
print("(J4) ok")

s = add(one, sc(8, S), sc(-32, S2))
u = add(one, sc(8, S2), sc(-32, S4))
v = add(sc(8, S), sc(-40, S2), sc(32, S4))
assert D(s) == mul(u, v), "(ODE)"
assert add(u, sc(-1, v)) == th4
print("(ODE) ok")

psiBracket = add(mul(Psi, Psi), sc(16, mul(Psi, D(Psi))), sc(96, mul(D(Psi), D(Psi))),
                 sc(-32, mul(Psi, D(D(Psi)))))
th8 = mul(th4, th4)
assert psiBracket == mul(mul(Psi, Psi), th8), "(B8)"
assert R4 == sc(2, psiBracket)
print("(B8) ok")

eisTwo = add(one, sc(24, add(S, sc(-2, S2))))
eisFour = add(one, sc(240, S3))
assert sc(9, th8) == add(sc(2, mul(eisTwo, eisTwo)), sc(8, expand(eisFour, 2)), sc(-1, eisFour)), "(J8)"
print("(J8) ok")

# (ETA): eta32 = q P(q^4)^2 P(q^8)^2; in w: rung 4 = 2 [w^n] P^2 P(w^2)^2 theta^6
assert R4 == sc(2, mul(mul(mul(P, P), mul(P2, P2)), power(th, 6))), "(ETA)"
print("(ETA) ok")

assert eisTwo == add(sc(2, power(B, 4)), sc(-1, th4)), "(E3)"
print("(E3) ok")
print("all ok")
