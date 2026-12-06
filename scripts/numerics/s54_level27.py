"""S54 C4 at level 27: the identities behind  a_p(y^2 + y = x^3) = c_p(eta(3z)^2 eta(9z)^2).

Lean: tau-track/TauTrack/CMCurves/LatticeSeries.lean, CMCurves/Level27Series.lean, CMCurves/Modularity27.lean, CMCurves/Eta27Form.lean,
CMCurves/KunnethTrace27.lean.
This script checks the same statements by exact integer arithmetic, with every map used in the proofs.

With P = sum (-1)^c x^{c(3c-1)/2} (Euler), phi = sum_{t in Z} x^{t^2}, psi = sum_{u in Z} x^{u(u+1)},
A1 = sum (3m+1) x^{3m^2+2m}, A2 = sum (6m+1) x^{3m^2+m}:

 (J)   P^3 = -sum (-1)^a a x^{a(a-1)/2}                       (Jacobi)
 (1)   P^2 phi = A2
 (2)   P^2 psi = 2 A1
 (3)   2 P(x^3)^2 = psi phi(x^9) - x^2 phi psi(x^9)
 (4)   2 P^2 P(x^3)^2 = 2 A1 phi(x^9) - x^2 A2 psi(x^9)
 (5)   with x = q^3:  2 c(N) = 2 sum_{(3n+1)^2 + 27 t^2 = N} (3n+1)
                              - sum_{(6n+1)^2 + 27 (2w+1)^2 = 4N} (6n+1),
       c(N) the coefficients of q P(q^3)^2 P(q^9)^2 = eta(3z)^2 eta(9z)^2.
 (H)   2 c(N) = sum of A over A^2 + 27 B^2 = 4N with A = 2 (mod 3): Hecke's theta series
       sum_{alpha = 1 mod 3} alpha q^{N(alpha)} of Z[w], with alpha = (A + B sqrt(-27))/2.
 (6)   c(p) = a_p(y^2 + y = x^3) for every prime p < PMAX (point count).
 (W)   F = eta(3z)^2 eta(9z)^2 Theta_hex(3z), Theta_hex = sum over Z[w] of x^{N(beta)}:
       F = q A2(q^3) A2(q^9) + 4 q^4 A1(q^3) A1(q^9), and 4 c_F(N) = sum of A^2 - 27 B^2 over the same
       pairs as in (H): F = sum_{alpha = 1 mod 3} alpha^2 q^{N(alpha)}.
 (7)   2p + a_p^2 = 3p + (p/3) p + c_p(F) for every prime p != 3 below PMAX (CMCurves/KunnethTrace27.lean).
 (M)   the maps: on each fibre of the exponent, the two linear bijections and the sign-reversing
       involution used for (1) and (2), and the five bijections used for (3).

Run: python3 scripts/numerics/s54_level27.py      (a few seconds)
"""

from collections import defaultdict

R, NM, PMAX = 80, 500, 400
pen = lambda c: c * (3 * c - 1) // 2
tri = lambda a: a * (a - 1) // 2
sg = lambda a: -1 if a % 2 else 1
Z = range(-R, R)
Z2 = [(a, b) for a in Z for b in Z]


def series(idx, e, w):
    s = defaultdict(int)
    for v in idx:
        E = e(*v)
        if 0 <= E < NM:
            s[E] += w(*v)
    return [s[n] for n in range(NM)]


def mul(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(NM)]


def expand(a, d):
    out = [0] * NM
    for i, x in enumerate(a):
        if d * i < NM:
            out[d * i] = x
    return out


def shift(a, c):
    return [0] * c + a[: NM - c]


sub = lambda a, b: [x - y for x, y in zip(a, b)]
scal = lambda c, a: [c * x for x in a]

P = series([(c,) for c in Z], pen, sg)
J = series([(a,) for a in Z], tri, lambda a: sg(a) * a)
phi = series([(t,) for t in Z], lambda t: t * t, lambda t: 1)
psi = series([(u,) for u in Z], lambda u: u * (u + 1), lambda u: 1)
A1 = series([(m,) for m in Z], lambda m: 3 * m * m + 2 * m, lambda m: 3 * m + 1)
A2 = series([(m,) for m in Z], lambda m: 3 * m * m + m, lambda m: 6 * m + 1)
P2 = mul(P, P)

assert J == scal(-1, mul(P2, P)), "(J)"
assert mul(P2, phi) == A2, "(1)"
assert mul(P2, psi) == scal(2, A1), "(2)"
P3 = expand(P, 3)
rhs3 = sub(mul(psi, expand(phi, 9)), shift(mul(phi, expand(psi, 9)), 2))
assert scal(2, mul(P3, P3)) == rhs3, "(3)"
lhs4 = scal(2, mul(P2, mul(P3, P3)))
assert lhs4 == sub(scal(2, mul(A1, expand(phi, 9))), shift(mul(A2, expand(psi, 9)), 2)), "(4)"
print("(J), (1)-(4): series identities hold to x^%d" % NM)

# (5)
eta27 = shift(expand(mul(P2, mul(P3, P3)), 3), 1)
th_a = series(Z2, lambda n, t: (3 * n + 1) ** 2 + 27 * t * t, lambda n, t: 3 * n + 1)
th_b = defaultdict(int)
for n, w in Z2:
    E4 = (6 * n + 1) ** 2 + 27 * (2 * w + 1) ** 2
    assert E4 % 4 == 0
    if E4 // 4 < NM:
        th_b[E4 // 4] += 6 * n + 1
assert all(2 * eta27[N] == 2 * th_a[N] - th_b[N] for N in range(NM)), "(5)"
assert eta27[:20] == [0, 1, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 5, 0, 0, 4, 0, 0, -7]
print("(5): 2c(N) = 2 theta_a(N) - theta_b(N) for N < %d" % NM)

# (H) one sum: 2c(N) = sum of A over A^2 + 27 B^2 = 4N, A = 2 mod 3.  With alpha = (A + B sqrt(-27))/2
# these are the elements of 1 + 3 Z[w] (w^2 + w + 1 = 0): alpha = 1 + 3(x + y w) has B = y, A = 2 + 6x - 3y.
hecke = defaultdict(int)
for A in range(-2 * R, 2 * R):
    for B in Z:
        E4 = A * A + 27 * B * B
        if A % 3 == 2 and E4 % 4 == 0 and E4 // 4 < NM:
            hecke[E4 // 4] += A
assert all(2 * eta27[N] == hecke[N] for N in range(NM)), "(H)"
ring = defaultdict(int)          # sum of the traces over 1 + 3(x + y w), norm = (A^2 + 27 B^2)/4
for x in range(-R, R):
    for y in range(-R, R):
        A, B = 2 + 6 * x - 3 * y, y
        assert (A * A + 27 * B * B) % 4 == 0
        if (A * A + 27 * B * B) // 4 < NM:
            ring[(A * A + 27 * B * B) // 4] += A
assert all(ring[N] == hecke[N] for N in range(NM)), "(H) ring form"
print("(H): 2c(N) = sum of the traces of the alpha in 1 + 3Z[w] of norm N, for N < %d" % NM)

# (W) weight 3: F = eta(3z)^2 eta(9z)^2 Theta_hex(3z), Theta_hex = phi phi(x^3) + x psi psi(x^3).
theta_hex = [x + y for x, y in zip(mul(phi, expand(phi, 3)), shift(mul(psi, expand(psi, 3)), 1))]
count = [0] * NM
for u in Z:
    for v in Z:
        if u * u - u * v + v * v < NM:
            count[u * u - u * v + v * v] += 1
assert theta_hex == count and count[:8] == [1, 6, 0, 6, 6, 0, 0, 12]
F = mul(eta27, expand(theta_hex, 3))
F2 = [x + 4 * y for x, y in zip(shift(expand(mul(A2, expand(A2, 3)), 3), 1),
                                shift(expand(mul(A1, expand(A1, 3)), 3), 4))]
assert F == F2, "(W) decomposition"
sq_sum = defaultdict(int)
for A in range(-2 * R, 2 * R):
    for B in Z:
        E4 = A * A + 27 * B * B
        if A % 3 == 2 and E4 % 4 == 0 and E4 // 4 < NM:
            sq_sum[E4 // 4] += A * A - 27 * B * B
assert all(4 * F[N] == sq_sum[N] for N in range(NM)), "(W) 4 c_F(N) = sum (A^2 - 27 B^2)"
assert F[:20] == [0, 1, 0, 0, 4, 0, 0, -13, 0, 0, 0, 0, 0, -1, 0, 0, 16, 0, 0, 11]
print("(W): F = eta27 * Theta_hex(3z) = sum alpha^2 q^N(alpha) for N < %d" % NM)

# (6)
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def a_p(p):
    cubes = defaultdict(int)
    for x in range(p):
        cubes[pow(x, 3, p)] += 1
    return p - sum(cubes[(y * y + y) % p] for y in range(p))


primes = [p for p in range(2, PMAX) if is_prime(p)]
assert all(a_p(p) == eta27[p] for p in primes), "(6)"
print("(6): a_p(y^2 + y = x^3) = c(p) at the %d primes below %d" % (len(primes), PMAX))
# (7) Frobenius on H^2(E x E): 2p + a_p^2 = 3p + (p/3) p + c_p(F), p != 3
assert all(2 * p + a_p(p) ** 2 == 3 * p + (1 if p % 3 == 1 else -1) * p + F[p] for p in primes if p != 3), "(7)"
print("(7): 2p + a_p^2 = 3p + (p/3) p + c_p(F) at every prime p != 3 below %d" % PMAX)

# (M) the maps of (1): Q(a,b) = tri a + b^2, T(c,m) = pen c + 3m^2 + m
r = range(-25, 25)
for c in r:
    for m in r:
        E = pen(c) + 3 * m * m + m
        a, b = c - 2 * m, -m - c
        assert tri(a) + b * b == E and (a + b) % 3 == 0 and sg(a) * (a + b) == sg(c) * (-3 * m)
        assert (a - 2 * ((a + b) // 3), -((a + b) // 3)) == (c, m)
        a, b = 2 * m + 1 - c, m + c
        assert tri(a) + b * b == E and (a + b) % 3 == 1 and sg(a) * (a + b) == -sg(c) * (3 * m + 1)
        assert (b - (a + b - 1) // 3, (a + b - 1) // 3) == (c, m)
for a in r:
    for b in r:
        assert tri(1 - a) == tri(a)
        if (a + b) % 3 == 2:
            a2, b2 = (a + 4 * b + 1) // 3, (2 * a - b - 1) // 3
            assert 3 * a2 == a + 4 * b + 1 and 3 * b2 == 2 * a - b - 1
            assert tri(a2) + b2 * b2 == tri(a) + b * b and (a2 + b2) % 3 == 2
            assert sg(a2) * (a2 + b2) == -sg(a) * (a + b)
            assert ((a2 + 4 * b2 + 1) // 3, (2 * a2 - b2 - 1) // 3) == (a, b)
# the maps of (2): Q(a,b) = tri a + b(b+1), T(c,m) = pen c + 3m^2 + 2m
for c in r:
    for m in r:
        E = pen(c) + 3 * m * m + 2 * m
        a, b = c + 2 * m + 1, m - c
        assert tri(a) + b * (b + 1) == E and (a + b) % 3 == 1 and sg(a) * (a + b) == -sg(c) * (3 * m + 1)
        assert ((a + b - 1) // 3 - b, (a + b - 1) // 3) == (c, m)
        a, b = -c - 2 * m, c - m - 1
        assert tri(a) + b * (b + 1) == E and (a + b) % 3 == 2 and sg(a) * (a + b) == -sg(c) * (3 * m + 1)
        assert (b + 1 - (a + b + 1) // 3, -((a + b + 1) // 3)) == (c, m)
for a in r:
    for b in r:
        if (a + b) % 3 == 0:
            a2, b2 = (a + 4 * b + 3) // 3, (2 * a - b - 3) // 3
            assert tri(a2) + b2 * (b2 + 1) == tri(a) + b * (b + 1) and (a2 + b2) % 3 == 0
            assert sg(a2) * (a2 + b2) == -sg(a) * (a + b)
            assert ((a2 + 4 * b2 + 3) // 3, (2 * a2 - b2 - 3) // 3) == (a, b)
# the maps of (3): S = 3 pen n + 3 pen m; R = u(u+1) + 9t^2; R' = 2 + s^2 + 9w(w+1)
for n in r:
    for m in r:
        E = 3 * pen(n) + 3 * pen(m)
        if (n + m) % 2 == 0:
            j, t = (n + m) // 2, (n - m) // 2
            for u in (-3 * j, 3 * j - 1):
                assert u * (u + 1) + 9 * t * t == E and u % 3 != 1
        else:
            i, w = (n + m - 1) // 2, (n - m - 1) // 2
            for s in (3 * i + 1, -(3 * i + 1)):
                assert 2 + s * s + 9 * w * (w + 1) == E and s % 3 != 0
for s in r:
    for w in r:
        if s % 3 == 0:
            u, t = 3 * w + 1, s // 3
            assert u * (u + 1) + 9 * t * t == 2 + s * s + 9 * w * (w + 1) and u % 3 == 1
print("(M): every map carries the exponent and the weight as stated")
print("all checks passed")
