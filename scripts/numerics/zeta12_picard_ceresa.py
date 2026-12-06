#!/usr/bin/env python3
"""The Picard test: symmetry pieces of H^3(Jac C0), C0 : y^3 = x^4 + 1.

Exact throughout (integers, Z[rho], finite fields). Companion to
`docs/CS-GKS-TRIPLE.md` and `TauTrack/Zeta12/PicardInvariants.lean`.

1. Characters. sigma : (x, y) -> (i x, rho y) generates mu12 = mu4 x mu3 acting on C0.
   On the holomorphic differentials x^m dx / y^n (n = 1, 2) it acts by i^(m+1) rho^(-n).
   With complex conjugates, H^1 (x) C is the sum of the six characters (a, b),
   a in {1, 2, 3} mod 4, b in {1, 2} mod 3.
2. Invariant counts in wedge^3 H^1 = H^3(Jac):
   - under mu12: 0                      (so the Ceresa class is killed: Laga-Shnidman criterion);
   - under mu6 = <(x, y) -> (-x, rho y)>, the symmetry of the whole family
     y^3 = x^4 + 2t x^2 + 1: 2, the lines det V_1, det V_2 (V_b = b-isotypic part of H^1),
     of Hodge types (2,1) and (1,2): the shape of h^1(E)(-1).
   - the extra generator x -> i x acts on that plane by i^(1+2+3) = -1.
3. Frobenius on the mu6 piece, exactly. For p = 1 mod 3, V_b is Frobenius-stable and
   tr(Frob^k | V_b) = -sum_{x in F_(p^k)} chi^b(x^4 + 1), chi the cubic character.
   Newton's identities give det(Frob | V_b) in Z[rho]. We assert
       det(Frob | V_1) + det(Frob | V_2) = p * a_p(E),   E : y^2 = x^3 + 1  (36a1),
   with a_p(E) by point count. For p = 2 mod 3 Frobenius swaps V_1, V_2 (trace 0) and
   a_p(E) = 0 (supersingular). This is Laga-Shnidman's h^3(J)^{mu6} = h^1(E^Delta)(-1) at t = 0.
4. The sign: E = 36a1 has rank 0 and root number +1, so nothing forces a zero in the piece the
   Ceresa class sees, matching the torsion theorem.

Usage: python zeta12_picard_ceresa.py
"""
from itertools import combinations, product

# ---------------------------------------------------------------- 1. characters
# x^m dx / y^n for the genus-3 basis: (m, n) in {(0, 2), (1, 2), (0, 1)}
HOL = sorted({((m + 1) % 4, (-n) % 3) for (m, n) in [(0, 2), (1, 2), (0, 1)]})
ANTI = sorted({((-a) % 4, (-b) % 3) for (a, b) in HOL})
H1 = sorted(HOL + ANTI)
assert H1 == sorted(product([1, 2, 3], [1, 2])), H1
assert set(HOL).isdisjoint(ANTI)

# ---------------------------------------------------------------- 2. invariant counts
def inv_triples(chars, modA, modB):
    return [t for t in combinations(chars, 3)
            if sum(a for a, _ in t) % modA == 0 and sum(b for _, b in t) % modB == 0]

mu12 = inv_triples(H1, 4, 3)
mu6 = inv_triples(H1, 2, 3)
assert mu12 == []
assert mu6 == [((1, 1), (2, 1), (3, 1)), ((1, 2), (2, 2), (3, 2))], mu6
hodge = [sum(c in HOL for c in t) for t in mu6]
assert hodge == [2, 1]                       # types (2,1) and (1,2)
assert all(sum(a for a, _ in t) % 4 == 2 for t in mu6)   # x -> ix acts by i^6 = -1
# the full tensor cube (Qiu-Zhang's count) is not zero under mu12: the vanishing is a wedge phenomenon
tensor12 = [t for t in product(H1, repeat=3)
            if sum(a for a, _ in t) % 4 == 0 and sum(b for _, b in t) % 3 == 0]
assert len(tensor12) == 12
# wedge^3 has dimension 20; the mu6 piece is 2 of them, the primitive part 20 - 6 = 14
assert len(list(combinations(H1, 3))) == 20
print("H^1 characters:", H1, " holomorphic:", HOL)
print("wedge^3 invariants: mu12 ->", len(mu12), ", mu6 ->", len(mu6), "(Hodge (2,1)+(1,2));",
      "tensor^3 mu12-invariants:", len(tensor12))

# ---------------------------------------------------------------- 3. Frobenius, exactly
# Z[rho] as pairs (u, v) = u + v rho, rho^2 = -1 - rho
def zr_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zr_mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def zr_scale(n, x): return (n * x[0], n * x[1])
def zr_conj(x): return (x[0] - x[1], -x[1])          # rho -> rho^2 = -1 - rho
RHO_POW = [(1, 0), (0, 1), (-1, -1)]

def poly_mulmod(f, g, mod, p):
    """f, g coefficient lists (low first) of degree < k, mod monic of degree k."""
    k = len(mod) - 1
    res = [0] * (2 * k - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                res[i + j] = (res[i + j] + a * b) % p
    for d in range(2 * k - 2, k - 1, -1):
        c = res[d]
        if c:
            for j in range(k + 1):
                res[d - k + j] = (res[d - k + j] - c * mod[j]) % p
    return res[:k]

def field_tables(p, k):
    """exp/log tables of F_(p^k) = F_p[t]/(mod) with t primitive; elements encoded base p."""
    q = p ** k
    if k == 1:
        g = next(g for g in range(2, p) if all(pow(g, (p - 1) // r, p) != 1
                                                 for r in prime_factors(p - 1)))
        exp = [0] * (q - 1); x = 1
        for n in range(q - 1):
            exp[n] = x; x = x * g % p
        log = [None] * q
        for n, e in enumerate(exp): log[e] = n
        return exp, log
    # search a primitive monic polynomial of degree k: t has order exactly q - 1
    # (then every non-zero class is a unit, so the quotient ring is the field F_q)
    def pw(e, mod):
        r = [1] + [0] * (k - 1); b = [0, 1] + [0] * (k - 2)
        while e:
            if e & 1: r = poly_mulmod(r, b, mod, p)
            b = poly_mulmod(b, b, mod, p); e >>= 1
        return r
    one = [1] + [0] * (k - 1)
    for tail in product(range(p), repeat=k):
        mod = list(tail) + [1]
        if mod[0] == 0: continue
        if pw(q - 1, mod) != one: continue
        if any(pw((q - 1) // r, mod) == one for r in prime_factors(q - 1)): continue
        exp = [0] * (q - 1)
        x = one[:]
        m = [c for c in mod]
        for n in range(q - 1):
            exp[n] = sum(c * p ** i for i, c in enumerate(x))
            top = x[-1]                       # multiply by t, reduce by mod
            x = [0] + x[:-1]
            if top:
                x = [(x[i] - top * m[i]) % p for i in range(k)]
        assert x == one
        log = [None] * q
        for n, e in enumerate(exp): log[e] = n
        return exp, log
    raise RuntimeError("no primitive polynomial")

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def char_sum(p, k, omega, A=0, B=1):
    """S_b = sum_{x in F_q} chi^b(x^4 + A x^2 + B) in Z[rho], b = 1, 2, with chi(z) = rho^j when
    z^((q-1)/3) = omega^j, omega a fixed element of order 3 in F_p (Norm-compatible)."""
    q = p ** k
    exp, log = field_tables(p, k)
    w = exp[(q - 1) // 3]               # element of order 3, lies in F_p
    assert w < p
    j_of_w = 1 if w == omega else 2     # w = omega^(j_of_w)
    assert w == pow(omega, j_of_w, p)
    def add(u, v):                      # digitwise addition of encodings
        out, P = 0, 1
        for _ in range(k):
            out += ((u % p + v % p) % p) * P
            u //= p; v //= p; P *= p
        return out
    A %= p; B %= p
    logA = log[A] if A else None
    S = {1: (0, 0), 2: (0, 0)}
    counts = [0, 0, 0]
    for x in range(q):
        if x == 0:
            z = B
        else:
            n = log[x]
            z = exp[(4 * n) % (q - 1)]
            if A:
                z = add(z, exp[(logA + 2 * n) % (q - 1)])
            z = add(z, B)
        if z == 0: continue
        counts[(log[z] * j_of_w) % 3] += 1
    for b in (1, 2):
        tot = (0, 0)
        for j in range(3):
            tot = zr_add(tot, zr_scale(counts[j], RHO_POW[(b * j) % 3]))
        S[b] = tot
    return S

def det_V(p, omega, A=0, B=1):
    """det(Frob_p | V_b), b = 1, 2, by Newton from traces over F_p, F_p^2, F_p^3."""
    t = {b: [] for b in (1, 2)}
    for k in (1, 2, 3):
        S = char_sum(p, k, omega, A, B)
        for b in (1, 2):
            t[b].append(zr_scale(-1, S[b]))
    out = {}
    for b in (1, 2):
        t1, t2, t3 = t[b]
        # e3 = (t1^3 - 3 t1 t2 + 2 t3) / 6
        num = zr_add(zr_add(zr_mul(t1, zr_mul(t1, t1)), zr_scale(-3, zr_mul(t1, t2))),
                     zr_scale(2, t3))
        assert num[0] % 6 == 0 and num[1] % 6 == 0
        out[b] = (num[0] // 6, num[1] // 6)
    return out

def ap_mordell(p, c):
    """a_p of y^2 = x^3 + c by counting points."""
    sq = [0] * p
    for y in range(p): sq[y * y % p] += 1
    n = sum(sq[(x * x * x + c) % p] for x in range(p))
    return p - n

def zr_norm(x): a, b = x; return a * a - a * b + b * b

PRIMES = [p for p in range(5, 110) if all(p % d for d in range(2, p))]
for p in PRIMES:
    ap = ap_mordell(p, 1)
    if p % 3 == 2:
        assert ap == 0
        continue
    omega = next(w for w in range(2, p) if pow(w, 3, p) == 1)
    d = det_V(p, omega)
    assert d[2] == zr_conj(d[1])
    assert zr_norm(d[1]) == p ** 3                      # |det V_b|^2 = p^3
    tr = zr_add(d[1], d[2])
    assert tr == (p * ap, 0), (p, d, ap)
    # det V_1 = p * pi with N(pi) = p
    assert d[1][0] % p == 0 and d[1][1] % p == 0
    pi = (d[1][0] // p, d[1][1] // p)
    assert zr_norm(pi) == p
    print(f"p = {p:2d}: det(Frob|V_1) = p*({pi[0]} + {pi[1]} rho),  trace on mu6 piece = {tr[0]} = p*a_p(36a1), a_p = {ap}")
print("every prime 5 <= p < 110: Frob on (wedge^3 H^1(C0))^{mu6} = p * Frob on H^1(y^2 = x^3 + 1)")

# ---------------------------------------------------------------- 4. the sign of the mu6 piece
# Exact PARI computations (Tate's algorithm, 2-descent): no floating point is asserted.
import cypari2
pari = cypari2.Pari()
E = pari.ellinit([0, 0, 0, 0, 1])
assert int(pari.ellglobalred(E)[0]) == 36
assert int(pari.ellrootno(E)) == 1
rk = pari.ellrank(E)                      # [r, R, ...]: r <= rank <= R by 2-descent
assert int(rk[0]) == 0 and int(rk[1]) == 0
assert int(pari.elltors(E)[0]) == 6
print("y^2 = x^3 + 1: conductor 36, root number +1, rank 0 (2-descent), torsion Z/6:",
      "no forced zero in the piece the Ceresa class of C0 sees")

# ---------------------------------------------------------------- 5. the family y^3 = x^4 + 2t x^2 + 1
# Only mu6 acts for general t. Laga-Shnidman: h^3(J_t)^{mu6} = h^1(E_t)(-1) with
# E_t : y^2 = x^3 + 64 (t^2 - 1)^2 and the point Q_t = (4(t^2 - 1), 8t(t^2 - 1)) on it
# (on E_t: x^3 + 64(t^2-1)^2 = 64 (t^2-1)^2 t^2 = y^2); kappa(C_t) is torsion iff Q_t is.
# We check the Frobenius identification exactly for t = 2..5 and read off sign, rank, Q_t.
print()
for t in range(2, 6):
    c = 64 * (t * t - 1) ** 2
    for p in [p for p in range(5, 62) if all(p % d for d in range(2, p))]:
        if p % 3 != 1 or (t * t - 1) % p == 0:
            continue
        omega = next(w for w in range(2, p) if pow(w, 3, p) == 1)
        d = det_V(p, omega, 2 * t, 1)
        assert zr_add(d[1], d[2]) == (p * ap_mordell(p, c), 0), (t, p)
    Et = pari.ellinit([0, 0, 0, 0, c])
    Q = [4 * (t * t - 1), 8 * t * (t * t - 1)]
    assert pari.ellisoncurve(Et, Q)
    order = int(pari.ellorder(Et, Q))            # 0 = infinite order (exact)
    w = int(pari.ellrootno(Et))
    rk = pari.ellrank(Et)
    print(f"t = {t}: E_t = y^2 = x^3 + {c}, root number {w:+d}, rank in [{int(rk[0])}, {int(rk[1])}],",
          f"Q_t {'of order ' + str(order) if order else 'of infinite order'};",
          "Frob identification checked at p = 1 mod 3, p < 62")
    if t == 3:
        assert order == 6
    else:
        assert order == 0 and int(rk[0]) >= 1
