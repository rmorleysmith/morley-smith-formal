"""Torsion, the Tate curve and Tamagawa numbers: S47 stage 7 (a), (b), (d), (e).

Pure Python, exact arithmetic (fractions and integers mod p). Every claim is asserted.

(a) Torsion and the Eisenstein congruence for 11a1, E: y² + y = x³ − x² − 10x − 20.
    - Δ = −11⁵, c₄ = 496 (11 ∤ c₄: multiplicative at 11), 1728Δ = c₄³ − c₆².
    - P = (5, 5) has order 5 over ℚ (exact rational arithmetic); its multiples are the four points (5, ±·), (16, ±·).
    - #E(𝔽_p) for good p < N from a square-root count; a_p = p + 1 − #E(𝔽_p) equals the q^p coefficient of
      η(z)²η(11z)² = q ∏(1 − qⁿ)²(1 − q¹¹ⁿ)² (S47 stage 1 and `LevelEleven`).
    - 5 | #E(𝔽_p), i.e. a_p ≡ 1 + p (mod 5); gcd of all #E(𝔽_p) is 5, so E(ℚ)_tors = ℤ/5 exactly (reduction is injective
      on torsion at good p ≥ 3).
    - E[5] ≅ ℤ/5 ⊕ μ_5 as a Galois module: E(𝔽_p)[5] has 25 points when p ≡ 1 (mod 5) and 5 points otherwise. So the
      mod-5 representation is literally 1 ⊕ χ_cyc, the shape of Δ mod 691 (1 ⊕ χ¹¹).
(b) Torsion under the pinch. The Tate curve monodromy M_v = [[1, v], [0, 1]] on (ℤ/n)² (basis ζ_n, q^{1/n}, v = v_p(q)).
    - Fixed subgroup of order n·gcd(n, v); for v = 1 it is ⟨ζ_n⟩ = μ_n (the toric part); M_v has order n/gcd(n, v).
    - For 11a1, v = 5: M_5 ≡ 1 on E[5], so E[5] is unramified at 11 (the level-lowering condition 5 | v₁₁(Δ)); level 1
      has no weight-2 cusp form, so the mod-5 form is Eisenstein: this is (a) again, from the bad prime.
    - Integrally, coker(N: ℤ → ℤ, ×v) = ℤ/v, the component group (Grothendieck's monodromy pairing).
(d) Torsion counts as intersection numbers on E × E (complex orientation ω = e₁∧e₃∧e₂∧e₄).
    - Γ_φ·Γ_ψ = |φ − ψ|², (0 × E)·Γ_φ = 1, with E × 0 = Γ_0 and Δ = Γ_1; four-curve Gram of E_i × E_i, determinant −4,
      and the basis change to U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩ (so the four curves are a ℤ-basis of NS).
    - Lefschetz: #E(𝔽_p) = Δ·Γ_π = |1 − π|² for E_i (y² = x³ − x), π ∈ ℤ[i] with ππ̄ = p; Δ·Γ_i = 2 = #fixed points of [i].
    - Hasse from the Hodge index theorem: on ⟨E × 0, 0 × E, Δ, Γ_π⟩ the Gram determinant is a_p² − 4p < 0, for 11a1 at
      every good p < N and for E_i.
(e) Tamagawa number at 11: v₁₁(Δ) = 5, split (−c₆ a square mod 11, tangent cone v² − 3u², 3 = 5² mod 11), so
    c₁₁ = 5 [S: Tate; Silverman, Advanced Topics IV.9]. #Ẽ(𝔽₁₁) = 11 counting the node, a₁₁ = 1. The node is (5, 5) and
    all four non-zero torsion points reduce to it, so E(ℚ)_tors ≅ Φ₁₁ = ℤ/5. BSD pointer (S48): L(E,1)/Ω = 1/5 = c₁₁/|tors|².
    Mazur's table: the rational torsion of J₀(N), N prime, has order num((N − 1)/12).

Run: python3 torsion_tamagawa.py [N]   (default N = 500, about a second).
"""

import sys
from fractions import Fraction as Fr
from math import gcd, isqrt

N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
assert N >= 100


def primes_below(n):
    s = bytearray([1]) * n
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n - 1) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n) if s[i]]


PRIMES = primes_below(N)

# ------------------------------------------------------------------------------------------------------------------
# Weierstrass data and the group law over a field given by (red, inv)
# ------------------------------------------------------------------------------------------------------------------

E11 = (0, -1, 1, -10, -20)  # 11a1: a1, a2, a3, a4, a6
EI = (0, 0, 0, -1, 0)  # E_i: y² = x³ − x (CM by ℤ[i], conductor 32)


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return dict(b2=b2, b4=b4, b6=b6, b8=b8, c4=c4, c6=c6, disc=disc)


def group_law(a, red, inv):
    a1, a2, a3, a4, a6 = a

    def on_curve(P):
        if P is None:
            return True
        x, y = P
        return red(y * y + a1 * x * y + a3 * y - (x**3 + a2 * x * x + a4 * x + a6)) == 0

    def neg(P):
        if P is None:
            return None
        x, y = P
        return (x, red(-y - a1 * x - a3))

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if red(y1 + y2 + a1 * x2 + a3) == 0:
                return None
            lam = red((3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * inv(red(2 * y1 + a1 * x1 + a3)))
        else:
            lam = red((y2 - y1) * inv(red(x2 - x1)))
        nu = red(y1 - lam * x1)
        x3 = red(lam * lam + a1 * lam - a2 - x1 - x2)
        y3 = red(-(lam + a1) * x3 - nu - a3)
        return (x3, y3)

    def mul(k, P):
        R, Q = None, P
        while k:
            if k & 1:
                R = add(R, Q)
            Q = add(Q, Q)
            k >>= 1
        return R

    return on_curve, neg, add, mul


def ops_Q(a):
    return group_law(a, lambda t: t, lambda t: 1 / t)


def ops_p(a, p):
    return group_law(a, lambda t: t % p, lambda t: pow(t, -1, p))


def affine_points(a, p):
    """All affine points of the reduction mod p (including a singular point, if any)."""
    a1, a2, a3, a4, a6 = a
    pts = []
    for x in range(p):
        rhs = (x**3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                pts.append((x, y))
    return pts


def count_points(a, p):
    """#E(𝔽_p) (with the point at infinity), by square roots of the discriminant in y; p = 2 by brute force."""
    a1, a2, a3, a4, a6 = a
    if p == 2:
        return 1 + len(affine_points(a, p))
    sq = [0] * p
    for z in range(p):
        sq[z * z % p] += 1
    total = 1
    for x in range(p):
        # y² + (a1 x + a3) y − f(x) = 0  ⇔  (2y + a1 x + a3)² = (a1 x + a3)² + 4 f(x)
        f = x**3 + a2 * x * x + a4 * x + a6
        total += sq[((a1 * x + a3) ** 2 + 4 * f) % p]
    return total


def vp(n, p):
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def is_square_mod(t, p):
    t %= p
    return t == 0 or pow(t, (p - 1) // 2, p) == 1


# ------------------------------------------------------------------------------------------------------------------
# (a) 11a1: torsion, point counts against the eta product, E[5] ≅ ℤ/5 ⊕ μ_5
# ------------------------------------------------------------------------------------------------------------------

inv11 = invariants(E11)
assert (inv11["b2"], inv11["b4"], inv11["b6"], inv11["b8"]) == (-4, -20, -79, -21)
assert inv11["disc"] == -(11**5) == -161051
assert inv11["c4"] == 496 and inv11["c4"] % 11 != 0  # multiplicative reduction at 11
assert inv11["c4"] ** 3 - inv11["c6"] ** 2 == 1728 * inv11["disc"]
BAD = {11}

onQ, negQ, addQ, mulQ = ops_Q(E11)
P = (Fr(5), Fr(5))
assert onQ(P)
multiples = [mulQ(k, P) for k in range(1, 6)]
assert multiples[4] is None and all(m is not None for m in multiples[:4])
TORS = [None] + multiples[:4]
assert {m for m in multiples[:4]} == {(Fr(5), Fr(5)), (Fr(16), Fr(-61)), (Fr(16), Fr(60)), (Fr(5), Fr(-6))}
assert all(m[0].denominator == 1 and m[1].denominator == 1 for m in multiples[:4])  # integral (Nagell–Lutz shape)
assert negQ(P) == multiples[3]


def eta_product_11(n_max):
    """Coefficients of q ∏ (1 − qⁿ)² (1 − q¹¹ⁿ)² up to q^n_max."""
    c = [0] * (n_max + 1)
    c[1] = 1
    for step in (1, 11):
        for n in range(step, n_max + 1, step):
            for _ in range(2):
                for k in range(n_max, n - 1, -1):
                    c[k] -= c[k - n]
    return c


f11 = eta_product_11(N)
counts = {}
for p in PRIMES:
    if p in BAD:
        continue
    counts[p] = count_points(E11, p)
    ap = p + 1 - counts[p]
    assert ap == f11[p], (p, ap, f11[p])  # Eichler–Shimura for 11a1
    assert ap * ap <= 4 * p  # Hasse
    assert counts[p] % 5 == 0 and (ap - 1 - p) % 5 == 0  # Eisenstein mod 5
g = 0
for p in counts:
    g = gcd(g, counts[p])
assert g == 5  # with injectivity of torsion reduction at good p ≥ 3: E(ℚ)_tors = ℤ/5

# reduction of the torsion: injective at every good p, and the image is a subgroup of order 5
for p in counts:
    on_p, neg_p, add_p, mul_p = ops_p(E11, p)
    red_pts = [None] + [(int(m[0]) % p, int(m[1]) % p) for m in multiples[:4]]
    assert all(on_p(Q) for Q in red_pts)
    assert len(set(red_pts)) == 5
    assert mul_p(5, red_pts[1]) is None and mul_p(1, red_pts[1]) is not None

# E(𝔽_p)[5]: 25 points iff p ≡ 1 (mod 5)  (E[5] ≅ ℤ/5 ⊕ μ_5; Frobenius acts as diag(1, p))
five_torsion_sizes = {}
for p in counts:
    if p > 160:
        break
    on_p, neg_p, add_p, mul_p = ops_p(E11, p)
    pts = [None] + affine_points(E11, p)
    assert len(pts) == counts[p]
    k = sum(1 for Q in pts if mul_p(5, Q) is None)
    five_torsion_sizes[p] = k
    assert k == (25 if p % 5 == 1 else 5), (p, k)

# ------------------------------------------------------------------------------------------------------------------
# (b) the Tate curve monodromy on (ℤ/n)²
# ------------------------------------------------------------------------------------------------------------------


def monodromy_data(n, v):
    def M(z):
        a, b = z
        return ((a + v * b) % n, b)  # ζ ↦ ζ,  q^{1/n} ↦ ζ^v q^{1/n}

    fixed = [(a, b) for a in range(n) for b in range(n) if M((a, b)) == (a, b)]
    order, z = 1, M((0, 1))
    while z != (0, 1):
        z = M(z)
        order += 1
    return fixed, order


for n in range(2, 31):
    for v in (1, 2, 3, 5, 6):
        fixed, order = monodromy_data(n, v)
        d = gcd(n, v)
        assert len(fixed) == n * d and order == n // d
        if v == 1:
            assert fixed == [(a, 0) for a in range(n)]  # exactly μ_n = ⟨ζ_n⟩, the toric part
fixed5, order5 = monodromy_data(5, vp(inv11["disc"], 11))
assert len(fixed5) == 25 and order5 == 1  # 11a1: inertia at 11 acts trivially on E[5]
# the component group as the cokernel of the integral monodromy N : Gr₂ = ℤ → Gr₀ = ℤ, x ↦ v x
v11 = vp(inv11["disc"], 11)
coker = sorted({(v11 * x) % v11 for x in range(v11)})
assert coker == [0] and v11 == 5  # ℤ/vℤ: the image of ×v is 0 mod v, so the cokernel has v elements

# Mazur: the rational torsion of J₀(N), N prime, is cyclic of order num((N − 1)/12)
mazur = {Np: Fr(Np - 1, 12).numerator for Np in primes_below(60) if Np > 1}
assert [mazur[q] for q in (2, 3, 5, 7, 13)] == [1, 1, 1, 1, 1]  # genus 0
assert mazur[11] == 5 and mazur[17] == 4 and mazur[19] == 3 and mazur[23] == 11 and mazur[37] == 3


# Ogg: the cusp difference (0) − (∞) on X₀(N) is the divisor of an eta quotient f = (η(z)/η(Nz))^r. Ligozat's conditions
# for f to be a function on X₀(N): Σ r_δ = 0, Σ δ r_δ ≡ 0 and Σ (N/δ) r_δ ≡ 0 (mod 24), ∏ δ^{r_δ} a square (r even).
# Then ord_∞ f = (1/24) Σ δ r_δ = −r(N − 1)/24, so (0) − (∞) has order r(N − 1)/24 for the least admissible r,
# which is Mazur's num((N − 1)/12). Level 11: r = 12, f = (η(z)/η(11z))¹², divisor 5(0) − 5(∞).
def ogg_order(Np):
    r = next(r for r in range(1, 49) if (r * (1 - Np)) % 24 == 0 and (r * (Np - 1)) % 24 == 0 and r % 2 == 0)
    assert (r * (Np - 1)) % 24 == 0
    return r, r * (Np - 1) // 24


for q in mazur:
    assert ogg_order(q)[1] == mazur[q], q
assert ogg_order(11) == (12, 5) and ogg_order(23) == (12, 11)

# ------------------------------------------------------------------------------------------------------------------
# (d) intersection numbers on E × E: Γ_φ·Γ_ψ = |φ − ψ|², the four curves, Lefschetz, Hasse as Hodge index
# ------------------------------------------------------------------------------------------------------------------


def det(m):
    m = [[Fr(x) for x in row] for row in m]
    n, d = len(m), Fr(1)
    for c in range(n):
        r = next((r for r in range(c, n) if m[r][c] != 0), None)
        if r is None:
            return Fr(0)
        if r != c:
            m[c], m[r] = m[r], m[c]
            d = -d
        d *= m[c][c]
        for r2 in range(c + 1, n):
            f = m[r2][c] / m[c][c]
            m[r2] = [m[r2][k] - f * m[c][k] for k in range(n)]
    return d


# coordinates in the complex order (e₁, e₃, e₂, e₄): (z₁ real, z₁ imag, z₂ real, z₂ imag)
def graph(a, b):  # Γ_φ for φ = a + bi: (1, φ·1) and (i, φ·i)
    return [(1, 0, a, b), (0, 1, -b, a)]


VERT = [(0, 0, 1, 0), (0, 0, 0, 1)]  # 0 × E


def inter(X, Y):
    d = det([*X, *Y])
    assert d.denominator == 1
    return int(d)


for a in range(-3, 4):
    for b in range(-3, 4):
        for c in range(-2, 3):
            for d_ in range(-2, 3):
                assert inter(graph(a, b), graph(c, d_)) == (a - c) ** 2 + (b - d_) ** 2
        assert inter(VERT, graph(a, b)) == 1 and inter(graph(a, b), VERT) == 1
        assert inter(graph(a, b), graph(0, 0)) == a * a + b * b  # (E × 0)·Γ_φ = deg φ = #ker φ
        assert inter(graph(1, 0), graph(a, b)) == (1 - a) ** 2 + b * b  # Δ·Γ_φ = deg(1 − φ)

FOUR = {"Ex0": graph(0, 0), "0xE": VERT, "Delta": graph(1, 0), "Gamma_i": graph(0, 1)}
names = list(FOUR)
G4 = [[inter(FOUR[s], FOUR[t]) for t in names] for s in names]
assert G4 == [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 2], [1, 1, 2, 0]]
assert det(G4) == -4  # = disc NS(E_i × E_i): the four curves are a ℤ-basis
# adapted basis: f₁ = E×0, f₂ = 0×E, D_φ = Γ_φ − f₁ − deg(φ) f₂ for φ = 1, i: U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩
B = [[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1, 1, 0], [-1, -1, 0, 1]]
GB = [[sum(B[i][k] * G4[k][l] * B[j][l] for k in range(4) for l in range(4)) for j in range(4)] for i in range(4)]
assert GB == [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]]
assert inter(graph(1, 0), graph(0, 1)) == 2  # Δ·Γ_i = |1 − i|² = #ker(1 − i) = #E_i[1 − i]


def gram_frobenius(p, ap):
    """Gram of (E×0, 0×E, Δ, Γ_π) for Frobenius π of degree p and trace a_p."""
    return [[0, 1, 1, p], [1, 0, 1, 1], [1, 1, 0, p + 1 - ap], [p, 1, p + 1 - ap, 0]]


for p, n_p in counts.items():
    ap = p + 1 - n_p
    assert det(gram_frobenius(p, ap)) == ap * ap - 4 * p < 0  # Hodge index ⇒ Hasse

lefschetz_checked = 0
for p in PRIMES:
    if p == 2:
        continue
    n_p = count_points(EI, p)
    ap = p + 1 - n_p
    assert det(gram_frobenius(p, ap)) == ap * ap - 4 * p < 0
    assert n_p % 4 == 0  # E_i[2] is rational
    if p % 4 == 3:
        assert ap == 0  # supersingular
        continue
    reps = [(a, b) for a in range(-isqrt(p), isqrt(p) + 1) for b in range(-isqrt(p), isqrt(p) + 1) if a * a + b * b == p]
    assert any(inter(graph(1, 0), graph(a, b)) == n_p for a, b in reps)  # #E(𝔽_p) = Δ·Γ_π = |1 − π|²
    assert n_p % 8 == 0
    # the automorphism [i]: (x, y) ↦ (−x, i y) with i² = −1 in 𝔽_p has exactly |1 − i|² = 2 fixed points
    i_p = next(t for t in range(p) if t * t % p == p - 1)
    pts = [None] + affine_points(EI, p)
    fixed = [Q for Q in pts if Q is None or ((-Q[0]) % p, i_p * Q[1] % p) == Q]
    assert len(fixed) == 2 == inter(graph(1, 0), graph(0, 1))
    lefschetz_checked += 1

# ------------------------------------------------------------------------------------------------------------------
# (e) the Tamagawa number at 11
# ------------------------------------------------------------------------------------------------------------------

p = 11
pts11 = affine_points(E11, p)
assert len(pts11) + 1 == 11  # #Ẽ(𝔽₁₁) counting the node once
assert p + 1 - (len(pts11) + 1) == 1 == f11[11]  # a₁₁ = +1: split multiplicative
a1, a2, a3, a4, a6 = E11
sing = [
    (x, y)
    for (x, y) in pts11
    if (2 * y + a1 * x + a3) % p == 0 and (a1 * y - 3 * x * x - 2 * a2 * x - a4) % p == 0
]
assert sing == [(5, 5)]
assert is_square_mod(-inv11["c6"], p)  # split ⇔ −c₆ is a square mod p (p odd, multiplicative)
x0, y0 = sing[0]
cone = (1, a1 % p, (-3 * x0 - a2) % p)  # F(x0 + u, y0 + v) = v² + a1 uv + (−3x0 − a2) u² + (cubic)
assert cone == (1, 0, 8)  # v² − 3u² (−3 ≡ 8 mod 11)
assert is_square_mod(cone[1] ** 2 - 4 * cone[0] * cone[2], p) and 5 * 5 % 11 == 3  # two rational tangents: 3 = 5²
assert (len(pts11) - 1) + 1 == p - 1  # Ẽ_ns(𝔽₁₁) (affine non-singular points and O) ≅ 𝔾_m(𝔽₁₁), order p − 1
reduced_torsion = [(int(m[0]) % p, int(m[1]) % p) for m in multiples[:4]]
assert all(Q == (5, 5) for Q in reduced_torsion)  # every non-zero torsion point meets the node
c11 = vp(inv11["disc"], 11)  # split multiplicative: c_p = v_p(Δ_min) (Tate)
assert c11 == 5 == len(TORS)  # E(ℚ)_tors ∩ E⁰(ℚ₁₁) = {O}, so E(ℚ)_tors ≅ Φ₁₁ = ℤ/5
assert Fr(c11, len(TORS) ** 2) == Fr(1, 5)  # BSD (S48): L(E, 1)/Ω = Sha · c₁₁ / |tors|² = 1/5

# ------------------------------------------------------------------------------------------------------------------

print(f"torsion_tamagawa.py  N = {N}")
print("(a) 11a1: Δ = −11⁵, c₄ = 496; P = (5, 5) of order 5; multiples", [tuple(map(int, m)) for m in multiples[:4]])
print(f"    a_p = coefficient of η²(z)η²(11z) and 5 | #E(F_p) at all {len(counts)} good p < {N}; gcd #E(F_p) = {g}")
print(f"    E(F_p)[5] sizes (p < 160):", {p: k for p, k in five_torsion_sizes.items() if p < 80}, "... (25 iff p ≡ 1 mod 5)")
print("(b) Tate monodromy [[1, v], [0, 1]] on (Z/n)², n ≤ 30: fixed group of order n·gcd(n, v), μ_n for v = 1;")
print(f"    11a1: v₁₁(q) = {v11}, so inertia at 11 is trivial on E[5]; component group = coker(×{v11}) = Z/{v11}")
print("    Mazur num((N−1)/12):", {q: mazur[q] for q in (11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)})
print("(d) Γ_φ·Γ_ψ = |φ − ψ|², (0×E)·Γ_φ = 1; four-curve Gram", G4, "det", det(G4), "→ U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩")
print(f"    E_i: #E(F_p) = Δ·Γ_π and [i] has 2 fixed points at {lefschetz_checked} primes p ≡ 1 mod 4;"
      " Hasse = Hodge index for 11a1 and E_i at every good p")
print(f"(e) 11: node (5, 5), #Ẽ(F_11) = 11, a₁₁ = 1 (split), v₁₁(Δ) = {c11} = c₁₁; all torsion meets the node;"
      " c₁₁/|tors|² = 1/5")
print("all assertions passed")
