"""S42 stage 5(a): the Siegel tower of the Gaussian and Eisenstein integers.

L = Z[i] (D = -4, w = 4) or Z[rho] (D = -3, w = 6, rho = e^(2 pi i/3)), as lattices in C with the
inner product <u, v> = Re(u v-bar). For a g-tuple x = (x_1, ..., x_g) in L^g the (doubled) Gram matrix
is G(x) = (2 Re(x_i x_j-bar)), an even integral symmetric matrix; the degree-g theta series of L has
Fourier coefficients
  r_g(G) = #{x in L^g : G(x) = G}.
Elements are integer pairs (x, y) = x + y omega, omega = i or rho; N is the norm, tr = 2 Re.

Asserts (exact integer arithmetic throughout):
A. The degree-two identity. For G = (A B; B C) with A = 2a, C = 2c,
     r_2(G) = sum over gamma in L with N gamma = a c, tr gamma = B of #{alpha : N alpha = a, alpha | gamma},
   because gamma = alpha beta-bar determines beta = conj(gamma / alpha). There are at most two such
   gamma: for Z[i] they are b +- i d with b = B/2, d^2 = det(G)/4 (the known input of S42), for Z[rho]
   they are (B +- i sqrt(3) m)/2 with det G = 3 m^2. Checked against direct enumeration for all G with
   a, c <= 25 (both rings); r_2(G) = 0 unless det G = 4 m^2 (Z[i]) or 3 m^2 (Z[rho]).
B. The Siegel Phi operator: r_2((A 0; 0 0)) = r_1(A) = r_L(a), and r_L(a) = 4 sum_{d | a} chi_-4(d)
   (Z[i]), 6 sum_{d | a} chi_-3(d) (Z[rho]), a <= 400.
C. Degree three. Every triple of elements of norm <= 5 has a singular Gram matrix (rank <= 2), so r_3
   vanishes on positive definite G; and r_3 of the Gram matrix of (alpha, beta, alpha + beta) equals
   r_2(G(alpha, beta)) (the third vector is forced), for all G with a, c <= 10.
D. The Koecher-Maass series. For positive definite G of determinant det(G_L) n^2 (det G_L = 4, 3),
   sum over GL_2(Z)-classes [G] of r_2(G) / eps(G) = sigma(n), eps(G) = #Aut(G) in GL_2(Z): the pairs
   with Gram matrix in [G] are the bases of the sublattices of index n with that Gram class, and each
   sublattice has eps(G) bases with Gram matrix exactly G. Split by the multiplier ring
   O(M) = Z + f O_K of the sublattice M (f read from G: f = n / gcd(a, B, c)):
     sum over [G] with conductor f of r_2(G) / eps(G) = psi_K(f) a_K(n / f),
   psi_K(f) = f prod_{p | f} (1 - chi_D(p)/p), a_K(m) = #{ideals of norm m} = r_L(m)/w. As Dirichlet
   series in det(T) = det(G)/4:
     sum_{[T] > 0} r_2(T) / (eps(T) det(T)^s) = det(T_L)^-s zeta(2s) zeta(2s - 1)
                                             = det(T_L)^-s zeta_K(2s) zeta(2s - 1) / L(2s, chi_D),
   the f-th layer being det(T_L)^-s psi_K(f) f^-2s zeta_K(2s). n <= 40 for both rings.
"""
from fractions import Fraction
from math import gcd, isqrt
from itertools import product

RINGS = {"Z[i]": {"D": -4, "w": 4, "detGL": 4}, "Z[rho]": {"D": -3, "w": 6, "detGL": 3}}

def mul(R, u, v):
    (x, y), (s, t) = u, v
    if R == "Z[i]":
        return (x * s - y * t, x * t + y * s)
    return (x * s - y * t, x * t + y * s - y * t)                    # rho^2 = -1 - rho
def conj(R, u):
    x, y = u
    return (x, -y) if R == "Z[i]" else (x - y, -y)
def norm(R, u):
    x, y = u
    return x * x + y * y if R == "Z[i]" else x * x - x * y + y * y
def tr(R, u):
    x, y = u
    return 2 * x if R == "Z[i]" else 2 * x - y
def bil(R, u, v): return tr(R, mul(R, u, conj(R, v)))                 # 2 Re(u v-bar)
_CACHE = {}
def of_norm(R, n):
    if (R, n) not in _CACHE:
        r = isqrt(4 * n // 3 + 4) + 1
        _CACHE[R, n] = [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1)
                        if norm(R, (x, y)) == n]
    return _CACHE[R, n]
def divides(R, al, ga):                                               # al | ga in L
    a = norm(R, al)
    q = mul(R, ga, conj(R, al))
    return q[0] % a == 0 and q[1] % a == 0
def gammas(R, nv, tv):                                                # N gamma = nv, tr gamma = tv
    if R == "Z[i]":
        if tv % 2:
            return []
        x = tv // 2; y2 = nv - x * x
        if y2 < 0 or isqrt(y2) ** 2 != y2:
            return []
        y = isqrt(y2)
        return sorted({(x, y), (x, -y)})
    disc = 12 * nv - 3 * tv * tv                                      # 3x^2 - 3 tv x + tv^2 - nv = 0
    if disc < 0 or isqrt(disc) ** 2 != disc:
        return []
    s = isqrt(disc); out = set()
    for num in (3 * tv + s, 3 * tv - s):
        if num % 6 == 0:
            x = num // 6
            out.add((x, 2 * x - tv))
    return sorted(out)

def r2_formula(R, A, B, C):
    if A % 2 or C % 2 or A < 0 or C < 0:
        return 0
    a, c = A // 2, C // 2
    if a == 0:
        return len(of_norm(R, c)) if B == 0 else 0
    return sum(1 for ga in gammas(R, a * c, B) for al in of_norm(R, a) if divides(R, al, ga))
def r2_brute(R, A, B, C):
    if A % 2 or C % 2:
        return 0
    return sum(1 for al in of_norm(R, A // 2) for be in of_norm(R, C // 2) if bil(R, al, be) == B)

def chi(D, n):
    if D == -4:
        return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
    return (0, 1, -1)[n % 3]
def r_L(R, n): return RINGS[R]["w"] * sum(chi(RINGS[R]["D"], d) for d in range(1, n + 1) if n % d == 0)

# ---------------------------------------------------------------- A. the degree-two identity
BOUND = 25
for R in RINGS:
    tally = {}
    elems = [u for n in range(0, BOUND + 1) for u in of_norm(R, n)]
    for al in elems:
        for be in elems:
            key = (2 * norm(R, al), bil(R, al, be), 2 * norm(R, be))
            tally[key] = tally.get(key, 0) + 1
    tested = 0
    for A in range(0, 2 * BOUND + 1, 2):
        for C in range(0, 2 * BOUND + 1, 2):
            for B in range(-isqrt(A * C), isqrt(A * C) + 1):
                rf = r2_formula(R, A, B, C)
                assert rf == tally.get((A, B, C), 0), (R, A, B, C)
                if rf:
                    m2, rem = divmod(A * C - B * B, RINGS[R]["detGL"])
                    assert rem == 0 and isqrt(m2) ** 2 == m2, (R, A, B, C)   # det G = detGL m^2
                tested += 1
    print(f"A. {R}: r_2(G) = sum_gamma #{{alpha : N alpha = a, alpha | gamma}}, "
          f"{tested} matrices with a, c <= {BOUND}; support on det G = {RINGS[R]['detGL']} m^2")

# ---------------------------------------------------------------- B. Siegel's Phi operator
for R in RINGS:
    for a in range(0, 401):
        rl = len(of_norm(R, a))
        assert r2_formula(R, 2 * a, 0, 0) == rl
        if a:
            assert rl == r_L(R, a)
print("B. Phi: r_2((2a 0; 0 0)) = r_1(2a) = 4 sum chi_-4(d) (Z[i]), 6 sum chi_-3(d) (Z[rho]), a <= 400")

# ---------------------------------------------------------------- C. degree three
def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
for R in RINGS:
    small = [u for n in range(0, 6) for u in of_norm(R, n)]
    count = 0
    for x in product(small, repeat=3):
        G = [[bil(R, u, v) for v in x] for u in x]
        assert det3(G) == 0
        count += 1
    for A in range(2, 21, 2):
        for C in range(2, 21, 2):
            for B in range(-isqrt(A * C), isqrt(A * C) + 1):
                r2 = r2_formula(R, A, B, C)
                # Gram of (alpha, beta, alpha + beta); count triples by brute force
                a, c = A // 2, C // 2
                n3 = (A + 2 * B + C) // 2
                if (A + 2 * B + C) % 2:
                    continue
                r3 = sum(1 for al in of_norm(R, a) for be in of_norm(R, c) if bil(R, al, be) == B
                         for ga in of_norm(R, n3)
                         if bil(R, al, ga) == A + B and bil(R, be, ga) == B + C)
                assert r3 == r2, (R, A, B, C)
    print(f"C. {R}: {count} triples of norm <= 5, all Gram matrices singular; "
          "r_3(Gram(alpha, beta, alpha + beta)) = r_2(Gram(alpha, beta)) for a, c <= 10")

# ---------------------------------------------------------------- D. Koecher-Maass, split by conductor
UNIMOD = [((p, q), (s, t)) for p, q, s, t in product((-1, 0, 1), repeat=4) if abs(p * t - q * s) == 1]
def eps(A, B, C):                                     # #Aut in GL_2(Z) of a reduced form
    k = 0
    for (p, q), (s, t) in UNIMOD:                     # U = (p q; s t), columns (p, s), (q, t)
        if (A * p * p + 2 * B * p * s + C * s * s == A and A * q * q + 2 * B * q * t + C * t * t == C
                and A * p * q + B * (p * t + q * s) + C * s * t == B):
            k += 1
    return k
def reduced(detv):                                    # 0 <= 2B <= A <= C, A and C even
    out = []
    A = 2
    while 3 * A * A <= 4 * detv:
        for B in range(0, A // 2 + 1):
            if (detv + B * B) % A == 0:
                C = (detv + B * B) // A
                if C >= A and C % 2 == 0:
                    out.append((A, B, C))
        A += 2
    return out
def sigma(n): return sum(d for d in range(1, n + 1) if n % d == 0)
def primes_of(n): return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
def psi_K(D, f):
    v = Fraction(f)
    for p in primes_of(f):
        v *= 1 - Fraction(chi(D, p), p)
    return v
NKM = 40
for R, data in RINGS.items():
    D, w, dg = data["D"], data["w"], data["detGL"]
    eps_seen = set()
    for n in range(1, NKM + 1):
        layers = {}
        for A, B, C in reduced(dg * n * n):
            r = r2_formula(R, A, B, C)
            e = eps(A, B, C)
            eps_seen.add(e)
            g = gcd(gcd(A // 2, B), C // 2)
            assert n % g == 0 and (B * B - A * C) == D * (n // g) ** 2 * g * g
            f = n // g
            layers[f] = layers.get(f, 0) + Fraction(r, e)
        assert sum(layers.values()) == sigma(n), (R, n)
        for f in range(1, n + 1):
            expect = psi_K(D, f) * Fraction(r_L(R, n // f), w) if n % f == 0 else 0
            assert layers.get(f, 0) == expect, (R, n, f)
    print(f"D. {R}: sum r_2/eps over classes of det {dg} n^2 = sigma(n), and the layer of conductor f "
          f"= psi_K(f) a_K(n/f), n <= {NKM}; eps values {sorted(eps_seen)}")
# the Euler-product identity behind D, on coefficients: sigma(n) = sum_{f | n} psi_K(f) a_K(n/f)
for R, data in RINGS.items():
    for n in range(1, 2001):
        tot = sum(psi_K(data["D"], f) * Fraction(r_L(R, n // f), data["w"])
                  for f in range(1, n + 1) if n % f == 0)
        assert tot == sigma(n), (R, n)
print("   zeta(s) zeta(s - 1) = zeta_K(s) * sum psi_K(f) f^-s = zeta_K(s) zeta(s - 1) / L(s, chi_D) "
      "on coefficients, n <= 2000, both rings")
print("all stage 5(a) assertions passed")
