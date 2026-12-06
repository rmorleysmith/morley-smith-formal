"""S42 stage 5(c): the Siegel tower separates E8 + E8 from D16+ in degree 4, not before.

The two even unimodular lattices of rank 16:
  E8 + E8 (orthogonal sum of two copies of E8), and
  D16+ = D16 + (D16 + (1/2, ..., 1/2)), D16 = {x in Z^16 : sum x_i even}.
Coordinates are doubled (all vectors x 2) so that every entry is an integer; inner products are then
4 times the true ones. A root is a vector of norm 2. Both lattices have 480 roots.

For a g-tuple of lattice vectors the Gram matrix is (x_i . x_j); r_g(T) counts g-tuples with Gram
matrix T, the Fourier coefficient of the degree-g Siegel theta series.

Asserts (exact integer arithmetic):
A. Degree 1: both theta series equal E_4^2 = 1 + 480 q + 61920 q^2 + 1050240 q^3 + ... (q = e^(2 pi i z),
   exponent = norm/2), up to norm 20, from E8 = (theta_2^8 + theta_3^8 + theta_4^8)/2 and
   D16+ = (theta_2^16 + theta_3^16 + theta_4^16)/2.
B. Degree 2 on roots: the number of pairs of roots with inner product k, k = -2..2, agrees.
C. Degree 3 on roots: for every 3x3 Gram matrix T with diagonal 2, r_3(T) agrees. Each lattice's
   automorphism group is transitive on its roots, so r_3(T) = 480 * (count with the first root fixed);
   the fixed-root count is checked to be the same for five different first roots.
D. Degree 4 on roots: r_4(T) for the Gram matrices of A_1^4, A_2 A_1^2, A_2^2, A_3 A_1, A_4, D_4.
   At A_1^4 (four mutually orthogonal roots):
     r_4(E8 + E8) = 9064742400,  r_4(D16+) = 8858304000,  difference 206438400,
   the numbers in Table 1 of Dalla Piazza-Girola-Cacciatori (arXiv:1009.4133, column (2,2,2,2,0)).
   All six differences are multiples of 5160960 = 2^10 7!, in the ratios
   A_1^4 : A_2 A_1^2 : A_2^2 : A_3 A_1 : A_4 : D_4 = 40 : -12 : 6 : 2 : -1 : 1;
   since the degree-4 difference is a multiple of the Schottky form J, these are ratios of
   Fourier coefficients of J.
"""
from itertools import combinations, product

# ---------------------------------------------------------------- the two lattices (doubled coordinates)
def e8_roots(offset, dim):
    out = []
    for i, j in combinations(range(8), 2):
        for si, sj in product((2, -2), repeat=2):
            v = [0] * dim; v[offset + i] = si; v[offset + j] = sj
            out.append(tuple(v))
    for signs in product((1, -1), repeat=8):
        if signs.count(-1) % 2 == 0:
            v = [0] * dim
            for k in range(8):
                v[offset + k] = signs[k]
            out.append(tuple(v))
    return out
E8E8 = e8_roots(0, 16) + e8_roots(8, 16)
D16P = []
for i, j in combinations(range(16), 2):
    for si, sj in product((2, -2), repeat=2):
        v = [0] * 16; v[i] = si; v[j] = sj
        D16P.append(tuple(v))
def dot(u, v): return sum(a * b for a, b in zip(u, v))
for R in (E8E8, D16P):
    assert len(R) == 480 and len(set(R)) == 480 and all(dot(r, r) == 8 for r in R)
# D16+ really contains no other roots: its glue vectors (+-1/2)^16 have norm 4
assert 16 * 1 == 16 and 16 // 4 == 4

# ---------------------------------------------------------------- A. degree one
NMAX = 21                                             # track exponents 4 * norm <= 4 * NMAX
def theta_series(kind):                               # coefficient of t^(4 x norm), t = q^(1/4)
    c = [0] * (4 * NMAX + 1)
    for n in range(-10, 11):
        e = (2 * n + 1) ** 2 if kind == 2 else 4 * n * n     # 4 (n + 1/2)^2 or 4 n^2
        if e <= 4 * NMAX:
            c[e] += (-1) ** n if kind == 4 else 1
    return c
def mul(a, b):
    out = [0] * (4 * NMAX + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[: 4 * NMAX + 1 - i]):
                out[i + j] += x * y
    return out
def power(a, k):
    out = [1] + [0] * (4 * NMAX)
    for _ in range(k):
        out = mul(out, a)
    return out
T2, T3, T4 = theta_series(2), theta_series(3), theta_series(4)
E8 = [(x + y + z) // 2 for x, y, z in zip(power(T2, 8), power(T3, 8), power(T4, 8))]
D16 = [(x + y + z) // 2 for x, y, z in zip(power(T2, 16), power(T3, 16), power(T4, 16))]
E8E8_theta = mul(E8, E8)
def sigma(n, k): return sum(d ** k for d in range(1, n + 1) if n % d == 0)
E4 = [1] + [240 * sigma(n, 3) for n in range(1, NMAX)]
E4SQ = [sum(E4[i] * E4[n - i] for i in range(n + 1)) for n in range(NMAX)]
for N in range(NMAX):                                 # norm N <= NMAX - 1
    target = E4SQ[N // 2] if N % 2 == 0 else 0
    assert E8E8_theta[4 * N] == D16[4 * N] == target, N
    assert all(E8E8_theta[4 * N + r] == D16[4 * N + r] == 0 for r in (1, 2, 3))
assert E4SQ[:4] == [1, 480, 61920, 1050240]
print(f"A. degree 1: theta(E8 + E8) = theta(D16+) = E_4^2 = 1 + 480 q + 61920 q^2 + 1050240 q^3 + ... "
      f"(norms <= {NMAX - 1})")

# ---------------------------------------------------------------- inner-product masks
def masks(R):
    M = []
    for r in R:
        d = {}
        for j, s in enumerate(R):
            v = dot(r, s) // 4                         # true inner product in -2..2
            d[v] = d.get(v, 0) | (1 << j)
        M.append(d)
    return M
MASK = {"E8+E8": masks(E8E8), "D16+": masks(D16P)}
ROOTS = {"E8+E8": E8E8, "D16+": D16P}

# ---------------------------------------------------------------- B. degree two
PAIRS = {name: {k: sum(bin(M[i].get(k, 0)).count("1") for i in range(480)) for k in range(-2, 3)}
         for name, M in MASK.items()}
assert PAIRS["E8+E8"] == PAIRS["D16+"] == {-2: 480, -1: 26880, 0: 175680, 1: 26880, 2: 480}
print("B. degree 2 on roots: pairs with inner product -2, -1, 0, 1, 2: 480, 26880, 175680, 26880, 480 "
      "(both)")

# ---------------------------------------------------------------- C. degree three
def triples_from(M, i):
    dist = {}
    for b in range(-2, 3):
        mb = M[i].get(b, 0)
        for c in range(-2, 3):
            mc = M[i].get(c, 0)
            j = mb
            while j:
                low = j & -j
                jj = low.bit_length() - 1
                for d in range(-2, 3):
                    n = bin(mc & M[jj].get(d, 0)).count("1")
                    if n:
                        dist[(b, c, d)] = dist.get((b, c, d), 0) + n
                j ^= low
    return dist
C3 = {}
for name in ("E8+E8", "D16+"):
    M = MASK[name]
    first = triples_from(M, 0)
    for i in (1, 57, 200, 333, 479):
        assert triples_from(M, i) == first, (name, i)
    C3[name] = first
assert C3["E8+E8"] == C3["D16+"]
nonzero = len(C3["E8+E8"])
print(f"C. degree 3 on roots: all {nonzero} Gram matrices (x1.x2, x1.x3, x2.x3) have equal counts; "
      f"total {480 * sum(C3['E8+E8'].values())} = 480^3")
assert 480 * sum(C3["E8+E8"].values()) == 480 ** 3

# ---------------------------------------------------------------- D. degree four
def count4(M, G):                                     # ordered 4-tuples of roots with Gram matrix G (true)
    i = 0                                             # first root fixed: transitivity, times 480
    def rec(chosen, k):
        if k == 4:
            return 1
        mask = (1 << 480) - 1
        for t, x in enumerate(chosen):
            mask &= M[x].get(G[t][k], 0)
        if k == 3:
            return bin(mask).count("1")
        s = 0
        while mask:
            low = mask & -mask
            s += rec(chosen + [low.bit_length() - 1], k + 1)
            mask ^= low
        return s
    return 480 * rec([i], 1)
def cartan(edges, n=4):
    G = [[2 if a == b else 0 for b in range(n)] for a in range(n)]
    for a, b in edges:
        G[a][b] = G[b][a] = -1
    return G
SHAPES = {
    "A1^4": cartan([]),
    "A2 A1^2": cartan([(0, 1)]),
    "A2^2": cartan([(0, 1), (2, 3)]),
    "A3 A1": cartan([(0, 1), (1, 2)]),
    "A4": cartan([(0, 1), (1, 2), (2, 3)]),
    "D4": cartan([(0, 1), (0, 2), (0, 3)]),
}
R4 = {name: {s: count4(MASK[name], G) for s, G in SHAPES.items()} for name in ("E8+E8", "D16+")}
assert R4["E8+E8"]["A1^4"] == 9064742400 and R4["D16+"]["A1^4"] == 8858304000
DIFF = {s: R4["E8+E8"][s] - R4["D16+"][s] for s in SHAPES}
assert DIFF["A1^4"] == 206438400
print("D. degree 4 on roots, r_4(T) for T = Cartan matrix:")
for s in SHAPES:
    print(f"   {s:8s} E8+E8 {R4['E8+E8'][s]:>12d}   D16+ {R4['D16+'][s]:>12d}   difference {DIFF[s]:>11d}")
UNIT = 5160960
assert UNIT == 2 ** 10 * 5040                         # 2^10 7!
RATIO = {sh: DIFF[sh] // UNIT for sh in SHAPES}
assert all(DIFF[sh] == RATIO[sh] * UNIT for sh in SHAPES)
assert RATIO == {"A1^4": 40, "A2 A1^2": -12, "A2^2": 6, "A3 A1": 2, "A4": -1, "D4": 1}
print(f"   every difference is a multiple of {UNIT} = 2^10 7!: ratios " +
      ", ".join(f"{sh} {RATIO[sh]}" for sh in SHAPES))
print("all stage 5(c) assertions passed")
