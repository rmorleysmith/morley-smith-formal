"""S70 side check: f_2 = eta(2z)^3 eta(6z)^3 and the frame shapes of M24 and of 2^12:M24 inside Co0.

Mason (1985): for each g in M24 acting on 24 points with cycle shape prod k^{a_k}, the eta product
eta_g = prod eta(kz)^{a_k} is a Hecke eigenform of weight (number of cycles)/2. The monomial subgroup
2^12:M24 of Co0 = Aut(Leech) (sign changes along Golay codewords, then a permutation) has more
frame shapes: a k-cycle whose signs multiply to -1 has characteristic polynomial x^k + 1, i.e. the
frame (2k)/k.

What this script checks (exact integer arithmetic throughout; the group is sampled, so the "found"
statements are certified by explicit elements and the lists of shapes are lower bounds, except the
M24 list, which is compared with the 21 cycle shapes of M24):
1. Conway's generators x+1, 2x, -1/x and delta (x^3/9 on squares, 9x^3 on non-squares) on
   PL(23) = {inf, 0, ..., 22} generate a group of order 244823040 = |M24|.
2. The cycle shapes found are the 21 cycle shapes of M24, and every eta product eta_g is
   multiplicative on coprime pairs up to q^400.
3. 2^3 6^3 is not a cycle shape of M24 (the order-6 shapes are 1^2 2^2 3^2 6^2 and 6^4), and
   3^2 9^2 is not (M24 has no element of order 9).
4. The Golay code, built from the quadratic-residue code, has 4096 words with weight enumerator
   1, 759, 2576, 759, 1 and is invariant under the generators.
5. 2^3 6^3 IS a frame shape of 2^12:M24: an explicit witness is the order-3 element 1^6 3^6 of M24
   with signs flipped on a Golay word meeting 3 of its fixed points and 3 of its 3-cycles oddly. So
   eta(2z)^3 eta(6z)^3 is the sign-twisted form of eta(z)^6 eta(3z)^6.
6. The frame shapes with all exponents positive found in 2^12:M24 are the 21 of M24 plus
   2^3 6^3, 4^2 8^2, 4 20, 2 22 (a lower bound from sampling).

Run: python3 scripts/numerics/s70_leech_frames.py
"""
import random
from collections import Counter
from math import gcd
from sympy.combinatorics import Permutation, PermutationGroup

p, INF = 23, 23
QR = {(x * x) % p for x in range(1, p)}


def inv(x):
    return pow(x, p - 2, p)


def mk(f):
    return Permutation([f(x) for x in range(24)])


def delta_map(x):
    if x in (INF, 0):
        return x
    return (pow(x, 3, p) * inv(9)) % p if x in QR else (9 * pow(x, 3, p)) % p


alpha = mk(lambda x: INF if x == INF else (x + 1) % p)
beta = mk(lambda x: INF if x == INF else (2 * x) % p)
gamma = mk(lambda x: 0 if x == INF else (INF if x == 0 else (-inv(x)) % p))
delta = mk(delta_map)
G = PermutationGroup([alpha, beta, gamma, delta])

# 1. the order
assert G.order() == 244823040
print("1. |<x+1, 2x, -1/x, delta>| = 244823040 = |M24|")


def shape(g):
    c = Counter(len(cyc) for cyc in g.full_cyclic_form)
    return tuple(sorted(c.items()))


def name(s):
    return " ".join(f"{k}^{a}" if a != 1 else f"{k}" for k, a in s)


random.seed(1)
shapes = Counter()
for _ in range(6000):
    g = G.random()
    o = g.order()
    for k in range(1, o + 1):
        if o % k == 0:
            shapes[shape(g ** k)] += 1

M24_SHAPES = {
    ((1, 24),), ((1, 8), (2, 8)), ((2, 12),), ((1, 6), (3, 6)), ((3, 8),), ((1, 4), (2, 2), (4, 4)),
    ((2, 4), (4, 4)), ((4, 6),), ((1, 4), (5, 4)), ((1, 2), (2, 2), (3, 2), (6, 2)), ((6, 4),),
    ((1, 3), (7, 3)), ((1, 2), (2, 1), (4, 1), (8, 2)), ((2, 2), (10, 2)), ((1, 2), (11, 2)),
    ((2, 1), (4, 1), (6, 1), (12, 1)), ((12, 2),), ((1, 1), (2, 1), (7, 1), (14, 1)),
    ((1, 1), (3, 1), (5, 1), (15, 1)), ((3, 1), (21, 1)), ((1, 1), (23, 1))}
assert set(shapes) == M24_SHAPES and len(M24_SHAPES) == 21

# 2. eta products are multiplicative
M = 400


def eta_prod(s):
    c = [0] * (M + 1)
    c[0] = 1
    for k, a in s:
        for _ in range(a):
            for n in range(1, M // k + 1):
                st = k * n
                for i in range(M, st - 1, -1):
                    c[i] -= c[i - st]
    sh = sum(k * a for k, a in s) // 24
    out = [0] * (M + 1)
    for i in range(M + 1 - sh):
        out[i + sh] = c[i]
    return out


def multiplicative(c):
    for m in range(2, 40):
        for n in range(m + 1, M // m + 1):
            if gcd(m, n) == 1 and c[m * n] != c[m] * c[n]:
                return False
    return True


print("2. the 21 cycle shapes of M24 and their eta products:")
for s in sorted(shapes, key=lambda s: (max(k for k, _ in s), s)):
    c = eta_prod(s)
    assert c[1] == 1 and multiplicative(c)
    print(f"   {name(s):22s} weight {sum(a for _, a in s) / 2:4}  q-expansion {c[1:9]}")

# 3. not in M24
assert ((2, 3), (6, 3)) not in shapes and ((3, 2), (9, 2)) not in shapes
assert all(9 not in dict(s) for s in shapes)
print("3. 2^3 6^3 and 3^2 9^2 are not cycle shapes of M24")


# 4. the Golay code
def vec(S):
    return sum(1 << i for i in S)


basis = []
shifts = [{(x + t) % p for x in QR | {0}} for t in range(23)]  # 12 points each, even weight
for w in [vec(S) for S in shifts] + [vec(range(24))]:
    for b in basis:
        w = min(w, w ^ b)
    if w:
        basis.append(w)
code = {0}
for b in basis:
    code |= {x ^ b for x in code}
wts = Counter(bin(x).count("1") for x in code)
assert len(basis) == 12 and dict(wts) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
for g in (alpha, beta, gamma, delta):
    for b in basis:
        assert vec({g(i) for i in range(24) if b >> i & 1}) in code
code = sorted(code)
print("4. Golay code: dimension 12, weights 0^1 8^759 12^2576 16^759 24^1, M24-invariant")


# 5. signed permutations: frame shapes
def frame(perm, signs):
    seen, f = [False] * 24, Counter()
    for i in range(24):
        if seen[i]:
            continue
        j, k, sg = i, 0, 0
        while not seen[j]:
            seen[j] = True
            sg ^= signs[j]
            j = perm[j]
            k += 1
        if sg == 0:
            f[k] += 1
        else:
            f[2 * k] += 1
            f[k] -= 1
    return tuple(sorted((k, a) for k, a in f.items() if a))


def mul(a, b):
    pa, sa = a
    pb, sb = b
    return ([pa[pb[i]] for i in range(24)], [sb[i] ^ sa[pb[i]] for i in range(24)])


# explicit witness: an element of shape 1^6 3^6 and a dodecad
random.seed(5)
witness = None
while witness is None:
    g = G.random()
    if g.order() % 3:
        continue
    h = g ** (g.order() // 3)
    if shape(h) != ((1, 6), (3, 6)):
        continue
    perm = [h(i) for i in range(24)]
    for c in code:
        signs = [c >> i & 1 for i in range(24)]
        if frame(perm, signs) == ((2, 3), (6, 3)):
            witness = (h, c)
            break
h, c = witness
wt = bin(c).count("1")
assert wt in (8, 12, 16)
fixed = [cyc[0] for cyc in h.full_cyclic_form if len(cyc) == 1]
odd3 = [cyc for cyc in h.full_cyclic_form if len(cyc) == 3 and sum(c >> i & 1 for i in cyc) % 2]
assert sum(c >> i & 1 for i in fixed) == 3 and len(odd3) == 3
print(f"5. witness: g of shape 1^6 3^6, signs on a Golay word of weight {wt} meeting 3 fixed points and 3 three-cycles oddly;")
print("   frame (x^2-1)^3 (x^6-1)^3 = 2^3 6^3, so eta(2z)^3 eta(6z)^3 comes from 2^12:M24 in Co0")

# 6. sampled positive frame shapes of 2^12:M24
random.seed(2)
frames = Counter()
for _ in range(8000):
    g = G.random()
    cw = random.choice(code)
    el = ([g(i) for i in range(24)], [cw >> i & 1 for i in range(24)])
    x = el
    for _ in range(48):
        frames[frame(*x)] += 1
        x = mul(x, el)
pos = {f for f in frames if all(a > 0 for _, a in f)}
extra = pos - M24_SHAPES
assert M24_SHAPES <= pos
assert extra == {((2, 3), (6, 3)), ((4, 2), (8, 2)), ((4, 1), (20, 1)), ((2, 1), (22, 1))}
for s in extra:
    assert multiplicative(eta_prod(s))
print(f"6. {len(frames)} frame shapes sampled in 2^12:M24; positive ones = the 21 of M24 plus")
for s in sorted(extra, key=lambda s: max(k for k, _ in s)):
    print(f"   {name(s):10s} weight {sum(a for _, a in s) / 2:4}  q-expansion {eta_prod(s)[1:9]}")
print("all assertions passed")
