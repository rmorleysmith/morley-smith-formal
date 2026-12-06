"""S44 stage 2: the Schottky form evaluated through theta constants with characteristics, genus 1 to 5.

theta[a, b](Z) = sum_{n in Z^g} exp(pi i (n + a/2)^T Z (n + a/2) + pi i (n + a/2).b),  a, b in {0, 1}^g,
even when a.b is even. Since exp(pi i (n + a/2).b) = i^{a.b} (-1)^{n.b}, one pass over n for each a gives all b:
theta[a, b] = i^{a.b} sum_c (-1)^{c.b} S_a(c), S_a(c) = the sum of the Gaussian terms over n = c mod 2.

f4 = Theta_{E8} = 2^{-g} sum_{even} theta^8,  f8 = Theta_{D16+} = 2^{-g} sum_{even} theta^16  [memory; for g = 1 the
classical formulas, checked exactly in A], and the Schottky form J = f4^2 - f8 = Theta_{E8+E8} - Theta_{D16+}
(Theta_{E8+E8} = Theta_{E8}^2 by siegelTheta_orthSum).

Double precision (cmath). Every point has Im Z = c 1 + d (ones - 1) with smallest eigenvalue lam = c - d, and the
sum runs over |n_j| <= R with pi lam (R - 1/2)^2 > 40 (tail below e^{-40} relative); truncation is checked by
comparing R with R + 1.

Asserts:
A. Genus 1, exactly as q-series: (theta2^8 + theta3^8 + theta4^8)/2 = E4 = 1 + 240 q^2 + 2160 q^4 + ...,
   (theta2^16 + theta3^16 + theta4^16)/2 = E4^2 = 1 + 480 q^2 + 61920 q^4 + 1050240 q^6 (S42 5(c)), q = e^{pi i tau}.
B. The numbers of even characteristics are 2^{g-1}(2^g + 1) = 3, 10, 36, 136, 528.
C. Degree 2 against the lattice: f4 at a genus-2 point agrees with the direct sum over pairs of E8 vectors of
   norm <= 4 (one representative per norm, the Weyl group being transitive), to the truncation error 1e-7.
D. Up to 3: |J| / |f4^2| < 1e-12 at three points each for g = 1, 2, 3.
E. At 4: |J| / |f4^2| > 1e-6 at three coupled points, stable under R -> R + 1 to 1e-6 relative; < 1e-12 at
   the block-diagonal points diag(Z1, Z3), diag(Z2, Z2') and at i 1_4 (E_i^4). The margin between "zero" and
   "non-zero" is at least six orders of magnitude.
F. After 4 (g = 5): J != 0 at a coupled point; J = 0 on diag(Z2, Z3) (both pieces of genus <= 3); and
   J(diag(tau, Z4)) = E8(tau) J(Z4) != 0: products with a genus-4 piece need not vanish.
"""
import cmath
import itertools
import math
import random

PI = math.pi


def even_chars(g):
    out = []
    for a in itertools.product((0, 1), repeat=g):
        for b in itertools.product((0, 1), repeat=g):
            if sum(x * y for x, y in zip(a, b)) % 2 == 0:
                out.append((a, b))
    return out


def theta_consts(Z, R):
    """All even theta constants theta[a, b](Z), Z a g x g complex symmetric matrix (lists)."""
    g = len(Z)
    rng = range(-R, R + 1)
    res = {}
    pts = list(itertools.product(rng, repeat=g))
    for a in itertools.product((0, 1), repeat=g):
        S = {}
        for n in pts:
            v = [n[j] + a[j] / 2 for j in range(g)]
            Q = 0j
            for j in range(g):
                vj = v[j]
                if vj == 0:
                    continue
                row = Z[j]
                s = row[j] * vj
                for k in range(j + 1, g):
                    s += 2 * row[k] * v[k]
                Q += vj * s
            t = cmath.exp(1j * PI * Q)
            c = tuple(x & 1 for x in n)
            S[c] = S.get(c, 0j) + t
        for b in itertools.product((0, 1), repeat=g):
            ab = sum(x * y for x, y in zip(a, b))
            if ab % 2:
                continue
            tot = 0j
            for c, val in S.items():
                tot += (-1 if sum(x * y for x, y in zip(c, b)) % 2 else 1) * val
            res[(a, b)] = (1j ** ab) * tot
    return res


def f4_f8(Z, R):
    g = len(Z)
    th = theta_consts(Z, R)
    s8 = sum(t ** 8 for t in th.values())
    s16 = sum(t ** 16 for t in th.values())
    return s8 / 2 ** g, s16 / 2 ** g


def schottky(Z, R):
    f4, f8 = f4_f8(Z, R)
    return f4 * f4 - f8, f4 * f4


def point(g, c, d, seed):
    """Z = X + iY, X symmetric with entries in [-1/2, 1/2], Y = c 1 + d (ones - 1)."""
    r = random.Random(seed)
    X = [[0.0] * g for _ in range(g)]
    for j in range(g):
        for k in range(j, g):
            X[j][k] = X[k][j] = r.uniform(-0.5, 0.5)
    return [[complex(X[j][k], c if j == k else d) for k in range(g)] for j in range(g)]


def R_for(lam):
    R = 1
    while PI * lam * (R - 0.5) ** 2 <= 40:
        R += 1
    return R


def blockdiag(A, B):
    n, m = len(A), len(B)
    Z = [[0j] * (n + m) for _ in range(n + m)]
    for j in range(n):
        for k in range(n):
            Z[j][k] = A[j][k]
    for j in range(m):
        for k in range(m):
            Z[n + j][n + k] = B[j][k]
    return Z


# ---------- A: genus one, exact q-series in q^{1/4} ----------
def series_A():
    N = 28                                  # exponents of q^{1/4} up to N
    def theta3():
        s = [0] * (N + 1)
        for n in range(-6, 7):
            e = 4 * n * n
            if e <= N:
                s[e] += 1
        return s
    def theta4():
        s = [0] * (N + 1)
        for n in range(-6, 7):
            e = 4 * n * n
            if e <= N:
                s[e] += (-1) ** n
        return s
    def theta2():
        s = [0] * (N + 1)
        for n in range(-6, 6):
            e = (2 * n + 1) ** 2                 # q^{(n + 1/2)^2} = (q^{1/4})^{(2n+1)^2}
            if e <= N:
                s[e] += 1
        return s
    def mul(a, b):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b[:N + 1 - i]):
                    c[i + j] += x * y
        return c
    def power(a, k):
        r = [1] + [0] * N
        for _ in range(k):
            r = mul(r, a)
        return r
    t2, t3, t4 = theta2(), theta3(), theta4()
    E4 = [(x + y + z) // 2 for x, y, z in zip(power(t2, 8), power(t3, 8), power(t4, 8))]
    E8 = [(x + y + z) // 2 for x, y, z in zip(power(t2, 16), power(t3, 16), power(t4, 16))]
    assert all((x + y + z) % 2 == 0 for x, y, z in zip(power(t2, 8), power(t3, 8), power(t4, 8)))
    # q^{1/4}-exponents 0, 8, 16, 24 are q^0, q^2, q^4, q^6, i.e. e^{2 pi i tau m}, m = 0, 1, 2, 3
    assert [E4[8 * m] for m in range(4)] == [1, 240, 2160, 6720]
    assert [E8[8 * m] for m in range(4)] == [1, 480, 61920, 1050240]
    assert all(E4[k] == 0 for k in range(N + 1) if k % 8) and all(E8[k] == 0 for k in range(N + 1) if k % 8)
    print("A. genus 1: Theta_E8 = 1 + 240 Q + 2160 Q^2 + 6720 Q^3, Theta_D16+ = 1 + 480 Q + 61920 Q^2 + 1050240 Q^3 "
          "(Q = e^{2 pi i tau})")


def section_B():
    counts = [len(even_chars(g)) for g in range(1, 6)]
    assert counts == [2 ** (g - 1) * (2 ** g + 1) for g in range(1, 6)] == [3, 10, 36, 136, 528]
    print("B. even characteristics:", counts)


# ---------- C: degree two against the E8 lattice ----------
def e8_vectors(maxnorm):
    out = []
    for x in itertools.product(range(-2, 3), repeat=8):
        if sum(x) % 2 == 0 and sum(t * t for t in x) <= maxnorm:
            out.append(tuple(2 * t for t in x))          # doubled coordinates
    for x in itertools.product((-3, -1, 1, 3), repeat=8):  # half-integers, doubled
        if sum(x) % 4 == 0 and sum(t * t for t in x) <= 4 * maxnorm:
            out.append(x)
    return out


def section_C():
    V = e8_vectors(4)
    norm = lambda v: sum(t * t for t in v) // 4
    assert sorted(set(norm(v) for v in V)) == [0, 2, 4]
    cnt = {k: sum(1 for v in V if norm(v) == k) for k in (0, 2, 4)}
    assert cnt == {0: 1, 2: 240, 4: 2160}
    hist = {}
    for k in (0, 2, 4):
        u = next(v for v in V if norm(v) == k)
        for v in V:
            key = (k, norm(v), sum(a * b for a, b in zip(u, v)) // 4)
            hist[key] = hist.get(key, 0) + cnt[k]
    Z = [[0.1 + 1.5j, 0.15 + 0.3j], [0.15 + 0.3j, -0.2 + 1.6j]]
    direct = sum(c * cmath.exp(1j * PI * (nu * Z[0][0] + 2 * ip * Z[0][1] + nv * Z[1][1]))
                 for (nu, nv, ip), c in hist.items())
    f4, _ = f4_f8(Z, R_for(1.2))
    assert abs(direct - f4) / abs(f4) < 1e-7, (direct, f4)
    print("C. degree 2: theta constants vs pairs of E8 vectors (norm <= 4): relative difference %.1e"
          % (abs(direct - f4) / abs(f4)))


# ---------- D, E, F: the Schottky form ----------
def section_DEF():
    up_to_3 = []
    for g in (1, 2, 3):
        for seed in (1, 2, 3):
            Z = point(g, 0.9, 0.15 if g > 1 else 0.0, 100 * g + seed)
            J, s = schottky(Z, R_for(0.75 if g > 1 else 0.9))
            up_to_3.append(abs(J) / abs(s))
    assert max(up_to_3) < 1e-12, up_to_3
    print("D. g = 1, 2, 3: max |J|/|f4^2| = %.1e (nine points)" % max(up_to_3))
    at4 = []
    for seed in (1, 2, 3):
        Z = point(4, 0.9, 0.15, 400 + seed)
        R = R_for(0.75)
        J, s = schottky(Z, R)
        J2, _ = schottky(Z, R + 1)
        assert abs(J - J2) / abs(J) < 1e-6
        at4.append(abs(J) / abs(s))
    assert min(at4) > 1e-6, at4
    Z1, Z3 = point(1, 0.9, 0.0, 41), point(3, 0.9, 0.15, 43)
    Z2, Z2b = point(2, 0.9, 0.15, 42), point(2, 0.9, 0.15, 44)
    Ei4 = [[1j if j == k else 0j for k in range(4)] for j in range(4)]
    prods = []
    for Z in (blockdiag(Z1, Z3), blockdiag(Z2, Z2b), Ei4):
        J, s = schottky(Z, R_for(0.75))
        prods.append(abs(J) / abs(s))
    assert max(prods) < 1e-12, prods
    assert min(at4) / max(max(prods), 1e-300) > 1e6
    print("E. g = 4: |J|/|f4^2| = %s at coupled points (stable under R -> R+1); %s at diag(Z1,Z3), diag(Z2,Z2'), i 1_4"
          % (["%.2e" % x for x in at4], ["%.1e" % x for x in prods]))
    # F: genus 5, Im Z = 1.2 1 + 0.15 (ones - 1), lam = 1.05
    Z5 = point(5, 1.2, 0.15, 501)
    J5, s5 = schottky(Z5, R_for(1.05))
    Z2c, Z3c = point(2, 1.2, 0.15, 52), point(3, 1.2, 0.15, 53)
    Jp, sp = schottky(blockdiag(Z2c, Z3c), R_for(1.05))
    tau = [[0.1 + 1.2j]]
    Z4 = point(4, 1.2, 0.15, 54)
    Jq, sq = schottky(blockdiag(tau, Z4), R_for(1.05))
    J4, _ = schottky(Z4, R_for(1.05))
    _, e8tau = f4_f8(tau, R_for(1.2))
    assert abs(J5) / abs(s5) > 1e-9 and abs(Jp) / abs(sp) < 1e-12
    assert abs(Jq - e8tau * J4) / abs(Jq) < 1e-6 and abs(Jq) / abs(sq) > 1e-9
    print("F. g = 5: |J|/|f4^2| = %.2e coupled; %.1e on diag(Z2, Z3); J(diag(tau, Z4)) = E8(tau) J(Z4), |J|/|f4^2| = %.2e"
          % (abs(J5) / abs(s5), abs(Jp) / abs(sp), abs(Jq) / abs(sq)))


if __name__ == "__main__":
    series_A()
    section_B()
    section_C()
    section_DEF()
    print("all assertions passed")
