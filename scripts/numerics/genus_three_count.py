"""Genus-three curves over F_3 counted by their Frobenius polynomial, and the twist that splits the count.

Continues docs/CENTRAL-OBJECT.md G7-G8 (genus two: Cohen's H over K+). Genus three adds one ingredient.
A principally polarised abelian threefold over F_q that is a Jacobian over the algebraic closure is a
Jacobian over F_q either of itself or of its quadratic twist pi -> -pi (Serre's obstruction; hyperelliptic
curves have no obstruction). On zeta functions the twist is T -> -T, the Witt rescaling by -1
(Hub/LocalFactors), an involution. So the count splits by linear algebra into its two eigenparts:
    W+(P) = (W(P) + W(P^-))/2,   W-(P) = (W(P) - W(P^-))/2,   P^-(x) = P(-x).

T1  Enumeration. All hyperelliptic curves y^2 = f, f a squarefree binary octic, and all smooth plane
    quartics over F_3. Weighted by 1/#Aut, the totals are q^5 = 243 and q^6 + 1 = 730. A form's
    singular points are searched over F_3, F_9 and F_27. A quartic whose singular points all lie
    deeper is a product of two conics, and those products are removed directly.
T2  Frobenius polynomials from #C(F_3), #C(F_9), #C(F_27), via Newton's identities.
The counts are cached in the scratch file named by GENUS3_CACHE (an .npz) when set. A full run takes a few
minutes on 16 cores.
"""
import itertools
import os
from collections import defaultdict
from fractions import Fraction

import numpy as np

q = 3


# ---------- finite fields F_{3^k} as integer codes 0 .. 3^k - 1 (base-3 digits = coordinates) ----------
MODULI = {1: [0, 1], 2: [1, 0, 1], 3: [1, 2, 0, 1], 4: [2, 0, 0, 1, 1]}  # x, x^2+1, x^3+2x+1, x^4+x^3+2


def field(k):
    mod = MODULI[k]
    n = q**k

    def dig(a):
        return [(a // q**i) % q for i in range(k)]

    def code(v):
        return sum(int(c) % q * q**i for i, c in enumerate(v))

    def mul(a, b):
        A, B = dig(a), dig(b)
        prod = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k):
                prod[i + j] += A[i] * B[j]
        for d in range(2 * k - 2, k - 1, -1):  # reduce by the monic modulus
            c = prod[d]
            if c:
                for i in range(k + 1):
                    prod[d - k + i] -= c * mod[i]
        return code(prod[:k])

    M = np.array([[mul(a, b) for b in range(n)] for a in range(n)], dtype=np.int64)
    A = np.array([[code([(x + y) for x, y in zip(dig(a), dig(b))]) for b in range(n)] for a in range(n)],
                 dtype=np.int64)
    sq = np.zeros(n, dtype=np.int64)
    for a in range(1, n):
        sq[M[a, a]] = 1
    chi = np.where(sq == 1, 1, -1)
    chi[0] = 0
    return n, M, A, chi, dig


FIELDS = {k: field(k) for k in (1, 2, 3)}


def proj_points(k):
    n, M, A, chi, dig = FIELDS[k]
    pts = []
    for x in range(n):
        for y in range(n):
            pts.append((1, x, y))
    for y in range(n):
        pts.append((0, 1, y))
    pts.append((0, 0, 1))
    return pts


# ---------- hyperelliptic genus three ----------
def hyperelliptic_counts():
    out = defaultdict(int)
    total = 0
    polys = np.array(list(itertools.product(range(q), repeat=9)), dtype=np.int64)  # c0..c8
    polys = polys[(polys[:, 8] != 0) | (polys[:, 7] != 0)]
    Ns = []
    for k in (1, 2, 3):
        n, M, A, chi, _ = FIELDS[k]
        vals = np.zeros((len(polys), n), dtype=np.int64)
        xs = np.arange(n)
        for i in range(8, -1, -1):  # Horner: v = v*x + c_i
            vals = A[M[vals, xs[None, :]], polys[:, i:i + 1]]
        aff = n + chi[vals].sum(axis=1)
        inf = np.where(polys[:, 8] != 0, 1 + chi[polys[:, 8]] if k % 2 else 2, 1)
        zeros = (vals == 0).sum(axis=1)
        Ns.append((aff + inf, zeros))
    # squarefree: no repeated root over F_3-bar; test via discriminant-free route: gcd(f, f') over F_3
    sqf = np.array([squarefree(list(p)) for p in polys])
    for idx in np.nonzero(sqf)[0]:
        N = [Ns[j][0][idx] for j in range(3)]
        out[frob(N)] += 1
        total += 1
    return out, total


def squarefree(c):
    """Binary octic c0..c8 (homogenised) squarefree over F_3-bar."""
    f = [int(x) % q for x in c]
    if f[8] == 0 and f[7] == 0:
        return False  # double root at infinity
    d = [(i * f[i]) % q for i in range(1, 9)]
    g = pgcd(trim(f), trim(d))
    if len(g) > 1:
        return False
    if f[8] == 0:
        return True  # simple root at infinity, finite part checked
    return True


def trim(a):
    a = list(a)
    while a and a[-1] % q == 0:
        a.pop()
    return a


def pmod(a, b):
    a = trim(a)
    inv = pow(b[-1], q - 2, q)
    while len(a) >= len(b):
        c = a[-1] * inv % q
        s = len(a) - len(b)
        for i in range(len(b)):
            a[s + i] = (a[s + i] - c * b[i]) % q
        a = trim(a)
    return a


def pgcd(a, b):
    a, b = trim(a), trim(b)
    if not b:
        return a  # derivative zero: f a cube, not squarefree when deg > 0
    while b:
        a, b = b, pmod(a, b)
    return a


def frob(N):
    """(s1, s2, s3) of P = x^6 - s1 x^5 + s2 x^4 - s3 x^3 + q s2 x^2 - q^2 s1 x + q^3."""
    S = [q**k + 1 - int(N[k - 1]) for k in (1, 2, 3)]
    s1 = S[0]
    s2 = (s1 * S[0] - S[1]) // 2
    s3 = (s2 * S[0] - s1 * S[1] + S[2]) // 3
    assert 2 * s2 == s1 * S[0] - S[1] and 3 * s3 == s2 * S[0] - s1 * S[1] + S[2]
    return (s1, s2, s3)


# ---------- plane quartics ----------
MONOS = [(a, b, 4 - a - b) for a in range(5) for b in range(5 - a)]  # 15 monomials


def columns(k):
    """For each point of P^2(F_{3^k}): coordinates (over F_3) of the 15 monomials and of the three partials."""
    n, M, A, chi, dig = FIELDS[k]
    pts = proj_points(k)

    def pw(x, e):
        r = 1
        for _ in range(e):
            r = M[r, x]
        return r

    F = np.zeros((15, len(pts), k), dtype=np.int64)
    D = np.zeros((3, 15, len(pts), k), dtype=np.int64)
    for j, (x, y, z) in enumerate(pts):
        for i, (a, b, c) in enumerate(MONOS):
            F[i, j] = dig(M[M[pw(x, a), pw(y, b)], pw(z, c)])
            for v, (e, ex) in enumerate(((a, (a - 1, b, c)), (b, (a, b - 1, c)), (c, (a, b, c - 1)))):
                if e % q and min(ex) >= 0:
                    D[v, i, j] = [(e * t) % q for t in dig(M[M[pw(x, ex[0]), pw(y, ex[1])], pw(z, ex[2])])]
    return F.reshape(15, -1), D.transpose(1, 2, 0, 3).reshape(15, -1), len(pts)


def conic_products():
    """Codes (base 3, normalised) of the quartics g1*g2, g1, g2 conics over F_3, and g*conj(g), g over F_9."""
    conics = [(a, b, 2 - a - b) for a in range(3) for b in range(3 - a)]
    idx = {m: i for i, m in enumerate(MONOS)}
    n2, M2, A2, _, dig2 = FIELDS[2]
    codes = set()

    def add(vec):
        vec = [v % q for v in vec]
        nz = next((v for v in vec if v), 0)
        if not nz:
            return
        if nz == 2:
            vec = [(2 * v) % q for v in vec]
        codes.add(sum(v * q**i for i, v in enumerate(vec)))

    c3 = list(itertools.product(range(q), repeat=6))
    for g1 in c3:
        for g2 in c3:
            vec = [0] * 15
            for i, m1 in enumerate(conics):
                if g1[i]:
                    for j, m2 in enumerate(conics):
                        if g2[j]:
                            vec[idx[(m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])]] += g1[i] * g2[j]
            add(vec)
    frob9 = [M2[a, M2[a, a]] for a in range(n2)]  # a^3
    for g in itertools.product(range(n2), repeat=6):
        gb = [frob9[a] for a in g]
        vec = [0] * 15
        for i, m1 in enumerate(conics):
            if g[i]:
                for j, m2 in enumerate(conics):
                    if gb[j]:
                        t = M2[g[i], gb[j]]
                        k = idx[(m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])]
                        vec[k] = A2[vec[k], t] if isinstance(vec[k], (int, np.integer)) else vec[k]
        # vec entries are F_9 codes; they lie in F_3 (code < 3)
        if all(v < q for v in vec):
            add(vec)
    return np.array(sorted(codes), dtype=np.int64)


def quartic_counts(batch=10000):
    cols = {k: columns(k) for k in (1, 2, 3)}
    Fall = np.concatenate([cols[k][0] for k in (1, 2, 3)], axis=1).astype(np.float32)
    Dall = np.concatenate([cols[k][1] for k in (1, 2, 3)], axis=1).astype(np.float32)
    npts = {k: cols[k][2] for k in (1, 2, 3)}
    exclude = conic_products()
    out = defaultdict(int)
    total = 0
    pw3 = (q ** np.arange(15)).astype(np.int64)
    for lead in range(15):  # normalised: first non-zero coefficient (index lead) is 1
        rest = 14 - lead
        nforms = q**rest
        for start in range(0, nforms, batch):
            ids = np.arange(start, min(nforms, start + batch), dtype=np.int64)
            C = np.zeros((len(ids), 15), dtype=np.int64)
            C[:, lead] = 1
            t = ids.copy()
            for i in range(lead + 1, 15):
                C[:, i] = t % q
                t //= q
            Cf = C.astype(np.float32)
            Dv = np.fmod(Cf @ Dall, q)
            # singular: a point where all 3k partial coordinates vanish
            sing = np.zeros(len(ids), dtype=bool)
            off = 0
            for k in (1, 2, 3):
                block = Dv[:, off: off + npts[k] * 3 * k].reshape(len(ids), npts[k], 3 * k)
                sing |= (block == 0).all(axis=2).any(axis=1)
                off += npts[k] * 3 * k
            keep = ~sing
            codes = C[keep] @ pw3
            keep_idx = np.nonzero(keep)[0][~np.isin(codes, exclude)]
            if len(keep_idx) == 0:
                continue
            Fv = np.fmod(Cf[keep_idx] @ Fall, q)
            N = []
            off = 0
            for k in (1, 2, 3):
                block = Fv[:, off: off + npts[k] * k].reshape(len(keep_idx), npts[k], k)
                N.append((block == 0).all(axis=2).sum(axis=1))
                off += npts[k] * k
            for a, b, c in zip(*N):
                out[frob((a, b, c))] += 2  # f and -f
            total += 2 * len(keep_idx)
    return out, total


def gl(n):
    r = 1
    for i in range(n):
        r *= q**n - q**i
    return r


def load_or_count():
    cache = os.environ.get("GENUS3_CACHE")
    if cache and os.path.exists(cache):
        z = np.load(cache, allow_pickle=True)
        return z["hyp"].item(), z["quart"].item()
    hyp, th = hyperelliptic_counts()
    quart, tq = quartic_counts()
    Wh = {P: Fraction(v, gl(2)) for P, v in hyp.items()}
    Wq = {P: Fraction(v, gl(3)) for P, v in quart.items()}
    assert sum(Wh.values()) == q**5, sum(Wh.values())
    assert sum(Wq.values()) == q**6 + 1, sum(Wq.values())
    if cache:
        np.savez(cache, hyp=np.array(Wh, dtype=object), quart=np.array(Wq, dtype=object))
    return Wh, Wq


if __name__ == "__main__":
    Wh, Wq = load_or_count()
    print(f"T1 hyperelliptic mass {sum(Wh.values())} = q^5, plane quartic mass {sum(Wq.values())} = q^6 + 1")
    print(f"T2 Frobenius polynomials: {len(Wh)} hyperelliptic, {len(Wq)} quartic, {len(set(Wh) | set(Wq))} in all")
