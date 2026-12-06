#!/usr/bin/env python3
"""C2d: which cyclic Fermat quotients of F_12 can carry a Gross-Kudla-Schoen cycle for M?

Exact throughout (integers, Z[zeta_12] = Z[t]/(t^4 - t^2 + 1), finite fields).
Companion to `docs/CS-GKS-TRIPLE.md` and `TauTrack/Zeta12/FermatQuotientInvariants.lean`.

Curves (Lilienfeldt-Shnidman's notation): C^12_{a,b} : y^12 = x^a (1 - x)^b, c = -a-b mod 12,
gcd(12, a, b, a + b) = 1, up to scaling (a, b, c) by units and permuting (a, b, c).

1. H^1 (x) C = sum of the characters u of mu_12 = <y -> zeta y> with ua, ub, uc != 0 mod 12;
   u is of type (1,0) iff <ua/12> + <ub/12> + <uc/12> = 1.
2. A cycle canonically attached to (C, e), e a mu_12-fixed point, is mu_12-invariant, so its
   class in wedge^3 H^1 lies in the span of the triples {u1, u2, u3} with u1 + u2 + u3 = 0.
   (Such triples are primitive: theta ^ H^1 has character sum != 0.)
3. Each triple carries the Hecke character alpha_{u1} alpha_{u2} alpha_{u3} of Q(zeta_12),
   alpha_u = -J(chi^{ua}, chi^{ub}). Its infinity type is the h-vector
   h(v) = #{i : v u_i of type (1,0)}, v in (Z/12)^x = {1, 5, 7, 11}.
   Our forced zero M = f_{psi_i} (x) f_{psi_rho^2} (the piece (j, l) = (1, 2) of H^3(E_i x E_rho^2))
   has h-vectors the Galois orbit of (3, 1, 2, 0); its mirror (2, 1) has the orbit of (3, 2, 1, 0).
4. Exact identification: for p = 1 mod 12 the trace of Frobenius on the 4-dimensional piece P
   spanned by a Galois orbit of triples is sum_{T in orbit} prod_{u in T} alpha_u (an integer),
   and at p != 1 mod 12 it is 0 when the orbit has 4 members (Frobenius moves every line).
   M has trace a_p(32a2) (a_p(27a3)^2 - 2p) at p = 1 mod 12 and 0 elsewhere (both factors CM).
   So P = M as Galois representations (away from 2, 3) iff the traces agree at p = 1 mod 12.
"""
from itertools import combinations
from math import gcd

M = 12
UNITS = [1, 5, 7, 11]

# ------------------------------------------------------------------ curves up to isomorphism
def canon(a, b):
    c = (-a - b) % M
    best = None
    for t in UNITS:
        trip = [(t * a) % M, (t * b) % M, (t * c) % M]
        for perm in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]:
            x, y, z = (trip[i] for i in perm)
            if x and y:      # need a, b != 0 for the affine model; c may be 0
                key = (x, y)
                best = key if best is None or key < best else best
    return best

curves = sorted({canon(a, b) for a in range(1, M) for b in range(1, M)
                 if gcd(gcd(M, a), gcd(b, a + b)) == 1})

def chars(a, b):
    c = (-a - b) % M
    U = [u for u in range(1, M) if (u * a) % M and (u * b) % M and (u * c) % M]
    hol = {u for u in U if ((u * a) % M + (u * b) % M + (u * c) % M) == M}
    return U, hol

def genus(a, b):
    c = (-a - b) % M
    return (M - gcd(M, a) - gcd(M, b) - gcd(M, c) + 2) // 2

def hvec(T, hol):
    return tuple(sum(((v * u) % M) in hol for u in T) for v in UNITS)

def orbit_vecs(h):
    # Galois action sigma_w: h -> (h(w v))_v
    idx = {v: i for i, v in enumerate(UNITS)}
    return {tuple(h[idx[(w * v) % M]] for v in UNITS) for w in UNITS}

O12 = orbit_vecs((3, 1, 2, 0))     # M = (1, 2)
O21 = orbit_vecs((3, 2, 1, 0))     # mirror (2, 1)
assert len(O12) == 4 and len(O21) == 4 and O12.isdisjoint(O21)

# ------------------------------------------------------------------ Z[zeta_12]
PHI = [1, 0, -1, 0, 1]   # t^4 - t^2 + 1, low first

def zreduce(v):
    v = list(v) + [0] * max(0, 4 - len(v))
    for d in range(len(v) - 1, 3, -1):
        c = v[d]
        if c:
            # t^d = t^(d-4) * t^4 = t^(d-4) (t^2 - 1)
            v[d] = 0
            v[d - 2] += c
            v[d - 4] -= c
    return v[:4]

def zmul(x, y):
    r = [0] * 7
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                r[i + j] += a * b
    return zreduce(r)

def zadd(x, y): return [a + b for a, b in zip(x, y)]

ZETA = [zreduce([0] * k + [1]) for k in range(M)]   # zeta^k

def alphas(p, a, b, U):
    """alpha_u = -sum_{x != 0, 1} chi^u(x^a (1-x)^b), chi(g) = zeta, g a primitive root mod p."""
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1
                                           for q in {2, 3} | prime_set(p - 1)))
    log = [0] * p
    x = 1
    for n in range(p - 1):
        log[x] = n; x = x * g % p
    cnt = [0] * M
    for x in range(2, p):
        cnt[(a * log[x] + b * log[(1 - x) % p]) % M] += 1
    out = {}
    for u in U:
        s = [0, 0, 0, 0]
        for j in range(M):
            if cnt[j]:
                s = zadd(s, [cnt[j] * z for z in ZETA[(u * j) % M]])
        out[u] = [-z for z in s]
    return out

def prime_set(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d); n //= d
        d += 1
    if n > 1: out.add(n)
    return out

def ap(p, f):
    """a_p of y^2 + h y = f by counting: given as callable count."""
    return p - f(p)

def count_32a2(p):     # y^2 = x^3 - x
    sq = [0] * p
    for y in range(p): sq[y * y % p] += 1
    return sum(sq[(x ** 3 - x) % p] for x in range(p))

def count_27a3(p):     # y^2 + y = x^3  <=>  (2y + 1)^2 = 4x^3 + 1
    sq = [0] * p
    for y in range(p): sq[y * y % p] += 1
    return sum(sq[(4 * x ** 3 + 1) % p] for x in range(p))

PRIMES = [p for p in range(13, 700) if p % 12 == 1 and all(p % d for d in range(2, p))]
TRACE_M12 = {p: (p - count_32a2(p)) * ((p - count_27a3(p)) ** 2 - 2 * p) for p in PRIMES}
TRACE_M21 = {p: ((p - count_32a2(p)) ** 2 - 2 * p) * (p - count_27a3(p)) for p in PRIMES}

# ------------------------------------------------------------------ scan
print(f"{len(curves)} curves C^12_(a,b) up to isomorphism (gcd condition)")
results = []
for (a, b) in curves:
    U, hol = chars(a, b)
    assert len(U) == 2 * genus(a, b) and len(hol) == genus(a, b)
    inv = [T for T in combinations(U, 3) if sum(T) % M == 0]
    # Galois orbits of invariant triples
    seen, orbits = set(), []
    for T in inv:
        key = frozenset(T)
        if key in seen: continue
        orb = {frozenset((w * u) % M for u in T) for w in UNITS}
        seen |= orb
        orbits.append(sorted(tuple(sorted(o)) for o in orb))
    rows = []
    for orb in orbits:
        hs = {hvec(T, hol) for T in orb}
        tag = "M(1,2)" if hs <= O12 else "M(2,1)" if hs <= O21 else ""
        match = None
        if tag and len(orb) == 4:
            target = TRACE_M12 if tag == "M(1,2)" else TRACE_M21
            ok = True
            for p in PRIMES:
                al = alphas(p, a, b, U)
                tr = [0, 0, 0, 0]
                for T in orb:
                    prod = [1, 0, 0, 0]
                    for u in T: prod = zmul(prod, al[u])
                    tr = zadd(tr, prod)
                assert tr[1:] == [0, 0, 0], (a, b, orb, tr)   # an integer
                if tr[0] != target[p]:
                    ok = False; break
            match = ok
        rows.append((orb, sorted(hs), tag, match))
    results.append(((a, b), genus(a, b), sorted(hol), len(inv), rows))

for (a, b), g, hol, ninv, rows in results:
    print(f"C^12_({a},{b}) c={(-a-b) % M:2d}  genus {g}  H^(1,0) chars {hol}  invariant triples {ninv}")
    for orb, hs, tag, match in rows:
        m = "" if match is None else ("  = M exactly (traces, p = 1 mod 12, p < 700)" if match
                                      else "  traces differ from M: a twist or another character")
        print(f"    orbit {orb}  h-vectors {hs} {tag}{m}")

# assertions recorded in CS-GKS-TRIPLE.md
hits12 = [(ab, orb) for ab, g, hol, n, rows in results for orb, hs, tag, mt in rows
          if tag == "M(1,2)" and mt]
hits21 = [(ab, orb) for ab, g, hol, n, rows in results for orb, hs, tag, mt in rows
          if tag == "M(2,1)" and mt]
print()
print("curves whose mu_12-invariant wedge^3 H^1 contains M(1,2) exactly:", hits12)
print("curves whose mu_12-invariant wedge^3 H^1 contains M(2,1) exactly:", hits21)

# exact facts recorded in the notes
assert hits12 == [] and hits21 == []
_U, _ = chars(1, 2)
_al = alphas(13, 1, 2, _U)
_tr = [0, 0, 0, 0]
for _T in [(1, 2, 9), (2, 3, 7), (3, 10, 11), (5, 9, 10)]:
    _pr = [1, 0, 0, 0]
    for _u in _T: _pr = zmul(_pr, _al[_u])
    _tr = zadd(_tr, _pr)
assert _tr == [-88, 0, 0, 0] and TRACE_M12[13] == -6     # the (1,2) piece is not M at p = 13

# ------------------------------------------------------------------ 5. root numbers (--signs)
# PARI identifies the Hecke character of Q(zeta_12) of each invariant orbit from its values at 40
# primes p = 1 mod 12 and its infinity type, checks it on further primes, and evaluates the root
# number of its L-function (= L of the 4-dimensional piece over Q). Floating point: printed only.
import sys
if __name__ == "__main__" and "--signs" in sys.argv:
    import cmath, math
    import cypari2
    pari = cypari2.Pari(); pari.set_real_precision(60); pari.allocatemem(3 * 10**9)
    bnf = pari.bnfinit(pari('polcyclo(12)'), 1)
    gc = pari.gcharinit(bnf, 144)
    roots = pari('(b)->b.nf.roots')(bnf)
    zeta = cmath.exp(2j * math.pi / 12)
    zval = lambda v: sum(c * zeta**k for k, c in enumerate(v))
    sprimes = [p for p in range(13, 2500) if p % 12 == 1 and all(p % d for d in range(2, p))]

    def piece_sign(a, b, T):
        U, hol = chars(a, b)
        hv = lambda v: sum(((v * u) % M) in hol for u in T)
        Lv, Lchi = [], []
        for i in range(2):                      # the two complex places of Q(zeta_12)
            v = round((cmath.phase(complex(roots[i])) / (2 * math.pi)) * 12) % 12
            Lv.append(i + 1); Lchi.append([(3 - hv(v)) - (3 - hv((-v) % M)), 0])
        data = []
        for p in sprimes:
            al = alphas(p, a, b, U)
            prod = [1, 0, 0, 0]
            for u in T: prod = zmul(prod, al[u])
            g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1
                                                   for q in prime_set(p - 1)))
            zt = pow(g, (p - 1) // 12, p)
            pr = [P_ for P_ in pari.idealprimedec(bnf, p)
                  if pari.idealval(bnf, pari('x') - zt, P_) > 0][0]
            data.append((pr, cmath.phase(zval(prod) / p**1.5) / (2 * math.pi)))
        chi = pari.gcharidentify(gc, Lv + [d[0] for d in data[:40]],
                                 Lchi + [pari(repr(d[1])) for d in data[:40]])
        err = 0
        for pr, th in data[40:]:
            d = (float(pari.gchareval(gc, chi, pr, 0)) - th) % 1
            err = max(err, min(d, 1 - d))
        L = pari.lfuncreate([gc, chi])
        w = complex(pari.lfunrootres(L)[2]).real
        print(f"  C^12_({a},{b}) orbit of {T}: checked on {len(data) - 40} more primes "
              f"(mismatch {err:.1e}), N(conductor) = "
              f"{pari.idealnorm(bnf, pari.gcharconductor(gc, chi)[0])}, "
              f"feq 2^{pari.lfuncheckfeq(L)}, root number {w:+.6f}, "
              f"L(1/2) = {float(abs(pari.lfun(L, 0.5))):.6f}, "
              f"L'(1/2) = {complex(pari.lfun(L, 0.5, 1)).real:.6f}")

    print("root numbers (unitary normalisation, centre 1/2 = motivic s = 2):")
    piece_sign(1, 2, (1, 2, 9))      # M-type, the whole (wedge^3 H^1)^{mu12} of y^12 = x(1-x)^2
    piece_sign(1, 1, (1, 3, 8))      # mirror type on the hyperelliptic C^12_(1,1); L(1/2) = 0.7239 is
                                     # Lilienfeldt-Shnidman's L(M^12, 2) ~ 0.724 (cross-check)
    piece_sign(1, 1, (1, 2, 9))      # the (1,2,1,2)-type orbit of C^12_(1,1)
    piece_sign(1, 4, (1, 4, 7))      # psi_rho^3 type; this is the base change to Q(zeta_12)
