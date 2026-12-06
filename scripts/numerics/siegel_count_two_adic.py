"""The 2-adic part of the genus-two count over Q(zeta_12), Q(zeta_8) and D = 1 mod 4  (CS-FRAMES §11.7-11.9).

Parity reads V = E (mod 2) (SiegelCount.Vt_sub_energy), and when E = 2E' it is used up:
V = 2V' with V' V'^H = E'(E' + 2) (Vt_halve). For the family D = tr^2 - 4 det = 3 f^2
(K = Q(zeta_12), p = (1 + i), p^2 = (2), v_p(e) = v_2(det E)) this script asserts:

  (a) local obstruction: if D = 12 mod 32 and tr E = 0 mod 4 (equivalently v_2(det E) = 0), the
      equations V = conj(E) (2), b z = conj(b) x + (c - a) y, V V^H = E(E + 4) have no solution
      mod 8 (exhaustive over residue classes of E); for tr E = 2 mod 4 (v_2(det E) = 1) they do;
  (b) for t <= TMAX: N(E) = 0 whenever v_2(det E) is 0 or odd (direct count);
  (c) for t <= TMAX and v_2(det E) even >= 2, the good generators per ideal n (as in
      siegel_count_cyclotomic.py) number 4 or 0 when v_2(det E) = 2 and 12 when v_2(det E) >= 4;
      weight 0 occurs only when f/2 has an odd prime factor.

So at 2 the weights carry no character: they are fixed by v_2(det E). The split 4 / 0 comes from odd
primes dividing the conductor f/2 of Z[i][e]. Part (d) (CS-FRAMES §11.8) runs the per-E parity
criterion over Q(zeta_8), Q(zeta_12) and D = 1 mod 4. Parts (e)-(h) (CS-FRAMES §11.9) assert the local
lemmas behind the proof that every ideal counts:

  (e) L1, L2 for Z_2[i] and Z_4[i] (F unramified at 2);
  (f) genus two, D odd: every solution mod 4 has V = E or iE (mod 2), never both (exhaustive);
  (g) LL(K, 0) for Q_2(zeta_8), Q_2(zeta_12) (exhaustive mod 2^P), and its failure at j = 1;
  (h) genus two, D odd: N(E)/32 is half the number of integral V (direct count, t <= 14).

Exact arithmetic; PARI through cypari2, numpy for (g).
"""
import os, itertools, math
from collections import Counter
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'siegel_count_cyclotomic.py')).read()
src = src.split("from collections import Counter\nfor FAM, TMAX")[0]
src = src.replace("os.path.dirname(os.path.abspath(__file__))",
                  repr(os.path.dirname(os.path.abspath(__file__))))
src = src.replace("        WEIGHTS[(v2, good-g0)]+=1\n", "        WEIGHTS[(v2, good-g0)]+=1\n        LOG.append(good-g0)\n")
exec(src)
LOG = []; WEIGHTS = Counter()

# (a) residue classes mod 8
Mo = 8
def mul(u, v): return ((u[0]*v[0]-u[1]*v[1]) % Mo, (u[0]*v[1]+u[1]*v[0]) % Mo)
def add(*us): return (sum(u[0] for u in us) % Mo, sum(u[1] for u in us) % Mo)
def cjm(u): return (u[0] % Mo, (-u[1]) % Mo)
G = [(p, q) for p in range(Mo) for q in range(Mo)]
res = Counter()
for a, c in itertools.product(range(Mo), repeat=2):
    if (a - c) % 2: continue
    for b in G:
        if ((a-c)**2 + 4*(b[0]**2 + b[1]**2)) % 32 != 12: continue
        cls = ((a + c) // 2) % 2
        Bc = cjm(b)
        T00 = add(((a*(a+4)) % Mo, 0), mul(b, Bc)); T11 = add(mul(Bc, b), ((c*(c+4)) % Mo, 0))
        T01 = add(mul((a, 0), b), mul(b, (c+4, 0)))
        ok = False
        for x in G:
            if (x[0]-a) % 2 or x[1] % 2: continue
            for y in G:
                if (y[0]-b[0]) % 2 or (y[1]+b[1]) % 2: continue
                if add(mul(x, cjm(x)), mul(y, cjm(y))) != T00: continue
                rhs = add(mul(Bc, x), (((c-a)*y[0]) % Mo, ((c-a)*y[1]) % Mo))
                for z in G:
                    if (z[0]-c) % 2 or z[1] % 2 or mul(b, z) != rhs: continue
                    if add(mul(y, cjm(y)), mul(z, cjm(z))) == T11 and add(mul(x, cjm(y)), mul(y, cjm(z))) == T01:
                        ok = True; break
                if ok: break
            if ok: break
        res[(cls, ok)] += 1
assert res[(0, True)] == 0 and res[(0, False)] > 0 and res[(1, False)] == 0 and res[(1, True)] > 0
print(f"(a) D = 12 mod 32: tr = 0 mod 4 -> no solution mod 8 in all {res[(0, False)]} classes; "
      f"tr = 2 mod 4 -> solutions in all {res[(1, True)]} classes")

# (b), (c)
TMAX = 56
zero = Counter(); W = Counter()
for t in range(2, TMAX + 1):
    for f in range(1, t):
        qd = t*t - 3*f*f
        if qd <= 0 or qd % 4: continue
        d = qd // 4; v2d = (d & -d).bit_length() - 1
        oddpart = (f // 2) >> ((f // 2) & -(f // 2)).bit_length() - 1 if f % 2 == 0 else f
        for a in range(t + 1):
            if a*(t - a) - d <= 0: continue
            for b in BN[a*(t - a) - d]:
                c = t - a
                if v2d == 0 or v2d % 2:
                    assert fast_count(a, b, c, True) == 0, (a, b, c)
                    zero[v2d] += 1; continue
                LOG.clear(); g, _, _ = gens_count(a, b, c)
                for w in LOG:
                    if v2d == 2: assert w in (0, 4) and (w == 4 or oddpart > 1), (a, b, c, w)
                    else: assert w == 12, (a, b, c, w)
                    W[(v2d, w, oddpart > 1)] += 1
print(f"(b) t <= {TMAX}: N(E) = 0 for all E with v_2(det E) = 0 or odd: {dict(sorted(zero.items()))}")
print(f"(c) t <= {TMAX}: (v_2(det E), weight, odd prime | f/2) -> #ideals {dict(sorted(W.items()))}")

# (d) Every family: Q(zeta_8) (D = 2f^2), Q(zeta_12) (D = 3f^2), D = 1 mod 4 squarefree.
#   crit(E): c Im(b) lies in the Z[i]-ideal (b, conj b, c - a)  <=>  some integral V = E (2) with E V = V conj(E).
#   Asserted: crit fails => N(E) = 0.  crit holds and f/2 a power of 2 (always for D = 1 mod 4) => every ideal
#   n with n c(n) = (m) and an exact-norm generator of n b_E has the same weight w(E) > 0, with
#   4 | w(E) exactly when E = 0 mod (1+i); w(E) in {2,4,8} (Q(zeta_8)), {2,4,12} (Q(zeta_12)), {2} (D = 1 mod 4).
#   For Q(zeta_12), crit fails exactly when v_2(det E) = 0, so (a) is the criterion at work.
def gmul(u, v): return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])
def gdivmod(u, v):
    n = v[0]**2+v[1]**2; p = gmul(u, (v[0], -v[1])); q = (round(p[0]/n), round(p[1]/n))
    return q, (u[0]-gmul(q, v)[0], u[1]-gmul(q, v)[1])
def ggcd(u, v):
    while v != (0, 0): _, r = gdivmod(u, v); u, v = v, r
    return u
def crit(a, b, c):
    g = (0, 0)
    for u in (b, (b[0], -b[1]), (c-a, 0)): g = ggcd(g, u) if g != (0, 0) else u
    if g == (0, 0): return b[1]*c == 0
    n = g[0]**2+g[1]**2; p = gmul((c*b[1], 0), (g[0], -g[1])); return p[0] % n == 0 and p[1] % n == 0
def v1i(z):
    if z == (0, 0): return 99
    v = 0
    while (z[0]+z[1]) % 2 == 0: z = ((z[0]+z[1])//2, (z[1]-z[0])//2); v += 1
    return v
def fam_spectra(fam, tmax):
    for t in range(2, tmax+1):
        if fam in (2, 3):
            for f in range(1, t):
                qd = t*t-fam*f*f
                if qd > 0 and qd % 4 == 0:
                    g = f//2; yield t, qd//4, (g >> ((g & -g).bit_length()-1)) if g else 1
        else:
            for d in range(1, t*t//4+1):
                D = t*t-4*d
                if D > 1 and D % 4 == 1 and all(D % (p*p) for p in range(2, int(D**.5)+1)): yield t, d, 1
for fam, tmax, name in ((2, 30, 'Q(zeta_8)'), (3, 40, 'Q(zeta_12)'), (1, 11, 'D = 1 mod 4 squarefree')):
    T = Counter(); vary = 0
    for t, d, odd in fam_spectra(fam, tmax):
        for a in range(t+1):
            if a*(t-a)-d <= 0: continue
            for b in BN[a*(t-a)-d]:
                c = t-a; cr = crit(a, b, c)
                if fam == 3: assert cr == ((d & -d).bit_length() - 1 > 0), (a, b, c)
                LOG.clear(); g, ni, mu = gens_count(a, b, c)
                ws = set(LOG)
                if not cr:
                    assert g == 0, (a, b, c); T['crit fails, N = 0'] += 1; continue
                if odd == 1:
                    assert len(ws) <= 1 and 0 not in ws, (a, b, c, LOG)
                    if ws:
                        w = ws.pop(); k = min(v1i((a, 0)), v1i((c, 0)), v1i(b))
                        assert (w % 4 == 0) == (k >= 1), (a, b, c, w, k)
                        assert w in ((2, 4, 8) if fam == 2 else (2, 4, 12) if fam == 3 else (2,)), (a, b, c, w)
                        T[(min(k, 2), w)] += 1
                else:
                    vary += len(ws) > 1
    print(f"(d) {name}: {dict(T)}; energies whose weights vary between ideals (odd prime | f/2): {vary}")

# (e) The local lemmas at 2 for F unramified at 2 (CS-FRAMES §11.9; the proofs there are by hand).
#   R = Z_2[i] (one factor of Z_2[i]^2 when 2 splits in F) or Z_4[i], Z_4 = Z_2[w], w^2 + w + 1 = 0 (2 inert);
#   bar: i -> -i, N(x + iy) = x^2 + y^2.
#   L1: a unit u of R with N(u) = 1 mod 4 is = 1 or i mod 2R (checked on all residues mod 4).
#   L2: N(1 + 2R) contains 1 + 4 Z_2 (resp. 1 + 4 Z_4) (checked mod 2^6).
def base_elems(inert, mod):
    return [(p,) for p in range(mod)] if not inert else [(p, q) for p in range(mod) for q in range(mod)]
def bmul(a, b, mod):      # in Z_2 or Z_2[w], w^2 = -1 - w
    if len(a) == 1: return ((a[0]*b[0]) % mod,)
    p = a[0]*b[0] - a[1]*b[1]; q = a[0]*b[1] + a[1]*b[0] - a[1]*b[1]
    return (p % mod, q % mod)
def badd(a, b, mod): return tuple((x + y) % mod for x, y in zip(a, b))
def norm(u, mod): return badd(bmul(u[0], u[0], mod), bmul(u[1], u[1], mod), mod)
for inert in (0, 1):
    one = (1,) if not inert else (1, 0)
    for x in base_elems(inert, 4):
        for y in base_elems(inert, 4):
            if not any(norm((x, y), 2)) or norm((x, y), 4) != one: continue
            ev = lambda v: all(t % 2 == 0 for t in v)
            od = lambda v: ev(badd(v, tuple(-t for t in one), 4))
            assert (od(x) and ev(y)) or (ev(x) and od(y)), (inert, x, y)
    M = 64
    got = {norm((badd(one, tuple(2*t for t in x), M), tuple(2*t for t in y)), M)
           for x in base_elems(inert, M // 2) for y in base_elems(inert, M // 2)}
    assert {badd(one, tuple(4*t for t in c), M) for c in base_elems(inert, M // 4)} <= got, inert
print("(e) L1: units of Z_2[i], Z_4[i] with norm = 1 mod 4 are = 1 or i mod 2; "
      "L2: N(1 + 2R) covers 1 + 4 Z_2 (resp. 1 + 4 Z_4) mod 2^6")

# (f) Genus two, D odd: the halving as a finite check mod 4 (a proof, CS-FRAMES §11.9).
#   For every E = (a b; bbar c) mod 4 with a - c odd and every symmetric V mod 4 with EV = V Ebar and
#   V V^H = E(E + 4) mod 4: V = E or V = iE (mod 2), never both. Every integral solution reduces to one of
#   these, and V -> iV preserves the equations, so the parity condition keeps exactly half.
M4 = 4
GR = [(x, y) for x in range(M4) for y in range(M4)]
def gm(p, q): return ((p[0]*q[0] - p[1]*q[1]) % M4, (p[0]*q[1] + p[1]*q[0]) % M4)
def ga(*ps): return (sum(p[0] for p in ps) % M4, sum(p[1] for p in ps) % M4)
def gc(p): return (p[0], (-p[1]) % M4)
def m22(X, Y):
    return (ga(gm(X[0], Y[0]), gm(X[1], Y[2])), ga(gm(X[0], Y[1]), gm(X[1], Y[3])),
            ga(gm(X[2], Y[0]), gm(X[3], Y[2])), ga(gm(X[2], Y[1]), gm(X[3], Y[3])))
def r2(V): return tuple((p[0] % 2, p[1] % 2) for p in V)
nsol = 0
for a in range(M4):
    for c in range(M4):
        if (a - c) % 2 == 0: continue
        for b in GR:
            E = ((a, 0), b, gc(b), (c, 0)); Eb = tuple(gc(p) for p in E)
            T = m22(E, (ga(E[0], (4, 0)), E[1], E[2], ga(E[3], (4, 0))))
            Em, iEm = r2(E), r2(tuple(gm((0, 1), p) for p in E))
            assert Em != iEm
            for x in GR:
                for y in GR:
                    for z in GR:
                        V = (x, y, y, z)
                        if m22(E, V) != m22(V, Eb) or m22(V, tuple(gc(p) for p in V)) != T: continue
                        nsol += 1
                        assert r2(V) in (Em, iEm), (E, V)
print(f"(f) genus 2, D odd, mod 4: all {nsol} solutions have V = E or iE (mod 2), never both")

# (g) The local lemma LL(K, 0) at a ramified 2 (CS-FRAMES §11.9), exact finite check:
#   K_2 = Q_2(zeta_8) or Q_2(zeta_12), c = complex conjugation, R = O_K. For every u* in O_K, every u0 in R with
#   N(u0) = N(u*) mod 4R and every norm-one lambda: zeta*lambda*u* lies in u0 + 2R for some zeta in mu_K.
#   For R = Z_2[i] + (1+i)^j O_K with j >= 1 this weak form fails (printed): there the parity class is needed.
import numpy as np, itertools
def ll_setup(kind):
    red4 = [-1, 0, 0, 0] if kind == 8 else [-1, 0, 1, 0]
    def mp(a, b):
        c = [0]*7
        for x in range(4):
            for y in range(4): c[x+y] += a[x]*b[y]
        for d in (6, 5, 4):
            co = c[d]; c[d] = 0
            for k in range(4): c[d-4+k] += co*red4[k]
        return c[:4]
    def pw(a, k):
        r = [1, 0, 0, 0]
        for _ in range(k): r = mp(r, a)
        return r
    th = [0, 1, 0, 0]
    ii = pw(th, 2) if kind == 8 else pw(th, 3)
    thinv = [0, 0, 0, -1] if kind == 8 else [0, 1, 0, -1]
    return mp, ii, [pw(thinv, k) for k in range(4)], [pw(th, k) for k in range(kind)]
def ll_hnf(gens, P):
    rows = [list(g) for g in gens] + [[2**P if k == l else 0 for l in range(4)] for k in range(4)]
    basis = []
    for col in range(4):
        piv = [r for r in rows if r[col] != 0]; rows = [r for r in rows if r[col] == 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col])); p0 = piv[0]; new = [p0]
            for r in piv[1:]:
                q = r[col] // p0[col]; rr = [u - q*v for u, v in zip(r, p0)]
                (new if rr[col] != 0 else rows).append(rr)
            piv = new
        basis.append(piv[0] if piv[0][col] > 0 else [-u for u in piv[0]])
    B = np.array(basis, dtype=np.int64)
    def red(X):
        X = X.copy()
        for k in range(4): X -= np.floor_divide(X[:, k], B[k, k])[:, None] * B[k][None, :]
        return X
    return red
def ll_fails(kind, j):
    mp, ii, cimg, mu = ll_setup(kind)
    P = 2 + (j + 1) // 2; M = 2**P
    g = [1, 0, 0, 0]
    for _ in range(j): g = mp(g, [1 + ii[0], ii[1], ii[2], ii[3]])
    Rg = [[1, 0, 0, 0], ii] + [mp(g, [int(k == l) for l in range(4)]) for k in range(4)]
    redR = ll_hnf(Rg, P + 3)
    red2 = ll_hnf([[2*u for u in r] for r in Rg], P + 3)
    red4 = ll_hnf([[4*u for u in r] for r in Rg], P + 3)
    X = np.array(list(itertools.product(range(M), repeat=4)), dtype=np.int64)
    MM = [np.array([mp([int(k == l) for l in range(4)], [int(kk == q) for kk in range(4)]) for k in range(4)],
                   dtype=np.int64) for q in range(4)]
    def mul(A_, B_): return sum(A_[:, q:q+1] * (B_ @ MM[q]) for q in range(4))
    def code(Y, red):
        Z = red(Y); return Z[:, 0] + Z[:, 1]*7919 + Z[:, 2]*104729 + Z[:, 3]*1299709
    Xc = X @ np.array(cimg, dtype=np.int64); Nrm = mul(X, Xc)
    k2, n4 = code(X, red2), code(Nrm, red4)
    inR = np.all(redR(X) == 0, axis=1)
    Gd = {}
    for u, v in zip(n4[inR].tolist(), k2[inR].tolist()): Gd.setdefault(u, set()).add(v)
    def inv(Y):
        one = np.tile(np.array([1, 0, 0, 0], dtype=np.int64), (len(Y), 1))
        Y3 = mul(mul(Y, Y), Y) % M; Z = one.copy()
        for _ in range(3*P + 3): Z = mul(Z, 2*one - mul(Y3, Z)) % M
        return mul(mul(Y, Y), Z) % M, np.all(mul(Y3, Z) % M == one, axis=1)
    _, isu = inv(X)
    Ucinv, _ = inv(Xc[isu] % M)
    S0 = np.unique(mul(X[isu], Ucinv) % M, axis=0)          # norm-one units mod 2^P (pi/c(pi) lies in mu_K)
    nus = []
    for lam in S0:
        L = mul(X, np.tile(lam, (len(X), 1))) % M
        nus.append(np.stack([code(mul(L, np.tile(np.array(z), (len(X), 1))), red2) for z in mu], axis=1))
    fails = 0
    for idx in range(len(X)):
        gs = Gd.get(int(n4[idx]))
        if gs and any(not gs <= set(cs[idx].tolist()) for cs in nus): fails += 1
    return fails
for kind in (8, 12):
    assert ll_fails(kind, 0) == 0, kind
print("(g) LL(K, 0) holds for Q_2(zeta_8) and Q_2(zeta_12); weak form at j = 1 fails for",
      {kind: ll_fails(kind, 1) for kind in (8, 12)}, "residues u*")

# (h) Genus two, D odd: N(E) = (1/2) #{V integral : V sym., EV = V Ebar, V V^H = E(E + 4)}, by direct count.
nh = 0
for t in range(1, 15):
    for a in range(t + 1):
        c = t - a
        if (a - c) % 2 == 0: continue
        for b0 in range(-t, t + 1):
            for b1 in range(-t, t + 1):
                if b0*b0 + b1*b1 > a*c or (b0, b1) == (0, 0): continue
                assert 2 * fast_count(a, (b0, b1), c, True) == fast_count(a, (b0, b1), c, False), (a, b0, b1, c)
                nh += 1
print(f"(h) genus 2, D odd, t <= 14: parity keeps exactly half of the integral V, {nh} energies")
