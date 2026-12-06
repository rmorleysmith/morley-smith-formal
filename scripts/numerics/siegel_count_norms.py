"""The genus-two count at iI_2 as an ideal count in K = Q(sqrt D, i)  (CS-FRAMES §11.5).

For Hermitian E over Z[i] with distinct eigenvalues e, e' (D = tr^2 - 4 det not a square):
F = Q(sqrt D), K = F(i), c = complex conjugation (i -> -i, fixing F). Identify Z[i]^2 with an
ideal a of K through e_1 -> 1, e_2 -> gamma = (e - E_00)/E_10, so that E acts as multiplication by e.
Put b_E = a / c(a) and m = e(e + 4).

(A) For every E with tr E <= 11 and D = 1 mod 4 squarefree (inputs: the Hermitian E with N(E) > 0):
      #{V in Sym_2(Z[i]) : V V^H = E(E+4), E V = V conj(E)}
        = |mu_K| * #{n integral ideal of O_K : n c(n) = (m), n b_E = (w) with w c(w) = m},
    and the parity condition V = conj(E) mod 2 halves it, giving N(E)/32 (Hub/SiegelCount.lean).
(B) For t <= 40 and D = t^2 - 4d = 1 mod 4 squarefree:
      #{Hermitian E over Z[i] : tr E = t, det E = d} = 8 h(K) / h(F).
Exact integer checks; PARI through cypari2.
"""
import itertools, math
from collections import defaultdict
import cypari2

pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)

def cm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def cj(x): return (x[0], -x[1])
def ad(x, y): return (x[0] + y[0], x[1] + y[1])
def mm(A, B): return [[ad(cm(A[i][0], B[0][j]), cm(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
def H(A): return [[cj(A[j][i]) for j in range(2)] for i in range(2)]
def C(A): return [[cj(A[i][j]) for j in range(2)] for i in range(2)]
bynorm = defaultdict(list)
for a in range(-60, 61):
    for b in range(-60, 61): bynorm[a*a + b*b].append((a, b))

def sym_count(a, b, c, parity):
    E = [[(a, 0), b], [cj(b), (c, 0)]]; E4 = [[(a + 4, 0), b], [cj(b), (c + 4, 0)]]
    T = mm(E, E4); t00, t11 = T[0][0][0], T[1][1][0]; Eb = C(E); k = 0
    for n01 in range(min(t00, t11) + 1):
        for v01 in bynorm[n01]:
            for v00 in bynorm[t00 - n01]:
                for v11 in bynorm[t11 - n01]:
                    V = [[v00, v01], [v01, v11]]
                    if mm(V, H(V)) != T or mm(E, V) != mm(V, Eb): continue
                    if parity and not all((V[i][j][0] - Eb[i][j][0]) % 2 == 0 and (V[i][j][1] - Eb[i][j][1]) % 2 == 0
                                          for i in range(2) for j in range(2)): continue
                    k += 1
    return k

def sqfree_odd(D): return all(D % (p*p) for p in range(3, math.isqrt(D) + 1, 2))

fields = {}
def field(t, d):
    if (t, d) not in fields:
        R = pari(f'polcompositum(x^2+1, x^2-{t}*x+{d}, 1)')[0]
        pol, I, Ee = R[0], pari.lift(R[1]), pari.lift(R[2])
        bnf = pari.bnfinit(pol, 1)
        sig = next(s for s in pari.nfgaloisconj(bnf)
                   if pari.Mod(pari.subst(I, 'x', s), pol) == pari.Mod(-I, pol)
                   and pari.Mod(pari.subst(Ee, 'x', s), pol) == pari.Mod(Ee, pol))
        fields[(t, d)] = (bnf, pol, I, Ee, sig, int(pari.nfrootsof1(bnf)[0]))
    return fields[(t, d)]

def conjK(z, pol, sig): return pari.Mod(pari.subst(pari.lift(z), 'x', sig), pol)

def ideal_prediction(a, b, c):
    t, d = a + c, a*c - (b[0]**2 + b[1]**2)
    bnf, pol, I, Ee, sig, mu = field(t, d)
    gam = pari.Mod((Ee - a) / (b[0] - b[1]*I), pol)
    A_ = pari.idealadd(bnf, 1, pari.lift(gam))
    B_ = pari.idealdiv(bnf, A_, pari.nfgaloisapply(bnf, sig, A_))
    m = pari.lift(pari.Mod(Ee * (Ee + 4), pol)); mI = pari.idealhnf(bnf, m)
    fa = pari.idealfactor(bnf, m); P, ex = fa[0], fa[1]
    fu = [pari.Mod(u, pol) for u in pari('(B)->B.fu')(bnf)]
    k = 0
    for exps in itertools.product(*[range(int(ex[j]) + 1) for j in range(len(P))]):
        n = pari.idealhnf(bnf, 1)
        for j in range(len(P)):
            if exps[j]: n = pari.idealmul(bnf, n, pari.idealpow(bnf, P[j], exps[j]))
        if pari.idealmul(bnf, n, pari.nfgaloisapply(bnf, sig, n)) != mI: continue
        isp = pari.bnfisprincipal(bnf, pari.idealmul(bnf, n, B_), 1)
        if any(int(z) for z in isp[0]): continue
        w = pari.Mod(pari.nfbasistoalg(bnf, isp[1]), pol)
        q = w * conjK(w, pol, sig) / pari.Mod(m, pol)        # a totally positive unit of F
        units = (math.prod([f**e for f, e in zip(fu, es)], start=pari.Mod(1, pol))
                 for es in itertools.product(range(-4, 5), repeat=len(fu)))
        if any(u * conjK(u, pol, sig) * q == 1 for u in units):
            k += 1
    return mu * k

# (A)
energies = []
for a in range(12):
    for cc in range(12 - a):
        for b in [(x, y) for x in range(-11, 12) for y in range(-11, 12)]:
            nb = b[0]**2 + b[1]**2
            if nb == 0 or nb > a*cc: continue
            t, d = a + cc, a*cc - nb; D = t*t - 4*d
            if D % 4 == 1 and math.isqrt(D)**2 != D and sqfree_odd(D):
                energies.append((a, b, cc))
checked = 0
for (a, b, c) in energies:
    full = sym_count(a, b, c, False)
    if full == 0: continue
    assert full == ideal_prediction(a, b, c), (a, b, c)
    assert 2 * sym_count(a, b, c, True) == full, (a, b, c)
    checked += 1
print(f"(A) ideal-count identity and parity halving for {checked} energies (tr <= 11, D = 1 mod 4 squarefree)")

# (B)
def nr(n):
    r = math.isqrt(n); return sum(1 for x in range(-r, r + 1) for y in range(-r, r + 1) if x*x + y*y == n)
ok = 0
for t in range(1, 41):
    for d in range(1, t*t // 4 + 1):
        D = t*t - 4*d
        if D <= 0 or D % 4 != 1 or math.isqrt(D)**2 == D or not sqfree_odd(D): continue
        nE = sum(nr(a*(t - a) - d) for a in range(t + 1) if a*(t - a) - d > 0)
        hK = int(pari(f'bnfinit(polcompositum(x^2+1,x^2-{D})[1],1).no')); hF = int(pari(f'quadclassunit({D}).no'))
        assert nE * hF == 8 * hK, (t, d)
        ok += 1
print(f"(B) #{{E : tr = t, det = d}} = 8 h(K)/h(F) for {ok} spectra (t <= 40)")
