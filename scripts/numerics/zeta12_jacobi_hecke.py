"""S68 C2d, Lean data: the Jacobi sums of C12: y^12 = x(1-x)^2 against the Hecke character
psi = chi_f * (infinity type), prime by prime, for TauTrack/Zeta12/JacobiHecke.lean.

Conventions (as in zeta12_root_number_local.py).
- p = 1 mod 12, g the least primitive root mod p, e = (p-1)/12, r = g^e. The 12th power residue
  character chi(x) = zeta^{ind x}, x^e = r^{ind x}; it is chi(x) = (x/pp)_12 for pp = (p, zeta - r).
- alpha_u = -J(chi^u, chi^{2u}), psi(pp) = alpha_1 alpha_2 alpha_9.
- pi generates pp (class number 1). The claim checked in Lean, in any commutative ring with
  w^8 - w^4 + 1 = 0 (w = zeta_24, zeta = w^2):
      alpha_1 alpha_2 alpha_9 = w^{chi2(pi mod 2) + chi3(pi mod pp3)} s_1^2 s_7^3 s_11,
      s_t = sigma_t(pi) = sum_j pi_j w^{2tj},
  with chi2, chi3 the tables of RootNumberLocal.lean (chi_f = w^{chi2 + chi3}) and the infinity
  type (m_1, m_5, m_7, m_11) = (2, 0, 3, 1).
- Also: pi(r) = 0 mod p and s_1 s_5 s_7 s_11 = p, so (pi) = pp.

For every prime, this script computes the count vectors of the Jacobi sums (exponents of w mod 24),
the exponent chi2 + chi3, and the quotients Q with LHS - RHS = Q (w^8 - w^4 + 1). It asserts the
division is exact. With --lean it prints the Lean blocks.

Run: python3 scripts/numerics/zeta12_jacobi_hecke.py [--lean] [PMAX]
"""
import sys

import cypari2
import sympy as sp

pari = cypari2.Pari()
bnf = pari.bnfinit(pari('polcyclo(12)'), 1)
PMAX = int(next((a for a in sys.argv[1:] if a.isdigit()), 200))
W = sp.symbols('w')
PHI24 = sp.Poly(W**8 - W**4 + 1, W)
CHI2 = [0, 0, 16, 20, 8, 16, 12, 0, 0, 0, 8, 4, 4, 20, 0, 12]
CHI3 = [0, 0, 0, 12, 18, 6, 12, 6, 18]
M = {1: 2, 5: 0, 7: 3, 11: 1}


def prime_set(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def data(p):
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in prime_set(p - 1)))
    e = (p - 1) // 12
    r = pow(g, e, p)
    ind = [0] * p
    for x in range(1, p):
        ind[x] = next(k for k in range(12) if pow(x, e, p) == pow(r, k, p))
    cnt = {}
    for u in (1, 2, 9):
        c = [0] * 24
        for x in range(2, p):
            c[(2 * u * ind[x] + 4 * u * ind[(1 - x) % p]) % 24] += 1
        cnt[u] = c
    pp = next(P for P in pari.idealprimedec(bnf, p) if pari.idealval(bnf, pari(f'x-{r}'), P) > 0)
    pi = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pp)[1]))
    pc = [int(c) for c in pari.Vec(pi)][::-1] + [0] * 4
    pc = pc[:4]
    assert sum(c * pow(r, j, p) for j, c in enumerate(pc)) % p == 0          # pi in pp
    x2 = sum((pc[i] % 2) << i for i in range(4))
    x3 = (pc[0] - pc[2]) % 3 + 3 * ((pc[1] - pc[3]) % 3)
    chi = CHI2[x2] + CHI3[x3]
    J = {u: sum(c * W**k for k, c in enumerate(cnt[u])) for u in cnt}
    s = {t: sum(c * W**((2 * t * j) % 24) for j, c in enumerate(pc)) for t in M}
    lhs = -J[1] * J[2] * J[9]
    rhs = W**chi * s[1]**2 * s[7]**3 * s[11]
    q, rem = sp.Poly(sp.expand(lhs - rhs), W).div(PHI24)
    assert rem.is_zero, (p, rem)
    qn, remn = sp.Poly(sp.expand(s[1] * s[5] * s[7] * s[11] - p), W).div(PHI24)
    assert remn.is_zero, (p, remn)
    return dict(p=p, g=g, e=e, r=r, ind=ind, cnt=cnt, pc=pc, x2=x2, x3=x3, chi=chi, q=q, qn=qn)


def lean_poly(q):
    return ' + '.join(f'({c}) * w ^ {k}' for (k,), c in q.terms()) or '0'


PRIMES = [p for p in range(13, PMAX) if p % 12 == 1 and pari.isprime(p)]
DATA = [data(p) for p in PRIMES]
for d in DATA:
    print(f"p = {d['p']}: r = {d['r']}, pi = {d['pc']}, pi mod 12 = ({d['x2']}, {d['x3']}), "
          f"chi2 + chi3 = {d['chi']}: alpha_1 alpha_2 alpha_9 = chi_f(pi) pi^T and N(pi) = p: OK")

if '--lean' in sys.argv:
    for d in DATA:
        p = d['p']
        print(f'\n-- p = {p}')
        print(f"theorem ind_{p} : ∀ x : ZMod {p}, x ≠ 0 → x ^ {d['e']} = ({d['r']} : ZMod {p}) ^ indTab{p} x := by decide +kernel")
        print(f"def indTab{p} (x : ZMod {p}) : ℕ := {d['ind']}.getD x.val 0")
        for u in (1, 2, 9):
            print(f"-- cnt {u}: {d['cnt'][u]}")
        print(f"-- pi = {d['pc']}, chi = {d['chi']}")
        print(f"-- Q = {lean_poly(d['q'])}")
        print(f"-- Qn = {lean_poly(d['qn'])}")
