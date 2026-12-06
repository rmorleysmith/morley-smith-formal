"""S68 C3c: exact relations for the harmonic volume of C12: y^12 = x(1-x)^2 from Stokes on the faces
of the dessin.

The preimage of [0,1] is the dessin. Its complement is three discs (faces), one around each point
over infinity, and the boundary of a face is a null-homotopic loop at e (the point over 0).
- With monodromy x1 at x = 0 and x2 at x = 1, going round the slit gives the boundary of face k:
  path_k . path_{k-2}^{-1} . path_{k-3} . path_{k-5}^{-1} . ... (four turns, since the
  ramification at infinity is 4).
- The iterated integral of any word in holomorphic forms vanishes on a null-homotopic loop.
- Chen's deconcatenation expands it in segment integrals: B_x (Beta), I_xy (3F2), T_xyz.
- On sheet m the phase is zeta^{m * (sum of the word)}. Reversal gives (-1)^{|w|} times the
  reversed word.

Results, exact (sympy over Q(zeta_12), asserted). The three faces give the same identities.
- Length 2 evaluates the forced pairs: R_13 = 1/sqrt3 and R_17 = 1/2 + sqrt3/6. It puts no
  constraint on the P pairs.
- Length 3 on the (3,0) triple {2,3,7}: after the shuffle relations
  B_x I_yz = T_xyz + T_yxz + T_yzx eliminate the six T's, exactly two relations remain:
    (1 + sqrt3) B_7 I_23 - 4 B_3 I_72 = (sqrt3 - 1) B_2 B_3 B_7,
    sqrt3 B_2 I_37 - 4 B_3 I_72       = (sqrt3 - 1) B_2 B_3 B_7.
  So R_37 = (1 + 1/sqrt3) R_23 and R_72 = (1 + sqrt3)(R_23 - 2 + sqrt3)/4. These are the
  symmetry relations PSLQ found in zeta12_harmonic_volume.py. They are the S3 symmetry of the
  cycle, seen as Riemann bilinear relations of the second order.
- With --lean, the script writes a linear_combination certificate to
  tau-track/TauTrack/Zeta12/HarmonicStokes.lean. The face identities and shuffles are its
  hypotheses, and the Lean file derives the two relations from them.

Run: python3 scripts/numerics/zeta12_harmonic_stokes.py [--lean]
"""
import itertools
import sys

import mpmath as mp
import sympy as sp

S3 = sp.sqrt(3)
ZETA = (S3 + sp.I) / 2
B = {x: sp.Symbol(f'B{x}') for x in [1, 2, 3, 7]}


def zp(k):
    return sp.expand(ZETA ** (k % 12))


def T(w):
    w = tuple(w)
    if len(w) == 1:
        return B[w[0]]
    return sp.Symbol(('I' if len(w) == 2 else 'T') + ''.join(map(str, w)))


def seg(edge, w):
    m, d = edge
    ph = zp(m * sum(w))
    return ph * T(w) if d == 1 else (-1) ** len(w) * ph * T(w[::-1])


def path_int(edges, w):
    """Chen: int over e_1...e_n of the word w, by deconcatenation."""
    if not w:
        return sp.Integer(1)
    if len(edges) == 1:
        return seg(edges[0], w)
    tot = 0
    for i in range(len(w) + 1):
        left, right = w[:i], w[i:]
        tot += path_int(edges[:-1], left) * (seg(edges[-1], right) if right else 1)
    return sp.expand(tot)


def face(k):
    E, m = [], k
    for _ in range(4):
        E += [(m % 12, 1), ((m - 2) % 12, -1)]
        m -= 3
    return E


# ---- length 2: the forced pairs -------------------------------------------------------------
def forced_value(a, b):
    vals = set()
    for k in range(3):
        r = sp.expand(path_int(face(k), (a, b)).subs(T((b, a)), B[a] * B[b] - T((a, b))))
        if r != 0:
            s = sp.solve(r, T((a, b)))
            if s:
                vals.add(sp.radsimp(sp.simplify(s[0] / (B[a] * B[b]))))
    return vals


def is_value(vals, expected):
    return bool(vals) and all(sp.simplify(v - expected) == 0 for v in vals)


assert is_value(forced_value(1, 3), S3 / 3)
assert is_value(forced_value(1, 7), S3 / 6 + sp.Rational(1, 2))
assert forced_value(2, 3) == set()          # a P pair: no constraint at length 2
print('length 2: R_13 = 1/sqrt3, R_17 = 1/2 + sqrt3/6 (exact); P pairs unconstrained')

# ---- length 3 on {2, 3, 7} -----------------------------------------------------------------
L = [2, 3, 7]
words = list(itertools.permutations(L))
pairs = [(2, 3), (3, 7), (7, 2)]
face_rels = [path_int(face(0), w) for w in words]
# the three faces give the same identities (the phases cancel on an invariant triple)
assert all(sp.expand(path_int(face(k), w) - path_int(face(0), w)) == 0 for k in (1, 2) for w in words)
sh2 = [T((x, y)) + T((y, x)) - B[x] * B[y] for (x, y) in pairs]
sh3 = [B[x] * T((y, z)) - (T((x, y, z)) + T((y, x, z)) + T((y, z, x)))
       for x in L for (y, z) in itertools.permutations([u for u in L if u != x])]
hyps = face_rels + sh2 + sh3

targets = [
    (1 + S3) * B[7] * T((2, 3)) - 4 * B[3] * T((7, 2)) - (S3 - 1) * B[2] * B[3] * B[7],
    S3 * B[2] * T((3, 7)) - 4 * B[3] * T((7, 2)) - (S3 - 1) * B[2] * B[3] * B[7],
]

# find multipliers lam_j (constants in Q(zeta)) with target = sum lam_j * hyp_j
lam = sp.symbols(f'l0:{len(hyps)}')
vars_ = [T(w) for w in words] + [T(p) for p in pairs] + [T(p[::-1]) for p in pairs]
certs = []
for tgt in targets:
    expr = sp.expand(tgt - sum(l * h for l, h in zip(lam, hyps)))
    # coefficients of each T/I variable, and of the pure-B part, must vanish
    eqs = []
    poly = sp.Poly(expr, *vars_)
    for mon, coeff in poly.terms():
        eqs.append(sp.expand(coeff))
    # coeff equations are polynomial in B; split by B-monomials
    eqs2 = []
    for e in eqs:
        pe = sp.Poly(e, *B.values())
        eqs2 += [sp.expand(c) for c in pe.coeffs()]
    sol = sp.solve(eqs2, lam, dict=True)
    assert sol, 'no certificate'
    s = {l: sol[0].get(l, l) for l in lam}
    s = {l: (v.subs({ll: 0 for ll in lam}) if v.free_symbols & set(lam) else v) for l, v in s.items()}
    check = sp.expand(tgt - sum(s[l] * h for l, h in zip(lam, hyps)))
    assert sp.simplify(check) == 0
    certs.append(s)
print('length 3: both relations derived exactly from the 6 face identities (all three faces agree) and the shuffles')

# numerical cross-check (printed)
mp.mp.dps = 40
fr = lambda k: mp.mpf(k % 12) / 12
AB = {u: (fr(u), fr(2 * u)) for u in [2, 3, 7]}


def Inum(u, v):
    Au, Bu = AB[u]
    Av, Bv = AB[v]
    return mp.beta(Au + Av, Bv) / Au * mp.hyp3f2(Au, 1 - Bu, Au + Av, 1 + Au, Au + Av + Bv, 1)


num = {B[u]: mp.beta(*AB[u]) for u in AB}
num.update({T(p): Inum(*p) for p in pairs})
for tgt in targets:
    val = sp.N(tgt.subs({k: sp.Float(str(v), 40) for k, v in num.items()}), 30)
    print('  residual of relation at 40 digits:', val)

HEADER = """import Mathlib

/-!
# The symmetry of the harmonic volume of `y¹² = x(1 − x)²`, from Stokes on the faces of the dessin

S68, `docs/CS-GKS-TRIPLE.md` §C3c. Generated by `scripts/numerics/zeta12_harmonic_stokes.py --lean`.

Variables (in a field of characteristic zero):
- `z` is a primitive twelfth root of unity (`z⁴ − z² + 1 = 0`), and `√3 = 2z − z³`;
- `B₂, B₃, B₇` are the Beta values `∫₀¹ f_u`;
- `Ixy` are the iterated integrals `∫∫_{s<t} f_x(s) f_y(t)` along `[0, 1]`;
- `Txyz` are the triple ones.

Hypotheses:
- `h0`–`h5`: the iterated integral of each word `xyz` (a permutation of `2, 3, 7`) around the
  boundary of a face is zero, expanded by Chen's deconcatenation. The boundary is a null-homotopic
  loop and the forms are holomorphic. All three faces give these same six identities.
- `h6`–`h8`: the shuffle relations `Ixy + Iyx = BₓB_y`.
- `h9`–`h14`: the shuffle relations `Bₓ I_yz = T_xyz + T_yxz + T_yzx`.

These are the analytic inputs. Lean does the elimination.

* `relation_one`: `(1 + √3) B₇ I₂₃ − 4 B₃ I₇₂ = (√3 − 1) B₂B₃B₇`.
* `relation_two`: `√3 B₂ I₃₇ − 4 B₃ I₇₂ = (√3 − 1) B₂B₃B₇`.

Dividing by `B₂B₃B₇`:
- `R₂₃ − 4R₇₂/(1 + √3) = 2 − √3`;
- `R₃₇ − (4/√3)R₇₂ = 1 − 1/√3`;
- hence `R₃₇ = (1 + 1/√3) R₂₃`.

These are the three readings `(2,3 | 7)`, `(3,7 | 2)`, `(7,2 | 3)` of the one `(3,0)` coordinate of
the Gross–Kudla–Schoen cycle.
-/

namespace TauTrack.Zeta12.HarmonicStokes
"""


# ---- Lean certificate ------------------------------------------------------------------------
if '--lean' in sys.argv:
    z = sp.Symbol('z')
    to_z = {S3: 2 * z - z ** 3, sp.I: z ** 3}
    PHI = z ** 4 - z ** 2 + 1

    def zpoly(e):
        e = sp.expand(sp.expand(e).subs(sp.I, z ** 3).subs(S3, 2 * z - z ** 3))
        e = sp.expand(e)
        # reduce modulo Phi_12 coefficientwise
        P = sp.Poly(e, z)
        return sp.expand(sp.rem(P, sp.Poly(PHI, z)).as_expr())

    def lean(e):
        s = sp.sstr(sp.expand(e)).replace('**', '^')
        return s

    def hyp_lines(used):
        return [f'    ({"" if j in used else "_"}h{j} : {lean(zpoly(h))} = 0)'
                for j, h in enumerate(hyps)]
    out = []
    for t_i, (tgt, cert) in enumerate(zip(targets, certs)):
        tz = zpoly(tgt)
        comb = ' + '.join(f'({lean(zpoly(cert[l]))}) * h{j}' for j, l in enumerate(lam)
                          if sp.simplify(cert[l]) != 0)
        # remainder modulo Phi_12: tgt - sum cert*h is a multiple of PHI after substitution
        resid = sp.expand(tz - sum(zpoly(cert[l]) * zpoly(h) for l, h in zip(lam, hyps)
                                   if sp.simplify(cert[l]) != 0))
        q, r = sp.div(sp.Poly(resid, z), sp.Poly(PHI, z))
        assert r.is_zero
        comb += f' + ({lean(q.as_expr())}) * hz'
        used = {j for j, l in enumerate(lam) if sp.simplify(cert[l]) != 0}
        out.append((tz, comb, used))
    path = 'tau-track/TauTrack/Zeta12/HarmonicStokes.lean'
    with open(path, 'w') as f:
        f.write(HEADER)
        vars_decl = ' '.join(['z'] + [str(B[x]) for x in [2, 3, 7]]
                             + [str(v) for v in vars_])
        for name, (tz, comb, used) in zip(['relation_one', 'relation_two'], out):
            f.write(f'\ntheorem {name} {{K : Type*}} [Field K] [CharZero K] ({vars_decl} : K)\n')
            f.write('    (hz : z^4 - z^2 + 1 = 0)\n')
            f.write('\n'.join(hyp_lines(used)) + ' :\n')
            f.write(f'    {lean(tz)} = 0 := by\n')
            f.write(f'  linear_combination {comb}\n')
        f.write('\nend TauTrack.Zeta12.HarmonicStokes\n')
    print('wrote', path)
