"""S68 C3: the harmonic volume (Abel-Jacobi image of the Gross-Kudla-Schoen / Ceresa cycle) of the
cyclic Fermat quotients C^N_{a,b}: y^N = x^a (1-x)^b, above all C12 = C^12_{1,2} (genus 4).

Set-up (docs/CS-GKS-TRIPLE.md, section C3).
- Base point e: the point over x = 0 (totally ramified, fixed by sigma: y -> zeta y).
- Holomorphic eigenforms: for u with <ua/N> + <ub/N> + <uc/N> = 1 (c = -a-b),
  eta_u = x^{<ua/N>-1} (1-x)^{<ub/N>-1} dx, so sigma^* eta_u = zeta^u eta_u. On the lift of [0,1] to
  sheet k, eta_u = zeta^{uk} f_u(x) dx with f_u > 0.
- Loops: the lifts of [0,1] form the dessin, which carries H_1(C). With d = gcd(b, N), sheets
  k, k+d end at the same point over x = 1, and kappa = path_0 . path_d^{-1} generates H_1 over
  Z[sigma] (up to finite index).
- For holomorphic u, v the iterated integral F(gamma) = int_gamma eta_u eta_v is a homomorphism
  pi_1 -> C / Lambda_uv (Chen: products and inverses add products of periods), with
  F(sigma gamma) = zeta^{u+v} F(gamma).
  - If w = -(u+v) is not a character of H^1, then zeta^{u+v} is not an eigenvalue of sigma on H_1.
    Hence F(kappa)/(periods) lies in Q(zeta_N): the pair is *forced*.
  - If w is a character of H^1 and w differs from u and v, then F is the coordinate of the cycle in
    the triple {u, v, w} (Darmon-Rotger-Sols / Harris-Pulte: AJ(eta_w (x) eta_u (x) eta_v)
    = F(PD eta_w)).
- With B_u = int_0^1 f_u and I_uv = int_{0<s<t<1} f_u(s) f_v(t) ds dt, Chen's formulas give
  F(kappa) = (1 - zeta^{(u+v)d}) I_uv + (zeta^{(u+v)d} - zeta^{vd}) B_u B_v and
  periods (1 - zeta^{ud})(1 - zeta^{vd}) B_u B_v. So everything is decided by the real number
      R_uv = I_uv / (B_u B_v).
- The test.
  - R_uv must lie in Q(zeta_N) ∩ R for every forced pair.
  - For a P pair, R_uv not in Q(zeta_N) means the point of J(P) is not torsion. If P is
    irreducible with a (3,0) part (S68: one Galois orbit, distinct Hodge weights), algebraically
    trivial cycles map to 0 in J(P). The cycle is then non-torsion modulo algebraic equivalence.
  - This has the shape of Otsubo's criterion for F_N (arXiv:1003.0357, Thm 1.1).
- I_uv is Tadokoro's 3F2 (arXiv:0710.5209, Prop. 3.7):
  I_uv = B(A_u + A_v, B_v)/A_u * 3F2(A_u, 1 - B_u, A_u + A_v; 1 + A_u, A_u + A_v + B_v; 1),
  with f_u = x^{A_u - 1}(1-x)^{B_u - 1}.

Exact parts (characters, Hodge types, the classification of pairs) are asserted. The R values and
the PSLQ relations are floating point, printed and not asserted.

Run: python3 scripts/numerics/zeta12_harmonic_volume.py [dps]
"""
import sys
from fractions import Fraction as Fr
from math import gcd

import mpmath as mp

DPS = int(sys.argv[1]) if len(sys.argv) > 1 else 60
mp.mp.dps = DPS


def curve(N, a, b):
    c = -a - b
    fr = lambda k: Fr(k % N, N)
    chars = [u for u in range(1, N) if (u * a) % N and (u * b) % N and (u * c) % N]
    hol = [u for u in chars if fr(u * a) + fr(u * b) + fr(u * c) == 1]
    AB = {u: (fr(u * a), fr(u * b)) for u in hol}
    pairs = []
    for i, u in enumerate(hol):
        for v in hol[i + 1:]:
            w = (-(u + v)) % N
            if w not in chars:
                kind = 'forced'
            elif w in (u, v):
                kind = 'repeat'          # {u, v, v}: zero in the exterior cube
            else:
                kind = '(3,0)' if w in hol else '(2,1)'
            pairs.append((u, v, w, kind))
    return chars, hol, AB, pairs


def q(F):
    return mp.mpf(F.numerator) / F.denominator


def R(AB, u, v):
    Au, Bu = map(q, AB[u])
    Av, Bv = map(q, AB[v])
    I = mp.beta(Au + Av, Bv) / Au * mp.hyp3f2(Au, 1 - Bu, Au + Av, 1 + Au, Au + Av + Bv, 1)
    return I / (mp.beta(Au, Bu) * mp.beta(Av, Bv))


def real_cyclotomic_basis(N):
    phi = sum(1 for k in range(1, N) if gcd(k, N) == 1)
    return [mp.mpf(1)] + [2 * mp.cos(2 * mp.pi * k / N) for k in range(1, phi // 2)]


# ---- exact checks ---------------------------------------------------------------------------
chars, hol, AB, pairs = curve(12, 1, 2)
assert chars == [1, 2, 3, 5, 7, 9, 10, 11] and hol == [1, 2, 3, 7]
assert [(u, v, k) for (u, v, w, k) in pairs] == [
    (1, 2, '(2,1)'), (1, 3, 'forced'), (1, 7, 'forced'),
    (2, 3, '(3,0)'), (2, 7, '(3,0)'), (3, 7, '(3,0)')]
# the P pairs complete to the invariant triples {1,2,9} and {2,3,7} (Lean: pPairs_complete)
assert {frozenset((u, v, w)) for (u, v, w, k) in pairs if k[0] == '('} == {
    frozenset({1, 2, 9}), frozenset({2, 3, 7})}
# no Moebius map lifts: the only unit permuting the exponents (1, 2, 9) is 1 (no_moebius_one_two)
assert [t for t in (1, 5, 7, 11) if sorted(t * e % 12 for e in (1, 2, 9)) == [1, 2, 9]] == [1]
# Picard curve: no P pair, only the repeat {2,5,5} (Lean: pPairs_one_three)
assert [k for (*_, k) in curve(12, 1, 3)[3]] == ['forced', 'forced', 'repeat']
# hyperelliptic C^12_{1,1}: every integrand is symmetric under x -> 1-x (the palindrome)
assert all(A == B for (A, B) in curve(12, 1, 1)[2].values())
print('exact checks: OK')

# ---- numerics (printed, not asserted) -------------------------------------------------------
CURVES = [((12, 1, 2), 'C12, the target'),
          ((12, 1, 1), 'hyperelliptic: palindrome, torsion'),
          ((12, 1, 3), 'Picard curve: torsion (Laga-Shnidman)'),
          ((12, 1, 4), "Schoen's family, psi_rho^3 type"),
          ((7, 1, 2), 'Klein quartic: non-torsion (Kimura)')]

for (N, a, b), label in CURVES:
    chars, hol, AB, pairs = curve(N, a, b)
    basis = real_cyclotomic_basis(N)
    print(f'\nC^{N}_{{{a},{b}}}  ({label})  hol = {hol}')
    for (u, v, w, kind) in pairs:
        r = R(AB, u, v)
        rel = mp.pslq([r] + basis, maxcoeff=10**8, maxsteps=10**6)
        print(f'  ({u},{v}) w={w:2d} {kind:7s} R = {mp.nstr(r, 25):28s} '
              f'relation over Q(zeta_{N})^+ (coeffs <= 1e8): {rel}')

# symmetry: the three (3,0) pairs of C12 compute one Abel-Jacobi coordinate, so their R values are
# affinely related over Q(sqrt 3); the (2,1) value is a different coordinate.
chars, hol, AB, pairs = curve(12, 1, 2)
s3 = mp.sqrt(3)
R23, R27, R37, R12 = (R(AB, *p) for p in [(2, 3), (2, 7), (3, 7), (1, 2)])
print('\nC12 symmetry (PSLQ on [x, sqrt3 x, y, sqrt3 y, 1, sqrt3]):')
for name, (x, y) in {'R27 ~ R23': (R27, R23), 'R37 ~ R23': (R37, R23),
                     'R12 ~ R23': (R12, R23)}.items():
    print(f'  {name}: {mp.pslq([x, s3 * x, y, s3 * y, 1, s3], maxcoeff=10**6, maxsteps=10**6)}')
print(f'  residual R37 - (1 + 1/sqrt3) R23 = {mp.nstr(R37 - (1 + 1 / s3) * R23, 3)}')
print(f'  residual (2+2sqrt3) R27 + (2+sqrt3) R23 - (3+2sqrt3) = '
      f'{mp.nstr((2 + 2 * s3) * R27 + (2 + s3) * R23 - (3 + 2 * s3), 3)}')
print('\nC12 membership in Q(sqrt 3) with coefficients up to 1e15:')
for name, x in {'R23': R23, 'R12': R12}.items():
    print(f'  {name} = {mp.nstr(x, DPS - 5)}: {mp.pslq([x, 1, s3], maxcoeff=10**15, maxsteps=10**7)}')
