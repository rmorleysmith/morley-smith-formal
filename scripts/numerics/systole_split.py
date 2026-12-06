"""S45 stage 5(b): the two pinches in higher genus, seen by the Schottky form J = f4^2 - f8 (S44 stage 2's code).

The separating pinch lands on block sums diag(Z_A, Z_B) (products of abelian varieties; the fact called "the
split": theta sees only the blocks). The non-separating pinch sends one diagonal entry to i*infinity (Siegel's Phi
operator, the cusp of A_g). Points are S44's `point(g, c, d, seed)` (random real parts, Im Z = c 1 + d (ones - 1)):
random period matrices, not Jacobians.

Asserts:
A. (Separating: the split.) |J|/|f4^2| < 1e-12 on every block sum whose blocks all have genus <= 3: 1+1+1+1, 1+3, 2+2
   (genus 4), 3+2, 2+2+1 (genus 5); and > 1e-6 at generic coupled points of genus 4 and 5 (Im Z = 0.9 1 + 0.25 (ones - 1)).
   With a genus-4 block the ratio J/f4^2 is that block's own, to 1e-9 relative: 4+1 at two values of tau (the Lean
   theorem schottkyForm_div_fromBlocks); and J(diag(Z4, tau)) = J(Z4) E4(tau)^2 to 1e-9 relative
   (schottkyForm_E8_D16_fromBlocks_one), with E4(tau) = f4 in genus 1.
   Failures recorded: (1) generic points at Im 1.2 and 1.5 failed the "non-zero" test at genus 5 (J/f4^2 = 5e-7): J is a
   cusp form, exponentially small high up (see C); (2) genus 6 is not asserted here: with one uniform truncation
   radius a genus-6 point with a low block costs about 64 * 11^6 Gaussian terms (about 20 minutes in pure Python), and
   a first run was stopped. The cases 3+3, 4+2, 5+1, 4+1+1 in genus 6 were evaluated separately (unasserted;
   docs/batches/S45-progress.md); the Lean theorems cover every genus.
B. (The hexagonal torus.) At tau = rho, f4 = E4(rho) vanishes (< 1e-12), so J(diag(Z4, rho)) and f4(diag(Z4, rho))
   are both < 1e-10 times their values at diag(Z4, i) (schottkyForm_E8_D16_fromBlocks_rho,
   siegelTheta_E8_fromBlocks_rho): every product A x E_rho is in the zero set of J. At i, E4(i) = 1.4558... != 0 and the
   ratio is the genus-4 one.
C. (Non-separating: the Phi operator.) Z_t = [[Z3, b], [b^T, i t]] with Z3 a generic genus-3 point and a real coupling
   b: as t grows, J/f4^2 -> 0 like e^{-2 pi t} (successive ratios for steps of 1/2 between 0.03 and 0.06, e^{-pi} = 0.0432;
   t = 2, ..., 3.5, where J/f4^2 ~ 1e-12, above the 1e-15 floor; from t = 1 to 1.5 the ratio is 0.093, the higher
   Fourier-Jacobi terms e^{-4 pi t} still counting), and f4(Z_t) -> f4(Z3) (genus 3) to 1e-6 at t = 3.5:
   Phi(Theta^(4)) = Theta^(3), so Phi J^(4) = J^(3) = 0, i.e. J is a cusp form, vanishing at the cusp where the
   non-separating pinch lands. The rate is the first Fourier-Jacobi coefficient: J is periodic in Z44 with period 1,
   so it expands in e^{2 pi i Z44}. A first run expected e^{-pi t} (the half-integer periods of the individual theta
   constants) and failed: the observed ratio per unit step was 0.00187 = e^{-2 pi}.
Double precision; truncation as in S44 (tail below e^{-40} relative).
"""
import cmath
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schottky_theta import f4_f8, schottky, point, R_for, blockdiag  # noqa: E402


def lam_of(c, d):
    return c - d


def ratio(Z, lam):
    J, f42 = schottky(Z, R_for(lam))
    return abs(J) / abs(f42), J, f42


def m1(tau):
    return [[tau]]


def main():
    S3 = math.sqrt(3)
    rho, ii = complex(-0.5, S3 / 2), 1j

    # A. separating pinch: block sums
    Z1s = [point(1, 1.1, 0.0, s) for s in (11, 12, 13, 14)]
    Z2, Z2b = point(2, 1.2, 0.3, 21), point(2, 1.3, 0.2, 22)
    Z3, Z3b = point(3, 1.2, 0.3, 31), point(3, 1.4, 0.2, 32)
    Z4 = point(4, 0.9, 0.25, 41)
    Z5 = point(5, 0.9, 0.25, 51)
    lam_small = 0.65  # the smallest Im-eigenvalue of any block below
    sums_zero = {
        "1+1+1+1": blockdiag(blockdiag(Z1s[0], Z1s[1]), blockdiag(Z1s[2], Z1s[3])),
        "1+3": blockdiag(Z1s[0], Z3),
        "2+2": blockdiag(Z2, Z2b),
        "3+2": blockdiag(Z3, Z2),
        "2+2+1": blockdiag(blockdiag(Z2, Z2b), Z1s[0]),
    }
    for name, Z in sums_zero.items():
        r, _, _ = ratio(Z, lam_small)
        assert r < 1e-12, (name, r)
        print(f"  {name:8s} g={len(Z)}  |J|/|f4^2| = {r:.3e}")
    r4, J4, _ = ratio(Z4, 0.65)
    r5, J5, _ = ratio(Z5, 0.65)
    assert r4 > 1e-6 and r5 > 1e-6
    print(f"  generic  g=4  {r4:.6e}    generic g=5  {r5:.6e}")
    for name, Z, ref in (("4+1", blockdiag(Z4, Z1s[1]), r4), ("4+1'", blockdiag(Z4, Z1s[2]), r4)):
        r, _, _ = ratio(Z, lam_small)
        assert abs(r / ref - 1) < 1e-9, (name, r, ref)
        print(f"  {name:8s} g={len(Z)}  |J|/|f4^2| = {r:.6e}  (the genus-4 block's value)")
    tau = Z1s[1][0][0]
    e4tau, _ = f4_f8(m1(tau), R_for(tau.imag))
    _, J41, _ = ratio(blockdiag(Z4, m1(tau)), lam_small)
    assert abs(J41 / (J4 * e4tau ** 2) - 1) < 1e-9
    print("A ok: J = 0 on sums of blocks of genus <= 3; a genus-4 block keeps its own J/f4^2; J(Z4 + tau) = J(Z4) E4(tau)^2")

    # B. the hexagonal torus
    e4rho, _ = f4_f8(m1(rho), R_for(rho.imag))
    e4i, _ = f4_f8(m1(ii), R_for(1.0))
    assert abs(e4rho) < 1e-12 and abs(e4i - 1.4558) < 1e-4
    Jr, f42r = schottky(blockdiag(Z4, m1(rho)), R_for(0.65))
    Ji, f42i = schottky(blockdiag(Z4, m1(ii)), R_for(0.65))
    assert abs(Jr) < 1e-10 * abs(Ji) and abs(f42r) < 1e-10 * abs(f42i)
    assert abs(abs(Ji) / abs(f42i) / r4 - 1) < 1e-9
    print(f"B ok: E4(rho) = {abs(e4rho):.1e}, E4(i) = {e4i.real:.6f}; |J(Z4+rho)| = {abs(Jr):.1e} vs |J(Z4+i)| = {abs(Ji):.3e}")

    # C. the Phi operator
    b = [0.3, -0.2, 0.1]
    _, f4_3 = (None, f4_f8(Z3, R_for(0.9))[0])
    prev = None
    for t in (2.0, 2.5, 3.0, 3.5):
        Zt = [row[:] + [complex(b[k], 0)] for k, row in enumerate(Z3)] + [[complex(x, 0) for x in b] + [complex(0, t)]]
        r, J, f42 = ratio(Zt, 0.9)
        if prev is not None:
            assert 0.03 < r / prev < 0.06, (t, r / prev)  # e^{-2 pi * 0.5} = e^{-pi} = 0.0432
        prev = r
        print(f"  t = {t:.1f}: |J|/|f4^2| = {r:.3e}")
    f4t = f4_f8(Zt, R_for(0.9))[0]
    assert abs(f4t / f4_3 - 1) < 1e-6
    print("C ok: along Z44 = i t the Schottky form dies like e^{-2 pi t} and f4 -> its genus-3 value: Phi J = 0, a cusp form")


if __name__ == "__main__":
    main()
