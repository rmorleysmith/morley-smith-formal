"""S44 stage 7: after four. The genus-5 Schottky-type form on a hyperelliptic Jacobian and on products.

Genus 5, C: y^2 = prod_{j=1}^{11} (x - e_j), eleven real branch points and infinity; the machinery of
genus4_jacobian.py with g = 5 (segment periods with the singularities removed, intersection signs decided by Riemann's
first bilinear relation, integer symplectic reduction), then Siegel reduction (weil_jacobian.py) before the theta sums.

Asserts:
A. The uniform tridiagonal intersection form satisfies Riemann's first relation (residual < 1e-12) and every single
   sign flip breaks it (> 1e-3); Z = Z^T to 1e-12; Im Z > 0 for one orientation.
B. Hyperelliptic: 66 of the 528 even theta constants vanish (528 - C(11, 5) = 66) [memory: Thomae, Mumford], the next
   is > 1e-3 of the largest.
C. J^(5) = Theta_{E8}^2 - Theta_{D16+} in genus 5 vanishes on this hyperelliptic Jacobian: |J| / |f4^2| < 1e-11
   (Grushevsky-Salvati Manni: the form vanishes on hyperelliptic Jacobians in every genus, and on M_5 exactly along the
   trigonal divisor, which contains them).
D. Products: J^(5)(diag(tau, Z4)) = E8(tau) J^(4)(Z4) vanishes when Z4 is a genus-4 Jacobian (stage 4's curve 1,
   < 1e-11) and not when Z4 is a coupled non-Jacobian point (> 1e-7).
"""
import itertools
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from genus4_jacobian import seg_period, tridiag, symplectic_basis, cinv, chol_ok, lam_min, period_matrix  # noqa
from schottky_theta import theta_consts, f4_f8, R_for, point, blockdiag                                  # noqa
from weil_jacobian import reduce_siegel                                                                   # noqa


def residual(P, K, g):
    Ki = cinv(K)
    n = len(K)
    return max(abs(sum(P[a][i] * Ki[i][j] * P[b][j] for i in range(n) for j in range(n)))
               for a in range(g) for b in range(g))


def hyperelliptic_Z(e):
    g = (len(e) - 1) // 2
    P = [[seg_period(e, j, k) for j in range(2 * g)] for k in range(g)]
    uni = (1,) * (2 * g - 1)
    r0 = residual(P, tridiag(uni), g)
    assert r0 < 1e-12, r0
    flips = []
    for t in range(2 * g - 1):
        s = list(uni)
        s[t] = -1
        flips.append(residual(P, tridiag(tuple(s)), g))
    assert min(flips) > 1e-3, flips
    found = []
    for sgn in (1, -1):
        A, B = symplectic_basis(tridiag((sgn,) * (2 * g - 1)))
        OA = [[sum(a[j] * P[k][j] for j in range(2 * g)) for a in A] for k in range(g)]
        OB = [[sum(b[j] * P[k][j] for j in range(2 * g)) for b in B] for k in range(g)]
        OAi = cinv(OA)
        Z = [[sum(OAi[i][k] * OB[k][j] for k in range(g)) for j in range(g)] for i in range(g)]
        assert max(abs(Z[i][j] - Z[j][i]) for i in range(g) for j in range(g)) < 1e-12
        Z = [[(Z[i][j] + Z[j][i]) / 2 for j in range(g)] for i in range(g)]
        if chol_ok([[Z[i][j].imag for j in range(g)] for i in range(g)]):
            found.append(Z)
    assert len(found) == 1
    return found[0], r0, min(flips)


def ratio(Z):
    g = len(Z)
    R = R_for(0.95 * lam_min([[Z[i][j].imag for j in range(g)] for i in range(g)]))
    th = theta_consts(Z, R)
    mx = max(abs(t) for t in th.values())
    mags = sorted(abs(t) / mx for t in th.values())
    s8 = sum(t ** 8 for t in th.values()) / 2 ** g
    s16 = sum(t ** 16 for t in th.values()) / 2 ** g
    return abs(s8 * s8 - s16) / abs(s8 * s8), mags, R


if __name__ == "__main__":
    e5 = [-4.2, -3.3, -2.5, -1.6, -0.8, 0.1, 0.9, 1.8, 2.6, 3.5, 4.4]
    Z5, r0, fl = hyperelliptic_Z(e5)
    lam0 = lam_min([[Z5[i][j].imag for j in range(5)] for i in range(5)])
    Z5r = reduce_siegel(Z5)
    if lam_min([[Z5r[i][j].imag for j in range(5)] for i in range(5)]) < lam0:
        Z5r = Z5                                         # keep the better-conditioned of the two (ratio invariant)
    rat, mags, R = ratio(Z5r)
    nv = sum(1 for x in mags if x < 1e-12)
    assert len(mags) == 528 and nv == 66 and mags[66] > 1e-3, (nv, mags[60:70])
    assert rat < 1e-11, rat
    print(f"A. genus 5: Riemann residual {r0:.1e}, single flips >= {fl:.2f}; lam_min {lam0:.3f} -> "
          f"{lam_min([[Z5r[i][j].imag for j in range(5)] for i in range(5)]):.3f} after reduction, R = {R}")
    print(f"B. {nv} of 528 even theta constants vanish (next {mags[66]:.2e})")
    print(f"C. J^(5) on the hyperelliptic Jacobian: |J|/|f4^2| = {rat:.1e}")
    # D
    _, _, Z4 = period_matrix([-3.1, -2.2, -1.4, -0.3, 0.5, 1.2, 2.6, 3.3, 4.7])
    tau = [[0.1 + 1.1j]]
    rj, _, _ = ratio(blockdiag(tau, Z4))
    Z4n = point(4, 0.9, 0.15, 401)
    rn, _, _ = ratio(blockdiag(tau, Z4n))
    assert rj < 1e-11 and rn > 1e-7, (rj, rn)
    print(f"D. J^(5)(diag(tau, Z4)): {rj:.1e} with Z4 a genus-4 Jacobian; {rn:.2e} with Z4 a coupled non-Jacobian point")
    print("all assertions passed")
