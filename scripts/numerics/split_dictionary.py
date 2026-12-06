"""S46 stage 4: the Fourier dictionary of the split and the pinch, and the order of J in the coupling Z12.

A. (exact, E8 in degree 2) The coefficient of Theta_E8^(2) at the Gram matrix (a r; r b) is N(a, b, r) = #{(u, v) in E8^2 :
   |u|^2 = a, |v|^2 = b, <u, v> = r}. The split forgets r: sum_r N(a, b, r) = N(a) N(b) (Theta^(2)(diag(t, t')) =
   Theta(t) Theta(t')). The pinch keeps b = 0: N(a, 0, 0) = N(a) (Phi Theta^(2) = Theta^(1)). Checked for a, b in {2, 4}
   (240 and 2160 vectors), and the distribution of r is recorded.
B. (double precision, S44's theta constants) The order to which the Schottky form J switches on in the coupling: at a
   product point P (J(P) = 0) and a real coupling direction C (Im unchanged), f(eps) = J(P + eps C)/Theta_E8(P)^2, split
   into even and odd parts in eps, orders from successive halvings eps = 0.32, 0.16, 0.08, 0.04.
   - 3 + 1 and 2 + 2: f is even (the reflection diag(1, -1) of the blocks fixes P and reverses C) and of order 4; at
     2 + 2 the eps^4 coefficient is kappa (det C12)^2 (four directions, constant to 1%), and a singular coupling block
     (det C12 = 0) gives order 6;
   - 2 + 1 + 1 (all three blocks coupled): even part of order 6, odd part of order 7;
   - 1 + 1 + 1 + 1 (E_i^4, and a non-CM product), all six couplings: even part of order 8, odd part of order 9;
   - control: E_i^4 with only factors 1 and 2 coupled stays a block sum of genus <= 2 pieces: J = 0.
   So in every case tested J switches on at order 2r in the coupling, r the number of blocks, for a coupling that joins
   the blocks non-degenerately [script]. Reading [hand]: the
   order-k Taylor term of a theta series in the coupling is a sum over cross inner products between the blocks; J sees a
   term only if it involves four lattice vectors jointly (degree <= 3 data agree, J^(3) = 0); a block of genus g_i supplies
   at most g_i vectors, and each block can only be reached through couplings, which come in pairs (u_i . v_j)^2 at the
   lowest order that survives the symmetry u -> -u; this is a heuristic, not a proof, and the rule is an observation.
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schottky_theta import blockdiag, e8_vectors, f4_f8, point, R_for, schottky  # noqa: E402


def section_A():
    V = e8_vectors(4)
    by_norm = {}
    for v in V:
        nv = sum(t * t for t in v) // 4
        by_norm.setdefault(nv, []).append(v)
    assert len(by_norm[2]) == 240 and len(by_norm[4]) == 2160
    for a in (2, 4):
        for b in (2, 4):
            dist = {}
            for u in by_norm[a]:
                for v in by_norm[b]:
                    r = sum(x * y for x, y in zip(u, v))
                    assert r % 4 == 0
                    dist[r // 4] = dist.get(r // 4, 0) + 1
            assert sum(dist.values()) == len(by_norm[a]) * len(by_norm[b])
            print(f"A ok: a = {a}, b = {b}: sum_r N = {len(by_norm[a])} x {len(by_norm[b])}; "
                  f"N(r) = {dict(sorted(dist.items()))}")
    # the pinch: b = 0 means v = 0, so N(a, 0, 0) = N(a)
    for a in (2, 4):
        assert sum(1 for u in by_norm[a] for v in [(0,) * 8]) == len(by_norm[a])
    print("A ok: the pinch keeps b = 0: N(a, 0, 0) = N(a) (only v = 0 has norm 0)")


def add(P, C, e):
    return [[P[i][j] + e * C[i][j] for j in range(len(P))] for i in range(len(P))]


def order_profile(P, C, R, eps_list):
    _, f4sq = schottky(P, R)
    out = []
    for e in eps_list:
        Jp, _ = schottky(add(P, C, e), R)
        Jm, _ = schottky(add(P, C, -e), R)
        out.append((e, Jp / f4sq, Jm / f4sq))
    return out


def even_odd_orders(P, C, R, eps):
    """Orders of the even and odd parts of f(eps) = J(P + eps C)/Theta_E8(P)^2, from successive halvings of eps."""
    prof = order_profile(P, C, R, eps)
    ev = [((fp + fm) / 2, (fp - fm) / 2) for _, fp, fm in prof]
    oe = [math.log2(abs(ev[k][0] / ev[k + 1][0])) for k in range(len(ev) - 1)]
    oo = [math.log2(abs(ev[k][1] / ev[k + 1][1])) if abs(ev[k + 1][1]) > 1e-14 else None
          for k in range(len(ev) - 1)]
    return ev, oe, oo


def couplings(pairs, seed):
    r = random.Random(seed)
    C = [[0.0] * 4 for _ in range(4)]
    for i, j in pairs:
        C[i][j] = C[j][i] = r.uniform(-1, 1)
    return C


def diag1(*taus):
    return [[taus[i] if i == j else 0j for j in range(4)] for i in range(4)]


def section_B():
    eps = [0.32, 0.16, 0.08, 0.04]
    cases = []
    # genus 3 + 1, coupling between the two blocks (even in eps: the reflection diag(1, 1, 1, -1))
    P = blockdiag(point(3, 1.0, 0.2, 11), [[complex(0.17, 1.0)]])
    cases.append(("3 + 1", P, couplings([(0, 3), (1, 3), (2, 3)], 1), R_for(0.8), 4, True))
    # genus 2 + 2, coupling between the blocks (even: diag(1, 1, -1, -1))
    P = blockdiag(point(2, 1.0, 0.2, 21), point(2, 1.1, 0.1, 22))
    C22 = [[0.0] * 4 for _ in range(4)]
    for i, j, c in ((0, 2, 0.6), (0, 3, -0.3), (1, 2, 0.4), (1, 3, 0.5)):      # det C12 = 0.42
        C22[i][j] = C22[j][i] = c
    cases.append(("2 + 2", P, C22, R_for(0.8), 4, True))
    # genus 2 + 1 + 1, all three blocks coupled
    P = blockdiag(blockdiag(point(2, 1.0, 0.2, 31), [[complex(0.12, 1.05)]]), [[complex(-0.31, 0.97)]])
    cases.append(("2 + 1 + 1", P, couplings([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 7), R_for(0.8), 6, False))
    # four elliptic curves: E_i^4 and a non-CM product, all six couplings
    all6 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    cases.append(("E_i^4", diag1(1j, 1j, 1j, 1j), couplings(all6, 5), R_for(1.0), 8, False))
    P = diag1(complex(0.1, 1.1), complex(-0.3, 0.95), complex(0.27, 1.3), complex(0.44, 1.05))
    cases.append(("1 + 1 + 1 + 1", P, couplings(all6, 5), R_for(0.95), 8, False))
    for name, P, C, R, k, even in cases:
        J0, f4sq = schottky(P, R)
        assert abs(J0) < 1e-12 * abs(f4sq), name
        ev, oe, oo = even_odd_orders(P, C, R, eps)
        assert abs(oe[-1] - k) < 0.25, (name, oe)
        if even:
            assert all(abs(b) < 1e-12 for _, b in ev), (name, ev)
            odd = "zero (even in eps)"
        else:
            assert oo[-1] is not None and abs(oo[-1] - (k + 1)) < 0.25, (name, oo)
            odd = f"order {oo[-1]:.2f} -> {k + 1}"
        print(f"B ok ({name}): even part order estimates "
              f"{[f'{o:.2f}' for o in oe]} -> {k}; odd part {odd}")
    # 2 + 2: the order-4 coefficient is kappa (det C12)^2; it vanishes for a singular coupling block (then order 6)
    P = blockdiag(point(2, 1.0, 0.2, 21), point(2, 1.1, 0.1, 22))
    R = R_for(0.8)
    ratios = []
    for (a, b, c, d) in ((0.6, -0.3, 0.4, 0.5), (1, 0, 0, 1), (0.5, 0.2, 0.1, 0.8), (0.3, 0.9, -0.7, 0.2)):
        Cm = [[0.0] * 4 for _ in range(4)]
        Cm[0][2] = Cm[2][0] = a; Cm[0][3] = Cm[3][0] = b; Cm[1][2] = Cm[2][1] = c; Cm[1][3] = Cm[3][1] = d
        ev, oe, _ = even_odd_orders(P, Cm, R, [0.04, 0.02, 0.01])
        ratios.append(abs(ev[-1][0]) / 0.01 ** 4 / (a * d - b * c) ** 2)
    assert max(ratios) / min(ratios) < 1.01, ratios
    for (a, b, c, d) in ((1, 0, 0, 0), (1, 1, 1, 1)):
        Cm = [[0.0] * 4 for _ in range(4)]
        Cm[0][2] = Cm[2][0] = a; Cm[0][3] = Cm[3][0] = b; Cm[1][2] = Cm[2][1] = c; Cm[1][3] = Cm[3][1] = d
        _, oe, _ = even_odd_orders(P, Cm, R, [0.08, 0.04, 0.02])
        assert abs(oe[-1] - 6) < 0.25, oe
    print(f"B ok (2 + 2): eps^4 coefficient / (det C12)^2 = {[f'{r:.4f}' for r in ratios]} (constant to 1%); "
          f"det C12 = 0 gives order 6")
    # control: E_i^4 with only factors 1, 2 coupled: blocks of genus 2, 1, 1 with no coupling between them, J = 0
    P = diag1(1j, 1j, 1j, 1j)
    C = couplings([(0, 1)], 3)
    prof = order_profile(P, C, R_for(1.0), eps)
    assert all(abs(fp) < 1e-12 and abs(fm) < 1e-12 for _, fp, fm in prof), prof
    print("B ok (control: E_i^4 with factors 1-2 coupled only): J/Theta^2 < 1e-12 for every eps")
    print("B   : in every case J switches on at order 2r in the coupling, r the number of blocks (4, 4, 6, 8, 8)")


def main():
    section_A()
    section_B()


if __name__ == "__main__":
    main()
