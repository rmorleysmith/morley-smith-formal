"""ZETA12 BSD lead: the twists of E_i (32a2, y^2 = x^3 - x) and E_rho (27a3, y^2 + y = x^3)
by the four characters 1, chi_-4, chi_-3, chi_12 of Q(zeta_12).

Checks (PARI via cypari2):
  * a_p(E^d) = chi_d(p) a_p(E) for p < 2000, and that the own-CM twist is invisible, so each
    curve has two trace sequences: E_i, y^2 = x^3 - 9x (288);  E_rho, y^2 = x^3 - 16 (432).
  * every twist, all arithmetic (no floating point in any assertion):
      - root number (local, ellrootno) and the 2-descent rank bound (ellrank): rank 0;
      - L(E,1)/omega_1 as an exact rational from modular symbols (msfromell/mseval: linear
        algebra over Q on H^1_c(X_0(N))), nonzero, so the analytic rank is 0;
      - Sha_an = (L/omega_1) * #tors^2 / (n_inf * prod c_p), n_inf = 2 if Delta > 0, exactly 1.
    The modular-symbol normalisation is calibrated once against 11a1 (L/omega_1 = 1/5) and
    against the analytic L(1) of each twist (printed, not asserted).
  * hence rank E(K) = 0 for K = Q, Q(i), Q(sqrt-3), Q(sqrt3), Q(zeta_12), and E(Q(zeta_12))_tors.
Lean: TauTrack/Zeta12/Twists.lean (traces), Rank432.lean, Rank288.lean (ranks over Q).
"""
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)
_ms = pari('(E) -> my(v = msfromell(E, 1)); abs(mseval(v[1], v[2], [0, oo]))')


def lratio(E):
    """L(E,1)/omega_1, exactly, from the plus modular symbol of E at {0, oo}."""
    return Fraction(str(_ms(E)))


assert lratio(pari.ellinit([0, -1, 1, -10, -20])) == Fraction(1, 5)  # 11a1: calibration
curves = {"E_i (32a2)": [0, 0, 0, -1, 0], "E_rho (27a3)": [0, 0, 1, 0, 0]}
chars = {"1": 1, "chi_-4": -4, "chi_-3": -3, "chi_12": 12}
fields = {"Q": ["1"], "Q(i)": ["1", "chi_-4"], "Q(sqrt-3)": ["1", "chi_-3"],
          "Q(sqrt3)": ["1", "chi_12"], "Q(zeta12)": list(chars)}
P = [int(p) for p in pari.primes(300) if int(p) > 3]
for name, a in curves.items():
    E = pari.ellinit(a)
    print("==", name)
    ranks = {}
    ap0 = {p: int(pari.ellap(E, p)) for p in P}
    for cn, d in chars.items():
        Ed = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E, d))))
        for p in P:
            assert int(pari.ellap(Ed, p)) == int(pari.kronecker(d, p)) * ap0[p]
        N = pari.ellglobalred(Ed)[0]
        tam = pari.ellglobalred(Ed)[2]
        rk = pari.ellrank(Ed)
        ratio = lratio(Ed)
        tors = int(pari.elltors(Ed)[0])
        ninf = 2 if Ed.disc() > 0 else 1
        sha = ratio * tors ** 2 / (ninf * int(pari.ellglobalred(Ed)[2]))
        assert int(pari.ellrootno(Ed)) == 1 and ratio != 0
        assert int(rk[0]) == 0 and int(rk[1]) == 0 and sha == 1
        ranks[cn] = 0
        print(f"  {cn:7s} d={d:3d}  [{','.join(str(x) for x in Ed[:5])}]  N={N}  w=+1"
              f"  L/omega_1={ratio}  (analytic {float(pari.ellL1(Ed, 0) / Ed.omega()[0]):.12f})"
              f"  tors={pari.elltors(Ed)[1]}  tam={tam}  Sha_an={sha}")
    for K, rows in fields.items():
        print(f"  rank E({K}) = {sum(ranks[r] for r in rows)}")
    # own CM twist invisible: chi_K(p) a_p = a_p
    own = -4 if "32" in name else -3
    assert all(int(pari.kronecker(own, p)) * ap0[p] == ap0[p] for p in P)
    nf = pari.nfinit(pari.polcyclo(12, "t"))
    print("  E(Q(zeta12))_tors structure:", pari.elltors(pari.ellinit(a, nf))[1])
print("all checks passed")
