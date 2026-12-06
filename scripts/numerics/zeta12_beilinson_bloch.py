"""S68: Beilinson-Bloch for E_i^a x E_rho^b -- signs, the mixed pieces, and Schoen's family.

Odd cohomology of E_i^a x E_rho^b (TauTrack/Zeta12/OddRows.lean) is a sum of
  * single pieces f_{psi^j} (x) chi, j odd (zeta12_psi_central.py: exact central values), and
  * mixed pieces f_{psi_i^j} (x) f_{psi_rho^l}, j + l odd (Rankin-Selberg, degree 4, centre (j+l+2)/2),
    the same on all four rows 1, chi_-4, chi_-3, chi_12 (each twist is absorbed by its own CM form).
This script:
 1. finds every CM form f_{psi^j}, j = 1..6, for both curves (level, weight, character) by exact
    a_p matching: levels 32, 16, 4 (j odd, 2, 0 mod 4) and 27, 27, 9, 27, 27, 3 (j = 1..6);
 2. for the mixed pieces, compares the root number from lfunrootres (with lfuncheckfeq) with the
    local formula of docs/S68-BEILINSON-BLOCH.md section 2:
        j odd:  w = (-1)^max(k1,k2);   j even:  w = -(-1)^max(k1,k2) (-1)^{v_3(N_g)}
    (printed: the root number here is analytic, so it is a cross-check, not an assertion);
 3. Schoen's family: eta(3z)^8 = f_{psi_rho^3} (exact, Sturm bound), the Kohnen plus space
    S^+_{5/2}(36) = <g_1, g_2> with g_1 supported on D = 1 (3), g_2 on D = 2 (3), both lifting to
    eta(3z)^8 (exact), and the list of fundamental D > 0, 3 does not divide D, with c(D) = 0 (exact);
    Waldspurger's proportionality c(D)^2 ~ L(f (x) chi_D, 2) D^{3/2} is printed per class;
 4. prints L'(centre) at the two first forced zeros (rank-one predictions).
"""
import os
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(6 * 10 ** 9)
pari("default(realprecision, 30)")
pari(f'read("{os.path.join(os.path.dirname(os.path.abspath(__file__)), "zeta12_beilinson_bloch.gp")}")')
Ei = pari("ellinit([0,0,0,-1,0])")
Er = pari("ellinit([0,0,1,0,0])")

print("1. CM forms f_{psi^j}: [level, weight, character]")
expect = {("i", 1): 32, ("i", 2): 16, ("i", 3): 32, ("i", 4): 4, ("i", 5): 32, ("i", 6): 16,
          ("rho", 1): 27, ("rho", 2): 27, ("rho", 3): 9, ("rho", 4): 27, ("rho", 5): 27, ("rho", 6): 3}
forms = {}
for nm, E, D in (("i", Ei, -4), ("rho", Er, -3)):
    for j in range(1, 7):
        F = pari("cmform")(E, D, j)
        assert F != 0 and int(F[0]) == expect[nm, j] and int(F[2]) == (D if j % 2 == 0 else 1)
        forms[nm, j] = F
        print(f"   psi_{nm}^{j}: level {F[0]}, weight {F[1]}, character {F[2]}")


def predicted(j, l):
    k1, k2 = j + 1, l + 1
    s = (-1) ** max(k1, k2)
    if j % 2 == 1:
        return s
    v3 = 3 if l % 3 else 2
    return -s * (-1) ** v3


print("2. mixed pieces f_{psi_i^j} (x) f_{psi_rho^l}")
for (j, l) in [(1, 2), (2, 1), (1, 4), (4, 1), (3, 2), (2, 3), (3, 4), (4, 3), (5, 2), (2, 5)]:
    L = pari("tensL")(forms["i", j], forms["rho", l])
    w = pari.lfunrootres(L)[2]
    chk = int(pari.lfuncheckfeq(L))
    c = (j + l + 2) // 2
    extra = ""
    if predicted(j, l) == -1:
        extra = f"  L'({c}) = {float(pari.lfun(L, c, 1)):.12f}"
    else:
        extra = f"  L({c}) = {float(pari.lfun(L, c)):.12f}"
    print(f"   (j,l) = ({j},{l}): formula {predicted(j, l):+d}, lfunrootres {float(pari.real(w)):+.6f}"
          f" (feq 2^{chk}){extra}")
    sys.stdout.flush()

print("3. Schoen's family: eta(3z)^8 and S^+_{5/2}(36)")
pari("f = mffrometaquo([3,8]); E = ellinit([0,0,1,0,0])")
assert all(pari("vector(30, t, my(p = prime(t + 2), a = ellap(E, p)); a^3 - 3*p*a == mfcoefs(f, p)[p+1])"))
assert int(pari("mfdim(mfinit([9,4],0))")) == 1  # S_4(9) = <eta(3z)^8>, so a_p up to Sturm suffice
B = 4000
pari(f"mfh = mfinit([36, 5/2], 1); K = mfkohnenbasis(mfh); C = vector(2, i, mfcoefs(mflinear(mfh, K[,i]), {B}))")
assert pari("matsize(K)[2]") == 2
for i, cls in ((1, 1), (2, 2)):
    assert all(int(pari(f"C[{i}][{n}+1]")) == 0 for n in range(1, B) if n % 3 != cls)
    t = 1 if cls == 1 else 5
    sh = pari(f"mfcoefs(mfshimura(mfh, mflinear(mfh, K[,{i}]), {t})[2], 20)")
    lam = sh[1]
    assert lam != 0 and all(sh[n] == lam * pari("mfcoefs(f, 20)")[n] for n in range(21))
    print(f"   g_{i}: supported on n = {cls} mod 3, Shimura lift (t = {t}) = {lam} * eta(3z)^8")
zeros, ratios = [], {1: set(), 2: set()}
pari("Lf = lfunmf(mfinit([9,4],0), f)")
for D in range(2, B):
    if D % 3 == 0 or not int(pari.isfundamental(D)):
        continue
    cls = 1 if D % 3 == 1 else 2
    c = int(pari(f"C[{cls}][{D}+1]"))
    if c == 0:
        zeros.append(D)
    elif D < 120:
        ratios[cls].add(round(float(c ** 2 / (pari(f"lfun(lfuntwist(Lf, {D}), 2)") * D ** 1.5)), 9))
assert zeros == [172, 524, 1292, 1564, 1793, 3016]
print(f"   c(D) = 0 for fundamental D < {B}, 3 not dividing D: {zeros}")
print(f"   Waldspurger ratio c(D)^2 / (L(f x chi_D, 2) D^1.5) by class (printed): {dict(ratios)}")
for D in zeros[:3]:
    print(f"   D = {D}: L''(f x chi_D, 2) = {float(pari(f'lfun(lfuntwist(Lf, {D}), 2, 2)')):.10f}")
print(f"4. first single forced zero: eta(3z)^8 (x) chi_-4: L'(2) = "
      f"{float(pari('lfun(lfuntwist(Lf, -4), 2, 1)')):.12f}")
print("all exact checks passed")
