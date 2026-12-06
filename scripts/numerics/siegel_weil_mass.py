"""S46 stage 8: the mass of the genus of E8 + E8 and D16+, and the Siegel-Weil split of the two theta series (exact).

The Siegel mass formula for even unimodular lattices of rank n = 8k [source, S: Conway-Sloane, SPLAG ch. 16]:
  sum over classes 1/|Aut L| = |B_{n/2}|/n * prod_{j=1}^{n/2 - 1} |B_{2j}|/(4j).
In rank 16 there are two classes, E8 + E8 (|Aut| = 2 |W(E8)|^2) and D16+ (|Aut| = |W(D16)| = 2^15 16!). Siegel's
Hauptsatz (Siegel-Weil) [source, S]: for weight k > g + 1, the Siegel Eisenstein series of degree g is the mass-weighted
average of the theta series of the genus, E_8^(g) = w1 Theta_{E8+E8} + w2 Theta_{D16+}, w_i = (1/|Aut L_i|)/mass; so
Theta_{E8+E8} = E + w2 J and Theta_{D16+} = E - w1 J with J = Theta_{E8+E8} - Theta_{D16+}: the Eisenstein part and the
cuspidal part (J is a cusp form in degree 4, S46 stage 3). Since Phi E^(g) = E^(g-1) [source, S] and Phi Theta = Theta
[Lean], the split is compatible with Phi.

Asserts:
A. Bernoulli numbers (exact); the mass in rank 8 is 1/|W(E8)| = 1/696729600 (one class); in rank 16 the mass equals
   1/(2 |W(E8)|^2) + 1/(2^15 16!), and its numerator is 691 (from B_12 = -691/2730).
B. Degree 1: r(norm 2) = 480 and r(norm 4) = 61920 for both lattices (E8 + E8: 2*2160 + 240^2; D16+: 32 + 16 C(16, 4) + 2^15),
   equal to the coefficients 480 sigma_7(1), 480 sigma_7(2) of E_8.
C. Degree 4, at the six root Gram matrices of S46 stage 3 (counts recomputed with schottky_birth.py): the Eisenstein
   coefficients a_E = w1 r1 + w2 r2, and r1 = a_E + w2 a_J, r2 = a_E - w1 a_J, a_J = r1 - r2 (exact); in degrees 1-3 the
   counts agree, so a_E = r1 = r2 there. The weights are w1 = 286/691, w2 = 405/691; every degree-4 Eisenstein
   coefficient computed has denominator exactly 691 (a_J is prime to 691), and a_J is a multiple of 5160960 = 2^10 7!.
"""
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schottky_birth import A1, A2, A3, A4, D4, blocks, count, d16_roots, e8e8_roots, neighbour_table  # noqa: E402


def bernoulli(nmax):
    """B_0..B_nmax (B_1 = -1/2), by the recurrence sum_{k=0}^{m} C(m+1, k) B_k = 0."""
    B = [Fr(1)]
    for mm in range(1, nmax + 1):
        B.append(-sum(math.comb(mm + 1, k) * B[k] for k in range(mm)) / (mm + 1))
    return B


def mass(n):
    B = bernoulli(n)
    out = abs(B[n // 2]) / n
    for j in range(1, n // 2):
        out *= abs(B[2 * j]) / (4 * j)
    return out


W_E8 = 2 ** 14 * 3 ** 5 * 5 ** 2 * 7


def section_A():
    B = bernoulli(14)
    assert B[2] == Fr(1, 6) and B[4] == Fr(-1, 30) and B[12] == Fr(-691, 2730) and B[14] == Fr(7, 6)
    assert W_E8 == 696729600 and mass(8) == Fr(1, W_E8)
    a1, a2 = 2 * W_E8 ** 2, 2 ** 15 * math.factorial(16)
    m16 = mass(16)
    assert m16 == Fr(1, a1) + Fr(1, a2)
    assert m16.numerator == 691
    print(f"A ok: mass(8) = 1/{W_E8} = 1/|W(E8)|; mass(16) = {m16} = 1/(2|W(E8)|^2) + 1/(2^15 16!), numerator 691 "
          f"(B_12 = -691/2730)")
    return Fr(1, a1) / m16, Fr(1, a2) / m16


def section_B():
    n4_e8 = 2160                                    # norm-4 vectors of E8
    e8e8 = 2 * n4_e8 + 240 * 240
    d16 = 2 * 16 + 16 * math.comb(16, 4) + 2 ** 15
    sigma7 = lambda m: sum(d ** 7 for d in range(1, m + 1) if m % d == 0)  # noqa: E731
    assert e8e8 == d16 == 61920 == 480 * sigma7(2) and 480 == 480 * sigma7(1)
    print("B ok: degree 1: r(2) = 480, r(4) = 61920 for both (2*2160 + 240^2 = 32 + 16 C(16,4) + 2^15 = 480 sigma_7(2))")


def section_C(w1, w2):
    R1, R2 = e8e8_roots(), d16_roots()
    T1, T2 = neighbour_table(R1), neighbour_table(R2)
    low = {"A1": A1, "A2": A2, "A1^2": blocks(A1, A1), "A3": A3, "A2+A1": blocks(A2, A1),
           "A1^3": blocks(A1, A1, A1)}
    for name, G in low.items():
        c1, c2 = count(T1, G), count(T2, G)
        assert c1 == c2 == w1 * c1 + w2 * c2
    four = {"D4": D4, "A4": A4, "A3+A1": blocks(A3, A1), "A2+A2": blocks(A2, A2), "A2+A1^2": blocks(A2, A1, A1),
            "A1^4": blocks(A1, A1, A1, A1)}
    rows = []
    for name, G in four.items():
        r1, r2 = count(T1, G), count(T2, G)
        aE, aJ = w1 * r1 + w2 * r2, r1 - r2
        assert r1 == aE + w2 * aJ and r2 == aE - w1 * aJ
        assert aE.denominator == 691 and aJ % 691 != 0 and aJ % 5160960 == 0
        rows.append((name, r1, r2, aE, aJ))
    assert 5160960 == 2 ** 10 * math.factorial(7)
    for name, r1, r2, aE, aJ in rows:
        print(f"C   : G = {name}: a_E = {aE} ({float(aE):.6e}), a_J = {aJ}")
    print(f"C ok: w1 = {w1} ({float(w1):.6f}), w2 = {w2} ({float(w2):.6f}); Theta_E8+E8 = E + w2 J, Theta_D16+ = E - w1 J "
          f"at all six degree-4 root Gram matrices, each a_E with denominator exactly 691; in degrees 1-3 a_E = r1 = r2")


def main():
    w1, w2 = section_A()
    section_B()
    section_C(w1, w2)


if __name__ == "__main__":
    main()
