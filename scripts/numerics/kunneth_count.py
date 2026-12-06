"""S42 stage 9(d): Hodge-number bookkeeping for H^4(X x X), X the Fermat quartic.

X is a K3 surface with Picard number 20: H^2(X, Q) = NS + T, NS of rank 20 and type (1,1), T of rank 2
and type (2,0) + (0,2) with complex multiplication by Z[i] (stages 7 and 9(c)). Exact integer arithmetic.

Asserts:
A. The Hodge diamond of X and, by Kunneth, the Hodge numbers of H^4(X x X):
   h^{4,0} = 1, h^{3,1} = 40, h^{2,2} = 404, h^{1,3} = 40, h^{0,4} = 1; total b_4 = 486.
B. The four Kunneth pieces of the Lean model (FermatVarieties/KunnethCount.lean) with their ranks and types:
   H^0 (x) H^4 + H^4 (x) H^0: 2, all (2,2); NS (x) NS: 400, all (2,2);
   NS (x) T + T (x) NS: 80 = 40 (3,1) + 40 (1,3); T (x) T: 4 = (4,0) + 2 (2,2) + (0,4).
   Their sum reproduces A type by type.
C. Hodge classes per piece (proved in Lean): 2, 400, 0, 2; total 404 = h^{2,2}: every (2,2) direction
   of X x X is spanned by rational Hodge classes. For a K3 with Picard number rho and
   E = End_Hdg(T_Q) a field of degree d, the count is 2 + rho^2 + d; Fermat (rho, d) = (20, 2): 404;
   generic projective K3 (1, 1): 4.
D. Worked example in a rank-2 piece of type (3,1) + (1,3): the lattice vector x = (1, 0) splits as
   x = a + conj(a), a = (1/2, i/2) in A = {v_2 = i v_1}, conj(a) = (1/2, -i/2) in conj(A); its
   component in (2,2) is 0, and phi_A(x) = x_2 - i x_1 = -i != 0, so x is not a Hodge class.
"""
from fractions import Fraction

F = Fraction

# A. Hodge numbers. A Hodge structure is a dict {(p, q): dimension}.
NS = {(1, 1): 20}
T = {(2, 0): 1, (0, 2): 1}
H0, H4 = {(0, 0): 1}, {(2, 2): 1}


def tensor(a, b):
    out = {}
    for (p, q), m in a.items():
        for (r, s), n in b.items():
            out[(p + r, q + s)] = out.get((p + r, q + s), 0) + m * n
    return out


def add(*hs):
    out = {}
    for h in hs:
        for k, m in h.items():
            out[k] = out.get(k, 0) + m
    return out


H2 = add(NS, T)
assert H2 == {(1, 1): 20, (2, 0): 1, (0, 2): 1} and sum(H2.values()) == 22
H4XX = add(tensor(H0, H4), tensor(H2, H2), tensor(H4, H0))
assert H4XX == {(4, 0): 1, (3, 1): 40, (2, 2): 404, (1, 3): 40, (0, 4): 1}, H4XX
assert sum(H4XX.values()) == 486 == 1 * 1 + 22 * 22 + 1 * 1            # b_4 = b_0 b_4 + b_2^2 + b_4 b_0

# B. The four pieces of the Lean model.
pieces = {
    "H0xH4 + H4xH0": add(tensor(H0, H4), tensor(H4, H0)),
    "NS x NS": tensor(NS, NS),
    "NS x T + T x NS": add(tensor(NS, T), tensor(T, NS)),
    "T x T": tensor(T, T),
}
assert pieces["H0xH4 + H4xH0"] == {(2, 2): 2}
assert pieces["NS x NS"] == {(2, 2): 400}
assert pieces["NS x T + T x NS"] == {(3, 1): 40, (1, 3): 40}
assert pieces["T x T"] == {(4, 0): 1, (2, 2): 2, (0, 4): 1}
ranks = {k: sum(v.values()) for k, v in pieces.items()}
assert list(ranks.values()) == [2, 400, 80, 4] and sum(ranks.values()) == 486
assert add(*pieces.values()) == H4XX

# C. Hodge classes per piece (the Lean theorems hodgeClasses_pure_eq_top, subsingleton_hodgeClasses_off,
# finrank_hodgeClasses_TT) and their total.
hodge = {"H0xH4 + H4xH0": 2, "NS x NS": 400, "NS x T + T x NS": 0, "T x T": 2}
for k, v in hodge.items():
    assert v <= pieces[k].get((2, 2), 0)                                 # classes lie in H^{2,2}
assert sum(hodge.values()) == 404 == H4XX[(2, 2)]


def count(rho, d):
    """Rank of the Hodge classes in H^4(X x X) for a K3 of Picard number rho, End_Hdg(T) of degree d."""
    return 2 + rho * rho + d


assert count(20, 2) == 404 and count(1, 1) == 4
# For rho = 20 the bound d <= rank T = 2 is attained, and the count equals h^{2,2}:
assert count(20, 2) == H4XX[(2, 2)]

# D. Worked example, exact: complex numbers as pairs of Fractions.
def cmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def cadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def conj(z):
    return (z[0], -z[1])


I = (F(0), F(1))
x = ((F(1), F(0)), (F(0), F(0)))                                         # x = (x_1, x_2) = (1, 0)
a1 = cmul((F(1, 2), F(0)), cadd(x[0], cmul((F(0), F(-1)), x[1])))         # (x_1 - i x_2)/2
a = (a1, cmul(I, a1))                                                    # a_2 = i a_1: a in A
b = (conj(a[0]), conj(a[1]))
assert a == ((F(1, 2), F(0)), (F(0), F(1, 2)))
assert b == ((F(1, 2), F(0)), (F(0), F(-1, 2)))
assert b[1] == cmul((F(0), F(-1)), b[0])                                 # b_2 = -i b_1: b in conj(A)
assert (cadd(a[0], b[0]), cadd(a[1], b[1])) == x                         # x = a + conj(a)
phiA = cadd(x[1], cmul((F(0), F(-1)), x[0]))                             # x_2 - i x_1
assert phiA == (F(0), F(-1))                                             # = -i != 0: not a Hodge class

print("H^4(X x X): h^{4,0..0,4} =", [H4XX[k] for k in [(4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]],
      " b_4 =", sum(H4XX.values()))
print("pieces (rank):", ranks)
print("Hodge classes per piece:", hodge, " total", sum(hodge.values()))
print("2 + rho^2 + d: Fermat", count(20, 2), " generic", count(1, 1))
print("worked example: x = (1,0) = a + conj(a), a =", a, " phi_A(x) =", phiA)
print("all assertions passed")
