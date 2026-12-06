r"""Two 41s: Harder's congruence prime for Delta*E10, and Euler's n^2 + n + 41 (S66, 30 Nov 2026).
Lean side: Hub/EulerPrimes.lean (hurwitz_163, euler_term, euler_prime).

H1. f = Delta*E10, the newform of weight 22 and level 1. With Lambda(s) = Gamma(s) L(f, s)/(2 pi)^s,
        Lambda(14)/Lambda(20) = 41/13680.
    41 divides the critical value at s = 14 = j + k for (j, k) = (4, 10). This is the prime in Harder's
    congruence (2003): a vector-valued Siegel eigenform F in S_{4,10}(Sp4(Z)) with
        lambda_F(p) = p^8 + a_f(p) + p^13  (mod 41).
    Faber and van der Geer checked it for p <= 37. Atobe, Chida, Ibukiyama, Katsurada and Yamauchi
    (Harder's conjecture I, JMSJ 2023; II, arXiv 2306.07582) prove a stronger congruence under conditions
    checkable in examples; whether this case was verified there is not checked here.
    The congruence itself needs eigenvalues of a vector-valued form and is not computed here.
H2. The odd ratios Lambda(s)/Lambda(21) all carry 131 * 593. These primes divide the numerator of
    B_22 = 854513/138 = 11 * 131 * 593/138. They are the weight-22 analogue of Ramanujan's 691: the
    Eisenstein congruence a_f(n) = sigma_21(n) (mod 131 * 593). The same constant appears in Igusa's
    normalisation of chi12. The congruence is checked for n <= 50.
H3. Euler: p = n^2 + n + 41 satisfies 4p - (2n + 1)^2 = 163. For n <= 6 and every j in F_p, the curve
    with invariant j has |a_p| = 2n + 1 only for j = -640320^3 (mod p), the CM curve of
    Z[(1 + sqrt(-163))/2]. This matches Deuring: the curves of trace 2n + 1 number H(163)/2 = 1/2,
    which is one curve with automorphisms +-1.
"""
import cypari2

pari = cypari2.Pari()
pari.default("realprecision", 60)


def main():
    mf = pari.mfinit([1, 22], 1)
    f = pari.mfeigenbasis(mf)[0]
    L = pari.lfunmf(mf, f)

    def Lam(s):
        return pari.gamma(s) * pari.lfun(L, s) / (2 * pari.Pi()) ** s

    r = pari.bestappr(Lam(14) / Lam(20), 10 ** 15)
    assert r == pari("41/13680"), r
    print("H1 Lambda(14)/Lambda(20) =", r)
    for s in (13, 15, 17, 19):
        r = pari.bestappr(Lam(s) / Lam(21), 10 ** 15)
        assert pari.numerator(r) % (131 * 593) == 0, (s, r)
    assert pari.numerator(pari.bernfrac(22)) == 11 * 131 * 593
    for n in range(1, 51):
        assert (int(pari.mfcoef(f, n)) - int(pari.sigma(n, 21))) % (131 * 593) == 0
    print("H2 odd ratios carry 131*593 = numerator(B_22)/11; a_f(n) = sigma_21(n) mod 131*593 for n <= 50")

    for n in range(0, 40):
        assert pari.isprime(n * n + n + 41)
    assert not pari.isprime(40 * 40 + 40 + 41)
    for n in range(0, 7):
        p = n * n + n + 41
        assert 4 * p - (2 * n + 1) ** 2 == 163
        jcm = (-640320 ** 3) % p
        hits = []
        for j in range(p):
            E = pari.ellinit(pari.ellfromj(pari.Mod(j, p)))
            if abs(int(pari.ellap(E))) == 2 * n + 1:
                hits.append(j)
        assert hits == [jcm], (p, hits, jcm)
        print(f"H3 p = {p} = {n}^2 + {n} + 41: the only j with |a_p| = {2 * n + 1} is -640320^3 = {jcm} mod p")
    print("all asserts passed")


if __name__ == "__main__":
    main()
