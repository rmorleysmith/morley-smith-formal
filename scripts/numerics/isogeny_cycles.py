r"""S48 stage 4: the isogeny cycles T_n on E_i x E_i, by enumeration (exact).

End(E_i) = Z[i]; phi = a + bi has degree N(phi) = a^2 + b^2. T_n is the sum of the graphs of the endomorphisms of degree
n. Lean (tau-track/TauTrack/CyclesOnTori/IsogenyCycles.lean): [T_n] = r_2(n) ([E x 0] + n [0 x E]), Delta . T_n = (n + 1) r_2(n),
T_m . T_n = (m + n) r_2(m) r_2(n), from S47's Gamma_phi . Gamma_psi = N(phi - psi).

Asserts (integers, standard library), n <= 200 unless said:
A. r_2(n) (enumeration) = the coefficient of q^n in theta(q)^2, theta = sum q^(k^2), and = 4 (d_1(n) - d_3(n)) for n >= 1
   (Jacobi; d_j counts divisors = j mod 4). r_2(0..5) = 1, 4, 4, 0, 4, 8.
B. sum over N(phi) = n of N(1 - phi) = (n + 1) r_2(n); sum over N(phi) = m, N(psi) = n of N(phi - psi)
   = (m + n) r_2(m) r_2(n) (m, n <= 40). So sum (Delta . T_n) q^n = theta^2 + q d/dq theta^2.
C. The cross terms: sum of phi over N(phi) = n is 0; sum of a^2 is n r_2(n)/2 and sum of ab is 0, so
   sum Re(phi) D_phi = (n r_2(n)/2) D_1.
D. Harmonic weights: sum of phi^2 over all phi of norm n is 0 (the units), but over the primary ones
   (a odd, b even, a + b = 1 mod 4) it is the coefficient of q^n in eta(4z)^6 = q prod (1 - q^(4k))^6: the CM form of
   weight 3 whose Hecke character psi is the dictionary's (docs/DICTIONARY.md, header).

Record: docs/batches/S48-progress.md, "Stage 4".
"""
from math import isqrt

N = 200


def norm_elts(n):
    r = isqrt(n)
    return [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1) if a * a + b * b == n]


def run():
    elts = [norm_elts(n) for n in range(N + 1)]
    r2 = [len(e) for e in elts]
    # A.
    th = [0] * (N + 1)
    for k in range(-isqrt(N), isqrt(N) + 1):
        th[k * k] += 1
    th2 = [sum(th[i] * th[n - i] for i in range(n + 1)) for n in range(N + 1)]
    assert r2 == th2 and r2[:6] == [1, 4, 4, 0, 4, 8]
    for n in range(1, N + 1):
        d1 = sum(1 for d in range(1, n + 1) if n % d == 0 and d % 4 == 1)
        d3 = sum(1 for d in range(1, n + 1) if n % d == 0 and d % 4 == 3)
        assert r2[n] == 4 * (d1 - d3)
    print("A. r_2(n) = coefficient of theta^2 = 4 (d_1 - d_3) for n <= %d; r_2(0..5) = 1, 4, 4, 0, 4, 8" % N)
    # B.
    for n in range(N + 1):
        assert sum((1 - a) ** 2 + b * b for a, b in elts[n]) == (n + 1) * r2[n]
    for m in range(41):
        for n in range(41):
            s = sum((a - c) ** 2 + (b - d) ** 2 for a, b in elts[m] for c, d in elts[n])
            assert s == (m + n) * r2[m] * r2[n]
    print("B. Delta . T_n = (n + 1) r_2(n) (n <= %d); T_m . T_n = (m + n) r_2(m) r_2(n) (m, n <= 40)" % N)
    # C.
    for n in range(N + 1):
        assert sum(a for a, b in elts[n]) == 0 == sum(b for a, b in elts[n])
        assert 2 * sum(a * a for a, b in elts[n]) == n * r2[n] and sum(a * b for a, b in elts[n]) == 0
    print("C. sum phi = 0; sum a^2 = n r_2(n)/2, sum ab = 0")
    # D.
    eta = [0] * (N + 1)
    P = [0] * (N + 1)
    P[0] = 1
    for k in range(1, N // 4 + 1):
        for _ in range(6):
            for i in range(N, 4 * k - 1, -1):
                P[i] -= P[i - 4 * k]
    for i in range(N):
        eta[i + 1] = P[i]
    for n in range(N + 1):
        allsq = sum(complex(a, b) ** 2 for a, b in elts[n])
        assert allsq == 0
        prim = [(a, b) for a, b in elts[n] if a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1]
        s_re = sum(a * a - b * b for a, b in prim)
        s_im = sum(2 * a * b for a, b in prim)
        assert s_im == 0 and s_re == eta[n], (n, s_re, eta[n])
    assert eta[1:18:4] == [1, -6, 9, 10, -30]
    print("D. sum of phi^2 over primary phi of norm n = coefficient of eta(4z)^6 = q - 6q^5 + 9q^9 + 10q^13 - 30q^17 ...")
    print("\nall assertions passed")


if __name__ == "__main__":
    run()
