"""ZETA12: the Hecke character psi of Q(sqrt(-3)) summed over the ideals of Z[rho].

psi(a) = alpha^2 for the primary generator alpha of a (alpha = 2 mod 3), 0 when 3 | N(a).
Checks  sum_{N a = n} psi(a) = c(n),  c(n) the n-th coefficient of
eta(3z)^2 eta(9z)^2 Theta_{A2}(3z)  (S54 eta27HexSeries), for n <= N.
Lean: TauTrack/Zeta12/IdealSumRho.lean, idealCoeff_psiRhoIdeal.
"""
import cmath

N = 400
rho = complex(-0.5, 3 ** 0.5 / 2)


def series_eta27hex(N):
    # eta(3z)^2 eta(9z)^2 = q * prod (1-q^{3n})^2 (1-q^{9n})^2 ; Theta_{A2}(3z) = sum q^{3(a^2+ab+b^2)}
    P = [0] * (N + 1)
    P[0] = 1
    for m, e in ((3, 2), (9, 2)):
        for n in range(1, N // m + 1):
            for _ in range(e):
                for k in range(N, n * m - 1, -1):
                    P[k] -= P[k - n * m]
    T = [0] * (N + 1)
    R = int(N ** 0.5) + 2
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            k = 3 * (a * a + a * b + b * b)
            if k <= N:
                T[k] += 1
    E = [0] * (N + 1)
    for i in range(N):
        if P[i]:
            for j in range(N - i):
                E[i + j + 1] += P[i] * T[j]
    return E


c = series_eta27hex(N)
R = int((4 * N / 3) ** 0.5) + 3
S = [0j] * (N + 1)
for x0 in range(-R, R + 1):
    for x1 in range(-R, R + 1):
        n = x0 * x0 - x0 * x1 + x1 * x1
        if 0 < n <= N and x1 % 3 == 2 and x0 % 3 == 0:
            S[n] += (x1 + x0 * rho) ** 2   # one primary generator per ideal
bad = [n for n in range(1, N + 1) if abs(S[n] - c[n]) > 1e-6]
assert not bad, bad[:10]
# psi vanishes on 3 | N(a)
assert all(abs(S[n]) < 1e-9 for n in range(3, N + 1, 3))
print("ideal sums match c(n) for n <=", N, "; first:", [c[n] for n in range(1, 14)])
