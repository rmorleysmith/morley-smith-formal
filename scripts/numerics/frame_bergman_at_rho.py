"""The spectral side of the hexagonal frame count: the weight-k Bergman kernel of SL2(Z) at the CM point rho.

rho = (-1 + sqrt(-3))/2, y0 = Im rho = sqrt(3)/2. For gamma = (a b; c d) the doubled Cayley coordinates at rho are
  A~ = (a - 2b + 2c - d) + (a + d) sqrt(-3) = 2 sqrt(-3) alpha,   B~ = (-a + 2b + c + d) + (a + c - d) sqrt(-3) = 2 sqrt(-3) beta,
with N(A~) - N(B~) = 12 and hexagonal frame energy n = N(B~)/4 (Lean: TauTrack/Hub/HexCayley.lean, HexFrameCount.lean).
Asserted:

  (1) arithmetic side (Lean: card_hexFramesSL, hexFrame_moment_three_dvd / _one_mod_three):
        sum_gamma conj(alpha)^{-k} = conj(2 sqrt(-3))^k sum_{n} eps(n) r(n) c_k(n + 3) / (4(n + 3))^k,
      r(n) = #{U^2 + 3V^2 = 4n}, c_k(N) = sum_{U^2+3V^2=4N} (U + V sqrt(-3))^k, eps = 1 for 3 | n, 1/2 for n = 1 mod 3;
      c_k = 0 unless 6 | k (Lean: hexMoment_eq_zero_of_odd, hexMoment_eq_zero_of_not_three_dvd; checked here exactly);
  (2) Bergman kernel: that sum = (8 pi/(k - 1)) y0^k sum_f |f(rho)|^2/<f, f> (basis-free Gram form), k = 12, 18, 24, 30;
  (3) Chowla-Selberg at rho: Delta(rho) = -27 (Om/2pi)^12, (Delta E6)(rho) = -5832 (Om/2pi)^18, Om = Gamma(1/3)^3/(2 pi);
  (4) central values over Q(sqrt(-3)) (BDP regime):
        L(f x theta_k, k) = 2^{2k+1} pi^{k+1} y0^k |f(rho)|^2 / (3^{5/2} (k - 1)!),
      theta_k = sum over ideals a of Z[rho] of x_a^k q^{N a} = (1/6) sum_{x in Z[rho]} x^k q^{N x} (6 | k), conductor 9,
      k = 12, 18 and both embeddings at k = 24 (PARI functional equation checked).
"""
import math
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

NMAX = 6000
ws = {}
R = 2 * math.isqrt(4 * NMAX) + 2
for U in range(-R, R + 1):
    for V in range(-R, R + 1):
        M = U * U + 3 * V * V
        if M % 4 == 0 and M <= 4 * NMAX:
            ws.setdefault(M // 4, []).append((U, V))


def moment_exact(k, N):
    """c_k(N) = X + Y sqrt(-3) as exact integers (X, Y)."""
    X, Y = 0, 0
    for U, V in ws.get(N, []):
        a, b = 1, 0
        for _ in range(k):
            a, b = a * U - 3 * b * V, a * V + b * U
        X += a
        Y += b
    return X, Y


for k in range(1, 13):
    if k % 6:
        assert all(moment_exact(k, N) == (0, 0) for N in range(1, 300)), k
print("c_k(N) = 0 for 6 does not divide k (k <= 12, N < 300), exactly")

s3 = pari("sqrt(-3)")


def frame_sum(k):
    tot = pari(0)
    for n in range(0, NMAX - 3):
        if n % 3 == 2 or n not in ws:
            continue
        X, Y = moment_exact(k, n + 3)
        eps = pari(1) if n % 3 == 0 else pari(1) / 2
        tot += eps * len(ws[n]) * (X + Y * s3) / pari(4 * (n + 3)) ** k
    return pari.conj(2 * s3) ** k * tot


def kernel(k):
    pari(f"mf = mfinit([1,{k}],1); BB = mfbasis(mf); d = #BB")
    pari("G = matrix(d,d,i,j, mfpetersson(mfsymbol(mf,BB[i]), mfsymbol(mf,BB[j])))")
    pari("v = vector(d,i, mfeval(mf,BB[i],(-1+sqrt(-3))/2))")
    return pari("conj(v) * G^(-1) * v~")


y0 = pari("sqrt(3)/2")
for k in (12, 18, 24, 30):
    lhs = frame_sum(k)
    rhs = 8 * pari("Pi") / (k - 1) * y0 ** k * kernel(k)
    assert pari.abs(lhs / rhs - 1) < pari("1e-15"), (k, lhs / rhs)
print("Bergman kernel at rho: frame sum = (8 pi/(k-1)) y0^k sum |f(rho)|^2/<f,f> for k = 12, 18, 24, 30")

pari("Om = gamma(1/3)^3/(2*Pi)")
for k, f, c in ((12, "mfDelta()", -27), (18, "mfmul(mfDelta(), mfEk(6))", -5832)):
    pari(f"mf = mfinit([1,{k}],1)")
    v = pari(f"mfeval(mf, {f}, (-1+sqrt(-3))/2)") / pari("Om/(2*Pi)") ** k
    assert pari.abs(v - c) < pari("1e-40"), (k, v)
print("Delta(rho) = -27 (Om/2pi)^12, (Delta E6)(rho) = -5832 (Om/2pi)^18")

pari("""locf(p) = { my(a = tauf[p + 1], l, q, z, l1, l2);
  if (p == 3, l = (-3)^(kk/2); return(1 / (1 - a * l * X + p^(kk - 1) * l^2 * X^2)));
  if (p % 3 == 2, l = p^kk; return(1 / (1 - (a^2 - 2 * p^(kk - 1)) * l * X^2 + p^(2 * kk - 2) * l^2 * X^4)));
  q = qfbsolve(Qfb(1, 1, 1), p); z = q[1] + q[2] * (1 + sqrt(-3)) / 2; l1 = z^kk; l2 = conj(z)^kk;
  1 / ((1 - a * l1 * X + p^(kk - 1) * l1^2 * X^2) * (1 - a * l2 * X + p^(kk - 1) * l2^2 * X^2)) }""")
for k in (12, 18, 24):
    pari(f"kk = {k}; mf = mfinit([1,{k}],1); F = mfeigenbasis(mf)[1]")
    pari("vv = mfeval(mf, F, (-1+sqrt(-3))/2); co = mfembed(F, mfcoefs(F, 4000))")
    ne = 2 if k == 24 else 1
    for e in range(1, ne + 1):
        if k == 24:
            pari(f"tauf = real(co[{e}]); val = vv[{e}]")
        else:
            pari("tauf = co; val = vv")
        pari("an = real(direuler(p = 2, 4000, locf(p)))")
        pari(f"Ldat = lfuncreate([an, 0, [0, 1, -{k} + 1, -{k} + 2], 2 * {k}, 9, 1])")
        chk = int(pari("lfuncheckfeq(Ldat)"))
        assert chk < -14, (k, chk)
        r = pari(f"lfun(Ldat, {k}) * ({k}-1)! / (Pi^({k}+1) * abs(val)^2 * 2^(2*{k}+1) * (3/4)^({k}/2) / 3^(5/2))")
        tol = {12: "1e-30", 18: "1e-20", 24: "1e-10"}[k]
        assert pari.abs(r - 1) < pari(tol), (k, e, r)
        print(f"k = {k}, embedding {e}: L(f x theta_k, k) = 2^(2k+1) pi^(k+1) y0^k |f(rho)|^2/(3^(5/2)(k-1)!) (feq {chk})")
print("done")
