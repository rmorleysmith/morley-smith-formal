"""The spectral side of the square frame count: the weight-k Bergman kernel of SL2(Z) at the CM point i.

For gamma = (a b; c d) in SL2(Z) put 2 alpha = (a + d) + i(b - c), 2 beta = (a - d) - i(b + c) (the Cayley transform:
|alpha|^2 - |beta|^2 = 1, |2 beta|^2 = frame energy n, |2 alpha|^2 = n + 4). Asserted:

  (1) arithmetic side (Lean: TauTrack/Hub/FrameCount.lean, frame_moment_even and the counts):
        sum_gamma conj(alpha)^{-k} = 2^k sum_{N >= 4} eps(N) r2(N - 4) c_k(N) / N^k,
      c_k(N) = sum_{u^2 + v^2 = N} (u + v i)^k, eps = 1 for N even, 1/2 for N = 1 mod 4; c_k = 0 unless 4 | k
      (Lean: latticeMoment_eq_zero);
  (2) Bergman kernel: sum_gamma conj(alpha)^{-k} = (8 pi/(k - 1)) sum_f |f(i)|^2 / <f, f> over the eigenforms of
      S_k(SL2(Z)) (PARI's mfpetersson), k = 12, 16, 20;
  (3) Chowla-Selberg: f(i) (pi/varpi)^k = 1/64, 3/64, 9/64 for Delta, Delta E4, Delta E8 (varpi = Gamma(1/4)^2/(2 sqrt(2 pi)));
  (4) the CM point value as a central value (BDP regime, the character theta_k dominates):
        L(f x theta_k, k) = 2^{2k-2} pi^{k+1} |f(i)|^2 / (k - 1)!,   theta_k = (1/4) sum_{alpha in Z[i]} alpha^k q^{N alpha},
      for k = 12, 16, 20 (conductor 16, sign +1, PARI functional equation checked);
  (5) so the frame sum computes the Petersson norm: <Delta, Delta> = (8 pi/11) (varpi/pi)^24 / (4096 sum conj(alpha)^{-12}).
"""
import math
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

NMAX = 6000
r2 = [0] * (NMAX + 1)
ws = {}
R = math.isqrt(NMAX) + 1
for u in range(-R, R + 1):
    for v in range(-R, R + 1):
        N = u * u + v * v
        if N <= NMAX:
            r2[N] += 1
            ws.setdefault(N, []).append((u, v))


def moment(k, N):
    """c_k(N) as an exact integer (real part; the imaginary part vanishes by conjugation symmetry)."""
    s = sum(pari(f"({u} + {v}*I)^{k}") for u, v in ws.get(N, []))
    assert pari.imag(s) == 0
    return int(pari.real(s))


def frame_sum(k):
    tot = pari(0)
    for N in range(4, NMAX + 1):
        n = N - 4
        if n % 4 == 3 or r2[n] == 0 or N not in ws:
            continue
        cnt = pari(r2[n]) if n % 2 == 0 else pari(r2[n]) / 2
        tot += cnt * pari(2) ** k * moment(k, N) * pari(1.0) / pari(N) ** k
    return tot


for k in (14, 18, 22):
    assert all(moment(k, N) == 0 for N in range(1, 400)), k
print("c_k(N) = 0 for k = 14, 18, 22 (N < 400)")

pari("varpi = gamma(1/4)^2 / (2 * sqrt(2 * Pi))")
fvals = {12: "1/64", 16: "3/64", 20: "9/64"}
for k in (12, 16, 20):
    mf = pari(f"mfinit([1, {k}], 1)")
    f = pari.mfeigenbasis(mf)[0]
    fi = pari.mfeval(mf, f, pari("I"))
    pet = pari.mfpetersson(pari.mfsymbol(mf, f))
    # (3) Chowla-Selberg value
    assert pari.abs(fi / (pari("varpi") / pari("Pi")) ** k - pari(fvals[k])) < pari("1e-35")
    # (1)-(2) Bergman kernel
    lhs = frame_sum(k)
    rhs = 8 * pari("Pi") / (k - 1) * pari.abs(fi) ** 2 / pet
    assert pari.abs(lhs / rhs - 1) < pari("1e-15"), (k, lhs, rhs)
    if k == 12:
        pet_from_frames = 8 * pari("Pi") / 11 * (pari("varpi") / pari("Pi")) ** 24 / (4096 * lhs)
        assert pari.abs(pet_from_frames / pet - 1) < pari("1e-15")
    # (4) L(f x theta_k, k)
    pari(f"kk = {k}")
    pari(f"tauf = mfcoefs(mfeigenbasis(mfinit([1, {k}], 1))[1], 6000)")
    pari("""locf(p) = { my(a = tauf[p + 1], l, q, z, l1, l2);
      if (p == 2, l = real((1 + I)^kk); return(1 / (1 - a * l * X + p^(kk - 1) * l^2 * X^2)));
      if (p % 4 == 3, l = p^kk; return(1 / (1 - (a^2 - 2 * p^(kk - 1)) * l * X^2 + p^(2 * kk - 2) * l^2 * X^4)));
      q = qfbsolve(Qfb(1, 0, 1), p); z = q[1] + I * q[2]; l1 = z^kk; l2 = conj(z)^kk;
      1 / ((1 - a * l1 * X + p^(kk - 1) * l1^2 * X^2) * (1 - a * l2 * X + p^(kk - 1) * l2^2 * X^2)) }""")
    pari("an = real(direuler(p = 2, 6000, locf(p)))")
    pari(f"Ldat = lfuncreate([an, 0, [0, 1, -{k} + 1, -{k} + 2], 2 * {k}, 16, 1])")
    chk = int(pari("lfuncheckfeq(Ldat)"))
    assert chk < -20, (k, chk)
    Lc = pari(f"lfun(Ldat, {k})")
    pred = 2 ** (2 * k - 2) * pari("Pi") ** (k + 1) * pari.abs(fi) ** 2 / pari.factorial(k - 1)
    tol = {12: "1e-30", 16: "1e-25", 20: "1e-18"}[k]
    assert pari.abs(Lc / pred - 1) < pari(tol), (k, Lc / pred - 1)
    print(f"k = {k}: f(i) = {fvals[k]} (varpi/pi)^k; frame sum = (8 pi/(k-1)) |f(i)|^2/<f,f> = {lhs};"
          f" L(f x theta_k, k) = 2^(2k-2) pi^(k+1) |f(i)|^2/(k-1)! (feq {chk})")
print("<Delta, Delta> recovered from the frame sum at k = 12")
print("done")
