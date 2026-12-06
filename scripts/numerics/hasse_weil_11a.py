"""Hasse–Weil versus modular: the curve 11a1 and the newform of level 11, next to Δ.

Pure Python, exact integer arithmetic. Checks, for primes p < N:

1. a_p(E) := p + 1 − #E(F_p) for E: y² + y = x³ − x² − 10x − 20 (Cremona 11a1, LMFDB 11.a2)
   equals the q-coefficient a_p(f) of f = q ∏ (1 − qⁿ)² (1 − q¹¹ⁿ)² (Eichler 1954 for this
   curve; the modularity theorem in general).
2. Euler factors: at good p, 1 − a_p T + p T²; at p = 11, 1 − a_11 T with a_11 = +1 (split).
3. The congruences
      a_p ≡ 1 + p   (mod 5),     p ≠ 11   (E has a rational point of order 5),
      τ(p) ≡ 1 + p¹¹ (mod 691)              (Ramanujan),
   i.e. L(E, s) ≡ ζ(s)ζ(s − 1) and L(Δ, s) ≡ ζ(s)ζ(s − 11) on prime coefficients.
4. Hasse |a_p| ≤ 2√p and Ramanujan–Deligne |τ(p)| ≤ 2p^{11/2} (as a_p² ≤ 4p, τ(p)² ≤ 4p¹¹).
5. Sato–Tate: x_p = a_p / (2√p) and y_p = τ(p) / (2p^{11/2}) in [−1, 1]; empirical moments
   E[x²], E[x⁴], E[x⁶] against 1/4, 1/8, 5/64 (the semicircle), and the correlation of x and y.
"""

import math
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def primes_below(n):
    s = bytearray([1]) * n
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n) if s[i]]


def series_mul(a, b, n):
    c = [0] * n
    for i, ai in enumerate(a[:n]):
        if ai:
            for j in range(0, n - i):
                if b[j]:
                    c[i + j] += ai * b[j]
    return c


def euler_prod_pow(n, e, step=1):
    """coefficients of ∏_{m ≥ 1} (1 − q^{step·m})^e up to q^{n−1}, by the exponent recursion."""
    # log-derivative recursion: P = ∏(1 − q^{sm})^e, q P'/P = −e Σ_m s·m q^{sm}/(1 − q^{sm})
    # so n c_n = −e Σ_{k=1}^{n} σ'(k) c_{n−k}, σ'(k) = Σ_{d | k, s | d} d
    sig = [0] * n
    for d in range(step, n, step):
        for k in range(d, n, d):
            sig[k] += d
    c = [0] * n
    c[0] = 1
    for m in range(1, n):
        c[m] = (-e * sum(sig[k] * c[m - k] for k in range(1, m + 1))) // m
    return c


def count_points(p):
    """#E(F_p) for y² + y = x³ − x² − 10x − 20, point at infinity included."""
    if p == 2:
        cnt = sum(1 for x in range(2) for y in range(2)
                  if (y * y + y - (x ** 3 - x * x - 10 * x - 20)) % 2 == 0)
        return cnt + 1
    cnt = 1
    for x in range(p):
        d = (4 * (x ** 3 - x * x - 10 * x - 20) + 1) % p  # (2y + 1)² = d
        if d == 0:
            cnt += 1
        elif pow(d, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def main():
    ps = primes_below(N)
    # f = q ∏(1 − qⁿ)²(1 − q¹¹ⁿ)²
    A = euler_prod_pow(N, 2)
    B = euler_prod_pow(N, 2, step=11)
    f = [0] + series_mul(A, B, N - 1)
    # Δ = q ∏(1 − qⁿ)²⁴
    D = [0] + euler_prod_pow(N - 1, 24)
    tau = D

    bad_match, bad5, bad691, bad_hasse, bad_ram = [], [], [], [], []
    xs, ys = [], []
    for p in ps:
        ap_f = f[p]
        if p != 11:
            ap_E = p + 1 - count_points(p)
            if ap_E != ap_f:
                bad_match.append((p, ap_E, ap_f))
            if (ap_f - 1 - p) % 5:
                bad5.append(p)
            if ap_f * ap_f > 4 * p:
                bad_hasse.append(p)
            xs.append(ap_f / (2 * math.sqrt(p)))
        t = tau[p]
        if (t - 1 - p ** 11) % 691:
            bad691.append(p)
        if t * t > 4 * p ** 11:
            bad_ram.append(p)
        ys.append(t / (2 * p ** 5.5))

    print(f"primes below {N}: {len(ps)}")
    print("first coefficients of f:", f[1:16])
    print("first τ(n):", tau[1:11])
    print("a_p(E) = p + 1 − #E(F_p) equals a_p(f) for every p ≠ 11:", not bad_match, bad_match[:5])
    print("a_11(f) =", f[11], "(split multiplicative: Euler factor 1 − T)")
    print("#E(F_p) for p = 2, 3, 5, 7, 13:", [count_points(p) for p in (2, 3, 5, 7, 13)])
    print("a_p ≡ 1 + p (mod 5) for every p ≠ 11:", not bad5, bad5[:5])
    print("τ(p) ≡ 1 + p¹¹ (mod 691) for every p:", not bad691, bad691[:5])
    print("Hasse a_p² ≤ 4p:", not bad_hasse, "  Ramanujan–Deligne τ(p)² ≤ 4p¹¹:", not bad_ram)

    def moments(v):
        n = len(v)
        return [sum(x ** k for x in v) / n for k in (2, 4, 6)]

    print("Sato–Tate moments (target 0.25, 0.125, 0.078125):")
    print("  curve 11a1, x_p = a_p/(2√p):      ", [round(m, 4) for m in moments(xs)])
    print("  Δ,          y_p = τ(p)/(2p^{11/2}):", [round(m, 4) for m in moments(ys)])
    ys2 = [y for p, y in zip(ps, ys) if p != 11]
    mx, my = sum(xs) / len(xs), sum(ys2) / len(ys2)
    cov = sum((a - mx) * (b - my) for a, b in zip(xs, ys2)) / len(xs)
    sx = math.sqrt(sum((a - mx) ** 2 for a in xs) / len(xs))
    sy = math.sqrt(sum((b - my) ** 2 for b in ys2) / len(ys2))
    print("  correlation of x_p and y_p:", round(cov / (sx * sy), 4))
    # the rational 5-torsion: (5, 5), (5, −6), (16, 60), (16, −61)
    pts = [(5, 5), (5, -6), (16, 60), (16, -61)]
    print("torsion points on E:", all(y * y + y == x ** 3 - x * x - 10 * x - 20 for x, y in pts))


if __name__ == "__main__":
    main()
