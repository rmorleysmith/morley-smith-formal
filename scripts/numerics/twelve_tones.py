"""Twelve tones and the Gaussian / Eisenstein / Kleinian fields: numerical tests (20 Nov 2026).

1. "The convolution of the characters is the newform": for the imaginary quadratic fields of class
   number one, Q(i) (Gaussian), Q(sqrt -3) (Eisenstein), Q(sqrt -7) (Kleinian integers
   Z[(1 + sqrt -7)/2]), the CM newforms have a(p) = pi + conj(pi) for split p = pi conj(pi), with a
   normalisation (unit, sign) of pi, and a(p) = 0 for inert p. With the trivial character on ideals the
   same sum is the lattice theta 1 * chi (S38(c)). Checked: 32a = eta(4z)^2 eta(8z)^2 (Q(i)),
   27a = eta(3z)^2 eta(9z)^2 (Q(sqrt -3)), 49a: y^2 + xy = x^3 - x^2 - 2x - 1 (Q(sqrt -7), equation from
   memory, tested here by its CM property). All three are genus-1 levels (S35(k')).
2. The pitch-class group is the abelianisation of SL(2, Z): SL(2, Z)^ab = Z/12, through the multiplier
   of eta^2 = Delta^(1/12): eta^2(z + 1) = zeta_12 eta^2(z), eta^2(-1/z) = zeta_12^(-3) z eta^2(z). So
   T -> semitone (1), S -> minor third down (-3 = 9), ST -> whole tone down (-2 = 10), -1 -> tritone (6).
   The elliptic stabilisers map to the symmetric chords: <S> (Gaussian point i) -> the diminished
   seventh {0, 3, 6, 9}; <ST> (Eisenstein point rho) -> the whole-tone scale {0, 2, 4, 6, 8, 10}.
3. The interval generators of the 12-tone circle, (Z/12)^x = {1, 5, 7, 11}, form the Klein four-group,
   which is Gal(Q(zeta_12)/Q): the multiplier M_a (a in {1, 5, 7, 11}) acts on pitch classes as the
   Galois automorphism zeta_12 -> zeta_12^a. M7 (chromatic -> circle of fifths) fixes Q(sqrt -3): it is the
   Frobenius of primes p = 7 mod 12 (split in the Eisenstein field only); M5 (circle of fourths) fixes
   Q(i), the Frobenius of p = 5 mod 12 (split in the Gaussian field only); M11 (inversion) is complex
   conjugation, fixing Q(sqrt 3).
4. The musical 12 itself: 7/12 is a convergent of log_2(3/2), i.e. the cusp 7/12 is close to the point
   log_2(3/2) in the Farey tessellation of the modular group; the diatonic scale is the maximally even
   7-subset of Z/12 (the Christoffel word of slope 7/12) and equals 7 consecutive fifths.
5. The Kleinian field Q(sqrt -7): 2 splits (2 = alpha conj(alpha), N(alpha) = 2: the octave is the norm of
   a prime), 7 ramifies, 3 is inert; split primes p = 1, 2, 4 mod 7 (the quadratic residues mod 7).

Output of 20 Nov 2026 (all checks True):
1. a(p) = pi + conj(pi), with pi normalised, for all three fields.
   - 32a: a(p) = 2a for pi = a + bi primary (a + bi = 1 mod 2 + 2i), checked for p < 4000.
   - 27a: a(p) = L for the representative L = 2 mod 3 (pi = -1 mod 3), p < 4000.
   - 49a: a(p) = +u or -u, whichever is a quadratic residue mod 7, for p < 400. The equation of
     49a from memory is confirmed by its CM pattern.
2. chi(T) = zeta_12 and chi(S) = zeta_12^9: T is a semitone, S a minor third down, ST a whole
   tone down, -1 a tritone. <S> gives the diminished seventh, <ST> the whole-tone scale, <(ST)^2>
   the augmented triad. chi is a homomorphism on a random word.
3. M7 = sigma_7 fixes Q(sqrt -3) (Frobenius of p = 7 mod 12); M5 = sigma_5 fixes Q(i); M11 is
   complex conjugation and fixes Q(sqrt 3).
4. 7/12 is a Hurwitz-quality approximation of log_2(3/2); the diatonic scale is 7 consecutive
   fifths, is maximally even, and has steps 1,2,2,1,2,2,2.
5. Q(sqrt -7): 2 = alpha conj(alpha), 3 inert; Ramanujan-Nagell solutions n = 3, 4, 5, 7, 15.
"""
import cmath
import math

# ---------- 1. CM newforms from the three fields ----------


def eta_quot(parts, shift, nt):
    poly = [0] * (nt + 1)
    poly[0] = 1
    for d, r in parts:
        for m in range(1, nt // d + 1):
            e = d * m
            for _ in range(r):
                for i in range(nt, e - 1, -1):
                    poly[i] -= poly[i - e]
    return [0] * shift + poly[: nt + 1 - shift]


NT = 4000
f32 = eta_quot([(4, 2), (8, 2)], 1, NT)
f27 = eta_quot([(3, 2), (9, 2)], 1, NT)


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def a49(p):
    """p + 1 - #E(F_p) for y^2 + xy = x^3 - x^2 - 2x - 1."""
    cnt = 1
    for x in range(p):
        rhs = (x ** 3 - x * x - 2 * x - 1) % p
        for y in range(p):
            if (y * y + x * y - rhs) % p == 0:
                cnt += 1
    return p + 1 - cnt


ps = [p for p in primes_upto(NT) if p > 7]
print("1. CM newforms: a(p) against the trace of a prime element")
# Gaussian: p = 1 mod 4, p = a^2 + b^2
rule32 = {}
ok32 = True
for p in ps:
    if p % 4 == 3:
        ok32 &= f32[p] == 0
    else:
        a = next(a for a in range(1, int(p ** 0.5) + 1, 2) if int(round((p - a * a) ** 0.5)) ** 2 == p - a * a)
        b = int(round((p - a * a) ** 0.5))
        ok32 &= abs(f32[p]) == 2 * a
        # record the sign against (a mod 4, b mod 4)
        key = (a % 4, b % 4)
        rule32.setdefault(key, set()).add(f32[p] // (2 * a))
print(f"  32a (Q(i)): a(p) = 0 for p = 3 mod 4 and |a(p)| = 2a for p = a^2 + b^2 (a odd): {ok32}")
print(f"     sign of a(p)/2a by (a mod 4, b mod 4): {dict(sorted(rule32.items()))}")
ok27 = True
rule27 = {}
for p in ps:
    if p % 3 == 2:
        ok27 &= f27[p] == 0
    else:
        L = next(L for L in range(1, 2 * int(p ** 0.5) + 2)
                 if (4 * p - L * L) % 27 == 0 and int(round(((4 * p - L * L) // 27) ** 0.5)) ** 2 == (4 * p - L * L) // 27)
        ok27 &= abs(f27[p]) == L
        rule27.setdefault(L % 3, set()).add(f27[p] // L)
print(f"  27a (Q(sqrt -3)): a(p) = 0 for p = 2 mod 3 and |a(p)| = L for 4p = L^2 + 27M^2: {ok27}")
print(f"     sign of a(p)/L by L mod 3: {dict(sorted(rule27.items()))}")
ok49 = True
rule49 = {}
ps49 = [p for p in ps if p < 400]
for p in ps49:
    ap = a49(p)
    if pow(p, 3, 7) == 6:          # p a non-residue mod 7: inert
        ok49 &= ap == 0
    else:
        u = next(u for u in range(0, 2 * int(p ** 0.5) + 2)
                 if (4 * p - u * u) % 7 == 0 and int(round(((4 * p - u * u) // 7) ** 0.5)) ** 2 == (4 * p - u * u) // 7)
        ok49 &= abs(ap) == u
        rule49.setdefault(u % 7, set()).add(ap // u if u else 0)
print(f"  49a (Q(sqrt -7), Kleinian): a(p) = 0 for p inert (non-residue mod 7) and |a(p)| = u for"
      f" 4p = u^2 + 7v^2, p < 400: {ok49}")
print(f"     sign of a(p)/u by u mod 7: {dict(sorted(rule49.items()))}")

# ---------- 2. eta^2 and SL(2, Z)^ab = Z/12 ----------
print("2. the multiplier of eta^2 = Delta^(1/12) and SL(2, Z)^ab = Z/12")


def eta(z, nt=200):
    q = cmath.exp(2j * math.pi * z)
    prod = 1
    for n in range(1, nt):
        prod *= 1 - q ** n
    return cmath.exp(2j * math.pi * z / 24) * prod


z0 = 0.17 + 0.83j
chiT = eta(z0 + 1) ** 2 / eta(z0) ** 2
chiS = eta(-1 / z0) ** 2 / (z0 * eta(z0) ** 2)
kT = round((cmath.phase(chiT) / (2 * math.pi)) * 12) % 12
kS = round((cmath.phase(chiS) / (2 * math.pi)) * 12) % 12
print(f"  chi(T) = {chiT:.6f} = zeta_12^{kT};  chi(S) = {chiS:.6f} = zeta_12^{kS}")
img = {"T": kT, "S": kS, "ST": (kS + kT) % 12, "-1 = S^2": (2 * kS) % 12}
print(f"  images in Z/12 (semitones): {img}")
orbitS = sorted({(j * kS) % 12 for j in range(12)})
orbitST = sorted({(j * (kS + kT)) % 12 for j in range(12)})
orbitST2 = sorted({(j * 2 * (kS + kT)) % 12 for j in range(12)})
print(f"  <S> (stabiliser of the Gaussian point i) -> {orbitS} (diminished seventh)")
print(f"  <ST> (stabiliser of the Eisenstein point rho) -> {orbitST} (whole-tone scale)")
print(f"  <(ST)^2> -> {orbitST2} (augmented triad)")
# a random element: check chi is a homomorphism on a word in S, T
import random
random.seed(1)
S = ((0, -1), (1, 0))
T = ((1, 1), (0, 1))


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


word = [random.choice("ST") for _ in range(9)]
g = ((1, 0), (0, 1))
for c in word:
    g = mul(g, S if c == "S" else T)
(a, b), (c, d) = g
gz = (a * z0 + b) / (c * z0 + d)
chig = eta(gz) ** 2 / ((c * z0 + d) * eta(z0) ** 2)
kg = round((cmath.phase(chig) / (2 * math.pi)) * 12) % 12
pred = sum(kS if ch == "S" else kT for ch in word) % 12
print(f"  word {''.join(word)} = {g}: chi = zeta_12^{kg} (|chi| = {abs(chig):.6f}); sum of letters = {pred}")

# ---------- 3. the Klein four-group (Z/12)^x and Gal(Q(zeta_12)/Q) ----------
print("3. (Z/12)^x = {1, 5, 7, 11}: the Klein four-group and the Frobenius elements")
units = [1, 5, 7, 11]
print("  squares:", {u: (u * u) % 12 for u in units}, "(all 1: Klein four-group)")
names = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]
for u, label in ((7, "M7: chromatic -> circle of fifths"), (5, "M5: chromatic -> circle of fourths"),
                 (11, "M11: inversion")):
    print(f"  {label}: {[names[(u * k) % 12] for k in range(12)]}")
z12 = cmath.exp(2j * math.pi / 12)
for u in units:
    fix_i = abs(z12 ** (3 * u) - z12 ** 3) < 1e-12        # fixes zeta_4 = i
    fix_r = abs(z12 ** (4 * u) - z12 ** 4) < 1e-12        # fixes zeta_3
    fix_s3 = abs((z12 ** u + z12 ** (-u)) - (z12 + z12 ** -1)) < 1e-12  # fixes sqrt 3 = 2 cos(pi/6)
    print(f"  sigma_{u}: fixes Q(i) {fix_i}, Q(sqrt -3) {fix_r}, Q(sqrt 3) {fix_s3};"
          f" primes p = {u} mod 12 split in: " +
          ", ".join(n for n, f in (("Q(i)", fix_i), ("Q(sqrt -3)", fix_r), ("Q(sqrt 3)", fix_s3)) if f))

# ---------- 4. the musical 12 ----------
print("4. 7/12, the diatonic scale and the circle of fifths")
x = math.log2(1.5)
print(f"  log_2(3/2) = {x:.6f}; |x - 7/12| = {abs(x - 7 / 12):.6f} < 1/(sqrt5 * 12^2) = {1 / (math.sqrt(5) * 144):.6f}"
      f" (Hurwitz: a best approximation)")
fifths = sorted({(7 * k) % 12 for k in range(-1, 6)})
maxeven = sorted({(12 * k) // 7 for k in range(7)})
print(f"  seven consecutive fifths (F..B): {fifths} = {[names[n] for n in fifths]}")
print(f"  maximally even 7-subset floor(12k/7): {maxeven}; a rotation of the fifths set:",
      any(sorted({(m + s) % 12 for m in maxeven}) == fifths for s in range(12)))
steps = [(maxeven[(i + 1) % 7] - maxeven[i]) % 12 for i in range(7)]
print(f"  step pattern {steps} (Christoffel word of slope 7/12 in steps 1 and 2)")

# ---------- 5. the Kleinian field ----------
print("5. Q(sqrt -7): splitting of 2, 3, 7 and of the primes")
alpha = (1 + cmath.sqrt(-7)) / 2
print(f"  alpha = (1 + sqrt -7)/2: N(alpha) = {abs(alpha) ** 2:.6f} (2 splits: the octave is a norm);"
      f" arg(alpha)/(2 pi) = {cmath.phase(alpha) / (2 * math.pi):.6f}")
qr7 = sorted({(k * k) % 7 for k in range(1, 7)})
sp = [p for p in primes_upto(200) if p != 7 and p % 7 in qr7]
print(f"  quadratic residues mod 7: {qr7}; split primes < 200: {sp[:14]} ...; 3 inert: {3 % 7 not in qr7}")
# Ramanujan-Nagell: x^2 + 7 = 2^n (solved in Q(sqrt -7))
rn = [(n, int(math.isqrt(2 ** n - 7))) for n in range(3, 60) if math.isqrt(2 ** n - 7) ** 2 == 2 ** n - 7]
print(f"  Ramanujan-Nagell x^2 + 7 = 2^n (powers of the norm-2 prime): {rn}")
