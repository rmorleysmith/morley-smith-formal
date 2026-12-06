"""Light, hydrogen, the class-number-one fields and the characters mod 12 (20 Nov 2026).
Modelling only.

(1) The rainbow. Seven colours is Newton's choice, made (from memory: Opticks 1704, after earlier
    divisions into fewer) by analogy with the seven notes of the diatonic scale. The spectrum is
    continuous and colour vision is three-dimensional (three cone types). Physical fact tested here:
    the visible band, about 380-750 nm, spans just under one octave of frequency. The twelve
    equal-tempered steps and the seven diatonic steps of that octave are mapped to wavelengths and set
    beside the conventional colour bands.
(2) Hydrogen. The Rydberg formula 1/lambda = R (1/m^2 - 1/n^2) makes every frequency ratio rational.
    The visible Balmer lines (m = 2) and their ratios are set beside just-intonation intervals.
(3) The class-number-one imaginary quadratic fields (Heegner numbers d = 1, 2, 3, 7, 11, 19, 43, 67, 163):
    h(-D) = 1 by counting reduced forms; j(tau_d) is an integer cube times a sign
    (j(i) = 1728 = 12^3, j(rho) = 0, j((1 + sqrt -7)/2) = -15^3, ..., -640320^3), and e^{pi sqrt d} is
    within 744 + small of an integer (Ramanujan's constant for d = 163).
(4) CM curves for the next fields, equations from memory, tested by their CM pattern
    (a_p = 0 exactly for the inert p): Q(sqrt -2): y^2 = x^3 + 4x^2 + 2x; Q(sqrt -11):
    y^2 + y = x^3 - x^2 - 7x + 10.
(5) The characters mod 12: (Z/12)^x = V4 has four characters, 1, chi_-4, chi_-3, chi_12, mutually
    orthogonal; they are the Dirichlet characters of Q(i), Q(sqrt -3), Q(sqrt 3) inside Q(zeta_12).

Output of 20 Nov 2026:
(1) 380-750 nm is a frequency ratio of 1.9737, just under an octave. The 12 equal steps fall 4 in
    red, 1 orange, 3 green, 1 blue and 3 violet. The diatonic band widths (82, 73, 33, 61, 55, 49, 22
    nm) do not match the conventional colour bands (70, 45, 75, 20, 30, 130 nm).
(2) Balmer ratios 27/20 (the just "acute fourth", 21.5 cents above 4/3), 28/25 (7.7 cents below
    9/8), 200/189 and 405/392. All are rational; the musical matches are approximate.
(3) Exactly the nine Heegner discriminants below 2000. The j-values are 12^3, 0, -15^3, 20^3,
    -32^3, -96^3, -960^3, -5280^3, -640320^3. e^(pi sqrt 163) = 262537412640768744.0 to 40 digits'
    working precision, shown to 25.
(4) Both CM curves are confirmed for p < 300.
(5) The Gram matrix of the characters mod 12 is 4 I.
"""
import math

import mpmath as mp

mp.mp.dps = 40
c = 299792458.0

print("=" * 72)
print("(1) the visible octave")
lo, hi = 380e-9, 750e-9
print(f"  380-750 nm: frequency ratio {hi / lo:.4f}  (an octave is 2; 375-750 nm would be exactly 2)")
bands = [("violet", 380, 450), ("blue", 450, 495), ("green", 495, 570), ("yellow", 570, 590),
         ("orange", 590, 620), ("red", 620, 750)]
print("  conventional bands (nm):", ", ".join(f"{n} {a}-{b}" for n, a, b in bands))
names = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]
print("  12 equal steps of the octave 750 nm -> 375 nm (frequency up = wavelength down):")
row = []
for k in range(13):
    lam = 750 * 2 ** (-k / 12)
    col = next((n for n, a, b in bands if a <= lam < b), "ultraviolet" if lam < 380 else "red")
    row.append(f"{names[k % 12]}{'' if k < 12 else chr(39)} {lam:.0f}nm {col}")
print("   ", "; ".join(row))
diat = [0, 2, 4, 5, 7, 9, 11, 12]
print("  the 7 diatonic steps:", ", ".join(f"{names[k % 12]} {750 * 2 ** (-k / 12):.0f}nm" for k in diat))
print("  widths of the 7 diatonic bands (nm):",
      [round(750 * 2 ** (-diat[i] / 12) - 750 * 2 ** (-diat[i + 1] / 12)) for i in range(7)])
print("  widths of the 6 conventional bands (nm):", [b - a for _, a, b in bands])

print("=" * 72)
print("(2) hydrogen: the Balmer series")
R = 1.0967757e7    # Rydberg constant for hydrogen, 1/m (from memory)
just = {"unison 1/1": 1, "minor second 16/15": 16 / 15, "whole tone 9/8": 9 / 8, "minor third 6/5": 6 / 5,
        "major third 5/4": 5 / 4, "fourth 4/3": 4 / 3, "tritone 45/32": 45 / 32, "fifth 3/2": 3 / 2,
        "minor sixth 8/5": 8 / 5, "major sixth 5/3": 5 / 3, "minor seventh 9/5": 9 / 5,
        "major seventh 15/8": 15 / 8, "octave 2/1": 2}
from fractions import Fraction
lines = {n: Fraction(1, 4) - Fraction(1, n * n) for n in range(3, 8)}
for n, f in lines.items():
    lam = 1e9 / (R * float(f))
    print(f"  n = {n} -> 2: 1/4 - 1/{n*n} = {f},  lambda = {lam:.1f} nm")
print("  frequency ratios of consecutive visible lines, nearest just interval:")
for n in range(3, 7):
    r = lines[n + 1] / lines[n]
    name, val = min(just.items(), key=lambda kv: abs(math.log(kv[1] / float(r))))
    cents = 1200 * math.log2(float(r) / val)
    print(f"    H{n+1}/H{n} = {r} = {float(r):.4f}  ~ {name} ({cents:+.1f} cents)")
r = lines[4] / lines[3]
print(f"  H-beta/H-alpha = {r}; 1/m^2 - 1/n^2 is a difference of reciprocal squares: a quadratic form")

print("=" * 72)
print("(3) the class-number-one fields")


def h(D):
    """number of reduced primitive forms of discriminant -D (D > 0)."""
    cnt = 0
    a = 1
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a) == 0:
                cc = (b * b + D) // (4 * a)
                if cc >= a and (b >= 0 or cc > a) and math.gcd(math.gcd(a, abs(b)), cc) == 1:
                    cnt += 1
        a += 1
    return cnt


fund = [D for D in range(3, 2000) if (D % 4 == 3 and all(D % (p * p) for p in range(3, int(D ** 0.5) + 1, 2)))
        or (D % 16 in (4, 8) and all((D // 4) % (p * p) for p in range(3, int(D ** 0.5) + 1, 2)))]
one = [D for D in fund if h(D) == 1]
print(f"  fundamental discriminants -D, D < 2000, with class number 1: {[-D for D in one]}")
for D in (4, 3, 7, 8, 11, 19, 43, 67, 163):
    tau = mp.mpc(0, mp.sqrt(D) / 2) if D % 4 == 0 else mp.mpc(mp.mpf(-1) / 2, mp.sqrt(D) / 2)
    if D == 8:
        tau = mp.mpc(0, mp.sqrt(2))
    j = mp.kleinj(tau) * 1728
    jr = mp.nint(mp.re(j))
    cube = round(abs(int(jr)) ** (1 / 3)) if jr != 0 else 0
    print(f"  d = {D:3d}: j = {mp.nstr(mp.re(j), 25)} = {'-' if jr < 0 else ''}{cube}^3 ? {cube ** 3 == abs(int(jr))}"
          f";  e^(pi sqrt {D if D % 4 else D // 4}) = {mp.nstr(mp.exp(mp.pi * mp.sqrt(D if D % 4 else D // 4)), 25)}")

print("=" * 72)
print("(4) CM curves for Q(sqrt -2) and Q(sqrt -11) (equations from memory, tested)")


def ap(curve, p):
    a1, a2, a3, a4, a6 = curve
    cnt = 1
    for x in range(p):
        r = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - r) % p == 0:
                cnt += 1
    return p + 1 - cnt


def kron(D, p):
    """(-D/p) for odd p not dividing D."""
    return pow((-D) % p, (p - 1) // 2, p) if pow((-D) % p, (p - 1) // 2, p) == 1 else -1


for name, curve, D, bad in (("Q(sqrt -2): y^2 = x^3 + 4x^2 + 2x", (0, 4, 0, 2, 0), 8, {2}),
                            ("Q(sqrt -11): y^2 + y = x^3 - x^2 - 7x + 10", (0, -1, 1, -7, 10), 11, {11})):
    ok = True
    zeros = 0
    tested = 0
    for p in [q for q in range(3, 300) if all(q % r for r in range(2, int(q ** 0.5) + 1)) and q not in bad]:
        a = ap(curve, p)
        inert = kron(D, p) == -1
        ok &= (a == 0) == inert
        tested += 1
    print(f"  {name}: a_p = 0 exactly at the inert primes, p < 300: {ok}")

print("=" * 72)
print("(5) the four characters mod 12")
units = [1, 5, 7, 11]
chars = {"1": lambda a: 1,
         "chi_-4 (Q(i))": lambda a: 1 if a % 4 == 1 else -1,
         "chi_-3 (Q(sqrt -3))": lambda a: 1 if a % 3 == 1 else -1,
         "chi_12 (Q(sqrt 3))": lambda a: (1 if a % 4 == 1 else -1) * (1 if a % 3 == 1 else -1)}
for n, f in chars.items():
    print(f"  {n:22s}: {[f(a) for a in units]}")
G = [[sum(f(a) * g(a) for a in units) for g in chars.values()] for f in chars.values()]
print("  Gram matrix sum_a chi(a) psi(a):", G, "(4 I: orthogonal)")
