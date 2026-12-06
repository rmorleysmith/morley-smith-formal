"""Check: <Delta,Delta> = (225/2048) Lambda(Delta,2) Lambda(Delta,3) and
L(Sym^2 Delta, 12) = pi^8 L(Delta,2) L(Delta,3)/693 = (4 pi^2/33) L(Delta,5) L(Delta,6),
with Lambda(s) = (2pi)^{-s} Gamma(s) L(s) = int_1^oo Delta(iy) (y^{s-1} + y^{11-s}) dy."""
import mpmath as mp
mp.mp.dps = 30
N = 60
p = [0] * (N + 1)
for m in range(-20, 21):
    e = m * (3 * m - 1) // 2
    if 0 <= e <= N: p[e] += (-1) ** abs(m)
nz = [(j, pj) for j, pj in enumerate(p) if j and pj]
c = [0] * (N + 1); c[0] = 1
for n in range(1, N + 1):
    c[n] = sum((25 * j - n) * pj * c[n - j] for j, pj in nz if j <= n) // n
tau = [0] + c[:N]
def delta_iy(y):
    q = mp.exp(-2 * mp.pi * y)
    return sum(tau[n] * q ** n for n in range(1, N + 1))
def Lam(s):
    return mp.quad(lambda y: delta_iy(y) * (y ** (s - 1) + y ** (11 - s)), [1, 2, 4, mp.inf])
def L(s):
    return Lam(s) * (2 * mp.pi) ** s / mp.gamma(s)
pet = mp.mpf('1.0353620568043209223478168122e-6')  # value from rankin_selberg_residue.py (10 digits there)
L2, L3, L5, L6 = L(2), L(3), L(5), L(6)
print("Lambda2*Lambda3*225/2048 =", Lam(2) * Lam(3) * 225 / 2048, "  <Delta,Delta> =", pet)
print("L(Delta,5), L(Delta,6) =", L5, L6)
print("pi^8 L2 L3/693        =", mp.pi ** 8 * L2 * L3 / 693)
print("4 pi^2/33 L5 L6       =", 4 * mp.pi ** 2 / 33 * L5 * L6)
print("(pi/2)(4pi)^12/11! <D,D> =", mp.pi / 2 * (4 * mp.pi) ** 12 / mp.factorial(11) * pet)
