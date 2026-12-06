#!/usr/bin/env python3
"""S56, input C of BSD for 27a3: the real period of y^2 + y = x^3.

Checks, to 25 digits (mpmath):
 (F)  4x^3 + 1 = 4 (x - e)((x - a)^2 + b^2),  e = -c, a = c/2, b = sqrt(3) c/2,  c = 2^(-2/3)
 (P1) int_0^1 (1 - s^3)^(-1/2) ds      = B(1/3, 1/2)/3
 (P2) int_0^oo (1 + t^3)^(-1/2) dt     = B(1/3, 1/6)/3
 (S1) int_e^0 (4x^3+1)^(-1/2) dx       = c * (P1)
 (S2) int_0^oo (4x^3+1)^(-1/2) dx      = c * (P2)
 (G)  (2c/3)(B(1/3,1/2) + B(1/3,1/6))  = sqrt(3) Gamma(1/3)^3 / (2 pi)
 (O)  Omega = 2 int_e^oo (4x^3+1)^(-1/2) dx = sqrt(3) Gamma(1/3)^3 / (2 pi)
 (D)  duplication and reflection at the arguments used.
"""
import mpmath as mp
mp.mp.dps = 30
tol = mp.mpf(10) ** (-22)
def close(x, y, name):
    assert abs(x - y) < tol, (name, x, y)
    print(f"({name}) ok")

d = mp.mpf(2) ** (mp.mpf(1) / 3)
c = 1 / d ** 2
e, a, b = -c, c / 2, mp.sqrt(3) * c / 2
for x in [mp.mpf(-3), mp.mpf('0.7'), mp.mpf(5)]:
    close(4 * x ** 3 + 1, 4 * (x - e) * ((x - a) ** 2 + b ** 2), "F")

B = mp.beta
G = mp.gamma
f = lambda x: 1 / mp.sqrt(4 * x ** 3 + 1)
# endpoint singularities removed by s = 1 - v^2 and x = e + v^2
P1 = mp.quad(lambda v: 2 / mp.sqrt(1 + (1 - v * v) + (1 - v * v) ** 2), [0, 1])
# the tail by t = u^(-2)
P2 = mp.quad(lambda t: (1 + t ** 3) ** mp.mpf(-0.5), [0, 1]) + mp.quad(lambda u: 2 / mp.sqrt(1 + u ** 6), [0, 1])
close(P1, B(mp.mpf(1) / 3, mp.mpf(1) / 2) / 3, "P1")
close(P2, B(mp.mpf(1) / 3, mp.mpf(1) / 6) / 3, "P2")
S1 = mp.quad(lambda v: 1 / mp.sqrt(((e + v * v) - a) ** 2 + b ** 2), [0, mp.sqrt(-e)])
S2 = mp.quad(f, [0, c]) + mp.quad(lambda u: 2 * c / mp.sqrt(1 + u ** 6), [0, 1])
close(S1, c * P1, "S1")
close(S2, c * P2, "S2")
target = mp.sqrt(3) * G(mp.mpf(1) / 3) ** 3 / (2 * mp.pi)
close(2 * c / 3 * (B(mp.mpf(1) / 3, mp.mpf(1) / 2) + B(mp.mpf(1) / 3, mp.mpf(1) / 6)), target, "G")
close(2 * (S1 + S2), target, "O")
# (D)
third, sixth = mp.mpf(1) / 3, mp.mpf(1) / 6
close(G(third) * G(2 * third), 2 * mp.pi / mp.sqrt(3), "D reflection")
close(G(sixth) * G(2 * third), G(third) * d ** 2 * mp.sqrt(mp.pi), "D duplication 1/6")
close(G(third) * G(5 * sixth), G(2 * third) * d * mp.sqrt(mp.pi), "D duplication 1/3")
print("Omega =", mp.nstr(target, 25))
print("s56_period27: all checks pass")
