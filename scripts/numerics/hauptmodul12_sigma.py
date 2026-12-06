"""The log-derivative of the Hauptmodul of X0(12) is a sigma Lambert series and a product of four thetas.

t = eta(4z)^4 eta(6z)^2 / (eta(2z)^2 eta(12z)^4) (the Hauptmodul of CS-PADIC section 8, the coordinate of the CM orbit
t^4 - 6t^2 - 24t - 3). With D = q d/dq and phi(q) = sum_n q^(n^2), asserted with exact integer q-series to q^QN:

  (1) eta side:   D log t = -1 - sum_d r_d d sum_n sigma(n) q^(dn),  (r_2, r_4, r_6, r_12) = (-2, 4, 2, -4)
                  (D log eta(dz) = d/24 - d sum sigma(n) q^(dn); Lean: S51 EtaLogDeriv logDeriv_eta_div_eta_mul);
  (2) theta side: D log t = -phi(-q^2)^2 phi(-q^6)^2;
  (3) so (1) = (2) is Liouville's formula for x^2 + y^2 + 3z^2 + 3w^2:
        r(n) = 4 sigma(n) - 8 sigma(n/2) - 12 sigma(n/3) + 16 sigma(n/4) + 24 sigma(n/6) - 48 sigma(n/12),
      read at -q^2. Level-3 analogue in Lean: S56 CubicSystem logDeriv_c_div_b (theta log(c^3/b^3) = a^2).
  (4) the reduction of Liouville to weight one, a(q) = sum q^(m^2+mn+n^2), psi(q) = sum q^(n(n+1)/2):
        3 phi(q)^2 phi(q^3)^2 = a(q)^2 - 2 a(q^2)^2 + 4 a(q^4)^2         (Liouville, since a^2 is a sigma series)
        (I)   3 phi(q) phi(q^3) = a(q) + 2 a(q^4)                           (Lean: Hub/HexSublattice.lean)
        (II)  a(q)^2 - 2 a(q) a(q^4) - 3 a(q^2)^2 + 4 a(q^4)^2 = 0, which with a(q) - a(q^4) = 6q psi(q^2) psi(q^6)
              is a(x)^2 - a(x^2)^2 = 12 x psi(x)^2 psi(x^3)^2, the product of
        (IIa) a(q) + a(q^2) = 2 psi(q)^3/psi(q^3),   (IIb) a(q) - a(q^2) = 6q psi(q^3)^3/psi(q).
      (I) squared plus (II) is Liouville's formula.
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
QN = 400
pari(f"QN = {QN}")
pari("et(d) = eta(q^d + O(q^(QN + 3)))")
pari("tt = q^-1 * et(4)^4 * et(6)^2 / (et(2)^2 * et(12)^4)")
pari("phi(s) = 1 + 2 * sum(n = 1, sqrtint(QN) + 1, s^(n^2)) + O(q^(QN + 1))")
pari("Dlt = q * deriv(tt, q) / tt")

# (2) theta side
assert int(pari("valuation(Dlt + phi(-q^2)^2 * phi(-q^6)^2, q)")) >= QN
# (1) eta side
pari("eis = -1 - sum(n = 1, QN, sigma(n) * (-2 * 2 * q^(2 * n) + 4 * 4 * q^(4 * n) + 2 * 6 * q^(6 * n) - 4 * 12 * q^(12 * n))) + O(q^(QN + 1))")
assert int(pari("valuation(Dlt - eis, q)")) >= QN
# (3) Liouville
pari("T4 = phi(q)^2 * phi(q^3)^2")
sig = lambda n, d=1: int(pari.sigma(n // d)) if n % d == 0 else 0
for n in range(1, QN // 2):
    r = int(pari(f"polcoef(T4, {n}, q)"))
    pred = 4 * sig(n) - 8 * sig(n, 2) - 12 * sig(n, 3) + 16 * sig(n, 4) + 24 * sig(n, 6) - 48 * sig(n, 12)
    assert r == pred, (n, r, pred)
pari("ah(s) = sum(m = -25, 25, sum(n = -25, 25, s^(m^2 + m*n + n^2))) + O(q^(QN + 1))")
pari("pz(s) = sum(n = 0, 30, s^(n*(n+1)/2)) + O(q^(QN + 1))")
for name, ex in [("Liouville via a", "3*phi(q)^2*phi(q^3)^2 - (ah(q)^2 - 2*ah(q^2)^2 + 4*ah(q^4)^2)"),
                 ("(I)", "3*phi(q)*phi(q^3) - ah(q) - 2*ah(q^4)"),
                 ("(II)", "ah(q)^2 - 2*ah(q)*ah(q^4) - 3*ah(q^2)^2 + 4*ah(q^4)^2"),
                 ("odd part", "ah(q) - ah(q^4) - 6*q*pz(q^2)*pz(q^6)"),
                 ("(IIa)", "ah(q) + ah(q^2) - 2*pz(q)^3/pz(q^3)"),
                 ("(IIb)", "ah(q) - ah(q^2) - 6*q*pz(q^3)^3/pz(q)")]:
    assert int(pari(f"valuation({ex}, q)")) >= QN, name
print(f"Liouville = (I)^2 + (II); (I), (II), (IIa), (IIb) to q^{QN}")
print(f"D log t = -phi(-q^2)^2 phi(-q^6)^2 = sigma Lambert series (to q^{QN}); Liouville's formula for "
      f"x^2+y^2+3z^2+3w^2 to n < {QN // 2}")
print("done")
