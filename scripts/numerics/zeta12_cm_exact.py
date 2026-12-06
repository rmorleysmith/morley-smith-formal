"""The square roots A(l) of the chi-branch values, in exact arithmetic over Q (CS-PADIC section 8b).

Setting (CS-PADIC 8a): S(l) = sum over the four classes of Pic(Z[6i]) of nu(a) psi_E(a)^{-n} w2^{-n} (delta^j f2)(tau_a),
n = l - 2, j = (l - 5)/2, f2 = eta(2z)^3 eta(6z)^3, CM points tau = 2/5 + i/30, 3/5 + i/30, 3/13 + i/78, i/6.

Parametrisation of X_0(12):
  theta1 = eta(2z) eta(12z)^6 / (eta(4z)^2 eta(6z)^3)   weight 1, chi_{-3}, a double zero at infinity and none elsewhere,
  t      = eta(4z)^4 eta(6z)^2 / (eta(2z)^2 eta(12z)^4)  Hauptmodul with a simple pole at infinity.
Every form of weight w on Gamma_0(12) with chi_{-3}^w is theta1^w P(t) with P a polynomial. Asserted exactly from
q-expansions:
  D t = -theta1^2 P0(t),  P0 = f2 / theta1^3 = t (t^2 - 1)(t^2 - 9)        (D = q d/dq; so D t = -f2 / theta1)
  (D - E2/12) theta1 = theta1^3 B(t),  E4 = theta1^4 C(t).
Zagier's modified derivatives f_[r] = theta1^{3 + 2r} P_r(t) then obey the polynomial recursion
  P_{r+1} = (3 + 2r) B P_r - P0 P_r' - r (r + 2)/144 C P_{r-1},
and delta^j f2 / (j! (3)_j) = sum_r (E2*/12)^{j-r}/(j-r)! f_[r]/(r! (3)_r).

At the CM points (asserted at 400 digits):
  (1) t is a root of t^4 - 6 t^2 - 24 t - 3 (one Galois orbit, D4 field of discriminant -2^6 3^3);
  (2) E2*/theta1^2 = -24 (1 + 5t + 3t^2 + t^3);
  (3) u := theta1 pi / (w2 psi_E(a) varpi) satisfies u^2 = 1/(16 t);
  (4) the period Pi(g) := sum_a zeta_24^{nu(a)} u_a g(t_a) of g in Q(t) vanishes for g = t^2 - 6t - 3, and
      |Pi(t^2 + 2t - 3)|^2 = 24 sqrt(2) / 3^(1/4).
So S(l) (pi/varpi)^n = Pi(X_l), with X_l = (16t)^{-(n-1)/2} R_j(t) in Q[t]/(t^4 - 6t^2 - 24t - 3).

Asserted in exact rational arithmetic, l = 7, ..., 231:
  (5) X_l = kappa_l (t^2 + 2t - 3) for l = 3 mod 4 and X_l = kappa_l (t^2 - 6t - 3) for l = 1 mod 4 (kappa_9 = 0), kappa_l in Q:
      the sign -1 zeros are the vanishing of Pi(t^2 - 6t - 3);
  (6) Q(l) = 9720 kappa_l^2 reproduces Q(l) of zeta12_cm_square_roots.py for l = 7, ..., 47, i.e.
      L(chi_l, 1/2) = c_l pi^{l-1} (varpi/pi)^{2l-4} (24 sqrt 2 / 3^{1/4}) kappa_l^2;
  (7) kappa_l = +- 2^a 3^b A(l), A(l) = 1, 1, 1, 7, 187, 11, 39937, ... ;
  (8) 13 does not divide A(l) (l = 3 mod 4); nor do 29 and 37.
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(400)

# ---- exact polynomials from q-expansions ----
pari("QN = 260")
pari("et(d) = eta(q^d + O(q^(QN + 3)))")
pari("th1 = q^2 * et(2) * et(12)^6 / (et(4)^2 * et(6)^3)")
pari("tt = q^-1 * et(4)^4 * et(6)^2 / (et(2)^2 * et(12)^4)")
pari("f2 = q * et(2)^3 * et(6)^3")
pari("E2 = 1 - 24 * sum(n = 1, QN, sigma(n) * q^n) + O(q^(QN + 1))")
pari("E4 = 1 + 240 * sum(n = 1, QN, sigma(n, 3) * q^n) + O(q^(QN + 1))")
pari("Dq(s) = q * deriv(s, q)")
pari("""topoly(G, m) = { my(P = 0, H = G, c, e);
  for (i = 0, m + 5, e = valuation(H, q); if (e > 0 || H == 0, break);
       c = polcoef(H, e, q); P += c * T^(-e); H -= c * tt^(-e));
  if (valuation(H, q) <= 0, error("not a polynomial in t"));
  P }""")
pari("P0 = topoly(f2 / th1^3, 8); A = topoly(Dq(tt) / th1^2, 6)")
pari("B = topoly((Dq(th1) - E2 * th1 / 12) / th1^3, 8); C = topoly(E4 / th1^4, 10)")
assert pari("P0") == pari("T * (T^2 - 1) * (T^2 - 9)")
assert pari("A") == pari("-P0")
assert pari("B") == pari("23/12*T^4 + 2*T^3 - 15/2*T^2 + 9/4")
assert pari("C") == pari("T^8 + 240*T^7 + 2148*T^6 + 4320*T^5 + 270*T^4 - 6480*T^3 - 972*T^2 + 729")
assert pari("valuation(f2 - th1^3 * subst(P0, T, tt), q)") > 250
assert pari("valuation(Dq(tt) + th1^2 * subst(P0, T, tt), q)") > 250
assert pari("valuation(E4 - th1^4 * subst(C, T, tt), q)") > 250
assert pari("valuation(Dq(th1) - E2 * th1 / 12 - th1^3 * subst(B, T, tt), q)") > 250
print("P0 = t(t^2-1)(t^2-9), D t = -theta1^2 P0, B, C: exact")

pari("""Prec(R) = { my(L = vector(R + 1)); L[1] = P0; L[2] = 3 * B * P0 - P0 * deriv(P0, T);
  for (r = 1, R - 1, L[r + 2] = (3 + 2 * r) * B * L[r + 1] - P0 * deriv(L[r + 1], T) - r * (r + 2) / 144 * C * L[r]);
  L }""")
pari("PL = Prec(115)")

# ---- the recursion against delta^j f2 computed from q-series (tau = i/6, 120 digits) ----
pari("ff = T^4 - 6*T^2 - 24*T - 3; eps = -2 * (1 + 5*T + 3*T^2 + T^3)")
pari("Rj(j) = j! * prod(i = 0, j - 1, 3 + i) * sum(r = 0, j, eps^(j - r) / ((j - r)! * r! * prod(i = 0, r - 1, 3 + i)) * PL[r + 1])")
pari("ez(z) = eta(z, 1)")
pari("th1z(z) = ez(2*z) * ez(12*z)^6 / (ez(4*z)^2 * ez(6*z)^3)")
pari("tz(z) = ez(4*z)^4 * ez(6*z)^2 / (ez(2*z)^2 * ez(12*z)^4)")
pari("""E2s(z) = { my(a = 1, b = 0, c = 0, d = 1, w = z, n, t);
  while (1, n = round(real(w)); w -= n; a -= n * c; b -= n * d;
    if (abs(w) < 1, w = -1 / w; t = [-c, -d, a, b]; a = t[1]; b = t[2]; c = t[3]; d = t[4], break));
  my(q = exp(2 * Pi * I * w), e = 1 - 24 * sum(n = 1, 260, n * q^n / (1 - q^n)));
  (e - 3 / (Pi * imag(w))) / (c * z + d)^2 }""")
pari("NF = 2000")
pari("f2v = Vec(q * eta(q^2 + O(q^(NF + 2)))^3 * eta(q^6 + O(q^(NF + 2)))^3)")
pari("""dj(z, j) = { my(y = imag(z), qq = exp(2 * Pi * I * z));
  sum(r = 0, j, binomial(j, r) * (2 + j)! / (2 + r)! * (-1 / (4 * Pi * y))^(j - r)
    * sum(m = 1, NF, f2v[m] * m^r * qq^m)) }""")
for j in (1, 4):
    t, th = pari(f"tz(I/6)"), pari("th1z(I/6)")
    lhs = pari(f"dj(I/6, {j})")
    rhs = th ** (3 + 2 * j) * pari(f"subst(Rj({j}), T, {t})")
    # Rj uses eps = E2*/(12 theta1^2) as a polynomial in t, valid on the CM orbit (checked below)
    assert pari.abs(lhs - rhs) < pari.abs(lhs) * pari("1e-100"), (j, lhs, rhs)
print("delta^j f2 at i/6 = theta1^(3+2j) R_j(t) (j = 1, 4)")

# ---- the CM points ----
pts = [("2/5 + I/30", "1", "-1 - 2*I", 21), ("3/5 + I/30", "1", "-1 + 2*I", 15),
       ("3/13 + I/78", "1", "3 + 2*I", 6), ("I/6", "1/37 + 6/37*I", "-1 + 6*I", 12)]
pari("varpi = gamma(1/4)^2 / (2 * sqrt(2 * Pi))")
tol = pari("1e-350")
us, ts, nus = [], [], []
for z, w2, psi, nu in pts:
    t, th = pari(f"tz({z})"), pari(f"th1z({z})")
    e = pari(f"E2s({z})") / th ** 2
    u = th / (pari(w2) * pari(psi)) * pari("Pi / varpi")
    assert pari.abs(t ** 4 - 6 * t ** 2 - 24 * t - 3) < tol
    assert pari.abs(e + 24 * (1 + 5 * t + 3 * t ** 2 + t ** 3)) < tol
    assert pari.abs(u ** 2 * 16 * t - 1) < tol
    us.append(u); ts.append(t); nus.append(nu)
z24 = pari("exp(2 * Pi * I / 24)")
Om = [sum(z24 ** nu * u * t ** i for u, t, nu in zip(us, ts, nus)) for i in range(4)]
Om_plus = Om[2] + 2 * Om[1] - 3 * Om[0]          # period of t^2 + 2t - 3
Om_minus = Om[2] - 6 * Om[1] - 3 * Om[0]         # period of t^2 - 6t - 3
assert pari.abs(Om_minus) < pari("1e-340")
assert pari.abs(pari.abs(Om_plus) ** 2 - pari("24 * sqrt(2) / 3^(1/4)")) < pari("1e-340")
print("CM orbit: t^4 - 6t^2 - 24t - 3 = 0, E2*/theta1^2 = -24(1+5t+3t^2+t^3), u^2 = 1/(16t);")
print("  period of t^2 - 6t - 3 is 0, |period of t^2 + 2t - 3|^2 = 24 sqrt(2) / 3^(1/4)")

# ---- exact: X_l lies on a line; the square root is its coefficient kappa_l ----
pari("Xl(l) = lift(Mod(Rj((l - 5) / 2), ff) * Mod(16 * T, ff)^(-(l - 3) / 2))")
Q_prev = {7: "3^7*5/2^3", 11: "3^9*5/2", 15: "3^13*5/2^5", 19: "3^17*5*7^2/2^3", 23: "3^19*5*11^2*17^2/2^5",
          27: "2^3*3^25*5*11^2", 31: "3^25*5*39937^2/2^7", 35: "3^27*5*(7*23*1597)^2/2",
          39: "3^31*5*(191*433)^2/2^5", 43: "3^33*5*(7*19*67*179*653)^2/2^3", 47: "3^35*5*(7*11*23*93539221)^2/2^7"}
gp_, gm_ = pari("T^2 + 2*T - 3"), pari("T^2 - 6*T - 3")
A_list = []
for l in range(7, 232, 2):
    X = pari(f"Xl({l})")
    g = gp_ if l % 4 == 3 else gm_
    kappa = pari.polcoef(X, 2, "T")
    assert X == kappa * g and (kappa != 0 or l % 4 == 1), l
    if l % 4 == 1:
        continue
    if l in Q_prev:
        assert 9720 * kappa ** 2 == pari(Q_prev[l]), l
    assert all(int(p) in (2, 3) for p in pari.factor(pari.denominator(kappa))[0])
    a = abs(int(pari.numerator(kappa)))
    while a % 2 == 0: a //= 2
    while a % 3 == 0: a //= 3
    A_list.append((l, a))
    assert a % 13 and a % 29 and a % 37, l
assert [a for _, a in A_list[:11]] == [1, 1, 1, 7, 187, 11, 39937, 257117, 82703, 1041580057, 165657960391]
print("X_l = kappa_l (t^2 + 2t - 3) for l = 3 mod 4 and kappa_l (t^2 - 6t - 3) for l = 1 mod 4, l = 7, ..., 231")
print("Q(l) = 9720 kappa_l^2 for l = 7, ..., 47 (so L(chi_l, 1/2) = c_l pi^(l-1) (varpi/pi)^(2l-4) (24 sqrt 2 / 3^(1/4)) kappa_l^2)")
print("A(l) = kappa_l without 2, 3, l = 7, 11, ..., 63:", [a for l, a in A_list if l <= 63])
print("13, 29, 37 do not divide A(l), l = 7, ..., 231")
print("done")
