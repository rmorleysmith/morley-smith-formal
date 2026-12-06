"""T_2 (Popa-Zagier's element) on P+ = X^2Y^2(X^2-Y^2)^3 and on X^10 - Y^10, degree 10.
Predicts the full even period polynomial of Delta, including the 691.  Exact; not a proof."""
import importlib.util, io, contextlib
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("ha", "hecke_adjoint.py")
ha = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(ha)
p2 = ha.p2
w = 10
Pp = [F(0)]*11
for j, c in {8: 1, 6: -3, 4: 3, 2: -1}.items(): Pp[j] = F(c)
e = [F(0)]*11; e[10] = F(1); e[0] = F(-1)
xi = ha.element(2)
print("support of xi_2:", [(str(c), M) for c, M in xi])
img = ha.hecke(Pp, xi, w)
diff = [x + 24*y for x, y in zip(img, Pp)]
print("P+|xi + 24 P+ =", diff)
c = diff[10]
print("so P+|xi = -24 P+ + c e with c =", c, "; check multiple of e:", all(diff[j] == c*e[j] for j in range(11)))
# r+ = a P+ + alpha e is a tau(2) = -24 eigenvector; e|xi = sigma_11(2) e = 2049 e
alpha_over_a = -c / (2049 + 24)
print("alpha / a =", alpha_over_a, " (2073 = 3 * 691)")
# coefficient of X^10 in r+ relative to X^8: alpha / a; compare with r_0 : r_2 numerics
# r+ coefficients: X^10 -> alpha, X^8 -> a (P+ has X^8 coefficient 1)
# from the period polynomial formula, coeff of X^j Y^(10-j) = (-1)^(10-j) C(10,j) i^(11-j) Lambda(11-j):
# j = 10: -i Lambda(1);  j = 8: C(10,8) i^3 Lambda(3) = -45 i Lambda(3)
print("predicted Lambda(1)/Lambda(3) =", alpha_over_a * 45, " numerics: r0/r2 = 1620/691 =", F(1620, 691))
