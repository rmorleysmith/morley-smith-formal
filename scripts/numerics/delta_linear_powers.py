"""Write D * P- as an integer combination of 10th powers of linear forms (Y - tX)^10, t = ±1..±5,
and recompute {P+, P-} through the reproducing property <R, (xY - yX)^w> = R(x, y).  Exact."""
from fractions import Fraction as F
from math import comb, lcm
p = {1: 4, 3: -25, 5: 42, 7: -25, 9: 4}
# unknowns c_t, t=1..5:  -2*C(10,j) * sum_t c_t t^j = p_j   (j = 1,3,5,7,9)
A = [[F(-2*comb(10, j)*t**j) for t in range(1, 6)] + [F(p[j])] for j in (1, 3, 5, 7, 9)]
n = 5
for c in range(n):
    piv = next(i for i in range(c, n) if A[i][c] != 0); A[c], A[piv] = A[piv], A[c]
    A[c] = [x/A[c][c] for x in A[c]]
    for i in range(n):
        if i != c and A[i][c] != 0:
            f = A[i][c]; A[i] = [x - f*y for x, y in zip(A[i], A[c])]
c = [A[i][n] for i in range(n)]
D = lcm(*[x.denominator for x in c]); nt = [int(x*D) for x in c]
print("c_t =", c); print("D =", D, " n_t =", nt)
Pp = lambda x, y: x**2*y**2*(x**2-y**2)**3
Aev = lambda x, y: Pp(x+y, y) - Pp(x-y, y)
tot = sum(nt[t-1]*(Aev(1, t) - Aev(1, -t)) for t in range(1, 6))
print("sum n_t [A(1,t) - A(1,-t)] =", tot, " = D * {P+,P-} with {P+,P-} =", F(tot, D))
print("values A(1,t), A(1,-t):", [(Aev(1, t), Aev(1, -t)) for t in range(1, 6)])
