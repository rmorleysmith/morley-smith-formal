# Kneser 2-neighbours of the level-37 quaternary lattice: the classes of its genus, their theta
# series, and the linear relations among them.  Certificate search: Lean checks the output.
import itertools, math
from fractions import Fraction as Fr

G0 = [[2,0,1,1],[0,4,-1,-2],[1,-1,10,1],[1,-2,1,20]]
M = 14
R4 = range(4)

def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def det(A):
    A = [[Fr(x) for x in r] for r in A]; n = len(A); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c+1, n):
            f = A[r][c]/A[c][c]
            A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return d
def inv(A):
    n = len(A); A = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [a/A[c][c] for a in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]
def Q(g, x): return sum(g[i][j]*x[i]*x[j] for i in R4 for j in R4)
def box(G, bound):
    Gi = inv(G)
    return [range(-b, b+1) for b in (math.isqrt(int(bound*Gi[i][i])) + 1 for i in R4)]
def theta(G, M):
    r = [0]*(M+1)
    for x in itertools.product(*box(G, 2*M)):
        q = Q(G, x)
        if q <= 2*M: r[q//2] += 1
    return tuple(r)
def short_vectors(G, bound):
    out = {}
    for x in itertools.product(*box(G, bound)):
        q = Q(G, x)
        if 0 < q <= bound: out.setdefault(q, []).append(x)
    return out
def reduce(G):
    G = [[int(x) for x in r] for r in G]
    changed = True
    while changed:
        changed = False
        for i in R4:
            for j in R4:
                if i != j:
                    k = math.floor(Fr(G[i][j], G[j][j]) + Fr(1, 2))
                    if k:
                        T = [[int(a == b) for b in R4] for a in R4]; T[i][j] = -k
                        G2 = mul(mul(T, G), tr(T))
                        if G2[i][i] < G[i][i]: G = G2; changed = True
        order = sorted(R4, key=lambda i: G[i][i])
        if order != list(R4):
            G = [[G[a][b] for b in order] for a in order]; changed = True
    return G
def isometric(G, H):
    sv = short_vectors(G, max(H[i][i] for i in R4))
    ip = lambda x, y: sum(G[i][j]*x[i]*y[j] for i in R4 for j in R4)
    def rec(k, ch):
        if k == 4: return abs(det(ch)) == 1
        return any(all(ip(v, ch[i]) == H[k][i] for i in range(k)) and rec(k+1, ch+[list(v)])
                   for v in sv.get(H[k][k], []))
    return rec(0, [])
def neighbours(G):
    out = []
    for v in itertools.product(range(2), repeat=4):
        if not any(v): continue
        x = next((y for y in ([v[i] + 2*w[i] for i in R4] for w in itertools.product(range(2), repeat=4))
                  if (Q(G, y)//2) % 4 == 0), None)
        if x is None: continue
        Gx = [sum(G[i][j]*x[j] for j in R4) for i in R4]
        if all(c % 2 == 0 for c in Gx): continue
        i0 = next(i for i in R4 if Gx[i] % 2)
        basis = []
        for i in R4:
            e = [0]*4; e[i] = 1
            if i == i0: e[i] = 2
            elif Gx[i] % 2: e[i0] = 1
            basis.append(e)
        coords = mul([x], inv(basis))[0]
        j0 = next(j for j in R4 if int(coords[j]) % 2)
        nb = [[Fr(c) for c in basis[j]] for j in R4 if j != j0] + [[Fr(c, 2) for c in x]]
        assert abs(det(nb)) == 1
        Gn = mul(mul(nb, G), tr(nb))
        assert all(c.denominator == 1 for r in Gn for c in r) and all(Gn[i][i] % 2 == 0 for i in R4)
        out.append(reduce(Gn))
    return out

classes = [reduce(G0)]; queue = [classes[0]]
while queue:
    G = queue.pop()
    for H in neighbours(G):
        if not any(theta(H, 6) == theta(K, 6) and isometric(K, H) for K in classes):
            classes.append(H); queue.append(H)
print(len(classes), "classes")
ths = []
for G in classes:
    t = theta(G, M); ths.append(t)
    A = [[int(37*c) for c in r] for r in inv(G)]
    assert det(G) == 1369 and mul(G, A) == [[37*int(i == j) for j in R4] for i in R4] and all(A[i][i] % 2 == 0 for i in R4)
    print(G, "\n  37*G^-1 =", A, "\n  theta", t)

# The linear relation and the two cusp forms (asserted to the order M computed).
A, B, C, D = ths
assert all(A[n] + B[n] == C[n] + D[n] for n in range(M + 1))
fa = [(C[n] - D[n])//2 for n in range(M + 1)]
fb = [(A[n] - B[n])//2 for n in range(M + 1)]
assert fa == [0, 1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6, -2, 2]
assert fb == [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2, -4, 0]
# T_2 on q-expansions at a level prime to 2: a_n(T_2 f) = a_{2n} + 2 a_{n/2}
T2 = lambda f, n: f[2*n] + (2*f[n//2] if n % 2 == 0 else 0)
assert all(T2(fa, n) == -2*fa[n] for n in range(M//2 + 1))
assert all(T2(fb, n) == 0 for n in range(M//2 + 1))
print("(theta_C - theta_D)/2 =", fa)
print("(theta_A - theta_B)/2 =", fb)
print("theta_A + theta_B = theta_C + theta_D, and T_2 = -2, 0 on the two forms, to order", M//2)

# Calibration: the prime coefficients against point counts on 37a1 (y^2 + y = x^3 - x) and on
# 37b1 (y^2 + y = x^3 + x^2 - 23x - 50).
def ap(p, a2, a4, a6):
    n = 1 + sum(1 for x in range(p) for y in range(p) if (y*y + y - (x**3 + a2*x*x + a4*x + a6)) % p == 0)
    return p + 1 - n
for p in (2, 3, 5, 7, 11, 13):
    assert ap(p, 0, -1, 0) == fa[p] and ap(p, 1, -23, -50) == fb[p]
print("a_p for p <= 13 agree with the point counts on 37a1 and 37b1")
