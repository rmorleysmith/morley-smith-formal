"""Odd cohomology of E_i^a x E_rho^b: the CM newforms f_{psi^j} (x) chi and their central values.

H^n(E^a) splits (TauTrack/Zeta12/OddRows.lean) into the Hodge rows and the CM newforms
f_{psi^j}, j = r - s, with multiplicity C(a,r) C(a,s). This script, for E_i = 32a2 (y^2 = x^3 - x)
and E_rho = 27a3 (y^2 + y = x^3), odd j and the four characters chi of Q(zeta_12):
  * finds f = f_{psi^j} (x) chi (weight j+1, trivial character, level 2^a 3^b) by exact a_p
    matching: a_p(psi^j) = s_j with s_0 = 2, s_1 = a_p(E), s_j = a_p s_{j-1} - p s_{j-2};
  * the root number w = (-1)^{k/2} eta_N from the Atkin-Lehner eigenvalue (exact), cross-checked
    against PARI's lfunrootres (printed);
  * the central value: L(f, k/2) vanishes iff the x^{k/2-1} coefficient of the modular symbol
    {0, oo} of the f-eigensymbol (sign (-1)^{k/2-1}) vanishes -- exact linear algebra over Q.
All arithmetic; no floating point in any assertion.
Usage: zeta12_psi_central.py [j-list, default 1,3,5,7,9,11]
"""
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(6 * 10 ** 9)
pari("P = select(p -> p > 3, primes(60))")
pari("psipow(a, p, j) = my(s0 = 2, s1 = a); if(j == 0, return(2)); "
     "for(t = 1, j - 1, [s0, s1] = [s1, a*s1 - p*s0]); s1")
pari("LV = vecsort(concat(vector(8, a, vector(5, b, 2^(a-1) * 3^(b-1)))))")
pari("""central(E, j, d) = my(k = j + 1, tg = vector(#P, t, kronecker(d, P[t]) * psipow(ellap(E, P[t]), P[t], j)));
  foreach(LV, N, if(N > 3000, break); my(mf = mfinit([N, k, 1], 0)); if(mfdim(mf) == 0, next);
    my(B = mfeigenbasis(mf));
    for(i = 1, #B, my(c = mfcoefs(B[i], P[#P]));
      if(vector(#P, t, c[P[t] + 1]) == tg,
        my(eta = mfatkineigenvalues(mf, N)[i][1], w = (-1)^(k/2) * eta, sg = (-1)^((k-2)/2));
        my(M = msinit(N, k, sg), S = mssplit(M, msnew(M)), cv = "none");
        for(u = 1, #S, my(V = S[u]); if(matsize(V[1])[2] != 1, next);
          if(vector(6, t, mshecke(M, P[t], V)[1, 1]) == tg[1..6],
            cv = polcoef(mseval(M, V[1][, 1], [0, oo]), (k-2)/2, 'x); break));
        my(wf = round(real(lfunrootres(lfunmf(mf, B[i]))[3])));
        return([N, k, w, wf, cv]))));
  "not found" """.replace("\n", " "))
J = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [1, 3, 5, 7, 9, 11]
curves = {"E_i": pari("ellinit([0,0,0,-1,0])"), "E_rho": pari("ellinit([0,0,1,0,0])")}
table = {}
for name, E in curves.items():
    for j in J:
        for d in (1, -4, -3, 12):
            r = pari("central")(E, j, d)
            assert str(r) != "not found" and r[4] != "none", (name, j, d)
            N, k, w, wf, cv = int(r[0]), int(r[1]), int(r[2]), int(r[3]), r[4]
            assert w == wf and (w == -1) == (cv == 0)
            table[name, j, d] = w
            print(f"{name:5s} j={j:2d} chi={d:3d}: level {N:4d} weight {k:2d}  w={w:+d}  "
                  f"central symbol coefficient {cv}")
            sys.stdout.flush()
# own-CM twist invisible for every j: the chi_own row is the trivial row
for name, own, other in (("E_i", -4, -3), ("E_rho", -3, -4)):
    for j in J:
        assert table[name, j, own] == table[name, j, 1]
        assert table[name, j, 12] == table[name, j, other]
print("root numbers (rows 1, chi_-4, chi_-3, chi_12):")
for name in curves:
    for j in J:
        print(f"  {name:5s} j={j:2d}: {[table[name, j, d] for d in (1, -4, -3, 12)]}")
print("all checks passed")
