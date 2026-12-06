\\ GP helpers for zeta12_beilinson_bloch.py: CM forms f_{psi^j} and the Rankin-Selberg L-function of two of them
\\ (Euler factors at bad primes: f ramified, g unramified there, so L_p = prod over the unramified Satake parameter).
cmform(E, D, j) =
{
  my(P = select(p -> p > 3, primes(40)), tg);
  tg = vector(#P, t, my(p = P[t], a = ellap(E, p), s0 = 2, s1 = a);
     if(kronecker(D, p) == -1, 0, if(j == 0, 2, for(u = 1, j - 1, [s0, s1] = [s1, a*s1 - p*s0]); s1)));
  foreach([1,3,4,9,16,27,32], N,
     my(ch = if((j+1) % 2, D, 1));
     if(ch != 1 && N % abs(ch), next);
     my(mf = mfinit([N, j + 1, ch], 0));
     if(mfdim(mf) == 0, next);
     my(Bs = mfeigenbasis(mf));
     for(i = 1, #Bs, my(c = mfcoefs(Bs[i], P[#P]));
        if(vector(#P, t, c[P[t] + 1]) == tg, return([N, j + 1, ch, Bs[i]]))));
  0
}
eulerfac(F, G, a, b, p) =
{
  my(k1 = F[2], k2 = G[2], x = 'X, ap = a[p+1], bp = b[p+1], w1 = kronecker(F[3], p), w2 = kronecker(G[3], p));
  if(F[1] % p == 0, return(1 - ap*bp*x + ap^2*w2*p^(k2-1)*x^2));
  if(G[1] % p == 0, return(1 - ap*bp*x + bp^2*w1*p^(k1-1)*x^2));
  1 - ap*bp*x + (ap^2*w2*p^(k2-1) + bp^2*w1*p^(k1-1) - 2*w1*w2*p^(k1+k2-2))*x^2
    - ap*bp*w1*w2*p^(k1+k2-2)*x^3 + w1^2*w2^2*p^(2*(k1+k2-2))*x^4
}
tensL(F, G) =
{
  my(k1 = F[2], k2 = G[2], m = min(k1, k2) - 1);
  my(co = n -> my(a = mfcoefs(F[4], n), b = mfcoefs(G[4], n)); direuler(p = 2, n, 1/subst(eulerfac(F, G, a, b, p), 'X, X)));
  lfuncreate([co, 0, [0, 1, -m, -m+1], k1 + k2 - 1, F[1]^2 * G[1]^2, 0])
}
