import cypari2; pari=cypari2.Pari()
curves={'11a1':[0,-1,1,-10,-20],'11a3':[0,-1,1,0,0],'37a1':[0,0,1,-1,0],'27a3':[0,0,1,0,0],'32a (E_i)':[0,0,0,-1,0],'15a1':[1,1,1,-10,-10],'14a1':[1,0,1,4,-6]}
for name,a in curves.items():
    E=pari.ellinit(a); N=int(pari.ellglobalred(E)[0])
    for p in [int(x) for x in pari.factor(N)[0]]:
        lr=pari.elllocalred(E,p); fp=int(lr[0]); cp=int(lr[3]); ap=int(pari.ellap(E,p))
        vj=int(pari.valuation(pari.denominator(E.j()),p)) if E.j()!=0 else 0
        if fp==1:   # multiplicative: Tate curve E = G_m/q^Z, v_p(q) = -v_p(j)
            kind='split' if ap==1 else 'non-split'
            pred = vj if ap==1 else (2 if vj%2==0 else 1)
            assert cp==pred, (name,p)
            print(f"{name:10s} p={p}: {kind:9s} multiplicative, v_p(q)={vj}, c_p={cp} (Tate: {pred}) OK")
        else:
            print(f"{name:10s} p={p}: additive (Kodaira {lr[1]}), no Tate curve, c_p={cp}")
