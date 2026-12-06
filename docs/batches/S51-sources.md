# S51 sources (stage 0(b), 26 Nov 2026)

Grades: `[P]` the source's own text was read (fetched, with the passage reported, or locally); `[S]` a later
source states it (named); `[Lean, TauCeti]` the statement is proved in TauCeti at the pin `522d48f`, and its Lean
statement was read here; `[not found]` no readable text was reached, so the claim stays `[memory]`; `[hand]` a step
derived here, not stated in a source read. §§2–4 were read in three parts, separately; the reading notes
are summarised, not copied.

## 1. Proved in TauCeti (read from the Lean statements)

- **The eta multiplier** `[Lean, TauCeti]`. `etaMultiplier γ` is the 24th root of unity with
  `η(γτ) = ε(γ)√(cτ + d)η(τ)` (`eta_smul`); its value by Dedekind sums for `c > 0` (`etaMultiplier_of_c_pos`:
  `exp(πi((a + d)/(12c) − s(d, c) − 1/4))`); its Kronecker-symbol form (`Kronecker.lean`).
- **Ligozat's criterion, the transformation half** `[Lean, TauCeti]` (`etaQuotient_slash_eq_smul`, docstring citing
  Ono, *The Web of Modularity*, Thm 1.64): if `Σ_{δ∣N} r_δ = 2k`, `24 ∣ Σ δ·r_δ` and `24 ∣ Σ (N/δ)·r_δ`, then
  `f ∣[k] γ = χ(d)·f` on `Γ₀(N)` with `χ(d) = (−1/d)^k·∏_δ (δ/d)^{r_δ}` (Kronecker symbols); `etaQuotientChar` is
  that character modulo `N`.
- **Ligozat's cusp-order formula, as an identity** `[Lean, TauCeti]` (`natCast_div_gcd_mul_etaQuotientOrder`):
  with `etaQuotientOrder N r c = Σ_δ gcd(δ, c)²·r_δ/(24δ)` and the width `w = N/gcd(N, d²)`, the product
  `w·etaQuotientOrder N r d` equals `(N/24)·Σ_δ gcd(d, δ)²·r_δ/(gcd(d, N/d)·d·δ)`. That `etaQuotientOrder` is the order
  at the cusp in the parameter `e(τ)` is proved (`orderAtInfty_etaQuotient_slash`); reading `w` times it as the order
  in the local parameter `e(τ/w)` is stated in TauCeti as an interpretation, not formalised.
- **2-descent** `[Lean, TauCeti]`: the `x − T` map with kernel `2E(K)` (`XSubT.lean`); the Selmer groups and their
  finiteness; `pow_rank_le_card_selmerGroup₂`; `two_mul_card_selmerGroup₂_le_card_selmerGroupA` for any finite set
  `S` of places outside which the coefficients are integral and `v(disc f) ≤ 1`; `pow_rank_add_one_le_prod` when
  `S = ∅` (`RankBound.lean`).
- **An exact rank** `[Lean, TauCeti]`: `y² = x³ − x + 1` has `E(ℚ) ≅ ℤ`
  (`nonempty_addEquiv_int_point_curveX3SubXAddOne`), from the cubic field of discriminant `−23` (unit rank 1, class
  number 1); provenance Stoll's `EllipticCurves` project (Apache-2.0).
- **The level-`N` functional equation** `[Lean, TauCeti]` (`CuspForm.frickeCompletedL_functional_equation`):
  `Λ_N(k − s, f) = i^k·Λ_N(s, g)` for a Fricke companion `g = (√N)^{2−k}·(f ∣[k] W_N)`, with
  `Λ_N(s, f) = Mellin(t ↦ f(it/√N))(s)`.
- **The BSD statement** `[Lean, TauCeti]` (`WeierstrassCurve.BirchSwinnertonDyer`): for every continuation `F` of
  `L(E, s)` to an open set containing 1, the order of `F` at 1 is the rank, and (if `Ш` is finite)
  `F^{(r)}(1)/r! = bsdQuotient E`.

## 2. The BSD ladder

- **The series for `L^{(r)}(E, 1)`** `[P]` (Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §2.13,
  Prop. 2.13.1, (2.13.2); the online text). If the `W_N`-eigenvalue is `ε = (−1)^{r−1}` and the order of vanishing
  is at least `r`, then `L^{(r)}(f, 1) = 2·r!·Σ (a_n/n)·G_r(2πn/√N)`, with
  `G_r(x) = (1/(r − 1)!)·∫_1^∞ e^{−xy}(log y)^{r−1} dy/y`, `G_0 = e^{−x}`, `G_r′ = −G_{r−1}/x`. The sign of the
  functional equation is `−ε`, so `ε = (−1)^{r−1}` is `w = (−1)^r`. Buhler–Gross–Zagier (12) is the same formula.
  The hypothesis is "order at least `r`": the series computes `L^{(r)}(1)` only once the lower derivatives are
  known to vanish.
- **Local images in a 2-descent** `[P]` (Schaefer–Stoll, Trans. AMS 356 (2004), 1209–1231, preprint; Silverman's
  book was not reached). Lemma 4.4: for `v ∤ p`, `#E′(K_v)/θE(K_v) = #E(K_v)[θ]·c_{E′,v}/c_{E,v}`; for `θ = [p]` this
  is `#E(K_v)[p]`. §5: for `v ∣ p`, `#E(K_v)/pE(K_v) = p^{[K_v:ℚ_p]}·#E(K_v)[p]`. With `p = 2`:
  **`#E(ℚ_ℓ)/2E(ℚ_ℓ) = #E(ℚ_ℓ)[2]` for odd `ℓ`, and `2·#E(ℚ₂)[2]` at `ℓ = 2`**. At the real place (Cremona §3.6;
  the last step `[hand]`): `#E(ℝ)/2E(ℝ) = #E(ℝ)[2]/2`.
- **LMFDB** `[P]` (the curve pages, read 26 Nov 2026).

  | | 11.a2 (11a1) | 37.a1 | 389.a1 | 5077.a1 |
  |---|---|---|---|---|
  | rank = analytic rank | 0 | 1 | 2 | 3 |
  | generators | torsion `(5, 5)` | `(0, 0)` | `(0, 0)`, `(1, 0)` | `(1, 0)`, `(2, 0)`, `(0, 2)` |
  | regulator | 1 | 0.051111408239968840 | 0.15246017794314375 | 0.41714355875838397 |
  | `Ω` | 1.2692093042795534 | 5.9869172924639193 | 4.9804251217101102 | 4.1516879830869330 |
  | `L^{(r)}(1)/r!` | 0.25384186085591068 | 0.30599977383405230 | 0.75931650028842677 | 1.7318499001193007 |
  | torsion | 5 | 1 | 1 | 1 |
  | `∏c_p` | 5 (`c₁₁ = 5`, split `I₅`) | 1 | 1 | 1 |
  | analytic `Ш` | 1 | 1 | 1 | 1 |

  The probe's numbers (`rank_ladder_probe.py`) agree with these. `Ω` is the full real period (at 5077 it equals
  Buhler–Gross–Zagier's `∫_{E(ℝ)}|ω|`). The global root numbers `+1, −1, +1, −1` are `[hand]` from the local ones
  (only the page of 11.a showed `ε = 1`; the others did not load). Our generators span LMFDB's lattices: at 389,
  `(−1, 1) = (1, 0) − (0, 0)` `[hand]`; at 5077, with `P₀ = (0, 2)`, `P₁ = (1, 0)`, `P₂ = (2, 0)`, Buhler–Gross–Zagier's
  Table 1 gives `(−3, 0) = −P₁ − P₂`, `(−1, 3) = −P₀ − P₂` and `(0, 2) = P₀`, a change of basis of determinant 1.
  So the probe's basis `(−3, 0), (−1, 3), (0, 2)` has index 1 by the published table, as the probe's regulator
  says.
- **The height** `[P]` (Cremona §3.4): `h(P) = log max{|a|, c²}` for `x = a/c²`, and `ĥ = lim 4^{−n}·h(2ⁿP)`. Of
  the two normalisations in use this is the one appropriate for BSD; Silverman's 1988 paper uses half of it.
  Silverman's algorithm `[S]` (through Cremona; the paper was not reached): `ĥ = ĥ_∞ + 2·log c + Σ_{p∣Δ, p∤c} ĥ_p`,
  with closed forms at the finite primes and Tate's series, made convergent by switching between `x` and `x + 1`,
  at the real place.
- **Buhler–Gross–Zagier** `[P]` (Math. Comp. 44 (1985), 473–481). `y² + y = x³ − 7x + 6`, conductor 5077; `E(ℚ)`
  torsion-free with generators `(0, 2), (1, 0), (2, 0)`; (8) `R = 0.41714355875838396981…`; (9)
  `Ω = 4.15168798308693304988…`; (14) `lim L(E, s)/(s − 1)³ = 1.73184990011930068979…`. `L′(1) ≈ 0` to 13
  decimals, and Gross–Zagier (with no points of small height) forces `L′(1) = 0`, so the order is at least 3.
  **Wording corrected**: Gross–Zagier rules out order 1; that the order is exactly 3 rests on the numerical
  non-vanishing of (14). The paper assumes modularity (verified by Serre and Mestre, note added in proof), and a
  2-descent shows `Ш[2]` trivial.
- **Gross–Zagier** `[P]` (Invent. Math. 84 (1986), 225–320). Ch. I Thm (6.3):
  `L′(f, χ, 1) = 8π²(f, f)·ĥ(c_{χ,f})/(h·u²·|D|^{1/2})`. Ch. V Thm 2.1:
  `L′(E/K, 1) = ‖ω‖²·ĥ(P_K)/(c²·u_K²·|D|^{1/2})`. Ch. I Thm 7.3: if `L(E, 1) = 0` then `L′(E, 1) = α·Ω·⟨P, P⟩` with
  `α ∈ ℚ^×`; the remark after it: sign `−1` and `P` torsion give order at least 3. **Corrections**: the point is
  the trace `P_K ∈ E(K)`, not the Heegner points over the class field; Gross–Zagier assume `D` odd (S. Zhang removed
  this, `[S]` through Miller, arXiv:1010.2431). "Order `≥ 2` makes the Heegner point torsion" is `[hand]` from
  `L(E/K, s) = L(E, s)·L(E^D, s)` and the theorem.
- **Kolyvagin** `[S]` (Gross, "Kolyvagin's work on modular elliptic curves", 1991, Thm 1.3; Miller Thm 4.2; the
  originals: abstracts only). If `P_K` has infinite order then `E(K)` has rank 1 and `Ш(E/K)` is finite.
  **Correction**: "analytic rank `≤ 1` gives rank = analytic rank and `Ш` finite" needs three ingredients
  (Miller Thm 4.4): Kolyvagin; Gross–Zagier; and an auxiliary field `K`, from Waldspurger (1985) or
  Bump–Friedberg–Hoffstein (1990) or Murty–Murty (1991). Papers: Izv. 52:3 (1988), 522–540; Izv. 52:6 (1988),
  1154–1180; "Euler systems", Grothendieck Festschrift II (1990), 435–483.
- **Miller** `[P]` (R. L. Miller, "Proving the Birch and Swinnerton-Dyer conjecture for specific elliptic curves
  of analytic rank zero and one", arXiv:1010.2431v3; read for stage 4(c)). Theorem 1.2: for `E/ℚ` of analytic rank
  at most 1 and conductor below 5000, the `p`-part of the formula holds at every `p`, except for 11 listed pairs of
  a curve and a prime (Table 9). Neither 11a1 nor 37a1 is listed. So, with the analytic order 1 (LMFDB),
  **`Ш(11a1/ℚ)` and `Ш(37a1/ℚ)` are trivial, and the full formula holds for both curves**. Ingredients: at 2, by
  2-, 4- and 8-descents (Thm 7.1); at 3, by 3-descent (Thm 7.2); 11a at 5, Mazur's Eisenstein-ideal paper (§8); at
  the other primes, Kato's bound, Heegner indices with Kolyvagin and Jetchev, and Stein–Wuthrich (Thm 7.5, 7.7).
  The paper states that the proof assumes the software ran without errors. On rank `≥ 2`: the analytic order of `Ш`
  is not known to be rational for any curve; there are 589 isogeny classes of rank 2 below 5000, all with analytic
  `Ш` equal to 1, and the theorem excludes them (nothing is proved for 389a1). The predecessor of
  Grigorov–Jorza–Patrikis–Stein–Tarniţă was not read.
- **Ogg and Mazur** `[S]` (Mazur's text was not reached; by MR0488287, Merel's 2023 survey, and
  Armana–Ho–Papikian, arXiv:2410.05502, §1). Ogg (Proc. Sympos. Pure Math. XXIV, **1973**, 221–231): the class of
  `(0) − (∞)` on `X₀(N)`, `N` prime, has order `n = num((N − 1)/12)`. Mazur (Publ. Math. IHÉS 47 (1977), 33–186):
  `J₀(N)(ℚ)_tors` is cyclic of order `n`, generated by that class; the Eisenstein quotient has finite Mordell–Weil
  group (Ch. III, Thm 3.1, by Mazur's own later citation), and the torsion maps isomorphically onto it.
  **Corrections**: Ogg's paper is of 1973; the order of the cuspidal class is Ogg's, and Mazur's theorem is that it
  is all of the rational torsion.
- **Rank 0 for 11a1, classically** `[S]`, partly `[not found]`. Not located in the textbooks tried. Billing–Mahler
  (J. LMS 15 (1940), 32–43, Lemma 2): `X₁(11)` (the curve 11a3) has exactly 5 rational points (through Lorenzini's
  2024 preprint; their method not seen); rank 0 passes to 11a1 by isogeny. Mazur 1977 at `N = 11`: `n = 5` and the
  Eisenstein quotient is all of `J₀(11)`, so `J₀(11)(ℚ)` is finite, cyclic of order 5.

## 3. Tate and Hodge

- **Tate's conjecture on poles** `[S]`. Tate's own text (Purdue 1963; Harper & Row 1965, pp. 93–110) was not
  reached. Milne, *The Work of John Tate* (arXiv:1210.7459, §4.5): for `k` finitely generated, with `d` its
  transcendence degree, plus 1 in characteristic 0, `ζ_{2r}(V, s)` has a pole of order `dim A^r(V)` at `s = d + r`.
  Over a number field, in the untwisted normalisation: the pole of `L(H^{2k}, s)` is at `s = k + 1`, and its order is
  the rank of the cycles **defined over the base field**. Over a finite field the point is `s = k` (Milne,
  arXiv:0709.3040, Thm 1.5(d)). Li–Zhang (arXiv:2112.15164, Conj. 1.2) restate it for number fields. The conjecture
  is for all finitely generated fields, not only finite ones.
- **Tate 1966** `[P]` (Invent. Math. 2, 134–144). Main Theorem: over a finite field,
  `ℤ_ℓ ⊗ Hom_k(A′, A″) → Hom_G(T_ℓA′, T_ℓA″)` is bijective. In the proof of §3 Thm 3:
  `NS_k(X × Y) = NS_k(X) × NS_k(Y) × Hom_k(Alb X, Pic Y)`. Thm 4: for products of curves and abelian varieties,
  the rank of `NS_k` is the order of the pole of `ζ` at `s = 1`. For elliptic curves:
  **`NS(E × E′) ≅ ℤ ⊕ ℤ ⊕ Hom(E, E′)`**, everything over `k`. (The same over an algebraically closed field of
  characteristic 0: Rosen–Shnidman, arXiv:1402.2233, Prop. 2.3, `[P]`.)
- **Faltings 1983** `[P]` (Invent. Math. 73, 349–366; the scan's text). §5 Satz 3 (semisimplicity), Satz 4
  (`End_K(A) ⊗ ℤ_ℓ ≅ End_π(T_ℓA)`), Korollar 1 (`Hom_K(A₁, A₂) ⊗ ℤ_ℓ ≅ Hom_π(T_ℓA₁, T_ℓA₂)`), Korollar 2 (isogenous
  iff the local `L`-factors agree), for `K` a number field. The statement for divisors is not in Faltings; it follows
  by Tate's 1966 argument (§3, Thm 3 and 4), which is the citation for "hence divisors".
- **Rankin–Selberg** `[S]` (Rankin 1939, Selberg 1940 and Iwaniec–Kowalski were not reached). The pole: Akbary's IPM
  lecture notes (2006), Thm 78, attributed to Rankin: `L(f × g, s)` has a simple pole at the edge with residue
  proportional to `⟨f, g⟩`, and none if `⟨f, g⟩ = 0`; in the arithmetic normalisation and weight 2 the edge is
  `s = 2`. The prime number theorem for `Σ a_p(f)a_p(g)`: Liu–Ye, Pure Appl. Math. Q. 3 (2007), 481–497, as stated by
  Gillespie–Ji (arXiv:0910.3660, Thm 1.1). **Citation corrected**: Liu–Wang–Ye 2005 (manuscripta math. 118) proves
  Selberg orthogonality (a `1/p`-weighted average), by its abstract; it is not the prime number theorem.
- **The CM factorisation** `[S]` for `Sym²` (Martin–Watkins, arXiv:math/0604095, §3.5 (5):
  `L(Sym²E, s) = L(ψ², s − 1)·L(θ_K, s − 1)`, `ψ` unitary), `[hand]` for the step to
  `L(E ⊗ E, s) = ζ(s − 1)·L(χ_K, s − 1)·L(ψ², s)` (`ψ` arithmetic, up to finitely many Euler factors).
- **Averages** `[S]` over `ℚ` (Martin–Watkins §4.1: the average of `a_p²/p` is 1 in both the Sato–Tate and the CM
  case); `[hand]` for the value 2 over `K` in the CM case. **Wording corrected**: "1 for `E = E′`" is "1 for `E`,
  `E′` isogenous over `ℚ`".
- **Hodge for products of elliptic curves** `[P]` for Gordon's survey (**arXiv:alg-geom/9709030**; the number
  9709025 in our notes was wrong) and for Imai (Kodai 27 (1976), §2: `Hg(E₁ × … × E_n) = ∏Hg(E_i)` for pairwise
  non-isogenous curves, in the three cases all CM, none CM, mixed); `[S]`, through Gordon §3, for Murasaki 1969
  (Hodge classes on `Eⁿ` are generated by divisors, in all degrees) and Murty 1990 (Progr. Math. 91, 141–158: the
  Hodge ring of any `E₁^{n₁} × … × E_r^{n_r}` is generated by divisors). Tate first checked `Eⁿ` and did not publish
  a proof. **Attribution corrected**: Gordon credits Tankeev with simple abelian varieties, not with products of
  elliptic curves; the general Hodge conjecture for such products is Abdulali's (Gordon 10.4.4).
- **Dimension counts**. Non-CM `[S]`: Milne, *The Work of John Tate* §4.5, reports Tate's count
  `rank A^i(A^m) = C(m, i)² − C(m, i − 1)·C(m, i + 1)` for `A` over `ℚ` without CM; at `i = 2` it is
  `m²(m² − 1)/12 = dim S_{(2,2)}(ℂ^m)`. CM `[hand]`: `K¹` acts by `z`, `z̄` on the two eigenlines of `H¹ ⊗ ℂ`
  (Gordon §3), so the invariants of `H^{2k} = ⊕_{a+b=2k} Λ^a ⊗ Λ^b` are `a = b = k`, of dimension `C(n, k)²`; no
  source was found stating the count.
- **Carlson's formula** `[S]` (the Angers paper was not reached): Carlson–Hain, Astérisque 179–180 (1989), (2.1):
  `Ext¹(B, A) ≅ Hom_ℂ(B, A)/(Hom_ℚ(B, A) + Hom_F(B, A))` for rational mixed Hodge structures; integrally, through
  Hain (arXiv:math/0109204, §10.2): `J^p(X) = Ext¹(ℤ, H^{2p−1}(X; ℤ(p)))` for torsion-free lattices.
- **The cycle-class sequence** `[P]` (Esnault–Viehweg, "Deligne–Beilinson cohomology", §7): (7.9)
  `0 → J^p(Y) → H^{2p}_D(Y, ℤ(p)) → Hg^p(Y) → 0` for `Y` complete; Cor. 7.7, the cycle map to `H^{2p}_D` is a ring
  map; Thm 7.11, on homologically trivial cycles it is the Abel–Jacobi map. They credit El Zein–Zucker (1984) and
  Beilinson (1985). The Bloch citations in our notes were not checked and may be misdated: `[memory]`.

## 4. Special cycles, eta quotients, M₂₄

- **Gross–Kudla** `[P]` (Compositio Math. 81 (1992), 143–209). Setting: `N > 1` squarefree; `f`, `g`, `h` weight-2
  newforms **all of level `N`**; sign `ε = −∏ε_p`, `ε_p = −a_p(f)a_p(g)a_p(h)`. When `ε = −1`, the curve `X` is the
  **Shimura curve** of the indefinite quaternion algebra ramified exactly at the `p ∣ N` with `ε_p = −1`; it is
  `X₀(N)` only when every `ε_p = +1`. Conjecture 13.2: `L′(F, 2) = (F, F)/(2πN·2^t)·⟨Δ_F, Δ_F⟩` (Beilinson–Bloch
  height of the `F`-component of the modified diagonal; `t` the number of primes dividing `N`).
- **Gross–Schoen** `[P]` (Ann. Inst. Fourier 45 (1995), 649–679). **Title corrected**: "The modified diagonal cycle
  on the triple product of a pointed curve". (0.1): `Δ_e = Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃`; Prop. 3.1:
  homologous to zero.
- **Yuan–Zhang–Zhang on triple products** `[P]` (the two versions on S. Zhang's page; not on arXiv, and not
  published: Lilienfeldt, arXiv:2111.14727, §1, `[S]`). The 2023 version proves the height identity for Hilbert
  modular forms of parallel weight 2 when the representation is unramified everywhere, and in general up to
  `Σ c_p·log p` over the ramified primes, `c_p` algebraic. Over `ℚ` a newform of level `N` is ramified at `p ∣ N`.
  **Wording corrected**: not "YZZ prove Gross–Kudla"; "YZZ (preprint, 2023) prove a totally real generalisation in
  the everywhere unramified case, and in general up to algebraic multiples of `log p` at ramified primes".
- **Yun–Zhang** `[P]` (Ann. of Math. 186 (2017), 767–911, Thm 1.2 and 1.6). Function fields of characteristic
  `> 2`; an étale double cover; `π` everywhere unramified for `PGL₂`; **every even `r ≥ 0`**:
  `|ω_X|·𝓛^{(r)}(π_{F′}, 1/2)/(2(log q)^r)` is the self-intersection of the `π`-part of the Heegner–Drinfeld cycle
  on the moduli of shtukas with `r` legs. `r = 0` is Waldspurger's formula.
- **Darmon's points** `[P]` (Ann. of Math. 154 (2001), 589–639, the author's 2007 revision). `N = pM`, `K` real
  quadratic, `p` inert, the primes of `M` split: Conjecture 7 (the points are global, over narrow ring class
  fields). Bertolini–Darmon (Ann. of Math. 170 (2009), Thm 1) `[P]`: with two primes of multiplicative reduction
  and a sign condition, the genus-character combinations are global points over the genus field, of infinite order
  iff `L′(E/K, χ, 1) ≠ 0`. Rationality over ring class fields in general stays conjectural.
- **Rank 2 over `ℚ`** `[P]` for the pieces, none for the sentence in our notes. Heegner points are torsion in
  analytic rank `> 1` (Darmon–Rotger, "Elliptic curves of rank two and generalised Kato classes", abstract; MSRI
  Publ. 49, preface). Darmon–Rotger conjecture that generalised Kato classes (`p`-adic classes from diagonal
  cycles) give canonical Selmer classes in analytic rank 2; first cases of non-vanishing: Castella–Hsieh,
  arXiv:1809.09066. No `E/ℚ` of rank `≥ 2` is known to have finite `Ш` (C. Li's survey). **Wording corrected**: not
  "Euler systems stop at analytic rank 1"; "no construction of two independent rational points from special points
  or cycles is known for `E/ℚ` of rank 2; Heegner points are torsion there, and the rank-2 analogues (generalised
  Kato classes) are `p`-adic Selmer classes whose link to points is conjectural".
- **Rouse–Webb** `[P]` (arXiv:1311.1460v3; the Adv. Math. 272 reference not verified). Thm 1: exactly 121 levels
  `N ≤ 500` have the graded ring of modular forms generated by eta quotients; in its proof, **no prime level has
  `M₂` spanned by eta quotients**. Thm 2: for fixed weight only finitely many spaces are spanned. Lemma 12: eta
  quotients of weight `k` on `Γ₀(N)`, even weakly holomorphic, exist only for `k` divisible by 12, 6, 4 or 2,
  according to the elliptic points; its proof gives `η(z)²η(pz)² ∈ M₂` for `p ≡ 11 (mod 12)` (so 11 and 23).
  Applied here `[hand]`: `37 ≡ 1 (mod 12)`, so level-37 eta quotients exist only in weights divisible by 12 (our
  check `a + 37b ≡ 4 + 12b ≢ 0 (mod 24)` agrees); at 389, only in weights divisible by 4; at 23 the only weight-2
  eta quotient is `η(z)²η(23z)²`, so `S₂(Γ₀(23))` (dimension 2) is not spanned.
- **Ligozat** `[P]` (Mém. SMF 43 (1975), 5–80). Prop. 3.1.1: the weight-2 criterion (`r_δ ≥ 0`, the two sums
  `≡ 0 (mod 24)`, `Σr_δ = 4`, `∏(N/δ)^{r_δ}` a square ⇒ a cusp form); its table gives `η(z)²η(11z)²` at 11. Prop.
  3.2.8: the cusp-order formula, as we state it. **Attribution corrected**: the general weight-`k` criterion with
  the character `((−1)^k·∏δ^{r_δ}/d)` is Newman's (Proc. LMS 1957, 1959) and Gordon–Hughes's (Contemp. Math. 143,
  1993), `[S]` (Savitt, arXiv:2507.16225, Thm 1.1; Banerjee–Kane, arXiv:2508.20573). Ono's Thm 1.64 (TauCeti's
  citation) was not read.
- **`M₂₄`** `[S]` (Contemp. Math. 45 was not reached). Dummit–Kisilevsky–McKay: exactly 30 multiplicative eta
  products, indexed by partitions of 24, among them `[11², 1²]` (weight 2, level 11, trivial character); by
  He–McKay, arXiv:1308.5233, §2. Mason: the eta product of each `M₂₄` cycle shape has Fourier coefficients that are
  virtual characters of `M₂₄`; all 21 cycle shapes are among the 30; by Cheng, arXiv:1005.5415, §3. Which result is
  in which paper was not checked against the originals.

## 5. Regrading of the plan (the unpublished plan of S51)

Every `[memory]` of the plan, with its new grade. The plan's text was corrected in the same commit.

| Plan | Claim | New grade | Correction |
|---|---|---|---|
| §1 | The cycle-class diagram: `0 → J^p → H^{2p}_D → Hg^p → 0`, Abel–Jacobi on the left | `[source, P]` (Esnault–Viehweg §7); Carlson's `Ext¹` `[source, S]` | the citation "Bloch 1984" is dropped (not checked) |
| §1 | Tate: rank of algebraic classes = order of the pole at `s = k + 1` | `[source, S]` (Milne) | **classes defined over the base field**; over a finite field the point is `s = k` |
| E3 | `r_p` even makes the character trivial ("Ligozat's criterion") | `[Lean, TauCeti]`; `[source, S]` for the attribution | the weight-`k` criterion is Newman's and Gordon–Hughes's; Ligozat's Prop. 3.1.1 is weight 2 |
| E4 | the cuspidal class has order `n_p`; rank 0 on the Eisenstein side | `[source, S]` | the order is Ogg's (1973, not 1974); Mazur: it generates the rational torsion, and the Eisenstein quotient is finite |
| E5 | Rouse–Webb on eta quotients spanning | `[source, P]` | **it answers E5**: no prime level has `M₂` spanned; on the ladder only `S₂(Γ₀(11))` is; no weight-2 eta quotient exists at 37, 389, 5077 (`[hand]` from Lemma 12, to assert in stage 14) |
| R0 | Silverman's height algorithm | `[source, S]` (Cremona §3.4); the normalisation `[source, P]` | Cremona's height is twice Silverman's and is the one for BSD |
| R5 | Gross–Kudla; Yuan–Zhang–Zhang | `[source, P]` | Shimura curve in general; squarefree `N`, one level; Yuan–Zhang–Zhang is an unpublished preprint, complete only where unramified; the book of 2013 is a different theorem |
| R5 | Yun–Zhang | `[source, P]` | function fields, characteristic `> 2`, unramified, even `r`, shtukas |
| T0 | Rankin–Selberg pole; prime number theorem | `[source, S]` | Liu–Ye 2007, not Liu–Wang–Ye 2005; the mean is 1 for curves isogenous over `ℚ`; "2 over `ℚ(i)`" is `[hand]` |
| T2 | `dim Hdg⁴(Eⁿ) = n²(n² − 1)/12` without CM | `[source, S]` (Tate's count, through Milne) | "skew Howe duality" replaced by the source's formula `C(n, 2)² − C(n, 1)·C(n, 3)` |
| T2 | products of elliptic curves: Hodge classes spanned by divisors | `[source, S]` (Murasaki, Murty, through Gordon `[P]`) | the CM count `C(n, 2)²` is `[hand]`; Gordon is arXiv:alg-geom/9709030 |
| §5 | "Euler systems stop at analytic rank 1" | replaced | see §4, rank 2 over `ℚ`; and §2, Kolyvagin's three ingredients |

**Still `[memory]` after this stage** (named, so that nothing is hidden):
- that `Ш(11a1)` is trivial: **graded in stage 4(c)**, `[source, P]` (Miller, Thm 1.2; §2 above). No longer
  `[memory]`.
- the sources for modularity of 11a1 in the form used (Eichler–Shimura for `X₀(11)`) and for its Manin constant
  being 1: not read.
- the Dedekind–Rademacher homomorphism (stage 1 ledger): **treated in stage 7**. Its formula is derived from
  Dedekind's formula for `log η` and checked by script against the product (`eisenstein_split.py`, G); the name,
  and Mazur's use of it, stay `[memory]` (§7).
- Bloch's papers; Ono's Thm 1.64; the Adv. Math. reference of Rouse–Webb; the originals of Rankin, Selberg,
  Silverman 1988, Mazur 1977, Tate 1965, Carlson 1980, Kolyvagin, Dummit–Kisilevsky–McKay and Mason (each reached
  only through a later source, graded `[S]` above).

**Found by hand while regrading** (`[hand]`; each is assigned in the ledger):
- For one newform `f = g = h` of prime level `N`, the Gross–Kudla sign is `ε = −ε_N = a_N(f)³ = a_N(f)`, and
  `a_N(f)` is the root number of `f`: `+1, −1, +1, −1` at 11a1, 37a1, 389a1, 5077a1 (`[script]` since stage 2:
  `rank_ladder_heights.py`, block C). So the cycle case `ε = −1` is the rungs of odd rank, on
  `X₀(N)³`, and not 389. There `L(f ⊗ f ⊗ f, s) = L(Sym³f, s)·L(f, s − 1)²` vanishes to order `≥ 2` at the centre, so
  the derivative that the conjecture equates to a height is 0. The diagonal cycle with three equal forms does not
  see rank; Darmon–Rotger use one form of weight 2 and two of weight 1 (`[memory]` for the weights).
- Over `ℚ`, `E_i × E_i` has `ρ = 3` and a simple pole; over `ℚ(i)`, `ρ = 4` and a double pole. The rung "ρ = 4" of the
  plan is a statement over `ℚ(i)`.

## 6. The Artin–Tate formula (stage 5(d), 26 Nov 2026)

- **The formula** `[P]` (Tate, "On the conjecture of Birch and Swinnerton-Dyer and a geometric analog", Séminaire
  Bourbaki 1965/66, exp. 306, p. 426, conjecture (C), "Mike Artin and I conjecture"). For a smooth projective
  surface `X` over `𝔽_q`: `Br(X)` is finite, and
  `P₂(X, q^{−s}) ~ #Br(X)·|det(D_i·D_j)|/(q^{α(X)}·(#NS(X)_tors)²)·(1 − q^{1−s})^{ρ(X)}` as `s → 1`, with
  `α(X) = χ(X, O_X) − 1 + dim PicVar(X)` ((4.2), p. 427). `NS(X)` is the image of `Pic(X)` in `NS(X̄)`, so
  everything is over `𝔽_q`. For an abelian surface `α = 1`.
- **Its equivalence with the formula for the generic fibre** `[P]`. In Tate's talk this is **conjecture (d)**
  (p. 427), not a theorem: for `f : X → V` onto a curve with connected fibres and smooth generic fibre, (B) for the
  Jacobian of the generic fibre is equivalent to (C) for `X`. Tate says it is checked when `f` is smooth with a
  section, which covers `E × E → E`. Theorem 3.1 there: with a section, `0 → Br(V) → Br(X) → Ш(V, A) → 0`, and
  `Br(V) = 0` for a complete curve. Proved in general by Liu–Lorenzini–Raynaud (Invent. Math. 159 (2005),
  Theorem 2).
- **From the Tate conjecture to the formula** `[P]` (Milne, Ann. of Math. 102 (1975), 517–533). Thm 4.1 and 6.1,
  for odd characteristic: the Tate conjecture for divisors implies the formula. The restriction `p ≠ 2` was removed
  by Milne himself (his notes on the paper; Amer. J. Math. 108 (1986), Thm 0.4(b)).
- **Constant abelian varieties** `[P]` (Milne, Invent. Math. 6 (1968), 91–105, Theorem 3 and its Corollary). For a
  constant abelian variety `B` over the function field `K` of a curve with Jacobian `A`: `Ш(B/K)` is finite,
  `q^{gd}·∏_{a_i ≠ b_j}(1 − a_i/b_j) = #Ш(B/K)·|det⟨p_i, p′_j⟩|`; `Hom_k(A, B) → B(K)` is an isomorphism modulo
  torsion; the height pairing is the trace form; `B(K)_tors = B(k)`; and the conjecture of Birch and
  Swinnerton-Dyer for `B/K` "reduces to" that theorem. **Corollary (p. 102): `Br(E₁ × E₂)` has `(n₁ − n₂)²`
  elements for two curves that are not isogenous (`n_i = #E_i(k)`), and `Br(E × E)` has `(End_k(E) : ℤ[F])²`
  elements for `E` not supersingular.** These are the two formulas of `artin_tate_products.py`. The supersingular
  case over a prime field (11a1 at `p = 19` in our table) is not in the Corollary as stated; it is our reading of
  the formula (`[hand]`; Milne's remarks on his 1968a paper cover an irreducible Frobenius
  polynomial, `[S]`).
- **The Tate conjecture for these surfaces** `[P]` (Tate, Invent. Math. 2 (1966), Theorem 4): for a product of
  curves and abelian varieties, the rank of `NS_k` is the order of the pole at `s = 1`. So the formula is a theorem
  for `E × E′` over `𝔽_p`, every `p`.
- **The order of `Br` is a square** `[P]` (Liu–Lorenzini–Raynaud 2005, Theorem 1; a step corrected in 2018, the
  conclusion unchanged): for a smooth proper geometrically connected surface over a finite field, if the `ℓ`-part
  of `Br(X)` is finite for some `ℓ`, then `#Br(X)` is a square.
- Not read: Gordon 1979, Kato–Trihan, Illusie.

## 7. Modular symbols and the two Eisenstein classes (stage 7, 26 Nov 2026)

Nothing in this section was read in stage 7: every item is `[memory]`, and what the stage asserts by script is
marked beside it. To be read before the package quotes any of them (stage 15).

- **Manin symbols** `[memory]` (Manin, "Parabolic points and zeta functions of modular curves", Izv. Akad. Nauk
  SSSR 36 (1972)): the symbols `(c : d) ∈ P¹(ℤ/N)` generate `H₁(X₀(N), cusps; ℤ)`, with the relations
  `x + xS = 0` and `x + xR + xR² = 0`. Used as the definition of `M*` in `eisenstein_split.py`, as in S48's
  `x0_23_exact.py`.
- **Hecke operators on Manin symbols** `[memory]` (Merel, "Universal Fourier expansions of modular forms", 1994):
  `T_q` by the matrices `(a b; c d)` with `a > b ≥ 0`, `d > c ≥ 0`, `ad − bc = q`. `[script]`: they commute with
  each other and with `ι`, `T_q δ = (q + 1)δ`, and `a₂` of each curve occurs as an eigenvalue.
- **Manin–Drinfeld** `[memory]`: the difference of two cusps is torsion in the Jacobian, so the path `{0, ∞}` has a
  rational projection to `H₁(X₀(N), ℚ)`. `[script]`: the projection and its denominator at four levels.
- **Dedekind's formula** `[memory]` (Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Thm 3.4):
  for `c > 0`, `log η(γτ) = log η(τ) + ½·log((cτ + d)/i) + πi·((a + d)/(12c) − s(d, c))`; the reciprocity law
  `s(h, k) + s(k, h) = −1/4 + (h/k + k/h + 1/(hk))/12`. `[script]`: reciprocity against the defining sum, and the
  resulting `Φ_N` against the product for `η`. TauCeti has the multiplier in this form (§1).
- **Mazur 1977** (§2 for what was reached through later sources). `[memory]` for: the Shimura subgroup `Σ` (the
  kernel of `J₀(N) → J₁(N)`, of order `n`, dual to the covering `X₂(N) → X₀(N)` whose group is the quotient of
  `(ℤ/N)^×` of order `n`); `C ∩ Σ = 0` for `n` odd; both are killed by the Eisenstein ideal `I`; the description
  of `I/I²` by `T_q − q − 1 ↦ (q − 1)·log q`; the good primes. `[script]`: the identity
  `T_q v_log = (q + 1)·v_log + (q − 1)·log q·δ (mod n)` at `q ≤ 7` and four levels. No section numbers are given:
  none was checked.
- **Merel's pairing** `[memory]` (Merel, "L'accouplement de Weil entre le sous-groupe de Shimura et le
  sous-groupe cuspidal de `J₀(p)`", J. reine angew. Math. 477 (1996)): a formula for the Weil pairing of `C` and
  `Σ`. Not used; a lead.
- **Atiyah** `[memory]` ("The logarithm of the Dedekind η-function", Math. Ann. 278 (1987)): the
  Dedekind–Rademacher function as a signature defect, an eta invariant and a framing correction. For
  the unpublished notes on physical parallels A18 only.
- **Tate's algorithm** `[memory]`: for split multiplicative reduction `c_p = v_p(Δ)`. Used for `c₁₁ = 5, 1, 1` on
  11a1, 11a2, 11a3 (for 11a1 this is `[Lean]`, S48 stage 12(d)).
- **LMFDB** `[memory]`: `#T(11a2) = 1`; for 37b1, `#T = 3` and `c₃₇ = 3`.

## 8. Mazur–Tate elements (stage 12(B), 27 Nov 2026)

- B. Mazur and J. Tate, "Refined conjectures of the 'Birch and Swinnerton-Dyer type'", Duke Math. J. 54 (1987),
  711–750. `[source, P]` for the existence of the paper and the definition of `θ_M` from modular symbols; the shape of
  the conjectures (weak vanishing `θ_M ∈ I^r`; the leading term in `I^r/I^{r+1}` as a `G`-valued regulator) is
  `[memory]` until the paper is read. Stage 12(B) checks only weak vanishing, by script.

## 9. The `p`-adic `L`-function and Iwasawa theory (stage 12(C)(i), 27 Nov 2026)

The reading notes are summarised here.
- K. Kato, "p-adic Hodge theory and values of zeta functions of modular forms", Astérisque 295 (2004), Theorem
  17.4 `[source, P]` (the numdam text, OCR noisy). Hypothesis: good ordinary reduction at `p`. (1) `X` is
  `Λ`-torsion. (2) `L_p ∈ Λ ⊗ ℚ`, and `length_𝔭 X ≤ ord_𝔭 L_p` at every height-one prime `𝔭` not containing `p`.
  (3) Under `p ≠ 2` and the big-image condition 12.5.2 (the image of `Gal(ℚ̄/ℚ(ζ_{p^∞}))` contains `SL₂(ℤ_p)`), the
  same at every height-one prime, with `L_p ∈ Λ`. Stage 12(C)(i) uses only (1) and (2) at `𝔭 = (T)`; nothing there
  excludes `p = 3`.
- B. Mazur, "Rational points of abelian varieties with values in towers of number fields", Invent. Math. 18 (1972):
  the control theorem (finite kernel and cokernel of `Sel_{p^∞}(E/ℚ_n) → Sel_{p^∞}(E/ℚ_∞)^{Γ_n}` at good ordinary
  `p`) `[source, S]`, from Greenberg, "Iwasawa theory for elliptic curves" (arXiv math/9809206), Thm 1.2. The step
  `corank Sel(ℚ) ≤ ord_T char(X)` is `[hand]` (structure theorem), and is the chain of Stein–Wuthrich §10.
- W. Stein and C. Wuthrich, "Algorithms for the arithmetic of elliptic curves using Iwasawa theory", Math. Comp. 82
  (2013) `[source, P]` (author preprint). Thm 6.1 (Schneider, Perrin-Riou, Jones): `ord_T char(X) ≥ r`, with equality
  if and only if the `p`-adic height is non-degenerate and `Ш[p^∞]` is finite. Thms 7.3, 7.4: `char(X)` divides
  `L_p` (integrally when `ρ_p` is surjective, up to `p^m` otherwise). **Thm 12.3: for the rank-2 curve of conductor
  389, `Ш[p] = 0` for every good ordinary `p < 48 859` except `p = 16 231`**, the exception because `v_p(Reg_p) = 3`
  there. Thm 1.1: `Ш[p] = 0` for curves of rank `≥ 2`, conductor `≤ 30 000`, non-CM, good ordinary `5 ≤ p < 1000`
  with `ρ̄_p` surjective. Their example curve was not matched to 389a1 beyond conductor and rank.
- B. Mazur, J. Tate and J. Teitelbaum, "On p-adic analogues of the conjectures of Birch and Swinnerton-Dyer",
  Invent. Math. 84 (1986) `[source, S]`, from Greenberg and from Stein–Wuthrich Conj. 5.1. The functional equation
  `L_p(E, 2 − s) = w_E⟨N⟩^{s−1}L_p(E, s)`; the conjecture `ord_{T=0} L_p = r` at good ordinary `p`, and
  `L_p^*(E, 0) = (1 − 1/α)²·∏c_v·#Ш/#E(ℚ)_tors²·Reg_γ`, `Reg_γ = Reg_p/log_p(κ(γ))^r`, as an exact equality. The
  measure's normalisation in `padic_L.py` is `[memory]`; the checks (distribution relation, `a₀ = (1 − 1/α)²[0]`)
  confirm it.
- Normalisation of the `p`-adic height (a second reading). Stein–Wuthrich (4.1)
  `[source, P]`: `ĥ_p(P) = 2 log_p(e(P)/σ_p(P))`, `e(P)` the square root of the denominator of `x(P)`. There is no
  `1/p`. The pairing carries the `1/2`, and `Reg_γ = Reg_p/log_p(κ(γ))^r`. Their footnote says the factor 2 relative
  to Mazur–Stein–Tate is what makes the conjecture hold unmodified. Mazur–Stein–Tate, "Computation of p-adic heights
  and log convergence", Doc. Math. Extra Vol. Coates (2006), (1.1) `[source, P]`: `h_p = (1/p) log_p(σ/d)`, with the
  pairing `h(P) + h(R) − h(P + R)` (no `1/2`). Their §4.3 table gives the regulator of 389a1:
  `1 + 2·5 + 2·5² + 4·5³ + 3·5⁴ + …` at 5 and `6 + 3·7² + 2·7³ + …` at 7. Stage 12(C)(ii) reproduces both, as
  `Reg_p/p²` in Stein–Wuthrich's normalisation, and finds the formula exact with constant 1 in that normalisation.
- K. Kedlaya, "Counting points on hyperelliptic curves using Monsky–Washnitzer cohomology", J. Ramanujan Math. Soc.
  16 (2001) `[memory]`: the algorithm. The script's checks (trace `a_p`, determinant `p`) validate the implementation
  without the paper. The relation of the unit-root line to `c` (Katz; Mazur–Stein–Tate §3) is `[memory]`. The script
  checks it by the integrality of `σ`, which singles out `c`.
- Serre, "Propriétés galoisiennes des points d'ordre fini des courbes elliptiques" (1972), Prop. 21: for a semistable
  curve, `ρ̄_{E,p}` irreducible implies surjective `[memory]`. Stein–Wuthrich Prop. 7.2: for `p ≥ 5`, `ρ̄_p` surjective
  iff `ρ_p` surjective `[source, P]`.

## 10. Kolyvagin's derived classes (stage 12(E), 27 Nov 2026)

None of these was read in this stage; all are `[memory]`, and the script checks what it uses directly.
- B. Gross, "Kolyvagin's work on modular elliptic curves", in *L-functions and Arithmetic* (Durham 1989), LMS
  Lecture Notes 153 (1991) `[memory]`: the derived operators `D_ℓ = Σ iσ^i` with `(σ − 1)D_ℓ = ℓ + 1 − Tr`; the
  norm relation `Tr_{K_ℓ/K} y_ℓ = a_ℓ y_K` (checked numerically); the classes `κ_n` and their Selmer property; the
  action of complex conjugation `τy_n = −ε σ y_n` up to torsion (checked numerically, with the reflection
  `y_i ↦ −y_{2−i}`). Section numbers are not cited.
- D. Jetchev, K. Lauter and W. Stein, "Explicit Heegner points: Kolyvagin's conjecture and non-trivial elements in the
  Shafarevich–Tate group", J. Number Theory 129 (2009) `[memory]`: Kolyvagin's conjecture verified for 389a1 with
  `K = ℚ(√−7)`, `ℓ = 5`, `p = 3`; and the relation of the conjecture to Selmer coranks at analytic rank `≥ 2`.
- V. Kolyvagin, "On the structure of Selmer groups", Math. Ann. 291 (1991) `[memory]`: the coranks of the
  eigenspaces of `Sel_{p^∞}(E/K)` from the least number of primes carrying a non-zero class.
- D. Cox, *Primes of the form x² + ny²*, Thm 9.4 and its version for orders `[memory]`: `q ∤ D` splits completely in
  the ring class field of the order of discriminant `D` if and only if `q` is represented by the principal form. The
  script also checks that `F` splits into six distinct roots at each prime used.
- H. Darmon, "A refined conjecture of Mazur–Tate type for Heegner points", Invent. Math. 110 (1992) `[memory]`: the
  Heegner element in `ℤ[G] ⊗ E` lies in a power of the augmentation ideal, with leading term a regulator.
- A. Popa, "Central values of Rankin L-series over real quadratic fields", Compositio Math. 142 (2006) `[memory]`
  (stage 12(F)): the square of a genus-character sum of closed-geodesic periods is `√D·L(f ⊗ χ_{D₁}, 1)·
  L(f ⊗ χ_{D₂}, 1)`. S48 8(c) checked the case `χ = 1`, `h = 1` at 11a1 to 30 digits; stage 12(F) uses only the
  vanishing `L(f, 1) = 0` at 37 and 389, and reports the genus-twisted sums without checking the formula.
- Darmon–Lauder–Rotger, "Stark points and `p`-adic iterated integrals attached to modular forms of weight one",
  Forum Math. Pi 3 (2015) `[memory]`: the elliptic Stark conjecture (a `2 × 2` regulator of `p`-adic logarithms).
## 11. Stage 14: eta quotients and the `M₂₄` shapes

- **The chain at prime level** `[hand]`, asserted in `eta_span.py` C. Two eta quotients of level `p` and the same
  weight differ by `u^c`, and the congruences force `r_p ∣ c`. Not taken from Rouse–Webb; their Lemma 12 is the
  weights (B).
- **Genus 0 at prime level** `[memory]`: `X₀(p)` has genus 0 exactly for `p = 2, 3, 5, 7, 13`. Asserted from the genus
  formula for `p < 1000` (D). That `(η(z)/η(pz))^{24/(p−1)}` is then a Hauptmodul is classical (`[memory]`); the
  script asserts only the divisor's degree `n_p = 1` (stage 6) and the spanning.
- **`η(z)η(23z) = (θ_{[1,1,6]} − θ_{[2,1,3]})/2`** `[memory]` (classical; attributed to Hecke in the literature, not
  checked), asserted to `n ≤ 400`.
- **Weight-2 eta quotients that are newforms of elliptic curves** `[memory]`: Martin–Ono (1997) list twelve
  conductors (11, 14, 15, 20, 24, 27, 32, 36, 48, 64, 80, 144). Not read; the six `M₂₄` cases (11, 14, 15, 20, 24, 36)
  are asserted by point counts.
