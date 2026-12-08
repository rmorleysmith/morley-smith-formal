# S74: the Galois strand, from Eisenstein congruences to Selmer classes (5 Dec 2026)

The first two steps of this strand, Eisenstein congruences of weight four and Ribet's lemma by lattice walks, are in
`docs/LATTICE-WALKS.md` (`LatticeWalks/`, `EisensteinCongruences/`). This account is the third step, from a non-split
lattice to a Selmer class (`GaloisSelmer/`).

## 1. The three steps

1. **L-value to congruence.**
   - Cusp form ≡ Eisenstein series modulo a prime dividing an L-value.
   - `docs/LATTICE-WALKS.md` §1–§2: `5.4.a.a` mod 13, `11.4.a.a` mod `(61, √3 − 8)`.
2. **Congruence to non-split lattice.**
   - Ribet's lemma by the lattice walk, for `GL₂`, both parabolics of `GSp₄` and isotropic planes, in every residue
     characteristic.
   - `docs/LATTICE-WALKS.md` §4–§12.
3. **Non-split lattice to Selmer class.** This batch, below.

## 2. Step 3 (a): the class and the condition away from `S`. Done 5 Dec 2026

In `GaloisSelmer/RibetClass.lean` and `GaloisSelmer/RibetUnramified.lean`, standard axioms, no `sorry`.

- **The class.**
  - For `σ` with upper-triangular reduction `(ā b̄; 0 d̄)`, the function `c(g) = b̄(g)/d̄(g)` is a 1-cocycle of `k(ā/d̄)`
    (`extFun_mem_cocycles₁`).
  - Its class in Mathlib's `H¹` vanishes exactly when the reduction splits (`H1π_extCocycle_eq_zero_iff`).
- **Ribet's lemma, read in `H¹`.**
  - `ribet_lemma` gives a nonzero class in `H¹(G, k(ā/d̄))` (`ribet_class`).
  - The other order gives one in `H¹(G, k(d̄/ā))` (`ribet_class_swap`).
  - Both hold when `K[ρ(G)] = M₂(K)` (`ribet_class_both`).
  - The characters are those of `ρ` itself.
- **What the class sees.**
  - The cocycle of the lattice `P O²` depends on `ρ` only modulo `ϖ · det P` (`extFun_eq_of_dvd`).
  - So the class is inflated from the image of `G` in `GL₂(O/ϖ det P)`. Its splitting field lies in the field cut out by
    `ρ mod ϖ det P`.
- **Away from `S`.**
  - Where `ρ` is trivial, every lattice is trivial, and the cocycle vanishes and is constant on cosets
    (`extFun_mul_of_eq_one`).
  - On `G_K = Gal(Kˢ/K)`, a `ρ` trivial on TauCeti's `inertiaOutsideSubgroup K S` descends to `G_{K,S}`. The nonzero class
    lives in `H¹(G_{K,S}, k(ā/d̄))` (`ribet_class_unramifiedOutside`).
  - The hypothesis follows from `ρ` killing local inertia at each `v ∉ S`, given that `ker ρ` is closed
    (`trivial_on_inertiaOutside_of_local`).
  - This is the unramified condition at every finite place outside `S`.
- **Continuity.**
  - The cocycle is constant on cosets of `{g : ρ(g) ≡ 1 mod ϖ det P}` (`extFun_mul_of_mem_congrSubgroup`).
  - So it is locally constant when that subgroup is open (`isLocallyConstant_extFun`).
  - `H¹` here is abstract group cohomology. Moving the class into TauCeti's continuous cohomology is not done.

For `f` of level `N` and the prime `ℓ`, take `S = {ℓ} ∪ {q ∣ N}`. Then `ρ_f` is unramified outside `ℓN` (Deligne, cited, as
in `EisensteinGalois`).

## 3. Step 3 (b): at `q ∣ N`. Done 5 Dec 2026

In `GaloisSelmer/RibetLocal.lean` and `GaloisSelmer/RibetLocalGalois.lean`, standard axioms, no `sorry`.

- **The local shape** (cited, fixed from sources 5 Dec 2026).
  - For a newform of weight `k`, trivial character and `q ∥ N`, the local component is `π_q ≅ St ⊗ μ`, with `μ` unramified
    and `μ(q) = a_q/q^{(k−2)/2}`. Source: Loeffler–Weinstein, arXiv:1008.2796, read from a search snippet, not the full paper.
  - By Carayol's local–global compatibility (1986, `[memory]`), `ρ_f|_{G_q}` is an extension of `μχ^{k/2−1}` by `μχ^{k/2}`
    (up to convention), with inertia acting unipotently through the tame `ℓ`-adic character.
  - Two consequences are used: `ρ_f` kills wild inertia at `q`, and `ρ_f(I_q)` is unipotent. Both are hypotheses in Lean,
    not proved.
- **Our numbers** (cypari2, 5 Dec 2026).
  - `a_5(5.4.a.a) = −5` and `a_11(11.4.a.a) = −11`, so `μ(Frob_q) = −1` in both.
  - The local characters reduce to `−q² ≡ 1` and `−q ≡ q³` (mod 13 and mod 61), matching `ρ̄^{ss} = 1 ⊕ χ̄³`. In fact
    `q² ≡ −1 mod ℓ` in both cases.
- **The Frobenius criterion** (`law_eq_zero_of_frob`).
  - Let `c` be a cocycle of `k(ψ)`, `t` an element with `ψ(t) = 1`, and `F` an element with `c(F t F⁻¹) = c(t^q)`.
  - Then `ψ(F)c(t) = c(F t F⁻¹) = q c(t)`, so `c(t) = 0` when `ψ(F) ≠ q`.
- **Unipotent inertia** (`res_diag_eq_one_of_unipotent`): if `(ρ(t) − 1)² = 0`, then `ψ(t) = 1`.
- **The tame relation** (`map_frob_conj_eq_pow`).
  - TauCeti's Iwasawa relation `σ τ σ⁻¹ = τ^q` in the tame quotient gives `ρ(σ τ σ⁻¹) = ρ(τ)^q` for any `ρ` trivial on
    wild inertia.
  - By `conj_eq_of_eq` the relation passes to every lattice.
- **Result.**
  - `ribet_class_unramified_at_place` (and `_swap_`): the nonzero Ribet class vanishes on the inertia group at `v` when
    `ψ(Frob_v) ≠ Nv`.
  - `ribet_class_unramified_outside_and_at`: one lattice for both conditions, on `G_K`.
- **The examples** (`examples_at_level`).
  - For the `χ̄³` twist, `ψ(Frob_q) = q³`, and `q³ ≢ q` mod `ℓ` for `(5, 13)` and `(11, 61)`. So the `χ̄³` classes are
    unramified at `q`.
  - For the `χ̄⁻³` twist, `ψ(Frob_q) = q⁻³ = q` exactly when `q⁴ ≡ 1 mod ℓ`. That is Billerey–Menares' condition `N^k ≡ 1`
    for `1 ⊕ χ̄^{k−1}` to arise at prime level `N` (arXiv:1309.3717, abstract).
  - So the criterion is silent for the `χ̄⁻³` class exactly when the congruence exists. There the local `H¹` is the Kummer
    line of `q`, and the class may be ramified at `q`. §3a decides it.
- **A witness for the shape** (`SteinbergWitness.lean`, 6 Dec 2026).
  - The hypotheses `hc`, `hspan`, `hu`, `hrel` and `hF` of `ribet_class_unramified_at` hold together, with nonzero
    monodromy, for the units of the Iwahori monoid, `t = (1 0; ϖ 1)`, `I = ⟨t⟩` and `F = (1 0; 0 q)`
    (`steinberg_shape_witness`). This needs `q` a unit of `O` and `q̄² ≠ 1`.
  - Here `F t F⁻¹ = t^q` is the tame relation (Iwasawa; Serre, *Local Fields* IV §2), and `ψ(F) = q̄⁻¹` is the order met at a Steinberg prime.
  - `steinberg_shape_ribet` runs the theorem on the witness. `steinberg_shape_witness_padic` checks the arithmetic
    hypotheses for `ℤ_[5]` and `q = 2`.

## 3a. Step 3 (b′): the `χ̄⁻³` class at `q`. Local part done 5 Dec 2026; ramified, from `NewformRep` in Lean (§3l, 6 Dec 2026)

In `GaloisSelmer/RibetLocalTrivial.lean`, standard axioms, no `sorry`.

- **`H¹_ur = 0` when `ψ(Frob) ≠ 1`** (`law_vanish_inertia_iff_coboundary`).
  - The zero set of a cocycle is a subgroup (`lawKernel`): `c(ab) = ψ(a)c(b) + c(a)`, `c(a⁻¹) = −ψ(a⁻¹)c(a)`.
  - If `c = 0` on a subgroup `J` with `ψ = 1` there, and `ψ(F) ≠ 1`, then `c − d x` with `x = c(F)/(ψ(F) − 1)` is a cocycle
    vanishing on `F` and on `J`, so `c = d x` on `⟨F⟩ ⊔ J` (`law_eq_coboundary_of_mem_sup`).
  - For locally constant `c` and `ψ`, the set `{c = d x}` is closed, so it contains the closure of `⟨F⟩ ⊔ J`
    (`law_vanish_iff_coboundary`). TauCeti's `topologicalClosure_zpowers_sup_inertiaSubgroup` says a Frobenius lift and inertia
    generate `G_{K_v}` topologically.
- **Restriction** (`resCocycle`, `H1π_resCocycle_eq_zero_iff`): `z ∘ ι` is a cocycle of `k(ψ ∘ ι)`, and its class vanishes iff
  `z(ι h) = ψ(ι h)x − x` for some `x`.
- **Result.**
  - `ribet_class_res_eq_zero_iff_unramified`: with `ρ ∘ ι` continuous (congruence subgroups open), unipotent on inertia, and
    `ψ(ι σ_F) ≠ 1`, the nonzero Ribet class restricts to zero in `H¹(G_{K_v}, k(ψ))` iff it vanishes on `ι(I_v)`.
    (`isLocallyConstant_extChar` gives the local constancy of `ψ`.)
  - `ribet_class_res_eq_zero_at_place`: if also `ψ(ι σ_F) ≠ q` and wild inertia is killed, the restriction is zero.
- **The examples** (`examples_frob_ne_one`): `13 ∤ 5³ − 1` and `61 ∤ 11³ − 1`, so `ψ(Frob_q) ≠ 1` for both twists.
  - The `χ̄³` class is locally trivial at `q`: it is unramified there (§3) and `H¹_ur = 0`.
  - The `χ̄⁻³` class is locally trivial at `q` iff it is unramified at `q`. Locally `ψ = ω` on `G_{ℚ_q}` (both unramified, `Frob ↦ q`),
    and `H¹(ℚ_q, μ_ℓ) = ℚ_q^×/ℓ` is the line of the Kummer class of `q`, since `ℓ ∤ q − 1`. That line is ramified.
- **It is ramified at `q`.** In Lean since 6 Dec 2026 from the fields of `NewformRep` (§3l (Z5)): the class spans the
  strict Selmer line, whose nonzero classes are locally nonzero at `q`. The first argument, below, cites FL and Herbrand.
  1. Suppose not. Then the class is unramified outside `ℓ` (§2 and the assumption).
  2. At `ℓ` (Lean side in §3b): `ρ_f` is crystalline with Hodge–Tate weights `0, 3` (`ℓ ∤ N`, Faltings; cited), and `3 ≤ ℓ − 2`, so the reduction
     of the lattice is a Fontaine–Laffaille module. In the FL category the extension of the weight-`0` piece by the weight-`3`
     piece is split (one parameter, killed by a change of basis), the analogue of `H¹_f(ℚ_ℓ, ℚ_ℓ(−3)) = 0`. So the class
     restricted to `G_{ℚ_ℓ}` is zero. (Check: in the other orientation the same computation leaves one parameter, the
     peu ramifié line of `H¹(ℚ_ℓ, μ_ℓ)`.)
  3. Restrict to `G_K`, `K = ℚ(μ_ℓ)`. Since `ψ = 1` on `G_K` the class is a homomorphism, unramified everywhere (split at `ℓ`
     by 2), on which `Δ = Gal(K/ℚ)` acts by `ψ = ω⁻³ = ω^{1−4}`. It is nonzero, by inflation–restriction (`ℓ ∤ |Δ|`).
  4. So `A(ω^{1−4}) ≠ 0` in the class group of `K`. Herbrand's theorem (Washington Thm 6.17 `[memory]`, `i = ℓ − 4` odd,
     `3 ≤ i ≤ ℓ − 2`) gives `ℓ ∣ B₄ = −1/30`. False for `ℓ ≥ 7` (`not_dvd_bernoulli_four_num`).
- **Local picture.** The `G_{ℚ_q}`-stable lattices form a ray, indexed by `m ≥ 0` with `N(T) = ϖ^m(T ∩ L)`, `L` the Steinberg
  line. Inertia acts nontrivially mod `ϖ` iff `m = 0`. The `χ̄³` lattice has `m ≥ 1` (its class is unramified, §3); by the
  argument above the `χ̄⁻³` lattice is at the end `m = 0` of the ray.
- **Expected class.** The `ω⁴`-part of the `q`-units of `K` (Kummer theory, `𝔽(ω⁻³) = μ_ℓ ⊗ ω⁻⁴`). The `q`-units form
  `Ind_{⟨q⟩}^{Δ} 1` modulo units, which contains `ω^{±4}` iff `q⁴ ≡ 1 (mod ℓ)`. Not checked further (in particular, not the
  condition at `ℓ`).
- **Link to Billerey–Menares (necessity).** The same steps work for any even `k` with `ℓ > k + 1` at prime level `q`.
  - If `q^k ≢ 1 (mod ℓ)`, the Frobenius criterion (§3, Lean) makes the `χ̄^{1−k}` class unramified at `q`. Steps 2–4 then give
    `ℓ ∣ B_k`.
  - Local matching at `q` (the Steinberg characters `μχ^{k/2}`, `μχ^{k/2−1}` against `{1, χ̄^{k−1}}`, cited) gives `q^k ≡ 1` or
    `q^{k−2} ≡ 1`.
  - Together: `q^k ≡ 1`, or `q^{k−2} ≡ 1` and `ℓ ∣ B_k`. That is the necessity half of Billerey–Menares' Theorem 1 (with
    `ℓ ∣ num(B_k) ⟺ ℓ ∣ num(B_k/k)`, as `ℓ > k + 1`).
  - Their own proof of necessity uses local characters and a constant-term computation (from a summary of the paper, not
    checked against it). The route here is Ribet's 1976 argument at prime level, with Herbrand's theorem in place of the
    constant term. We do not know whether it is written down; the link is that our Lean criterion is its local step.
  - For `k = 4` no prime `ℓ ≥ 7` divides `B₄`, so `1 ⊕ χ̄³` at prime level `q` forces `q⁴ ≡ 1`, and then the `χ̄⁻³` class is
    ramified at `q`.

## 3b. Step 3 (c): at `ℓ`. Done 5 Dec 2026 for the `χ̄⁻³` class, under cited local shapes

Two routes, both in Lean on our side, each with one cited input.

- **The ordinary route** (`GaloisSelmer/RibetOrdinary.lean`, `GaloisSelmer/OrdinaryExamples.lean`).
  - `resSplit_of_eigenvector`: if `σ̄ = (ā b̄; 0 d̄)` has an eigenvector `(u, v)` with eigencharacter `ε̄`, and `ε̄(t) ≠ ā(t)` for
    some `t`, then `v ≠ 0`, `ε̄ = d̄`, and `b̄ = (u/v)(d̄ − ā)`: the reduction splits.
  - The eigenline of `ρ` is carried to the walk's lattice `P O²` by `adj P` (`adj P · ρ = σ · adj P`), then made primitive
    (`exists_eq_pow_smul_primitive`).
  - `ribet_class_res_eq_zero_of_eigenline`: for `ι : H → G` and an eigenvector of `ρ ∘ ι` whose residual character differs
    from `ā` somewhere, the nonzero Ribet class restricts to zero in `H¹(H, k(ψ ∘ ι))`.
  - Cited input: for `f` ordinary at `ℓ`, `ρ_f|_{D_ℓ}` stabilises a line on which inertia acts by `χ^{k−1}` (Wiles 1988,
    Thm 2.1.4, `[memory]`). Its reduction `ω^{k−1}` is not `1` on inertia (`ℓ − 1 ∤ k − 1`), while the `χ̄^{1−k}` lattice has
    sub character `1`. So the `χ̄^{1−k}` class is zero on `D_ℓ`.
  - **Both examples are ordinary** (`five_four_ordinary`, `eleven_four_ordinary`). The congruences of `EisensteinCongruences/` hold at every `n ≥ 1`,
    so at `n = ℓ`: `a_ℓ ≡ σ₃(ℓ) = 1 + ℓ³ ≡ 1`. Values (cypari2): `a₁₃(5.4.a.a) = −38`, `a₆₁(11.4.a.a) = 420 + 184√3`, and
    `420 + 184·8 = 1892 = 31·61 + 1`.
- **The Fontaine–Laffaille route** (`GaloisSelmer/FLSplit.lean`, on TauCeti's `FilteredFrobeniusModule`).
  - `exists_comp_eq_id_of_ker_le_fil`: over `(W, id, ϖ)`, on `E` killed by `ϖ`, a morphism `p` onto a jump-`b` object
    (`concentrated ϖ ψ b`, `ψ` bijective), strict in degree `b`, with kernel in `Fil^{b+1} E`, has a section. Lift linearly
    by `s₀`; the defect `δ = φ^b s₀ − s₀ ψ` lies in `ker p ⊆ Fil^{b+1}`, where `φ^b = ϖ φ^{b+1} = 0`; take `s = s₀ + δ ψ⁻¹`.
  - `not_exists_comp_eq_id_peu`: the other orientation does not split. On `W²`, `Fil^1 = W e₂`, `φ^0(x, z) = (x, 0)`,
    `φ^1(z e₂) = z(y e₁ + e₂)`: no section for `y ≠ 0`. The kernel `W e₁` has jump `0`.
  - Cited input: the Fontaine–Laffaille functor (1982), exact and fully faithful on weights in `[0, ℓ − 2]`, contravariant
    (FL sub ↔ Galois quotient), with jump `j` ↔ `ω^j`. Through it, an extension with Galois sub `1` and quotient `ω^j`,
    `1 ≤ j ≤ ℓ − 2`, from a crystalline lattice splits; one with sub `ω` and quotient `1` need not (the peu ramifié line).
    The functor is not in TauCeti (checked 5 Dec 2026: `FilteredFrobeniusModule/` has `Basic`, `Biprod`, `Concentrated`,
    `Twist`; no realization functor, no `A_cris`).
  - This is the route for the general necessity argument of §3a (any `f`, not only ordinary ones).
- **Consequence.** For `5.4.a.a` mod 13 and `11.4.a.a` mod 61, step 2 of §3a now has its Galois-side content in Lean, from
  the cited ordinary shape. The `χ̄⁻³` class: unramified outside `{q, ℓ}`, zero on `D_ℓ`, and (by §3a) ramified at `q`.
- **The `χ̄³` class at `ℓ`** is not constrained by either route: its sub character agrees with the ordinary line on inertia, and
  its FL orientation is the non-split one.

## 3c. Step 3 (c′): the FL functor in rank one. Done 5 Dec 2026 on a tame period

`GaloisSelmer/FLRankOne.lean`, on TauCeti's `FilteredFrobeniusModule` over `(𝔽_p, id, 0)`. Fontaine–Laffaille's
contravariant functor is `T*(M) = Hom_{Fil,φ}(M, A)` for a period object `A` with a Galois action. We build `A` from
ring theory alone and compute `T*` on every rank-one object.

- **The period object** (`flPeriod π hπ`). For an `𝔽_p`-algebra `R` and `π ∈ R` with `π^{p−1} = 0`:
  - `Fil^i = π^{max(i,0)} R`;
  - `φ_i(π^i y) = (−1)^i π^i y^p` for `i ≥ 0`, and `φ_i = 0` for `i < 0`.

  This is `φ_i = p^{−i} φ` read through `π^{p−1} = −p`. It is well defined because `π^i(y − y′) = 0` gives
  `π^i(y − y′)^p = 0` (`frobDiv_pow_mul`). The axiom `φ_i = 0 · φ_{i+1}` on `Fil^{i+1}` holds because `π^{i+1+p−1} = 0`.
- **Galois action** (`flPeriodHom`). A ring endomorphism with `g π = c π`, `c ∈ 𝔽_p`, is an endomorphism of `A`, since
  `c^p = c`. Postcomposition then acts on `T*(M)`.
- **Morphisms out of rank one** (`homRankOneEquiv`). Let `M_j(u)` be the object `concentrated 0 (u · id) j`. For any `E`,
  maps `M_j(u) ⟶ E` are the `x ∈ Fil^j E` with `φ_j x = u x`. Below `j` the conditions are automatic, since
  `φ_i = 0 · φ_{i+1}`.
- **Tame periods** (`IsTamePeriod p ι π`). `R` is spanned over a field `k` by `1` and `π R`, with `π^{p−1} = 0`, and no
  nonzero scalar kills `π^{p−2}`. For `u ≠ 0` and `0 ≤ j ≤ p − 2`:
  - `mem_rankOne_iff`, `hom_rankOne_iff`: `T*(M_j(u)) = {c π^j : c^p = (−1)^j u c}`. Write `x = π^j(a + π z)`. Then
    `y^p = a^p` (as `π^p = 0`). Multiplying the equation by `π^{p−2−j}` forces `(−1)^j a^p = u a`, and then `π^{j+1} z = 0`.
  - `hom_rankOne_eq_smul`: the dimension is at most one. The ratio of two solutions satisfies `λ^p = λ`, so `λ ∈ 𝔽_p`
    (Mathlib's `Subfield.mem_bot_iff_pow_eq_self`).
  - `exists_hom_rankOne_ne_zero_of_isAlgClosed`: the dimension is exactly one when `k` is algebraically closed. Take
    `c^{p−1} = (−1)^j u`.
  - **`hom_rankOne_inertia`**: if `g` fixes `k` and sends `π ↦ ζπ`, it acts on `T*(M_j(u))` by `ζ^j`.
  - **`hom_rankOne_frob`**: if `g` fixes `π` and acts on `k` by `a ↦ a^p`, it acts by `(−1)^j u`.
- **The model** (`isTamePeriod_adjoinRoot`). The model is `k[π]/(π^{p−1})`, built with `AdjoinRoot`.
  - Its inertia `tamePeriodInertia ζ` and Frobenius `tamePeriodFrob` come from `AdjoinRoot.lift`.
  - `flRankOne_adjoinRoot` collects the four statements for algebraically closed `k`. The rank-one object of jump `j`
    goes to `ω^j ⊗ unr((−1)^j u)`.
  - `exists_hom_rankOne_zmod`: over `𝔽_p` with `u = (−1)^j`, `π^j` is a nonzero vector.
- **Cited bridge to `G_{ℚ_p}`.**
  - Take `π = (−p)^{1/(p−1)}`. Then `O_{ℚ_p^{ur}(π)}/p = k̄[π]/(π^{p−1})`.
  - Inertia acts by `σ(π) = ζ(σ)π`, where `ζ(σ)` is TauCeti's `inertiaKummerCharacter (p − 1) _ (−p)`
    (`coe_inertiaKummerCharacter_apply`). Its reduction is `ω(σ)` (Serre 1972, the fundamental character of level 1).
  - Two things are cited, not formalised: that identification, and the agreement of `Hom(−, A)` with Fontaine–Laffaille's
    `A_cris` functor on rank-one objects.
- **Not seen.** The tame model sees only tame inertia. It cannot detect the wild (peu ramifié) rank-two extensions that
  `not_exists_comp_eq_id_peu` describes on the module side.
- **Link.** The FL splitting lemma (§3b) is stated in jumps. Its Galois reading (sub `1`, quotient `ω^j`) used the cited rule
  "jump `j` ↔ `ω^j`". That rule is now a theorem on our period object; only the comparison with `A_cris` is still cited.

## 3d. Step 3 (d): continuous cohomology. Done 5 Dec 2026

`GaloisSelmer/RibetContinuous.lean`, on TauCeti's explicit continuous cohomology (`ContCohomology.Z1`, `B1`, `H1`) and its
comparison `explicitH1AddEquivContinuousCohomology` with Mathlib's `continuousCohomology 1` of the discrete module.

- **The coefficients** (`CharMod ψ`). This is the residue field with `G` acting by `g · x = ψ(g) x`, given the discrete
  topology. It is a continuous module once `ker ψ` is open (`continuousSMul_charMod`): `(g, x) ↦ ψ(g)x` is constant on
  `g ker ψ × {x}`. For `ψ = ā/d̄` the kernel contains the congruence subgroup mod `ϖ` (`isOpen_ker_extChar`).
- **Same cocycles, same coboundaries.** The unbundled conditions in `CharMod ψ` are Mathlib's `cocycles₁` and
  `coboundaries₁` of `charRep ψ` (`isCocycle₁_charMod_iff`, `isCoboundary₁_charMod_iff`). Continuity only restricts which
  functions are allowed. So:
  - `extFun_mem_Z1`: the walk's extension function is a continuous cocycle once it is locally constant, which is
    `isLocallyConstant_extFun` from §2;
  - `H1pi_contExtCocycle_eq_zero_iff`: its continuous class vanishes iff the reduction splits.
- **Descent of continuity** (`isOpen_congrSubgroup_galRepS`). The congruence subgroup of `ρ_S` on `G_{K,S}` pulls back to
  that of `ρ` on `G_K`, and restriction is a quotient map (TauCeti's `isQuotientMap_restrictionS`).
- **`ribet_class_continuous`.** Assume:
  - `ρ : G_K → GL₂(O)` is unramified outside `S`;
  - `ρ` is continuous: every congruence subgroup `{ρ ≡ 1 mod m}`, `m ≠ 0`, is open;
  - `ρ` has upper-triangular reduction, and `b E₀₁` lies in the `O`-span of `ρ(G_K)`.

  Then `k(ā/d̄)` of `ρ_S` is a continuous `G_{K,S}`-module, and the walk's lattice gives a continuous cocycle of `G_{K,S}`.
  Its class is nonzero in the explicit `H¹` and in `continuousCohomology 1`.
- **`ribet_class_continuous_inflation`.** The same lattice on `G_K` (`σ ∘ res`) gives the cocycle `c ∘ res`. It is
  continuous and its class in `H¹(G_K, k(ā/d̄))` is nonzero: a splitting of `σ ∘ res` splits `σ`, since `res` is onto.
- **`ribet_class_continuous_finite`.** With `S` finite and `k` finite, `H¹(G_{K,S}, k(ā/d̄))` is finite (`finite_H1_charMod`)
  and nonzero.
  - Finiteness is TauCeti's `finite_H1_galoisGroupS`, through Hermite's theorem (Milne, ADT I.4.9).
  - For the examples this is the group `H¹(G_{ℚ,{q,ℓ}}, 𝔽_ℓ(χ̄^{±3}))` in which the classes of §3a–§3b live.
- **Not here.** Two things are not formalised:
  - the cardinality of that group, which would need the global Euler characteristic (Tate) or class-field theory (local
    orders: §3f);
  - continuity of `ρ_f` itself, which is cited with `ρ_f` (§4 (e)).

## 3e. Step 3 (d′): the Selmer subgroup. Done 5 Dec 2026

`GaloisSelmer/Selmer.lean`, on TauCeti's explicit `H¹`, its pullback `explicitMap1`, its unramified classes `unramifiedH1` and
the decomposition maps `localToGaloisGroupS : G_{K_v} → G_{K,S}`. Standard axioms, no `sorry`.

- **Local restriction** (`charLocalRes ψ ι`). For a continuous `ι : D → G` the map is `H¹(G, κ(ψ)) → H¹(D, κ(ψ ∘ ι))`.
  `κ(ψ ∘ ι)` is again continuous (`continuousSMul_charMod_comp`). A class restricts to zero iff `z(ι d) = ψ(ι d)x − x`
  for some `x` (`charLocalRes_mk_eq_zero_iff`).
- **The Selmer group** (`selmerH1 ψ ι L`). Fix a family of local maps `ι_v` and subgroups `L_v ⊆ H¹(D_v, κ(ψ ∘ ι_v))`. The
  Selmer group is `⋂_v res_v⁻¹(L_v)`.
  - It is monotone in `L` (`selmerH1_mono`), and is everything for relaxed conditions (`selmerH1_top`).
  - It is finite for finite `S` and `k` (`finite_selmerH1_galoisGroupS`).
- **Unramified and strict agree when `ψ|_{G_{K_v}} ≠ 1`** (`unramifiedH1_charMod_eq_bot`,
  `mem_unramifiedH1_charMod_iff`). `H⁰(G, κ(ψ)) = 0` for nontrivial `ψ`, and TauCeti's `natCard_unramifiedH1_eq_natCard_H0`
  gives `#H¹_ur = #H⁰` for finite modules. This is the clean form of `law_vanish_inertia_iff_coboundary` (§3a). It does
  not need `ψ` unramified: if `ψ` is ramified, `κ(ψ)^{I} = 0` already.
- **Unramified outside `S`** (`charLocalRes_mem_unramifiedH1_of_not_mem`). At `v ∉ S` the decomposition map kills inertia
  (TauCeti's `localToGaloisGroupS_eq_one_of_mem_inertia`). So every class of `G_{K,S}` restricts into `H¹_ur(K_v, κ(ψ))`.
- **Local criteria on a fixed lattice.** The earlier local theorems each called Ribet's lemma and so picked their own
  lattice. Here the criteria are stated for any `σ = P⁻¹ρP` with the diagonal reduction of `ρ`:
  - `resSplit_comp_of_hasOrdinaryLine`: an ordinary line of `ρ ∘ ι` (`HasOrdinaryLine`, §3b) splits `σ ∘ ι`;
  - `resSplit_comp_of_frobCriterion`: wild inertia killed, unipotent inertia and `ψ(Frob) ∉ {1, q}` (`FrobCriterion`, §3)
    split `σ ∘ ι`.

  The cocycle vanishes on inertia, hence is a coboundary on `G_{K_v}`.
  Witnesses: a lower-triangular local shape with distinct residual diagonal characters (`hasOrdinaryLine_of_lower`), and an
  unramified shape with `ψ(Frob) ∉ {1, q}` (`frobCriterion_of_unramified`).
- **One lattice for every place** (`ribet_class_selmer`). Ribet's lemma for `ρ_S` picks `P` and `σ` before any place is
  looked at. Along every local map `ι`, the class restricts to zero iff the reduction of `σ ∘ ι` splits.
- **`ribet_class_mem_selmerH1`.** Take TauCeti's decomposition maps `ι_v` and local conditions `L_v`, and suppose that at
  each finite place one of the following holds:
  - the condition is relaxed;
  - `v ∉ S` and `L_v ⊇ H¹_ur`;
  - `ρ_S ∘ ι_v` has an ordinary line;
  - the Frobenius criterion holds on Mathlib's `G_{K_v}`, through TauCeti's `absoluteGaloisGroupRestrictEquiv`.

  Then the nonzero Ribet class lies in the Selmer group `H¹_L(G_{K,S}, k(ψ))`.
- **For the examples** (`S = {q, ℓ}`, once `ρ_f` is supplied, §4 (e)):
  - The `χ̄⁻³` class lies in the group that is strict at `ℓ` (ordinary line) and relaxed at `q`.
  - At `q`, `ψ(Frob_q) = q⁻³ ≠ 1` (`examples_frob_ne_one`), so "unramified at `q`" and "strict at `q`" are one condition.
    By §3a (given cited FL and Herbrand) the class satisfies neither.
  - The `χ̄³` class lies in the group that is strict at `q` (Frobenius criterion) and relaxed at `ℓ`.

## 3f. Step 3 (d″): local orders of `H¹`. Done 5 Dec 2026; Selmer orders in §3g; global `H¹` orders in §3h

`GaloisSelmer/LocalOrder.lean`, on TauCeti's Tate local Euler characteristic (`natCard_H1_eq_mul`) and local duality
(`natCard_H2_eq_natCard_H0_internalHom`), with Mathlib's `modularCyclotomicCharacter`. Standard axioms, no `sorry`.

- **The cyclotomic character** (`cycloCharMod`, `cycloCharIn`, `cycloPow`). `ω : G_{K_v} → (ℤ/ℓ)ˣ` on the `ℓ`-th roots of
  unity of `K_vˢ`; its image in `κ`; and `ω^n`. The Tate twist `μ_ℓ` is `k(ω)` (`smul_kummerCoeff_eq`).
- **The Tate dual of `κ(ψ)`** (`natCard_internalHom_charMod`, `H0_tateDual_charMod_eq_top/bot`). `Hom(κ(ψ), μ_ℓ)` has
  `#κ` elements, and its invariants are everything when `ψ = ω` and zero otherwise.
- **The local order** (`natCard_H1_charMod_eq_pow`). For a `p`-adic field `K_v` with `ℓ ≠ char`:

  `#H¹(K_v, κ(ψ)) = #κ ^ ([ψ = 1] + [ψ = ω] + [p = ℓ]·[K_v : ℚ_p])`.

  The three terms are `H⁰`, `H²` (dual to `H⁰` of the Tate dual) and Tate's `p`-adic factor.
- **Frobenius and inertia** (`cycloCharMod_frob`, `cycloCharMod_inertia`, `cycloCharMod_pow_eq_one_iff`). At `v ∤ ℓ`,
  `ω` is unramified with `ω(Frob) = q = #𝓀_v`. A power `ω^j` is trivial iff `q^j = 1` in `ℤ/ℓ`. The proof is that the kernel
  of `ω^j` is closed and contains `⟨Frob⟩ ⊔ I_v`, whose closure is everything.
- **For `ψ = ω^{a+1}`** (`natCard_H1_cycloPow`). At `v ∤ ℓ`: `#H¹ = #κ ^ ([q^{a+1} = 1] + [q^a = 1])`.
- **At `v = ℓ` over `ℚ`** (`natCard_H1_cycloPow_of_surjective`, `irreducible_cyclotomic_adicCompletion_rat`). `Φ_ℓ` is
  irreducible over `ℚ_ℓ`, transported from TauCeti's `ℚ_[ℓ]` to the completion `ℚ_v`, so `ω` is onto. Then
  `#H¹ = #κ ^ ([ℓ−1 ∣ a+1] + [ℓ−1 ∣ a] + 1)`.
- **The examples** (`5.4.a.a` mod 13, `11.4.a.a` mod 61; `χ̄ = ω`):

  | place | `H¹(ℚ_v, 𝔽_ℓ(ω³))` | `H¹(ℚ_v, 𝔽_ℓ(ω⁻³))` | reason |
  |---|---|---|---|
  | `q = 5`, `ℓ = 13` | `0` | line, no unramified class | `5³ ≢ 1`, `5² ≢ 1`; `5⁴ ≡ 1 (mod 13)` |
  | `q = 11`, `ℓ = 61` | `0` | line, no unramified class | `11² ≡ −1`, `11⁴ ≡ 1 (mod 61)` |
  | `ℓ = 13` | line | line | Tate's factor `[ℚ_ℓ : ℚ_ℓ] = 1` |
  | `ℓ = 61` | line | line | same |

  (`natCard_H1_q5_cycloPow_three`, `_nine`, `natCard_H1_q11_cycloPow_three`, `_fiftySeven`, `natCard_H1_ell13_cycloPow`,
  `natCard_H1_ell61_cycloPow`.) So the condition at `q` on the `χ̄³` class is automatic. At `q` the `χ̄⁻³` class lives in a
  line of ramified classes; by §3a it is that line.
- **Selmer indices** (`natCard_selmerH1_le`, `selmerH1_eq_of_subsingleton`). Relaxing the condition at one place multiplies
  `#H¹_L` by at most `#H¹(K_v, κ(ψ))`. A place with `H¹(K_v, κ(ψ)) = 0` imposes no condition.
- **Expected global orders, not formalised.** Tate's global Euler characteristic over `ℚ` gives
  `dim H¹(G_{ℚ,S}, κ(ψ)) = dim H⁰ + dim H² + 1` for odd `ψ`, and `ω^{±3}` are odd. Poitou–Tate gives
  `H²(G_{ℚ,S}, κ(ψ))` from the local `H²(ℚ_v) = H⁰(ℚ_v, ψ⁻¹ω)^∨` and `Ш²`. `Ш²` vanishes for the regular primes 13 and 61.
  - `ψ = ω³`: `ψ⁻¹ω = ω⁻²` is nontrivial at `q` and at `ℓ`, so `H² = 0` and `H¹(G_{ℚ,{q,ℓ}}, 𝔽_ℓ(ω³))` is a line.
    In Kummer terms it is the `ω⁻²` eigenspace of the cyclotomic units of `ℚ(μ_ℓ)`.
  - `ψ = ω⁻³`: `ψ⁻¹ω = ω⁴` is trivial at `q` (`q⁴ ≡ 1`), so `H²` is a line and `H¹` is a plane. In Kummer terms it is the
    `ω⁴` unit plus the `ω⁴` part of the `q`-units (`q` has order 4 mod `ℓ`).
  - Greenberg–Wiles then predicts that both Selmer groups of §3e are lines, spanned by the Ribet classes. The dual Selmer
    groups are `ω⁴` classes unramified outside `ℓ` and `ω⁻²` classes unramified everywhere, and both vanish for `ℓ = 13, 61`.
  - What a proof needs beyond this file: the Ribet class gives `≥ ℓ`. `natCard_selmerH1_le` reduces `≤ ℓ` to the vanishing
    of everywhere-unramified `ω³` and `ω⁻³` classes, which is Herbrand's theorem for `B_10` and `B_4` at `ℓ = 13`. It is also
    the class number of the cyclic quartic field of conductor 13, whose Minkowski bound is about 7. **Done in §3g** for the
    Selmer groups (by Stickelberger and Artin reciprocity, not Poitou–Tate). For the full `H¹(G_{ℚ,S})` see §3h: the `ω³`
    line is proved, and the `ω⁻³` group has at most `ℓ²` elements.
  - In TauCeti (listed 5 Dec 2026): no Poitou–Tate or global Euler characteristic. `grep -rli poitou` finds only mentions,
    in RootDiscr, WeilPairing/Unramified, Selmer/Isogeny/{Unramified, Comparison, Reciprocity} and MatlisGenerator.
    Present:
    - the orthogonality half of Poitou–Tate for isogeny Selmer groups (`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`);
    - Stickelberger's relation (`StickelbergerPhi/Relation.lean`);
    - the Stickelberger ideal (`Cyclotomic/Stickelberger/Ideal.lean`);
    - the Galois action on the cyclotomic class group (`Cyclotomic/ClassGroupAction.lean`).

    Stickelberger's annihilation theorem is not stated there (`grep` for `annihil` near `stickelberger`).

## 3g. Step 3 (d‴): Herbrand and the exact Selmer orders. Done 5 Dec 2026

`GaloisSelmer/Herbrand.lean`, `ClassArtin.lean`, `HerbrandSelmer.lean`. Standard axioms, no `sorry`. The upper bound
`#Sel ≤ ℓ` is proved; with the Ribet class (§3e) it gives `#Sel = ℓ`.

- **Stickelberger kills the eigenspaces** (`Herbrand.lean`). For `f : Cl(ℚ(μ_m)) → κ` additive and `χ`-equivariant, TauCeti's
  Stickelberger relation (the ideal `∏_σ (σ⁻¹𝔞)^{⌊b c(σ)/m⌋}` is principal) gives `(∑_σ ⌊b c(σ)/m⌋ χ(σ)⁻¹) · f = 0`
  (`eq_zero_of_stickelbergerScalar_ne_zero`). The scalar at `b = 2` is computed by `decide +kernel` and is nonzero for
  `ω³, ω⁹` mod 13 and `ω³, ω⁵⁷` mod 61 (`cyclotomic13_eigen_eq_zero`, `cyclotomic61_eigen_eq_zero`). Herbrand's theorem gets
  the same from `13 ∤ B₁₀, B₄` and `61 ∤ B₅₈, B₄`.
- **The Artin map is equivariant** (`ClassArtin.lean`). For `L/F` abelian with the trivial modulus admissible and `F/ℚ`
  Galois, TauCeti's ray-class Artin map at modulus `1` is a surjection `Cl(F) ↠ Gal(L/F)` with `Art([σ𝔞]) = τ Art([𝔞]) τ⁻¹`
  (`classArtin_mk0_smul`), proved on primes by uniqueness of Frobenius at unramified primes, then by factorisation. So a
  cocycle of `Gal(L/ℚ)` in `κ(χ)` restricts on `Gal(L/F)` to a `χ`-equivariant map `Cl(F) → κ`, zero when the `χ`-part
  vanishes (`cocycle_eq_zero_of_classGroup_eigen`).
- **Locally trivial classes vanish** (`HerbrandSelmer.lean`, `H1_eq_zero_of_locallyTrivial`). Let `F₀ ⊆ ℚ_S` be abelian and
  totally complex, and `ψ` on `G_{ℚ,S}` inflated from `χ` on `Gal(F₀/ℚ)`, with some `ψ(δ) ≠ 1`. A class locally trivial
  at every `v ∈ S` is zero when the `χ`-part of `Cl(F₀)` vanishes. The steps:
  1. Inflate the cocycle to `G_ℚ`. On `N = Gal(ℚˢ/F₀)` it is a homomorphism, `ψ`-equivariant under conjugation.
  2. Its kernel is open and normal; the fixed field `L₀` (`cocycleField`) is finite Galois over `ℚ`, contains `F₀`, and
     `Gal(L₀/F₀)` is abelian.
  3. `L₀/F₀` is unramified everywhere. At `v ∉ S` this holds because `L₀ ⊆ ℚ_S`. At `v ∈ S`, local triviality makes the
     decomposition group trivial, through TauCeti's stabiliser lemma for `absoluteGaloisGroupMap`. At infinity it holds
     because `F₀` is totally complex.
  4. Descend the cocycle to `Gal(L₀/ℚ)` (`descendCocycle`), apply `ClassArtin`: `z = 0` on `N`.
  5. A cocycle vanishing on a normal subgroup containing all commutators, with `ψ(δ) ≠ 1`, is the coboundary of
     `z(δ)/(ψ(δ) − 1)` (`exists_eq_coboundary_of_eq_zero`).
- **The index bound** (`natCard_selmerH1_le_of_herbrand`). With the strict Selmer group zero, `natCard_selmerH1_le` (§3f)
  gives `#Sel ≤ #H¹(ℚ_{v₀}, κ(ψ))` for a Selmer group strict at every place of `S` but `v₀`. The cyclotomic case
  (`natCard_selmerH1_le_cycloPow`) takes `F₀ = ℚ(μ_ℓ)`, `ψ = ω^j` with `j` odd (`δ` = complex conjugation), and transports the
  local order along `ψ ∘ ι_v = ω^j` on `G_{ℚ_v}` (`comp_localToGaloisGroupS_eq_cycloPow`). A nonzero class pins the order,
  since `H¹` is killed by `ℓ` (`natCard_selmerH1_eq_of_mem`).
- **The examples** (`S = {q, ℓ}`, `ψ = ω^j` on `G_{ℚ,S}`, any `τ_v`):

  | theorem | coefficients | local conditions | `#Sel` |
  |---|---|---|---|
  | `natCard_selmerH1_five_four_three` | `𝔽₁₃(ω³)` | any (at 5 forced to 0) | `≤ 13`, `= 13` with a nonzero class |
  | `natCard_selmerH1_five_four_nine` | `𝔽₁₃(ω⁹) = 𝔽₁₃(ω⁻³)` | strict at 13 | `≤ 13`, `= 13` with a nonzero class |
  | `natCard_selmerH1_eleven_four_three` | `𝔽₆₁(ω³)` | any (at 11 forced to 0) | `≤ 61`, `= 61` with a nonzero class |
  | `natCard_selmerH1_eleven_four_fiftySeven` | `𝔽₆₁(ω⁵⁷) = 𝔽₆₁(ω⁻³)` | strict at 61 | `≤ 61`, `= 61` with a nonzero class |

  These are the Selmer structures of §3e (the `χ̄³` class relaxed at `ℓ`; the `χ̄⁻³` class strict at `ℓ`, relaxed at `q`).
  So both Selmer groups are lines, spanned by the Ribet class once it is there, as Greenberg–Wiles predicted (§3f).
- **Elsewhere.** PaperLib's `PaperLib/NumberTheory/ModularityLifting/HerbrandRibet.lean` proves `Iwasawa.herbrand_ribet_iff`
  on `CyclotomicField p ℚ` (Herbrand by Stickelberger, Ribet's converse by Rubin's Euler-system bound). Its PaperLib import
  closure (9 modules) has no `megatheorem` or `sorry` by grep; not built here, `#print axioms` not run. With
  `13 ∤ B₁₀, B₄` and `61 ∤ B₅₈, B₄` its `herbrand_theorem` gives the same vanishing as `Herbrand.lean`, which we prove
  directly from TauCeti's Stickelberger relation.
- **Joined in §3h.** The examples (and the local orders of §3f) take coefficients in any field `κ` of characteristic `ℓ`
  with `#κ = ℓ`, such as the residue field of `O`. The Stickelberger scalar is computed in `𝔽_ℓ` and passed along
  `𝔽_ℓ ↪ κ` (`stickelbergerScalar_map`).
- **Pitfalls met** (also in PROOF-OUTLINES):
  - `Algebra ℚ (v.adicCompletion ℚ)` has two instances: `DivisionRing.toRatAlgebra` and TauCeti's
    `instAlgebraAdicCompletion`. Stating the decomposition maps for a generic number field `K` (`SepClosureEmb`,
    `sepClosureEmbMap`) and specialising avoids the clash;
  - `IsLocallyConstant` of a cocycle needs the discrete topology of `CharMod ψ`, not of `κ`.

## 3h. Step 3 (d⁗): the Ribet class pins the orders. Done 5 Dec 2026

`GaloisSelmer/RibetSelmerOrder.lean` (cab2f7c, 896ed30). Standard axioms, no `sorry`.

- **Trace and determinant fix the diagonal** (`eq_one_or_eq_one_of_trace_det`, `diag_eq_or_eq_of_trace_det`). Let `a`, `d`
  be multiplicative with `a + d = 1 + χ` and `a d = χ`. Then `(a − 1)(d − 1) = 0` pointwise. A group is not the union of two
  proper subgroups, so `a ≡ 1` or `d ≡ 1`. Hence `(ā, d̄) = (ω³, 1)` or `(1, ω³)` for the walk's diagonal residues. The
  walk's character on `G_ℚ` is `ψ = ā/d̄` (`extChar_galRepS_restrictionS`), so `ψ = ω³` or `ψ = ω⁻³ = ω^{ℓ−1−3}`
  (`cycloPow_mul_cycloPow_eq_one`).
- **`ω³`: the whole `H¹` is a line.** `H¹(ℚ_q, ω³) = 0` (§3f), so the Selmer group relaxed everywhere is all of
  `H¹(G_{ℚ,S}, k(ω³))` (`selmerH1_top`). §3g then bounds the whole group:
  - `natCard_H1_five_four_three_le` and `natCard_H1_eleven_four_three_le` give `#H¹(G_{ℚ,S}, k(ω³)) ≤ ℓ`;
  - with the Ribet class, `#H¹ = ℓ` (`ribet_natCard_H1_five_four_three`, `ribet_natCard_H1_eleven_four_three`).

  This is the line that §3f expected from Poitou–Tate. It is reached here without Poitou–Tate.
- **`ω⁻³`: the Selmer group strict at `ℓ` is a line.** Given an ordinary line at `ℓ`, the Ribet class lies in the Selmer
  group strict at `ℓ` and relaxed at `q`. That group has exactly `ℓ` elements (`ribet_natCard_selmerH1_five_four_nine`,
  `ribet_natCard_selmerH1_eleven_four_fiftySeven`). Relaxing at `ℓ` costs at most `#H¹(ℚ_ℓ, ω⁻³) = ℓ`, so the whole
  `H¹(G_{ℚ,S}, k(ω⁻³))` has at most `ℓ²` elements (`natCard_H1_five_four_nine_le`, `natCard_H1_eleven_four_fiftySeven_le`).
  Poitou–Tate predicts exactly `ℓ²`. The missing class is Kummer: the `ω⁴` part of the `q`-units of `ℚ(μ_ℓ)` (§3f).
- **Together** (`ribet_five_four`, `ribet_eleven_four`). From the trace `1 + ω³` and determinant `ω³` of `ρ` mod `ϖ`, one
  of the two conclusions holds, according to the order of the diagonal. The general forms, for any `ℓ`, `j` and any bound
  on the target group, are `ribet_natCard_H1_eq` and `ribet_natCard_selmerH1_eq`.
- **Hypotheses on `ρ`.** `ρ : G_ℚ → GL₂(O)` is a hypothesis, with these properties:
  - continuity: congruence subgroups are open (`hU`);
  - unramified outside `S` (`hSρ`);
  - lower-left entry in `(ϖ)` (`hc`);
  - the Eisenstein congruence, as trace and determinant mod `ϖ`;
  - `K[ρ(G)] ∋ b·E₁₂` (`hspan`, Ribet 1977);
  - for `ω⁻³`, an ordinary line at `ℓ` (`hord`, Wiles 1988).

  All of these hold for Deligne's `ρ_f` on a suitable lattice. That is the cited bridge of §4 (e).
- **Pitfall.** `obtain` on the `∃`-chain of `ribet_class_mem_selmerH1` needs about 300 000 heartbeats at `whnf`, whereas
  `have h := …` alone is fast. A wrong-direction hypothesis passed to `natCard_selmerH1_le` (`le_top` where `⊤ ≤ L v` was
  needed) also showed up as a `whnf` timeout, not as a type error. To find it, cut the proof with `sorry` and add
  `(ψ := ψ)` explicitly.

## 3i. Step 3 (d⁵): the `ω⁻³` plane by Kummer classes. Done 5 Dec 2026

`TauTrack/GaloisSelmer/KummerPlane.lean` (builds; axioms `propext`, `Classical.choice`, `Quot.sound`):

- `natCard_H1_five_four_nine`: `#H¹(G_{ℚ,{5,13}}, κ(ω⁹)) = 13²` for `κ ≅ 𝔽₁₃` (`5.4.a.a` mod 13);
- `natCard_H1_eleven_four_fiftySeven`: `#H¹(G_{ℚ,{11,61}}, κ(ω⁵⁷)) = 61²` for `κ ≅ 𝔽₆₁` (`11.4.a.a` mod 61).

Both hold with no hypothesis on `ρ`. The upper bounds are §3h's `natCard_H1_*_le`. The lower bound is the generic
`le_natCard_H1_of_kummerPlane`: two `S`-units of `F₀ = ℚ(μ_ℓ)`, projected to the `ω⁴` eigenspace, whose Kummer classes
are independent, give `ℓ² ≤ #H¹(G_{ℚ,S}, κ(ω^j))` with `4 + j = ℓ`. The Kummer class of an `ω⁴`-eigen unit lives in
`μ_ℓ ⊗ ω⁻⁴ = κ(ω⁻³)`.

- **(P1) Equivariant hom to cocycle** (`extendCocycle`, `extendCocycle_mul`). `N = ker ω`, `ψ` trivial on `N`. An
  additive `f : N → κ` with `f(g n g⁻¹) = ψ(g) f(n)` that is `ℓ`-torsion extends to a cocycle `z(g) = f(g g₁^i)` with
  `g g₁^i ∈ N`. Take `g₁ = g₀^ℓ`, `ω(g₀)` a generator of `(ℤ/ℓ)ˣ`. No Schur–Zassenhaus.
- **(P2) Kummer homs** (`kummerLog`, `kummerLog_mul`, `kummerLog_conj_of_eigen`, `exists_kummerCocycle`). For `X` with
  `X^ℓ = W ∈ F₀`: `K_X(h) = dlog_ζ(hX/X)` on `N`, additive in `h` and multiplicative in `X`. If `σ(W) ≡ W^{ω(σ)^a}`
  modulo `ℓ`-th powers, `K_X` is `ω^j`-equivariant, `a + j = ℓ`. Locally constant through `ℚ(X)`.
- **(P3) Descent to `G_S`** (`mem_maxUnramifiedOutside_of_pow_eq_tower`, `exists_Z1_of_cocycle`). `F₀(X)/F₀` is
  unramified outside `S` by TauCeti's Kummer criterion (`isUnramifiedIn_adjoin_simple_of_pow_eq_of_valuation_eq_one`);
  `IsUnramifiedAt.comp` gives the tower over `ℚ`; the cocycle factors through `restrictionS` by `Function.surjInv`, and is
  continuous because `restrictionS` is a quotient map.
- **(P4) The units** (`kummerW`, `kummerW_eigen`, `evalSparse_mul_of_forall`). `kummerW ℓ a P ζ = ∏_c P(ζ^c)^{c^{-a}}` is
  in the `ω^a` eigenspace modulo `ℓ`-th powers. It is an `S`-unit when `P(x)B(x) = N` at every primitive `ℓ`-th root, `N`
  an `S`-integer (checked by `linear_combination` modulo `x^ℓ − 1` and `Φ_ℓ`).
  - `ℓ = 13`: `1 + ζ` (`N = 1`) and `π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹ = 2 + η`, `η` the Gauss period of `{±1, ±5}` at `2`,
    in the cubic subfield (`N = 5`).
  - `ℓ = 61`: `1 + ζ` (`N = 1`) and `η₀ − 1 = −1 + ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰`, `η₀` the Gauss period of
    `⟨11⟩ = {±1, ±11}`, in the degree-15 subfield (`N = 11`).
- **(P5) Independence** (`pow_mul_pow_eq_one_of_testPrime`, `thirteen_indep`, `sixtyOne_indep`). If `A c₁ + B c₂ = 0`
  on `N`, the generator `X₁^A X₂^B` is fixed by `N`, so it lies in `F₀` (`InfiniteGalois.fixedField_fixingSubgroup`) and
  `W₁^A W₂^B` is an `ℓ`-th power in `𝓞 F₀`. Reduce along `𝓞 F₀ → 𝔽_p`, `ζ ↦ r`, `ℓ m = p − 1`, raise to `m`:
  `(w₁^m)^A (w₂^m)^B = 1`. Test primes (all values by kernel `decide`):

  | `ℓ` | `(p, r, m)` | `w₁^m` | `w₂^m` | forces |
  |---|---|---|---|---|
  | 13 | `(131, 107, 10)` | 1 | 84 | `13 ∣ B` |
  | 13 | `(859, 773, 66)` | 551 | 1 | `13 ∣ A` |
  | 61 | `(8053, 6694, 132)` | 1 | 6509 | `61 ∣ B` |
  | 61 | `(6833, 1917, 112)` | 1506 | 1 | `61 ∣ A` |
- **(Count)** `le_natCard_H1_of_independent`: two cocycles independent on a subgroup where `ψ = 1` give `ℓ²` classes.

So for both examples `H¹(G_{ℚ,S}, κ(ω³))` is a line (§3h) and `H¹(G_{ℚ,S}, κ(ω⁻³))` is a plane. The second dimension
comes from the prime `q ∈ S`, `q ≠ ℓ`: it splits in the subfield cut out by `{±1, ±q}`, and the unit above it has a
nonzero `ω⁴` projection.

## 3j. Step 3 (d⁶): the Selmer line inside the plane. Done 6 Dec 2026

`TauTrack/GaloisSelmer/KummerLine.lean` (generic) and `KummerLineData.lean` (data and examples); both build, axioms
`propext`, `Classical.choice`, `Quot.sound`:

- `selmerH1_strict_five_four_nine`: for any Kummer cocycles `c₁`, `c₂` of `W₁`, `W₂` (§3i), the Selmer group strict at
  `13` is `⟨[3 c₁ + c₂]⟩`, and it has 13 elements;
- `selmerH1_strict_eleven_four_fiftySeven`: the same at `61`, with `⟨[31 c₁ + c₂]⟩`;
- `natCard_selmerH1_strict_five_four_nine`, `natCard_selmerH1_strict_eleven_four_fiftySeven`: `#Sel_strict = ℓ`, with no
  hypothesis on a nonzero class (§3g needed one).

"Strict" is `strictAtCond`: `0` at `ℓ`, everything elsewhere. The plane `H¹(G_{ℚ,S}, κ(ω⁻³))` meets it in a line, and the
line is now named.

- **(L1) The congruence.** `[x c₁ + c₂]` is the Kummer class of `V = X₁ˣ X₂ g`, `Vˡ = W₂ W₁ˣ gˡ`. With `g ≡ W(1)⁻¹`
  modulo `ℓ` (`g = 3` for 13, `g = 25` for 61), `W₂ W₁ˣ gˡ = 1 + ℓ (1 − ζ)² β(ζ) + ℓ² r(ζ)` with `β` explicit and `r`
  integral. Numerics (cross-checked by Kummer's logarithmic derivatives: `φ₄(1 + T) = −1/8 = (2⁴ − 1)B₄/4` and
  `x = −φ₄(P₂)/φ₄(P₁)` modulo `ℓ`): only `x = 3` (13) and `x = 31` (61) make `W₂ W₁ˣ` a local `ℓ`-th power.
- **(L2) Kernel check.** The products are computed on lists of residues modulo `ℓ²` and `ζˡ − 1`
  (`lMulMod`, `lPow`, `lKummer`); evaluation lemmas (`lEval_lKummer`, `kummerW_eq_prod_range'`) turn the list identity
  into the ring identity in any ring with `tˡ = 1`, `ℓ² = 0` (`kummerW_mul_pow_eq_of_lists`), and then over
  `ℤ[X] ⧸ (Xˡ − 1, ℓ²)` into an identity with an integer polynomial `r` (`exists_kummerW_mul_pow_eq`). The `ℓ = 13`
  check takes 2 s. For `ℓ = 61` the two Kummer products are checked in twelve blocks of five factors each
  (`lKummerFrom_of_blocks`), each block its own declaration: about 6 GB at peak, where one check of a whole product
  needed about 30 GB.
- **(L3) Local `ℓ`-th powers by norms** (`eq_of_norm_pow_sub_one_lt`). In an ultrametric field with a primitive `ℓ`-th
  root `ζ`, a norm-preserving automorphism `h` fixing `ζ` and `Vˡ`, with `‖Vˡ − 1‖ < ‖1 − ζ‖ˡ`, fixes `V`. Since
  `Vˡ − 1 = ∏ (V − ζⁱ)`, some `ζⁱ` is within `‖1 − ζ‖` of `V`; `h` fixes `ζⁱ` and keeps distances, so `hV = ζʲ V` is
  as close, and `‖1 − ζʲ‖ < ‖1 − ζ‖` forces `ℓ ∣ j`. No Hensel lemma. The bound comes from
  `‖ℓ‖ = ‖1 − ζ‖^{ℓ−1}` (`norm_natCast_eq_norm_one_sub_pow`) and `ℓ ≥ 3` (`norm_sub_one_lt_of_eq`).
- **(L4) The spectral norm on `ℚ_ℓˢ`.** TauCeti's `algebraicExtensionNormedField`: ultrametric, Galois-invariant
  (`spectralNorm_eq_of_equiv`), `‖ℓ‖ < 1` from the normalized valuation of `ℓ` (`norm_natCast_lt_one_sepClosure`), and
  integer polynomials in roots of unity have norm `≤ 1` (`norm_eval₂_int_le_one`, `norm_lEval_le_one`).
- **(L5) From `ker ω` to `G_{ℚ_ℓ}`** (`exists_eq_coboundary_of_ker`). A cocycle that vanishes on the kernel of a
  character to a commutative group of exponent `e`, `e ≠ 0` in `κ`, is a coboundary: §3h's cocycle trick when `ψ ≠ 1`,
  and `e · z = 0` when `ψ = 1`. Here `e = ℓ − 1` and the character is `ω` through the decomposition map
  (`charLocalRes_eq_zero_of_congr`).
- **(L6) The line** (`selmerH1_strictAtCond_eq_zmultiples`). `[x c₁ + c₂]` is in `Sel_strict` by (L5), nonzero by the
  independence of §3i (a coboundary would make `W₁ˣ W₂` an `ℓ`-th power, `ℓ ∣ 1`), so `#Sel_strict = ℓ` by §3g's bound and
  `Sel_strict = ⟨[x c₁ + c₂]⟩` by counting.

So for both examples the Selmer group strict at `ℓ` is the explicit line `⟨[x c₁ + c₂]⟩`. Two consequences:

- **(L7) The Ribet class on the line** (`TauTrack/GaloisSelmer/RibetKummerLine.lean`, done 6 Dec 2026; axioms
  `propext`, `Classical.choice`, `Quot.sound`). §3h puts the Ribet class of the `ω⁻³` twist into this Selmer group
  (given `ρ` and an ordinary line at `ℓ`), with coefficient character `ā/d̄ = ω^{ℓ−4}`, to which §3i and §3j apply. A
  nonzero element of a line of prime order spans it (`zmultiples_eq_and_exists_nsmul_of_mem`), so the class `[z]` of the
  lattice cocycle `z = extFun σ` of Ribet's lemma spans `Sel_strict` and `[z] = n • [x c₁ + c₂]` with `0 < n < ℓ`
  (`ribet_class_mem_selmerLine`; examples `ribet_class_kummerLine_five_four_nine`, `n • [3 c₁ + c₂]`, and
  `ribet_class_kummerLine_eleven_four_fiftySeven`, `n • [31 c₁ + c₂]`). The inputs are those of §3h (`ρ`, `hspan`, the
  ordinary line); the Kummer side needs only the defining property of `c₁`, `c₂`. So, up to a unit of `𝔽_ℓ`, the class
  built from the lattice walk is the Kummer class of `W₂ W₁ˣ`, the `ω⁴`-projection of `π (1 + ζ)ˣ` with `π` a unit
  above `q`.
- `c₁` is independent of the line (§3i), so the class of the cyclotomic unit `1 + ζ` is not locally trivial at `ℓ`, and
  relaxing the condition at `ℓ` adds exactly its direction (not separately stated in Lean).

## 3k. The bridge to `ρ_f`. Done 6 Dec 2026

`TauTrack/GaloisSelmer/DeligneBridge.lean`; builds, axioms `propext`, `Classical.choice`, `Quot.sound`. The examples
of §3h–§3j took an integral `ρ` with triangular reduction and the congruence on its diagonal. They now take only named
classical inputs about Deligne's `ρ_f` on a lattice, the fields of the structure `NewformRep ϖ ℓ a w Sf S`:

| field | content | source |
|---|---|---|
| `isOpen_congrSubgroup` | `ρ ≡ 1 mod m` on an open subgroup, every `m ≠ 0` | continuity |
| `unramified` | `ρ = 1` on the inertia outside `S` | Deligne; Carayol |
| `residualFrob` | Eichler–Shimura modulo `ϖ` at finite level (`ResidualFrob`) | Deligne |
| `span_eq_top` | `ρ(G_ℚ)` spans `M₂(Frac O)` | Ribet 1977, complex conjugation, Burnside |
| `ordinary` | on each decomposition group at `ℓ`, a stable line with character `ε`, `ε̄(t) ≠ 1` at one `t` | Mazur–Wiles; Wiles 1988, Thm 2.1.4 |

`ResidualFrob ϖ ℓ ρ a w S`: for every finite Galois `L ⊆ ℚˢ` containing `μ_ℓ` with `ρ ≡ 1 mod ϖ` on `Gal(ℚˢ/L)`, every
`q ∉ S` unramified in `L` and every `g` restricting to an arithmetic Frobenius above `q`, `ρ(g) mod ϖ` has
characteristic polynomial `X² − ā_q X + q^{w−1}`. It uses `a` only modulo `ϖ`, so `a = a11 = h + 8 G₂` serves for
`11.4.a.a` (coefficients in `ℤ[√3]`, `ϖ` over `(61, √3 − 8)`).

- **(B1) Chebotarev** (`charpoly_residue_eq_of_residualFrob`). `N = congrSubgroup ρ ϖ ⊓ Gal(ℚˢ/ℚ(μ_ℓ))` is open and
  normal, so its fixed field `L` is finite Galois (`InfiniteGalois`). TauCeti's Chebotarev puts `g|_L` at a Frobenius
  above some `q ∉ S`, where `ω(g) = q` (`cycloCharMod_eq_absNorm_of_isArithFrobAt`). With `ā_q = 1 + q^{w−1}`, every
  `g` acts through `ρ mod ϖ` with characteristic polynomial `(X − 1)(X − ω^{w−1}(g))`. The converse holds
  (`residualFrob_of_charpoly`), so `residualFrob_iff`: under the congruence, the cited input says exactly
  `(ρ mod ϖ)^{ss} ≅ 1 ⊕ ω^{w−1}`, the `G_ℚ` form of `five_four_galois`. Witness: `residualFrob_one`.
- **(B2) Brauer–Nesbitt** (`exists_stable_line`). TauCeti's semisimplification criterion: equal characteristic
  polynomials with `1 ⊕ χ` give a stable line (irreducible case: isomorphic to `1 ⊕ χ`; reducible case: a
  one-dimensional subrepresentation).
- **(B3) The Eisenstein lattice** (`exists_lattice`). A stable line gives a triangular lattice (`exists_triangular`).
  Trace and determinant fix its diagonal as `(1, χ)` or `(χ, 1)` (`diag_add_mul_of_charpoly`,
  `diag_eq_or_eq_of_trace_det`). In the second order, the swapped half of `ribet_lemma_both` reverses it. A change of
  lattice `ρ(g)P = Pσ(g)` carries everything: `ρ ≡ 1 mod m·det P` gives `σ ≡ 1 mod m` (`congrSubgroup_le_of_conj`), and
  `conj_eq_one`, `fullRank_conj`, `adjugate_mulVec_eigen` carry unramifiedness, the span and eigenvectors.
- **(B4)** `NewformRep.exists_eisensteinLattice`: from the cited inputs and the congruence, a lattice `ρ'` of `ρ_f` with
  reduction `(1 *; 0 ω^{w−1})`, unramified outside `S`, continuous, `b • M` in the span of its image, and an ordinary
  line at `ℓ` whose character differs from `ā = 1`. These are all of §3h's inputs.
- **(B5) The examples** (`NewformRep.ribet_class_kummerLine_five_four_nine`,
  `NewformRep.ribet_class_kummerLine_eleven_four_fiftySeven`). For `R : NewformRep` of `5.4.a.a` mod 13
  (resp. `11.4.a.a` mod `(61, √3 − 8)`), a character `ψ` of `G_{ℚ,S}` with `ψ = ω⁹` (resp. `ω⁵⁷`) on `G_ℚ`, and Kummer
  cocycles `c₁`, `c₂`: a lattice `P` of `ρ_f` gives a cocycle `z = extFun σ` whose class spans `Sel_strict` and equals
  `n • [3 c₁ + c₂]` (resp. `n • [31 c₁ + c₂]`), `0 < n < ℓ`. `ψ` is `ā/d̄` of the lattice (`eq_extChar_of_cycloPow`).
  The statement keeps the `Prop` instance `ContinuousSMul G_{ℚ,S} k(ψ)`, which the inputs imply
  (`NewformRep.continuousSMul_charMod_of_cycloPow`).
- **(B6) The `ω³` twist** (`exists_lattice_swap`, `NewformRep.exists_eisensteinLattice_swap`,
  `NewformRep.ribet_H1_line_five_four_three`, `NewformRep.ribet_H1_line_eleven_four_three`). The swapped half of Ribet's
  lemma applied to the lattice of (B3) gives the other order, `ā = ω³`, `d̄ = 1`. For any `ψ` of `G_{ℚ,S}` with `ψ = ω³`
  on `G_ℚ`, a lattice `P` of `ρ_f` gives a cocycle `z = extFun σ` whose class spans all of `H¹(G_{ℚ,S}, k(ψ))`, which
  has `ℓ` elements (§3h's Herbrand bound). The continuity of `k(ψ)` is part of the conclusion, and no ordinary line is
  used.

The inputs are true for both forms: the congruences of `EisensteinCongruences/` hold at `q = ℓ`, so `a_13(5.4.a.a) ≡ 1` and `ā_61 ≡ 1`, and both
forms are ordinary. The ordinary character is `ω³` on inertia, and `ω³ ≠ 1` there since `ℓ − 1 ∤ 3`. Not in Lean: the
existence of a `NewformRep` for these forms, which is the classical theorem (Deligne, Ribet, Wiles). PaperLib's
`exists_galoisRep_adicCompletion` is a megatheorem and lacks the ordinary line, so it is not used. The witness covers
`ResidualFrob` alone; one `ρ` satisfying all five fields at once would be `ρ_f` itself.

## 3l. The ζ(−3) loop. Done 6 Dec 2026

In `GaloisSelmer/ZetaLoop.lean` (33bc45a, bd5b5df, 07499ea), standard axioms, no `sorry`. The Selmer orders of §3g–§3j
are read off `ζ(1 − k) = ζ(−3) = 1/120` (`k = 4`, `ψ = ω^{1−k} = ω⁻³`), in the shape of Mazur–Wiles and Bloch–Kato.

| | `5.4.a.a` mod 13 | `11.4.a.a` mod 61 |
|---|---|---|
| `v_ℓ(ζ(−3))` | `v₁₃(1/120) = 0` | `v₆₁(1/120) = 0` |
| `#Sel`, zero on `S` | `1` | `1` |
| `(q⁴ − 1) ζ(−3)` | `624/120 = 26/5` | `14640/120 = 122` |
| `#Sel`, strict at `ℓ`, free at `q` | `13` | `61` |

- **(Z1) The value** (`eq_inv_of_cast_eq_riemannZeta_neg_three`, `padicValRat_thirteen_five_zeta`,
  `padicValRat_sixtyOne_eleven_zeta`). A rational `r` with `(r : ℂ) = ζ(−3)` is `1/120`, from Mathlib's
  `riemannZeta_neg_three`. The theorems take `ζ(−3)` as such a hypothesis, so the statements carry the ζ-value itself.
- **(Z2) Primitive** (`natCard_selmerH1_bot_five_four_nine_eq_zeta`, `natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta`).
  For any local conditions that are zero at the places of `S`, `#Sel = ℓ^{v_ℓ(ζ(−3))} = 1`. At `q` the zero condition
  is the unramified one, since `H¹_ur(ℚ_q, κ(ω⁻³)) = 0` (§3f), so this is the Bloch–Kato Selmer group up to the
  condition at `ℓ`. Proof: §3g's Stickelberger bound, relaxed at an auxiliary place over `2 ∉ S`, where
  `H¹(ℚ₂, κ(ω⁻³)) = 0` (`2⁹, 2⁸ ≢ 1 (mod 13)`; `2` is a primitive root mod 61) (`natCard_H1_q2_cycloPow_nine`,
  `natCard_H1_q2_cycloPow_fiftySeven`). The index bound charges `#H¹` of the relaxed place, and at `2` that is `1`.
- **(Z3) Relaxed at `q`** (`natCard_selmerH1_strict_five_four_nine_eq_zeta`, `…_eleven_four_fiftySeven_eq_zeta`).
  `#Sel_strict = ℓ^{v_ℓ((q⁴ − 1) ζ(−3))} = ℓ`, from §3j. Dropping the condition at `q` adds
  `H¹(ℚ_q)/H¹_ur(ℚ_q) ≅ H⁰(ℚ_q, κ(ω^k))^∨` (local duality and the Euler characteristic, §3f), which is nonzero iff
  `q^k ≡ 1 (mod ℓ)`. With `ℤ_ℓ` coefficients this is `ℤ_ℓ/(q^k − 1)`, the dual Euler factor `1 − q^k`; only the
  residual statement is in Lean.
- **(Z4) Both halves together**: `zetaLoop_five_four_nine`, `zetaLoop_eleven_four_fiftySeven`.
- **(Z5) Ramified at `q`** (`charLocalRes_ne_zero_of_mem_strict_five_four_nine`, `…_eleven_four_fiftySeven`;
  `NewformRep.ribet_class_ramified_five_four_nine`, `NewformRep.ribet_class_ramified_eleven_four_fiftySeven`).
  - Every nonzero class of the strict line restricts to a nonzero class at `q`: otherwise it would lie in the primitive
    Selmer group (Z2).
  - With §3k, the `χ̄⁻³` Ribet class of `ρ_f` is locally nonzero at `q`, from the fields of `NewformRep` alone. Since
    `H¹_ur(ℚ_q) = 0`, it is ramified. This settles §3a's "it is ramified at `q`". Fontaine–Laffaille is replaced by
    Wiles's ordinary line (a field of `NewformRep`), and Herbrand is in Lean (Stickelberger, §3g). In §3a's local
    picture, the lattice is the end `m = 0` of the ray.
  - In Lean, "ramified" is: locally nonzero, plus `H¹_ur = 0` for the local character `cycloPow`
    (`natCard_H1_q5_cycloPow_nine`, `natCard_H1_q11_cycloPow_fiftySeven`). The identification
    `ψ ∘ loc_q = cycloPow` is `comp_localToGaloisGroupS_eq_cycloPow`. Transporting the unramified subgroup along it is
    not stated.
- **Reading.**
  - The primitive part is trivial because `ℓ ∤ B₄` for `ℓ ≥ 7` (Herbrand). The whole `ℓ` comes from the Euler factor at
    `q`, that is, from the congruence `q⁴ ≡ 1` (Billerey–Menares' condition, §3a).
  - Where `ℓ ∣ B_k` the primitive part is nonzero, and Ribet's converse (1976) is needed. Example: `k = 12`,
    `ℓ = 691`, `ζ(−11) = 691/32760` (done, §3m).
  - The degree-zero companion is Tate's: Galois-fixed classes, rank equal to a pole order
    (`GaussianSurface/GaloisTate.lean`). The pairing of the
    two is STRUCTURES 1.75.

## 3m. `Δ` modulo 691: the primitive part nonzero. Done 6 Dec 2026

In `GaloisSelmer/RibetDelta.lean` (2405d8b) and `GaloisSelmer/StickelbergerSixNineOne.lean` (42322ec), standard
axioms, no `sorry`. In weight 4 (§3l) the primitive Selmer group is zero and the `ℓ` comes from the Euler factor at the
level. `Δ` has level 1 and no such factor, and the `ℓ` sits in the value itself: `ζ(−11) = −B₁₂/12 = 691/32760`. This is
Ribet's own example (1976).

- **(D1) The value** (`eq_of_cast_eq_riemannZeta_neg_eleven`, `padicValRat_six_nine_one_zeta`). TauCeti's
  `bernoulli_twelve` and Mathlib's `riemannZeta_neg_ofNat_eq_bernoulli` give `ζ(−11) = 691/32760`, so `v₆₉₁ = 1`.
- **(D2) The inputs are true** (`ramanujanTau_prime_residue`, `ramanujanTau_six_nine_one_modEq`).
  - Ramanujan's congruence `τ(q) ≡ σ₁₁(q) = 1 + q¹¹ (mod 691)` (corpus, `ramanujanTau_congr`) is the `NewformRep`
    hypothesis `ā_q = 1 + q^{w−1}` for `w = 12`, `Sf = {691}`.
  - `τ(691) ≡ 1 (mod 691)` witnesses that `Δ` is ordinary at 691. The ordinary character reduces to `ω¹¹ ≠ 1` on
    inertia, since `690 ∤ 11`.
- **(D3) The class** (`NewformRep.ribet_class_delta`). Take `R : NewformRep ϖ 691 τ 12 {691} S` and
  `ψ = ω⁶⁷⁹ = ω⁻¹¹`. A lattice of `ρ_Δ` gives a cocycle `z = extFun σ` with `[z] ≠ 0` in `H¹(G_{ℚ,S}, k(ψ))`, lying in
  the Selmer group strict at 691. When `S` is the places over 691, that is the Selmer group zero on `S`.
  - The route is §3k's: `exists_eisensteinLattice`, then `eq_extChar_of_cycloPow` (`j = 11`, `j′ = 679`), then
    `ribet_class_mem_selmerH1` with the ordinary line at 691.
  - The theorem needs no hypothesis on `S`.
- **(D4) Lower bound** (`NewformRep.le_natCard_selmerH1_delta`): `691^{v₆₉₁(ζ(−11))} = 691 ≤ #Sel`. The Ribet class
  spans a line of 691 elements inside it.
  - Equality is Mazur–Wiles: the `ω⁻¹¹`-part of `Cl(ℚ(μ₆₉₁))` has order 691 `[memory]`. It is not in Lean.
  - The Herbrand bound of §3g is not available here, by (D6).
- **(D5) The class group** (`exists_classGroup_hom_ne_zero_of_locallyTrivial`, `NewformRep.ribet_delta_classGroup`).
  This is Herbrand's step read backwards.
  - In general: for `ℓ > 2` and `j` odd, a nonzero class of `H¹(G_{ℚ,S}, κ(ω^j))` that is zero at every place of `S`
    gives a nonzero map `Cl(ℚ(μ_ℓ)) → κ` that is `ω^j`-equivariant.
  - For `Δ`: `Hom(Cl(ℚ(μ₆₉₁)), k)` has a nonzero `ω⁻¹¹`-part. This is Ribet's theorem at 691, `A(ω⁶⁷⁹) ≠ 0`, from the
    fields of `NewformRep` alone.
- **(D6) Herbrand's route is closed** (`stickelbergerScalar_sixNineOne_sixSevenNine`). The Stickelberger scalar of
  `ω⁶⁷⁹` at `b = 2` is `0` mod 691, as `691 ∣ B₁₂` requires (`ω^{−679}(a) = a¹¹` moves the sum to `ℕ`, and the kernel
  checks `691 ∣ ∑_{a < 691} ⌊2a/691⌋ a¹¹` in about a second). So §3g gives no bound
  here, and the class comes from the cusp form.
- **Both halves on the same Selmer groups.**
  - When the Stickelberger scalar is a unit (`ℓ ∤ B_k` in the examples), the primitive group is zero (§3g, §3l).
  - When `ℓ ∣ B_k`, the cusp form congruent to `E_k` gives a nonzero class (this section).
  - These are the two directions of Herbrand–Ribet, for `(13, 4)`, `(61, 4)` and `(691, 12)`.
- **Not in Lean.**
  - A `NewformRep` for `Δ`. That is the classical theorem: Deligne's `ρ_Δ`, irreducibility, ordinarity at 691.
  - The upper bound `#Sel ≤ 691` (Mazur–Wiles, or Thaine–Kolyvagin–Rubin by cyclotomic units).

## 4. Still open in step 3

- **(b′) The `χ̄⁻³` class at `q`.** Settled: locally trivial iff unramified (§3a, Lean), and ramified, in Lean from the
  fields of `NewformRep` (§3l (Z5), 6 Dec 2026), with no FL step. So the Selmer structure for that twist is relaxed at
  `q`, as for Mazur's Eisenstein ideal at prime level. The class is identified with Kummer classes: it is
  `n • [x c₁ + c₂]` (§3j (L7), §3k), with `c₁` from `1 + ζ` and `c₂` from an `S`-unit above `q`. This is §3a's expected
  `q`-unit class, up to the cyclotomic-unit part `c₁`. The FL step in Lean is still open under (c), but (b′) no longer
  needs it.
- **(c) At `ℓ`.** Done for the `χ̄⁻³` class (§3b), under the cited ordinary shape or the cited FL functor. Still open:
  - the FL realization functor in rank one is done on a tame period (§3c), as is "jump `j` ↦ `ω^j ⊗ unr((−1)^j u)`".
    Still open:
    - higher rank and exactness, which need the wild part of `O_{K̄}/p` (or `A_cris/ℓ`);
    - the comparison of the tame period with `O_{K̄}/p` as `G_{ℚ_p}`-modules.

    TauCeti's `SerreWeight.lean` is combinatorial (no Galois input). PaperLib (scan of 5 Dec 2026) has the module side:
    - `GaloisDeformation/FontaineLaffaille/{Defs, FilteredPhiModule, CrystallineTangentDim, ExtensionCocycle}.lean` give the
      `FLModule` category, strictness, duals and Mazur's inequality, proved;
    - θ with principal kernel, the Galois-equivariant tilt, `B_dR⁺` and Breuil–Kisin modules are proved.

    PaperLib has no realization functor to `G_{ℚ_p}`-representations and no `A_cris`, so this wall stands;
  - the local condition for the `χ̄³` class (peu ramifié or not).
- **(d) Continuous cohomology.** Done (§3d): the class is a nonzero continuous class of `G_{K,S}`, and of `G_K` by inflation,
  in a finite group. The Selmer subgroup cut out by the local conditions of §3a–§3b is done (§3e), with the class in it. Still
  open:
  - the local orders are done (§3f), and the Selmer orders (lines, `#Sel = ℓ`) by Herbrand plus the index bound (§3g).
    The full `H¹(G_{ℚ,S}, k(ψ))` is a line for `ω³` (§3h, proved) and a plane for `ω⁻³` (§3i, proved: `≤ ℓ²` from
    §3h, `≥ ℓ²` by two Kummer classes of `S`-units). Inside the plane the Selmer group strict at `ℓ` is the explicit line
    `⟨[x c₁ + c₂]⟩`, `x = 3` (13) and `x = 31` (61), of order `ℓ` with no hypothesis on a nonzero class (§3j, proved),
    and the Ribet class is `n • [x c₁ + c₂]`, `0 < n < ℓ` (§3j (L7), proved given §3h's inputs).
    The PaperLib leads recorded on 5 Dec 2026 (the Kummer count
    `KummerSelmerCard.lean`, the abstract Greenberg–Wiles formula in `Iwasawa/PoitouTatePairing.lean`, Poitou–Tate as
    hypotheses) were not needed; they are in an unpublished working note.
  - the local condition at `ℓ` for the `χ̄³` class (§4 (c)).
- **(e) The examples.**
  - The congruences of `EisensteinCongruences/` give `ρ̄^{ss}` over `𝔽_ℓ`, while the walk needs an integral `ρ` over `O`.
  - The bridge is `ρ_f` with values in `O_{f,λ}`, cited, with `K[ρ_f(G_ℚ)] = M₂(K)` by irreducibility (Ribet 1977,
    cited). §3h states the join with `ρ` as a hypothesis carrying exactly these properties.
  - PaperLib (scan of 5 Dec 2026):
    - `GaloisDeformation/ModularGaloisRep.lean` has `exists_galoisRep_adicCompletion` for a general newform, but as a
      **megatheorem** (trace, determinant, unramified outside `Np`, odd, irreducible). It says nothing about the local
      shape at `p` or at `q ∣ N`.
    - `GaloisRepresentation/ModularNewform/NewformGaloisAssembly.lean` constructs `ρ` only in weight 2, from the Tate
      module of an elliptic curve (`_of_ellipticCurve`), with Ribet irreducibility and an integral lattice; it is proved
      and clean.
    - The general weight is hypothesis-driven (`HasAlgModelAndIgusa`).

    So for weight 4 (`5.4.a.a`, `11.4.a.a`) `ρ_f` stays a cited input. Using the megatheorem would only rename the hypothesis
    and would still lack `hord`.
  - **Done 6 Dec 2026 (§3k).** The cited input is now the structure `NewformRep`, whose fields are the classical
    statements themselves (Eichler–Shimura modulo `ϖ`, Ribet's irreducibility, Wiles's ordinary line, continuity,
    unramified outside `S`). Chebotarev, Brauer–Nesbitt and the walk derive §3h's hypotheses from it, and the examples
    are stated from it (`NewformRep.ribet_class_kummerLine_five_four_nine`, `…_eleven_four_fiftySeven`).

The full PaperLib record for these walls (5 Dec 2026, both scans, absences listed) is
an unpublished working note.

## 6. Classical credit

- Ribet (1976): the lattice construction and the class.
- Mazur–Wiles (1984) and Wiles (1990): Eisenstein ideals.
- Harder: congruences of Eisenstein type in genus two.
- Urban (2001), Bellaïche–Chenevier (2009), Skinner–Urban (2014).
- `[memory]` for the section numbers.
- Fontaine–Laffaille (1982), Herbrand (1932), Billerey–Menares (arXiv:1309.3717), Serre (1972, fundamental characters).
- Selmer structures: Bloch–Kato (1990), Mazur–Rubin (*Kolyvagin systems*, 2004); `#H¹_ur = #H⁰` (Serre, *Galois cohomology*,
  II.5.5). `[memory]` for the section numbers.
- Local orders: Tate's local Euler characteristic and local duality (Tate 1962; Milne, ADT I.2.8; Neukirch–Schmidt–Wingberg
  7.3.1), here from TauCeti; surjectivity of the cyclotomic character of `ℚ_ℓ` (Serre, *Local fields* IV §4). Global:
  Tate's global Euler characteristic and Poitou–Tate (Milne, ADT I.5.1, I.4.10), Greenberg–Wiles (Wiles 1995, Prop. 1.6),
  Kummer's regularity criterion and Herbrand (1932). `[memory]` for the section numbers.
- Selmer orders (§3g): Stickelberger (1890) and Herbrand (1932) for the eigenspaces (Washington, *Cyclotomic fields*,
  §6.2–6.3), here from TauCeti's Stickelberger relation; Artin reciprocity from TauCeti's ray-class Artin map; the
  "locally trivial cocycle cuts out an unramified abelian extension" argument is the standard proof of Herbrand's half of
  Herbrand–Ribet in cohomological form (Washington §6.3; Ribet 1976, §1) `[memory]`.
- Our links:
  - the class is read off the walk's lattice, with no topology;
  - the Frobenius criterion is the local step of a Galois-cohomology route to the necessity half of Billerey–Menares'
    theorem (§3a);
  - the "sees `ρ` modulo `ϖ det P`" lemma replaces the usual compactness argument for continuity and for unramifiedness.
  - the class lands in TauCeti's continuous `H¹` with no new topology: the walk's congruence subgroups give continuity, and
    restriction to `G_{K,S}` being a quotient map carries it down (§3d);
  - one lattice serves every place: the local criteria hold for every lattice with the given diagonal reduction, so the
    class from the walk is in the Selmer group without choosing lattices place by place (§3e);
  - the rank-one value of the Fontaine–Laffaille functor (jump `j` ↦ `ω^j ⊗ unr((−1)^j u)`, classical) is reached on TauCeti's
    category through a ring-theoretic tame period `k[π]/(π^{p−1})`, without `A_cris` (§3c).
  - the exact Selmer orders (§3g) come from the one-place-relaxed index bound plus Stickelberger and Artin reciprocity,
    with no global Euler characteristic or Poitou–Tate; the result is the classical Greenberg–Wiles prediction.
  - the same bound, relaxed at every place, gives the whole `H¹(G_{ℚ,S}, k(ω³))` (§3h). The result, a line, is the
    classical value from Tate's global Euler characteristic and Poitou–Tate. For `ω⁻³` it gives the upper half (`≤ ℓ²`) of
    the classical plane;
  - the twist (`ω³` or `ω⁻³`) is read off from the trace and determinant alone by "a group is not a union of two proper
    subgroups" (§3h). This is the elementary form of Ribet's choice of orientation.
- The ζ(−3) loop (§3l): Mazur–Wiles (1984) and Bloch–Kato (1990) for the shape `#Sel = ℓ^{v_ℓ(L-value)}`; Greenberg's
  imprimitive Selmer groups for the Euler factors at relaxed places; Herbrand (1932) and Ribet (1976) for
  `ℓ ∣ B_k ⟺ A(ω^{1−k}) ≠ 0` (Washington §6.3 for Herbrand) `[memory]`. Our link reaches the formula in two instances, in
  both its primitive and imprimitive forms. The Selmer groups are computed from units, Herbrand is applied through
  Stickelberger, one place is relaxed, and neither Poitou–Tate nor Iwasawa theory is used. It also reaches the
  ramification at the level of the class of `ρ_f` (Ribet 1976 at prime level) from `NewformRep`, without
  Fontaine–Laffaille.
- `Δ` mod 691 (§3m): Ramanujan (1916) for the congruence; Ribet (1976) for the construction and `A(ω^{1−k}) ≠ 0` when
  `ℓ ∣ B_k`, with `Δ` mod 691 as his first example; Mazur–Wiles (1984) for the order. Our link reaches Ribet's theorem at
  691 from `NewformRep`, through Herbrand's step read backwards on TauCeti's Artin map.
