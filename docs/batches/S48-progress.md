# S48 progress: Hodge and BSD in tandem, by building cycles explicitly

Plan: the unpublished plan of S48. Begun 26 Nov 2026 at the author's direction: to progress the Hodge conjecture and the
conjecture of Birch and Swinnerton-Dyer in tandem, by creating and showing algebraic cycles explicitly, one result
at a time.

**Facts carried forward.**
- **Hom against Ext.** A Hodge class is a map `ℤ(−p) → H^{2p}`; a rational point is an extension of `ℤ` by `H₁(E)`.
- **Special points plus transport.** Heegner points: CM points through the modular parametrisation. Markman: the
  Abel–Jacobi curve through Orlov's equivalence and a deformation theorem.
- **Four curves** (S43), **the split** (S44–S46), **the walls W1–W7** (`docs/batches/S47-limits.md`).
- **The Heegner numbers** (the author, 11 Nov 2026): the class-number-one discriminants. Of the nine, 11 splits in the
  fields of `2, 7, 19, 43`; the probe used the first three.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti pin and upstream, AxiomMath, open Mathlib PRs); this file | done 26 Nov 2026 | see git log |
| 0(b) | Sources graded in `docs/batches/S48-sources.md` (Markman's two papers; van Geemen, Schoen, Milne; Zagier, Gross–Kohnen–Zagier; LMFDB); the plan regraded (17 items; two corrections: the range of `d` in the secant sheaf, and Schoen's method) | done 26 Nov 2026 | see git log |
| 1 | A1: Heegner points on 11a1 as theorems. (a): **four points, exactly** (`D = −7, −8, −19, −43`): on the curve; trace `(16, −61)` every time; minus parts as rational points `(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`, `(769209/16, 675794317/64)` on the twists `W_D`; a two-prime certificate of infinite order for each; reduction to the node at 11 (`scripts/numerics/heegner_twists_11a.py`). (b): Lean: **the four points lie on `E`** over every commutative ring with the square root; `heegnerTwist D` is TauCeti's quadratic twist and equals `W_D`; **the twist map on points**; the minus parts on `E`; **the four rational points on the twists** (`BirchSwinnertonDyer/HeegnerPoints.lean`). (c): Lean: **the four rational points have infinite order** (two-prime certificates, checked in the kernel), and **the four twists have positive rank** (`BirchSwinnertonDyer/HeegnerInfiniteOrder.lean`); the links (HU) and `Q_D = P_D − c(P_D)` stay `[script]` | done 26 Nov 2026 | see git log |
| 2 | B1: **the Abel–Jacobi curve class `γ = Σ a_k ∧ b_k` is Hodge on `ℂ^g/(ℤ^g + Zℤ^g)` for every `Z ∈ ℍ_g`**, and so is every divided power `γ^d/d!`; `Λ(A)` sends the bivector of `S` to that of `ASAᵀ`; Poincaré's formula as a named input (`CyclesOnTori/AbelJacobiClass.lean`); off the product locus the single axis classes are not Hodge (`scripts/numerics/curve_class_hodge.py`) | done 26 Nov 2026 | see git log |
| 3 | D2, D1. (a): **the secant condition as arithmetic in `ℚ[Θ]`**: for `n = 3`, `ch(I(kΘ)) ∈ ⟨α, β⟩` iff `k = 1`, `m = d + 1` (Markman's sheaf); `ch = α + β`; the line through `ch(F^∨)` and `ch(F)` meets `t ↦ exp(tΘ)` only at `t² = −d`; for `n = 2`, the ideal sheaf of `d` points has `ch = α`; for genus `≥ 4` curve-ideal sheaves are never secant (`scripts/numerics/secant_sheaf.py`). (b): Lean: **`ΛM` as a module over the Clifford algebra of `M* × M`** (wedge and contraction), written directly on `ExteriorAlgebra R M` (TauCeti has the general theory, `spinAction`); the anticommutator is Markman's pairing; **annihilators of spinors are isotropic**; **the spinor `1` is annihilated exactly by `M* × 0`, and `1 + a ∧ b` by the graph `{(d, d(b)a − d(a)b)}`** (`WeilClasses/SpinorModule.lean`) | done 26 Nov 2026 | see git log |
| 4 | A3: **the isogeny cycles `T_n = Σ_{deg φ = n} Γ_φ` on `E_i × E_i`**: `D_φ` is linear in `φ`; `[T_n] = r₂(n)([E × 0] + n[0 × E])`; `Δ · T_n = (n + 1)r₂(n)`; `T_m · T_n = (m + n)r₂(m)r₂(n)`; each `T_n` Hodge (`CyclesOnTori/IsogenyCycles.lean`); `r₂` as the coefficients of `θ²`, and the primary sum of `φ²` as `η(4z)⁶` (`scripts/numerics/isogeny_cycles.py`) | done 26 Nov 2026 | see git log |
| 5 | C1: points as extensions. (a): **a point of a complex torus as an extension of `ℤ` by the lattice**: the extension `E_z` (the lattice `H × ℤ` with period map `(h, n) ↦ p(h) − n·z`); **`E_z ≅ E_{z′}` iff `z′ − z` is a period**, so the classes are the points of the torus `L/p(H)`; **an integral class in `F⁰` lifting 1 exists iff the class is zero**; the Baer sum is the sum of the points; **the cusp class at level 11 has order exactly 5** (`MixedHodge/PointExtension.lean`); the classes of the cusp and of the four Heegner points in coordinates `ℝ²/ℤ²` (`scripts/numerics/point_extensions_11a.py`). (b): **the same object as a mixed Hodge structure in TauCeti's sense**: the twist of a mixed Hodge structure by an automorphism acting trivially on the weight-graded pieces is a mixed Hodge structure; **the extension of `ℤ(m)` by `X` attached to `ζ ∈ W_{−2m−1}X_ℂ`**, with its Hodge filtration, the maps `X → E_ζ → ℤ(m)` as morphisms, and **shears between two of them respect `F` iff `ζ′ − ζ − μ ∈ F^{−m}`**, which for integral `μ` is the classification of (a); **torsion classes split over `ℚ`**; the example for every `Z ∈ ℍ_n` (`MixedHodge/Extension.lean`) | done 26 Nov 2026 | see git log |
| 6 | D3: Markman at `n = 1, 2` in our coordinates. (a): **the spinor square, exactly, for `n = 1, 2, 3`**: `ℓ = exp(√−d·Θ)` is killed by `W = ⟨∂_j − √−d·(∂_j ⌟ Θ)⟩`; the action of `K` on `X × X̂` is rational (`η² = −d`); **`Λ^{2n}W = Ωⁿ/n!` with `Ω = B − dA + √−d·π`**; **`T(ℓ, ℓ) = 4ⁿ·Ωⁿ/n!`, in degree `2n` only** (Markman's Prop. 1.2.1); so **the Weil classes of `X × X̂` are the real and imaginary parts of `(B − dA + √−d·π)ⁿ/n!`**, polynomials in three divisor classes, integral and primitive; the image of `P ⊗ P` in degree `2n` is these two and `(B + dA)ⁿ/n!`; at `n = 1` on `E × E`: `[E × pt] − d[pt × E]` and `[Δ] − [E × pt] − [pt × E]` (`scripts/numerics/markman_spinors.py`). (b): Lean, every `n`, any commutative ring: **`δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`**, so **`exp(ω)` is killed by the isotropic graph `{(δ, −δ ⌟ ω)}`**; `exp(tΘ)` by `∂x_j − t·y_j`, `∂y_j + t·x_j`; the `K`-structure `η` (`η² = −d`, the pairing scales by `d`, `η = t` on the graph); **`(Σ a_i ∧ b_i)ⁿ = n!·(a₁ ∧ b₁ ∧ ⋯ ∧ a_n ∧ b_n)`** and **`Ωⁿ = n!·Λ^{2n}W`** (`WeilClasses/PureSpinor.lean`). (c): **on `E_i⁴`, Markman's action of `ℚ(i)` (the swap `N`) against S43's (`M = (i, i, −i, −i)`)**: the isogeny `c` of degree 16 with `Nc = cM`; **`Λ⁴(c)w_M = 4w_N`**; **the image of `P ⊗ P` in degree 4 is the space of `SU(H_N)`-invariants `⟨θ², Re w_N, Im w_N⟩`**; **`w_N` is a polynomial in axis curves and diagonals (no complex multiplication), `w_M` is not** (`scripts/numerics/markman_ei4.py`) | done 26 Nov 2026 | see git log |
| 6(d) | **Added 26 Nov 2026 at the author's direction** (the extra lemma was judged useful and included; it arose from a parallel question on generalised complex geometry and the Siegel modular group). **The Weil classes of `X × X̂` are Hodge for every `Z ∈ ℍ_n`.** Lean, linear algebra. On `V = M* ⊕ M` the complex structure of `X × X̂` is `J` on `M` (`siegelJ Z`) and its inverse transpose on `M*`. Either form, or both: (i) `η` commutes with that complex structure exactly when `J` preserves `Θ` (the Riemann form condition, `isRiemannForm_siegelACS`; in matrices `MᵀJM = J`), so `η` is an endomorphism of the Hodge structure of `X × X̂`; (ii) `π = Σ ∂_j ∧ x_j` is fixed by `g` on `M` with its inverse transpose on `M*` for every invertible `g`, and `A`, `B` are fixed when `g` preserves `Θ`; so `A`, `B`, `π` lie in the Hodge subalgebra, and with them the real and imaginary parts of `(B − dA + √−d·π)ⁿ/n!`. It closes the item "of type `(n, n)`: not checked" of stage 6(a), and is the formal version of physics link A14 (that commuting is the generalised Kähler condition is `[memory]`). It may also be done as part of stage 13. **Done** (`WeilClasses/HodgeOnProduct.lean`): form (ii) in full (`A`, `B`, `π` and both Weil classes are Hodge at every `Z`), and form (i) as `etaMat_commute_iff` | done 26 Nov 2026 | see git log |
| 7 | B2 and the eta congruence mod 11. (a): Lean: **the `q`-expansion of `Δ` is the integer series `q∏(1 − qⁿ)²⁴`**, so `τ(n)` is its `n`-th coefficient; **`q∏(1 − qⁿ)²⁴ = q∏(1 − qⁿ)²(1 − q¹¹ⁿ)²` in `𝔽₁₁⟦q⟧`**; **`τ(n) ≡ a_n (mod 11)` for every `n`** (`EtaQuotients/Congruence11.lean`); the numbers (`scripts/numerics/eta_congruence_11.py`). (b): Lean: **the function `u = (η(z)/η(11z))¹²`**: invariant under `Γ₀(11)`; no zero on the upper half-plane; **`u·q⁵ = ∏((1 − qⁿ)/(1 − q¹¹ⁿ))¹² → 1`** at `∞`; **`u(−1/(11z))·u(z) = 11⁶`**; read together: `div u = 5(0) − 5(∞)` (`EtaQuotients/Level11Function.lean`); the numbers (`scripts/numerics/eta_quotient_11.py`) | done 26 Nov 2026 | see git log |
| 8 | A2: Gross–Zagier and Gross–Kohnen–Zagier numerically. (a): **Gross–Zagier on the four Heegner points of 11a1**: `L(E, 1)·L′(E_D, 1)·√|D| = 4π²(f, f)·ĥ(R_D)` for `D = −7, −8, −19, −43`, to 25 digits; equivalently `L′(E/K, 1) = (8π²(f, f)/√|D|)·2ĥ(P_D)` and `L′(E_D, 1) = (5/2)·Ω_D·ĥ(R_D)`; canonical heights to 30 digits (`scripts/numerics/gross_zagier_11a.py`). (b): **Heegner points on 37a1 as multiples `b(d)·(0, 0)`**, for the 38 values `d ≤ 150`; Zagier's `b(67) = 6`, `b(83) = −1`, `b(148) = −3` recovered; **the Hecke relation of weight 3/2** in 15 cases; **`L′(E, 1)·L(E_{−d}, 1)·√d = 4·Area(ℂ/Λ_E)·b(d)²·ĥ(P₀)`** for the 20 fundamental `−d` prime to 37; `L′(E, 1) = 2ω₁ĥ(P₀)` (`scripts/numerics/heegner_37a.py`). The form `g` of weight 3/2 itself is not built (sheet CS4). (c), next | (a), (b) done 26 Nov 2026 | see git log |
| 8(c) | **Added 26 Nov 2026 at the author's direction** (judged to augment the work; it arose from a parallel question on Ramanujan, secants and geodesics). **Geodesic periods on `X₀(11)`: the real-quadratic twin of stage 1.** For `D > 0` with 11 split, the closed geodesic of `Q = [11, b, c]`; its period `p(Q) = period of γ_Q ∈ Γ₀(11)`, an integer vector of `Λ_f`; the class sum `P_D`; **`P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)`**. A probe exists and passes for 13 discriminants (`scripts/numerics/geodesic_periods_11a.py`, to be recorded at this stage). To do: the entry (objects and maps first; tandem lines: Heegner point ↔ geodesic, `L′` ↔ `L`, extension ↔ period); grade the sources (Waldspurger, Popa 2006, Shintani, Kohnen; Duke–Imamoḡlu–Tóth 2011; Bruinier–Ono 2010; Lalín–Rodrigue–Rogers 2014, Berndt–Straub 2016: all `[memory]` now); `docs/NUMERICS.md`; then Lean: `period11 γ_Q` for `D = 5` (`γ = [[−2, −1], [11, 5]]`, period `Ω` by the probe) as an explicit lattice vector if S36's symbols reach it, else a construction sheet | (i) recorded 26 Nov 2026: the script is in the repository, the law holds to `10⁻¹¹` on 13 discriminants, the sources are graded `[memory]` (entry "Stage 8(c)(i)"). (ii) done 26 Nov 2026: Lean: **the period of the geodesic of `D = 5` is `−5·I₀`** (in the normalisation `2πi∫`: `5L(f, 1) = Ω`); the four cusps `a/5`; **`g(χ)·L(f ⊗ χ, 1) = 25·L(f, 1)`** for the quadratic character mod 5; **the law `(2πi·period)² = L(f, 1)·g(χ)·L(f ⊗ χ, 1)`** (`BirchSwinnertonDyer/GeodesicFive.lean`) | see git log |
| 9 | C2: the Tate parameter as an extension class. Lean: `q = e^{2πiζ}`; **extensions of `ℤ` by `ℤ(1)` are classified by `q`** (`Ext¹(ℤ, ℤ(1)) = ℂ^×`), in the period-map model and on TauCeti's `MixedHodgeStructure`; **the monodromy `1 + N` is the shear by `m`, an isomorphism `E_ζ → E_{ζ+m}` that leaves `q` unchanged**; **on graded pieces `N` is multiplication by `m`, with cokernel of order `|m|`**; at `p = 11` for 11a1: `Δ = −11⁵`, local index 5, cokernel of order 5 (`MixedHodge/TateParameter.lean`) | done 26 Nov 2026 | see git log |
| 10 | B3: `X₀(23)` inside its Jacobian, exactly. Script, integers only: the lattice `H¹(X₀(23), ℤ)` from Manin symbols, with unimodular pairing; the Hecke action, **`T₂² + T₂ − 1 = 0`** (real multiplication by `ℤ[φ]`); **the cusp class has order 11**; **`NS(J₀(23)) = ℤθ ⊕ ℤθ₂`, Gram `[[2, −1], [−1, −2]]`, spanned by the curve and its image under the automorphism `T₂`**; **Picard number exactly 2** (Frobenius at `p = 2, 5, 7`, with Tate's theorem); `#J(𝔽_p) = 11, 11, 44, 44`; an equation checked by point counts (`x0_23_exact.py`) | done 26 Nov 2026 | see git log |
| 11 | Integral classes in Lean. (a): **`θ^c/c!` is a primitive vector of `Λ^{2c}(ℤ^{2g})`, for every `g` and `c ≤ g`**: the divided power `e_c` over any commutative ring; `θ^c = c!·e_c`; two contractions act as `∂/∂ν_k`; a linear functional with value 1 on `e_c`; so `e_c = m·x ⟹ m = ±1`, `n·x = m·e_c ⟹ n ∣ m`, and `θ^c = m·x ⟹ m ∣ c!`; **the ring map `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}` carries `e_c` to S47's class, Hodge at every `Z ∈ ℍ_g`** (`WeilClasses/IntegralClasses.lean`). (b): **S43's gap 64 as an index**: for `E_i × E_{Ni}`, the map `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)` from `Λ²ℤ⁴` onto `(ℤ/2N)²` has kernel `NS ⊕ T`; so **`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²` and the index is `4N²`**, the determinant of the Gram matrix of `T`; 64 at `N = 4` (`CyclesOnTori/GlueIndex.lean`) | done 26 Nov 2026 | see git log |
| 12 | BSD for 11a1, conditional, against TauCeti's statement. (a): **`WeierstrassCurve.BirchSwinnertonDyer` for 11a1 from six named inputs** (modularity, Manin constant 1, rank 0, `Ш` trivial, `∏c_p = 5`, `#tors = 5`): every continuation of `L(E, s)` agrees with Mathlib's entire `L(f, s)`; `L(f, 1) ≠ 0`; the quotient is `Ω·1·1·5/5² = L(f, 1)` (`BirchSwinnertonDyer/Curve11.lean`). (b): **`#E(ℚ)_tors = 5`**: `#E(𝔽₃) = 5`, reduction modulo 3 is injective on torsion, and `(5, 5)` has order 5 (`BirchSwinnertonDyer/Torsion11.lean`); the torsion input is removed, **five inputs remain**. (c): **`c_p = 1` at every prime other than 11, so `∏c_p = c₁₁`** (`BirchSwinnertonDyer/Tamagawa11.lean`); (d): **`c₁₁ = 5` over `ℚ₁₁`**: 11 is a uniformiser of the integers of `ℚ₁₁`, Tate's algorithm stops there at `I₅`, and TauCeti's local index is the Tamagawa number; so `∏c_p = 5`. **The conditional theorem now has exactly the four inputs of the plan**: modularity, Manin constant 1, rank 0, `Ш` trivial | done 26 Nov 2026 | see git log |
| 13 | D4 and the `(p, p)` comparison. (a): **the shape of Markman's theorem**: `SemiregularTransport` as the named input (on a connected family, a class that is algebraic at one member and Hodge at every member is algebraic at every member; seed and connectedness added after review, 26 Nov 2026); with it, the seed, and S47's theorem that the Weil classes are Hodge on the whole family, **the Weil classes are algebraic at every member** (signature `(n, n)`); for `p ≠ q` they are not both algebraic anywhere; the `K`-determinant has weight `p − q`, and a class of weight `w` is fixed by the circle iff `w = 0` (`WeilSeed/MarkmanShape.lean`). (b): **on a pure Hodge structure of weight `2k` (TauCeti's), a vector is of type `(k, k)` iff every point of the circle of the Deligne torus fixes it** (`HodgeStructures/CircleType.lean`). The bridge from there to our exterior algebra of a torus is construction sheet CS5 | done 26 Nov 2026 | see git log |
| 14 | The package. (a): `docs/batches/S48-package.md` (the tandem table with Lean names, both sides, the fives at level 11, the two conditional theorems, the queue, the construction sheets CS1–CS5, what is not done, corrections, verification: all fifteen scripts exit 0 and `lake build` passes); an unpublished working note updated. (b): `docs/DICTIONARY.md` §11 (seventeen terms) and ROADMAP row S48 | done 26 Nov 2026 | see git log |

## The queue (plan §5; one result at a time)

| # | Result | Grade now | Target | Stage | Status |
|---|---|---|---|---|---|
| 1 | Four Heegner points on 11a1: on the curve, of infinite order | `[Lean]`: on the curve, on the twists, infinite order of the twist points, positive rank of the twists. `[script]`: (HU), and the group-law link from `P_D` to the twist point | `[Lean]` | 1 | done as far as Lean reaches; the links are under Open problems |
| 2 | `γ` is Hodge on every principally polarised torus | `[Lean]`, all `Z` (stage 2) | `[Lean]`, all `Z` | 2 | done |
| 3 | The secant sheaf count `m = d + 1`, `k = 1` | `[script]` (stage 3(a)); the Chern characters fed to it are `[hand]` | `[script]` | 3(a) | done |
| 4 | Hecke correspondences on `E_i × E_i` (the isogeny cycles `T_n`) | `[Lean]` (stage 4) | `[Lean]` | 4 | done |
| 5 | `η(z)²η(11z)² ≡ Δ (mod 11)` | `[Lean]` (stage 7(a)): the series identity over `𝔽₁₁` and `τ(n) ≡ a_n (mod 11)` | `[Lean]` | 7 | done |
| 6 | Points as extensions | `[Lean]`: the period-map model with integral isomorphisms (5(a)); the mixed Hodge structure on TauCeti's `MixedHodgeStructure`, with the two classifications matched (5(b)). `[memory]`: Carlson's general theorem; not computed: the `Ext¹` group of the category | `[Lean]` | 5 | done |
| 7 | The Clifford module; Markman at `n = 1` | the module and the first pure spinors: `[Lean]` (stage 3(b)); the spinor square at `n = 1, 2, 3`: `[script]`, exact (stage 6(a)); the annihilator of `exp(ω)`, the `K`-structure and `Ωⁿ = n!·Λ^{2n}W` for every `n`: `[Lean]` (stage 6(b)); `E_i⁴` against S43: `[script]`, exact (stage 6(c)) | `[Lean]` | 3(b), 6 | done; the spinor square stays `[script]`, `n ≤ 3` |
| 8 | `θ^c/c!` primitive; S43's gap 64 | primitivity: `[Lean]`, every `g` and `c ≤ g` (stage 11(a)); the gap 64: the index `[Lean]`, with the quotient group `(ℤ/2N)²` (stage 11(b)) | `[Lean]` | 11 | done |
| 9 | Gross–Zagier, Gross–Kohnen–Zagier numerically | Gross–Zagier on four points: `[script]`, 25 digits (stage 8(a)); the theorem `[memory]`. Gross–Kohnen–Zagier on 37a1: the multiples `b(d)`, the Hecke relation and the `L`-values `[script]` (stage 8(b)); Zagier's theorem `b(d) = c(d)` `[source, P, OCR]`; `g` not built | `[script]` | 8 | (a), (b) done |
| 10 | BSD for 11a1, conditional | `[Lean]`, conditional on four named inputs (stages 12(a)–(d)): modularity, Manin constant 1, rank 0, `Ш` trivial; `#tors = 5`, `∏c_p = 5`, `L(f, 1) ≠ 0` and the regulator are `[Lean]` | `[Lean]`, conditional | 12 | done |
| 11 | `X₀(23) ⊂ J₀(23)`, exact | `[script]`, numerical | `[script]`, exact | 10 | done |
| 12 | Circle-invariants are the classes of type `(p, p)` | degree 2: `[Lean]` (S47, `isRiemannType_iff_circle`); a class of weight `w` is fixed iff `w = 0`, and the Weil form has weight `p − q`: `[Lean]` (stage 13(a)); on any abstract Hodge structure of weight `2k`: `[Lean]` (stage 13(b), `mem_piece_iff_circle_fixed`); for `Λ^k` of a torus the Hodge structure itself is not built (CS5) | `[Lean]` | 13 | done on abstract Hodge structures; CS5 for the bridge |
| 13 | Geodesic periods on `X₀(11)`: `P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)` (added 26 Nov 2026 at the author's direction) | `[script]` probe, 13 discriminants; the theorem behind it `[memory]` | `[script]` recorded; `[Lean]` for one period | 8(c) | done: `[script]` on 13 discriminants; `[Lean]` for `D = 5`, including the law |
| 14 | The Weil classes of `X × X̂` are Hodge for every `Z`: `η` commutes with the complex structure (added 26 Nov 2026 at the author's direction) | `[Lean]` (stage 6(d)): `A`, `B`, `π` and both Weil classes Hodge at every `Z`; `η` commutes iff `J` preserves the form | `[Lean]` | 6(d) | done |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| **Fixed by the circle is type `(k, k)`**: the point `e^{iπ/m}` of the circle, with `m`-th power `−1`; on a pure Hodge structure of weight `2k`, a point `z` of the circle acts on `H^{p, 2k−p}` by `z^{2(k−p)}`; **`x ∈ H^{k,k}` iff every point of the circle `z·z̄ = 1` of the Deligne torus fixes `x`** | `circleUnit`, `circleUnit_mul_star`, `circleUnit_zpow`, `deligneAction_circle_of_mem`, `mem_piece_iff_circle_fixed` | `tau-track/TauTrack/HodgeStructures/CircleType.lean` | `[Lean]` (uses TauCeti's `HodgeStructureOn`, `deligneAction`, `deligneAction_realPointsMulEquiv_symm_apply_of_mem`, `proj_pieceSMul`, `mem_of_proj_mem`) |
| **The shape of Markman's theorem**: `e^{iwθ} = 1` for all `θ` iff `w = 0`; **a non-zero class of weight `w` is fixed by the circle iff `w = 0`**; the two Weil classes as real classes; Hodge at a member; **the two Weil classes are Hodge at a member iff `p = q`**; **the `K`-determinant has weight `p − q`**; **`SemiregularTransport`** (the named input: connected family, seed at one member, Hodge at every member ⟹ algebraic at every member); the input can hold, and holds with no algebraic classes (`semiregularTransport_hodge`, `semiregularTransport_empty`); **for signature `(n, n)`, a seed and semiregular transport of the two Weil classes imply they are algebraic at every member**; **for `p ≠ q`, if algebraic classes are Hodge, the two Weil classes are not both algebraic at any member** | `exp_weight_eq_one_iff`, `fixed_iff_weight_eq_zero`, `WClass`, `weilRe`, `weilIm`, `IsHodgeAt`, `isHodgeAt_weil_iff`, `weilForm_weight`, `SemiregularTransport`, `semiregularTransport_hodge`, `semiregularTransport_empty`, `weil_algebraic_of_semiregularTransport`, `not_weil_algebraic_of_ne` | `tau-track/TauTrack/WeilSeed/MarkmanShape.lean` | `[Lean]`, conditional: `SemiregularTransport` and the seed are hypotheses, and `Alg` a parameter (uses S47's `weilClasses_circle_iff`, `det_circleMat_Jfam_eq_exp`) |
| **The Tamagawa number of 11a1 at 11 is 5**: the valuation of 11 in `ℚ₁₁` is `exp(−1)`; **11 is a uniformiser of the integers of `ℚ₁₁`**; **Tate's algorithm stops at `I₅` over that ring** on the equation changed by `(1, 5, 0, 5)`; **`c₁₁ = 5`**; **`∏_v c_v = 5`** | `valued_eleven`, `irreducible_eleven_integer`, `isTateTerminal_curve11a2_integer`, `finiteQuotientInt` (a local instance), `tamagawaNumberAt_curve11a2_primeEleven`, `tamagawaProduct_curve11a2_eq_five` | `tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean` | `[Lean]` (uses TauCeti's `tamagawaNumber_smul`, `tamagawaNumber_eq_tateLocalIndex`, `tateLocalIndex_curve11a2_11`, `isTateTerminal_map_iff`, `Nat.Prime.pow_dvd_intCast_iff`, `integralModel_eq_of_baseChange_eq`, `mem_maximalIdeal_integer_pow_iff`) |
| **The Tamagawa product of 11a1 is its factor at 11**: an integer is integral in every completion `ℚ_v`; **`c_v = 1` at every prime `v` not containing 11** (the equation is integral over `ℤ_v` and `Δ = −11⁵` is a unit there: good reduction); the prime `(11)`, the only one containing 11; **`∏_v c_v = c₁₁`** | `algebraRatAdicCompletion` (a local instance), `exists_integer_adicCompletion`, `tamagawaNumberAt_curve11a2_of_notMem`, `primeEleven`, `primeEleven_asIdeal`, `eq_primeEleven_of_mem`, `tamagawaProduct_curve11a2` | `tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean` | `[Lean]` (uses TauCeti's `tamagawaProduct_eq_prod`, `tamagawaNumberAt_eq_one_of_hasGoodReduction`, `hasGoodReduction_iff_isUnit_integralModel_Δ`, `isUnit_integer_adicCompletion_iff_valuation_eq_one`) |
| **The rational torsion of 11a1 has order 5**: the curve is elliptic over `𝔽₃`; **`#E(𝔽₃) = 5`**; for every prime `p`, `p ∉ (3)^{p−1}`; **the torsion order divides 5** (reduction modulo 3 is injective on torsion); 5 divides it (`(5, 5)` has order 5); **`#E(ℚ)_tors = 5`** | `isElliptic_curve11a2_zmod_three`, `card_point_curve11a2_zmod_three`, `natCast_notMem_span_three_pow`, `card_torsion_dvd_five`, `five_dvd_card_torsion`, `card_torsion_curve11a2` | `tau-track/TauTrack/BirchSwinnertonDyer/Torsion11.lean` | `[Lean]` (uses TauCeti's `card_torsion_dvd_card_reduction`, `card_point_reduction_baseChange`, `pointCount_eq_card_point`; S35's `addOrderOf_P`) |
| **The numbers of the torsion of 11a1**: `E(𝔽₃) = {O, (1, 0), (1, 2), (2, 0), (2, 2)}`, `a₃ = −1`; `O, (5, 5), (16, −61), (16, 60), (5, −6)` on the curve, `5P = O`, reducing bijectively modulo 3; `#E(𝔽_p) = 5, 5, 5, 10, 10, 20, 20, 25` for `p = 2, 3, 5, 7, 13, 17, 19, 23`, and `p + 1 − #E(𝔽_p) = a_p(f)` | asserts A–C | `scripts/numerics/torsion_11a_mod3.py` | `[script]`, exact |
| **The Birch and Swinnerton-Dyer conjecture for 11a1 from named inputs**: a continuation of a Dirichlet series agrees on its domain with any entire function equal to the series on a right half-plane; 11a1 over `ℚ`; `L(f, s)` entire; **`L(f, 1) ≠ 0`**; `L(f, s) = Σ a_n(f)n^{−s}` for `Re s > 2`; the six inputs; under modularity **every continuation of `L(E, s)` equals `L(f, s)` on its domain**, so its value at 1 is `L(f, 1)`; under the other five **the quotient `Ω·Reg·#Ш·∏c_p/#tors²` is `L(f, 1)`**; **the inputs imply `WeierstrassCurve.BirchSwinnertonDyer`** | `eqOn_of_differentiable_of_eq_on_lt_re`, `E11Q`, `Lf`, `differentiable_Lf`, `Lf_one_ne_zero`, `LSeries_newform11`, `BSDInputs11`, `isContinuation_eqOn`, `isContinuation_apply_one`, `bsdQuotient_eq`, `birchSwinnertonDyer_11a1` | `tau-track/TauTrack/BirchSwinnertonDyer/Curve11.lean` | `[Lean]`, conditional: the fields of `BSDInputs11` are hypotheses (six in stage 12(a); four since 12(b) proved the torsion order and 12(c), 12(d) the Tamagawa product) (uses TauCeti's statement, `bsdQuotient_def`, `regulator_eq_one_of_finrank_eq_zero`, `CuspForm.LSeries_qExpansion_coeff_eq`; ours `L_one_pos`, `newform11_spec`) |
| **The Weil classes of `X × X̂` are Hodge at every `Z`**: the parts `Re_m`, `Im_m` of `(R + tP)^m` by recursion, `Re₁ = R`, `Im₁ = P`, `Re₂ = R² − d·P²`, `Im₂ = RP + PR`; **`(R + t·P)^m = Re_m + t·Im_m`** (`d = −t²`), in any algebra; both parts in every subalgebra containing `R`, `P`; **a linear map commuting with the complex structures carries Hodge classes to Hodge classes**; the inclusions `M* → V`, `M → V`; `A`, `B`, `π` and their sums; `𝕁 = diag(−Jᵀ, J)`: `𝕁² = −1`, `𝕁` preserves the canonical symplectic form of `M* ⊕ M`, and the inclusions commute with it; **`π` is Hodge whenever `J² = −1`**; **`A`, `B` are Hodge when `J` preserves the symplectic form**; the algebra generated by `A, B, π` is Hodge; **both Weil classes are Hodge, for every `Z ∈ ℍ_n`, every `d`, every power**; `η² = −d`; **`η𝕁 = 𝕁η` iff `JᵀJ₀J = J₀`** | `weilPair`, `weilRe`, `weilIm`, `weilRe_zero`, `weilIm_zero`, `weilRe_succ`, `weilIm_succ`, `weilRe_one`, `weilIm_one`, `weilRe_two`, `weilIm_two`, `weil_pow_eq`, `weil_mem`, `map_mem_hodgeSubalgebra`, `inclDual`, `inclPrimal`, `inclDual_single`, `inclPrimal_single`, `classA`, `classB`, `classPi`, `classA_eq`, `classB_eq`, `classPi_eq`, `dualJ`, `transpose_mul_self_of_mul_self`, `dualJ_mul_self`, `dualJ_symplectic`, `dualJ_comp_inclPrimal`, `dualJ_comp_inclDual`, `classPi_mem`, `classA_mem`, `classB_mem`, `adjoin_le_hodge`, `weilClassRe`, `weilClassIm`, `weilClass_mem`, `siegelJ_mul_self`, `siegelJ_symplectic`, `weilClass_mem_siegel`, `etaMat`, `etaMat_mul_self`, `etaMat_commute_iff` | `tau-track/TauTrack/WeilClasses/HodgeOnProduct.lean` | `[Lean]` (uses stage 2's `curveClass_mem_hodge`; S47's `hodgeSubalgebra`; `Siegel/ComplexStructure.lean`) |
| **S43's gap 64 as an index**: `NS` and `T` of `E_i × E_{Ni}` as additive subgroups of `Λ²ℤ⁴ = ℤ⁶`; they are S43's Hodge classes and their orthogonal complement for the wedge pairing; `NS ∩ T = 0`; the glue map `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)` to `(ℤ/2N)²`, onto; **its kernel is `NS ⊕ T`**; **`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`**; **the index is `4N²`**; it equals `det Gram(T)`; it is the index at `N = 1` times `N²`; **64 at `N = 4`**, 16 at `N = 2`, 4 at `N = 1` | `L6`, `nsLattice`, `trLattice`, `mem_nsLattice`, `mem_trLattice`, `mem_nsLattice_iff_hodge`, `mem_trLattice_iff_perp`, `nsLattice_inf_trLattice`, `glue`, `glue_apply`, `glue_surjective`, `ker_glue`, `glueEquiv`, `index_ns_sup_tr`, `index_eq_disc`, `index_eq_index_one_mul_sq`, `gap_sixty_four_index`, `index_two`, `index_one` | `tau-track/TauTrack/CyclesOnTori/GlueIndex.lean` | `[Lean]` (uses S43's `mem_hodgeClasses_N`, `perp_hodgeClasses_iff`, `wedgeZ_tN`; Mathlib's `AddSubgroup.index_ker`) |
| **`θ^c/c!` is primitive in `Λ^*ℤ^{2g}`**: `e_m(ν)` of a list of classes in any ring, preserved by ring maps; `(x + s)^{m+1} = s^{m+1} + (m + 1)·x·s^m` for commuting `x, s`, `x² = 0`; **`(Σ ν_k)^m = m!·e_m(ν)`**; `δ ⌟ (x ∧ y ∧ z) = δ(x)·(y ∧ z) − δ(y)·(x ∧ z) + x ∧ y ∧ (δ ⌟ z)`; a functional killing the `a_j, b_j` of the list passes through `e_m` and kills it; **`β_k ⌟ (α_k ⌟ e_{m+1}(k :: l)) = e_m(l)`**; **a linear functional with value 1 on `e_c`, `c ≤ \|l\|`**; **`e_c = m·x ⟹ m` a unit**; **`n·x = m·e_c ⟹ n ∣ m`**; **`θ^c = m·x ⟹ m ∣ c!`**; over `ℤ` on `ℤ^{Fin g ⊕ Fin g}`: `θ^c = c!·e_c`, `m = ±1`, saturation, `m ∣ c!`; `esymmF` of a list's set is `e_m` of the list; S47's `esymmClass g c` is `e_c` of the axis classes; **the ring map `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}` sends `e_c` to `esymmClass g c`**; **`e_c` is Hodge at every `Z ∈ ℍ_g`** | `divPowL`, `divPowL_zero`, `divPowL_nil_succ`, `divPowL_cons_succ`, `map_divPowL`, `add_pow_succ_of_mul_self_eq_zero`, `sum_pow_eq_factorial_smul_divPowL`, `pairClass`, `pairClass_mul_self`, `pairClass_commute`, `contractLeft_pair_mul`, `DualFrame`, `contractLeft_divPowL_mul`, `contractLeft_divPowL`, `lower_divPowL`, `exists_linearMap_divPowL_eq_one`, `exists_dual_divPowL_eq_one`, `isUnit_of_divPowL_eq_smul`, `dvd_of_smul_eq_smul_divPowL`, `dvd_factorial_of_sum_pow_eq_smul`, `stdA`, `stdB`, `dualFrame_std`, `latticeTheta`, `latticeDivPow`, `latticeTheta_eq`, `latticeTheta_pow`, `latticeDivPow_primitive`, `latticeDivPow_saturated`, `dvd_factorial_of_latticeTheta_pow`, `esymmF_toFinset_eq_divPowL`, `esymmClass_eq_divPowL`, `latticeToRealLin`, `latticeToReal`, `latticeToReal_ι`, `latticeToReal_pairClass`, `latticeToReal_divPow`, `latticeDivPow_hodge` | `tau-track/TauTrack/WeilClasses/IntegralClasses.lean` | `[Lean]`, the first part over any commutative ring (uses stage 6(b)'s `wedgePair_commute`, `wedgePair_mul_self`; S46's `esymmF`; S47's `esymmClass`; stage 2's `esymmClass_mem_siegel`) |
| **`X₀(23)` inside `J₀(23)`, exactly**: `M*` of rank 5, `δ ∈ M*` in the radical of `P`; **`P/6` integral and unimodular on `H¹ = M*/ℤδ`**; Merel's `T_p` preserve `M*`, `T_pδ = (p + 1)δ`, commute, self-adjoint (`p = 2, 3, 5, 7`); on `S₂ = ⟨η(z)²η(23z)², η(z)η(23z)θ_Q⟩`: `x² + x − 1`, `x² − 5`, `x² + 2x − 4`, `x² − 2x − 4`; **the same polynomials annihilate `T_p` on `H¹`**; **`(T₂² + T₂ − 1)v = n_vδ`, `n_δ = 11`, the others of gcd 1: the cusp class has order 11**; **`θ·θ = 2`, `θ·θ_p = t_p`, `θ_p·θ_p = 2n_p`; Gram of `(θ, θ₂)` is `[[2, −1], [−1, −2]]`, determinant `−5`**; **`θ(T₂·, T₂·) = θ − θ₂`; the curve and its image under `T₂`: `[[2, 3], [3, 2]]`**; the Frobenius quartics irreducible; **`s_m(a_p) ∉ ℚ` for `m ≤ 30`, `p = 2, 5, 7`** (Picard number 2, with Tate's theorem); `Nm(p + 1 − a_p) = P_p(1) = 11, 11, 44, 44`; `τ(n) ≡ c(n) (mod 23)`, `n ≤ 400`; `y² = (x³ − x + 1)(x³ − 8x² + 3x − 7)` has `p + 1 − t_p` points at ten primes | asserts A–J | `scripts/numerics/x0_23_exact.py` | `[script]`, exact (standard library, 0.1 s) |
| **The Tate parameter as an extension class**: `tateParam ζ = e^{2πiζ} ≠ 0`; `q(ζ) = q(ζ′)` iff `ζ′ − ζ ∈ ℤ`; every `q ≠ 0` occurs; `q(ζ + m) = q(ζ)`; **`E_ζ ≅ E_{ζ′}` iff `q(ζ) = q(ζ′)`** (period map `k ↦ k` of `ℤ(1)`); `tateExtension ζ`, a mixed Hodge structure on `ℤ × ℤ` with weights `−2`, `0`; **an integral shear respects its Hodge filtrations iff the parameters agree**; `N_m(h, n) = (m·n, 0)`, `N² = 0`; **the shear by `m` is `1 + N_m`**; the shear by `μ` is an isomorphism `E_z → E_{z + p(μ)}`; **the monodromy is an isomorphism `E_ζ → E_{ζ+m}`**; `N_m` on graded pieces is multiplication by `m`, its range is `mℤ`, **of index `|m|`**; **11a1 at 11: `Δ = −11⁵`, local index 5, cokernel of order 5** | `tateParam`, `tateParam_ne_zero`, `tateParam_eq_iff`, `exists_tateParam_eq`, `tateParam_add_int`, `exists_isExtIso_tate_iff`, `mem_tateMHS_WC`, `tateExtension`, `tateExtension_shear_iff`, `monoN`, `monoN_apply`, `monoN_monoN`, `shear_eq_add_monoN`, `isExtIso_shear`, `monodromy_isExtIso`, `grN`, `monoN_eq_grN`, `range_grN`, `index_range_grN`, `level11_three_fives` | `tau-track/TauTrack/MixedHodge/TateParameter.lean` | `[Lean]` (uses stage 5's `exists_isExtIso_iff`, `extension`, `shearC_map_F_iff`; TauCeti's `Δ_curve11a2`, `tateLocalIndex_curve11a2_11`) |
| **The closed geodesic of discriminant 5 on `X₀(11)`, in Lean**: `γ = (−2 −1; 11 5) ∈ Γ₀(11)`; it preserves `11x² + 7xy + y²`; its fixed points are the roots, `(22z + 7)² = 5`; `γ₀·γ₀⁻¹ = 1` with `γ₀⁻¹ = (2 −1; −11 6)`; **`period11 γ = −5·I₀`**, a vector of the period lattice; **`2πi·period11 γ = 5·L(f, 1)`**; `∫₀^{1/5} f = −5I₀`, `∫₀^{2/5} f = 10I₀ + w`, `∫₀^{3/5} f = 5I₀ − w`, `∫₀^{4/5} f = −5I₀`; a character mod 5 with `ψ(2) = −1` is non-trivial and primitive; **`Σ_a ψ(a)∫₀^{a/5} f = −25·I₀`**; **`g(ψ)·L(f ⊗ ψ⁻¹, 1) = 2πi·(−25I₀) = 25·L(f, 1)`**; **`(2πi·period11 γ)² = L(f, 1)·g(ψ)·L(f ⊗ ψ⁻¹, 1)`** | `geodesicFive`, `geodesicFive_mem`, `geodesicFive_form`, `geodesicFive_fixed`, `geodesicFive_roots`, `gamma0ElevenInv`, `gamma0Eleven_mul_inv`, `period11_geodesicFive`, `period11_geodesicFive_mem`, `two_pi_I_mul_period11_geodesicFive`, `cuspIntegral_zero_one_fifth`, `cuspIntegral_zero_one_half`, `cuspIntegral_zero_two_fifths`, `cuspIntegral_zero_three_fifths`, `cuspIntegral_zero_four_fifths`, `ne_one_of_apply_two`, `isPrimitive_five_of_ne_one`, `sum_cuspIntegral_five`, `gaussSum_mul_twistL_five`, `gaussSum_mul_twistL_five_eq_L`, `geodesicFive_law` | `tau-track/TauTrack/BirchSwinnertonDyer/GeodesicFive.lean` | `[Lean]` (uses S36: `period11`, `x_values`, `sym_eq_of_dvd_sub`, `gaussSum_mul_twistL_eq`, `five_mul_cuspIntegral`) |
| **Geodesic periods on `X₀(11)`** (written in a parallel line of work, recorded in stage 8(c)(i)): for 13 fundamental `D > 0` with 11 split and class number 1: `p(Q) = mΩ + nω₂` with integers `m, n`; unit of norm `−1`: `p(Q)` real; norm `+1`: `p(Q′) = conj p(Q)`; **`P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)`**, that is `L(E_D, 1)√D/Ω = 5(P_D/Ω)²`; `P_D/Ω = 1, 1, 1, 2, −2, 3, 1, −1, 2, −2, 2, 2, 1` for `D = 5, 12, 37, 53, 56, 69, 92, 93, 133, 141, 152, 188, 213`; also `Σ sech(πn) = θ(e^{−π})² = √2ϖ/π`, and the secant Dirichlet series at `√2`, `√6` | asserts A–C | `scripts/numerics/geodesic_periods_11a.py` | `[script]` (mpmath, 30 digits; the law to `10⁻¹¹`; B to `10⁻⁴`) |
| **Heegner points on 37a1**: `a_n` from point counts; `Λ_E = ℤω₁ + ℤω₂` by the AGM, and the periods of `f` generate it; for `d ≤ 150` (38 values): `Σ_j φ(τ_j) = u·b_prim(d)·P₀`, the same for `±β`; **`b(d) = Σ_{c² | d} b_prim(d/c²)`, halved when `37 | d`**; `b(67) = 6`, `b(83) = −1`, `b(148) = −3`; **`b(p²n) = (a_p − χ_{−n}(p))b(n) − p·b(n/p²)`** (`p = 2, 3`, 15 cases); `ĥ(P₀) = 0.0511114082399688…`; **`L′(E, 1) = 2ω₁ĥ(P₀)`**; **`L′(E, 1)L(E_{−d}, 1)√d = 4ω₁|ω₂|b(d)²ĥ(P₀)`** for 20 fundamental `−d` (and `L(E_{−d}, 1) = 0` when `b(d) = 0`: `d = 95, 104, 107, 139`) | asserts A–F | `scripts/numerics/heegner_37a.py` | `[script]` (mpmath, 34 digits; points to `10⁻¹⁸`, `L`-identities to `10⁻¹⁵`) |
| **Gross–Zagier on 11a1, four points**: `(f, f) = Ω·Im ω₂/(4π²) = 0.0469001478734951878…`; `L(f, 1) = Ω/5`; `L′(f_D, 1)` by the series with `E₁`; **canonical heights** `ĥ(R_D) = 0.44454458856795…, 0.73207637260037…, 4.49027006690892…, 10.6815146375672…` (checked: `ĥ(2R) = 4ĥ(R)` to `10⁻²⁸`; against exact doubling); **`L(f, 1)·L′(f_D, 1)·√|D| = 4π²(f, f)·ĥ(R_D)`** and **`L′(f_D, 1) = (5/2)·Ω_D·ĥ(R_D)`** for the four `D` | asserts A–D | `scripts/numerics/gross_zagier_11a.py` | `[script]` (mpmath, 45 digits; identities to `10⁻²⁵` relative) |
| **The function `(η(z)/η(11z))¹²` on `X₀(11)`**: `u = (η²(z)/η²(11z))⁶`; `η² ≠ 0`, `u ≠ 0` on `ℍ`; **`u(γz) = u(z)` for `γ ∈ Γ₀(11)`**; **`u(z)·q⁵ = (∏(1 − qⁿ)/∏(1 − q¹¹ⁿ))¹²`**; **`u·q⁵ → 1` as `Im z → ∞`**; **`u(−1/w)·u(w/11) = 11⁶`** | `etaQuot11`, `etaSq_ne_zero`, `etaQuot11_ne_zero`, `etaQuot11_smul`, `etaQuot11_mul_qParam`, `tendsto_etaQuot11_mul_qParam`, `etaQuot11_S_smul` | `tau-track/TauTrack/EtaQuotients/Level11Function.lean` | `[Lean]` (uses S35's `etaSq_smul`, `etaSqExp_conjScale`, `etaSq_S_smul`) |
| **The numbers of `u`**: `q⁵u = 1 − 12q + 54q² − 88q³ − 99q⁴ + 540q⁵ − 418q⁶ − 648q⁷ + 594q⁸ + 836q⁹ + 1056q¹⁰ − 4092q¹¹ + ⋯` (it leaves `∏(1 − qⁿ)¹²` at `q¹¹`); invariance under four elements of `Γ₀(11)` at three points; `u(−1/(11z))u(z) = 1771561`; `u(i/√11) = 1331` | asserts A–C | `scripts/numerics/eta_quotient_11.py` | `[script]` (A exact; B, C double precision, relative error below `10⁻⁹`) |
| **`τ(n) ≡ a_n (mod 11)`**: powers of a represented series; `deltaSeries = q·P²⁴` over `ℤ`; it represents `q∏(1 − qⁿ)²⁴` on the unit disc; **the `q`-expansion of `Δ` is `deltaSeries`**; **`τ(n)` is its `n`-th coefficient**; `P` reduces to `P` over any ring; **`q·P²⁴ = q·P²·P(q¹¹)²` in `𝔽₁₁⟦q⟧`**; **`τ(n) ≡ a_n (mod 11)`** | `Rep.pow_add_one`, `Rep.pow`, `deltaSeries`, `rep_deltaSeries`, `discriminant_coeff`, `ramanujanTau_eq_coeff`, `map_pentagonalSeries`, `map_deltaSeries`, `ramanujanTau_modEq_newform11` | `tau-track/TauTrack/EtaQuotients/Congruence11.lean` | `[Lean]` (uses Mathlib's `discriminant_eq_q_prod`, `pentagonalSeries`, `FiniteField.PowerSeries.expand_card`; ours `Rep`, `eta11Series`) |
| **The numbers of `τ(n) ≡ a_n (mod 11)`**: `τ(1..12)`, `a_1..a_12`; the congruence for `n ≤ 3000`; `(τ(p) − a_p)/11 = −2, 23, 439, −1522, 48601` for `p = 2, 3, 5, 7, 11`; `τ(2) − a_2 = −22`, so not modulo 121 | asserts A–D | `scripts/numerics/eta_congruence_11.py` | `[script]`, exact |
| **Two actions of `ℚ(i)` on `E_i⁴`**: `M = (i, i, −i, −i)` (S43) and the swap `N` (Markman's `η`, `d = 1`): squares `−1`, commute with `J`, preserve the form; the isogeny `c` with `Nc = cM`, `c*E = 2E`, `det c = 16`; `w_N = Ω²/2`, `Ω = B − A + iπ`, `π = D₁₃ + D₂₄`, `D_ab = [Δ_ab] − [E_a] − [E_b]`; **`Λ⁴(c)w_M = 4w_N`**, `Λ²(c)θ = 2θ`; **image of `P ⊗ P` in degree 4 `= ⟨θ², Re w_N, Im w_N⟩ =` the `SU(H_N)`-invariants (dimension 3) `= Λ⁴(c)⟨θ², Re w_M, Im w_M⟩`**; all four Weil classes Hodge at `J`; **products of axis curves and diagonals span 20 dimensions, containing `Re w_N`, `Im w_N` and neither `Re w_M` nor `Im w_M`** | asserts A–F | `scripts/numerics/markman_ei4.py` | `[script]`, exact (uses `weil_classes.py`, `shioda_inose.py`) |
| **The pure spinor `exp(ω)` and `Λ^{2n}W = Ωⁿ/n!`, every `n`**: `expWedge = ∏(1 + a_i ∧ b_i)`; `contrMap : δ ↦ δ ⌟ ω`; `z ∧ (x ∧ y) = (x ∧ y) ∧ z`; **`δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`**; **`exp(ω)` is killed by `(δ, −δ ⌟ ω)`**; `δ ↦ δ ⌟ ω` is skew; **the graph is isotropic**; scaling `ω` by `t`; `δ ⌟ Σ x_i ∧ y_i = Σ δ(x_i)y_i − δ(y_i)x_i`; **`exp(tΘ)` is killed by `∂x_j − t·y_j` and `∂y_j + t·x_j`**; `η(δ, x) = (−f⁻¹x, d·fδ)`: **`η² = −d`**, **`Q(ηv) = d·Q(v)`**, **`η = t` on `{(δ, −t·fδ)}` when `t² = −d`**; products of two vectors commute and square to zero; **`(Σ_{i<n} a_i ∧ b_i)ⁿ = n!·∏ a_i ∧ b_i`**; `(p − ts) ∧ (q + tr) = p ∧ q + t(p ∧ r + q ∧ s) + t²(r ∧ s)`; **`(B + tπ + t²A)ⁿ = n!·∏(p_i − ts_i) ∧ (q_i + tr_i)`** | `expWedge`, `expWedge_nil`, `expWedge_cons`, `contrMap`, `contrMap_nil`, `contrMap_cons_apply`, `ι_mul_ι_mul_comm`, `contractLeft_expWedge`, `spinorGen_expWedge`, `dual_contrMap_swap`, `dual_contrMap_self`, `dualProd_graph_expWedge`, `scaleList`, `scaleList_cons`, `contrMap_scaleList_apply`, `spinorGen_expWedge_scale`, `contrMap_ofFn_apply`, `spinorGen_expTheta`, `etaMap`, `etaMap_apply`, `etaMap_etaMap`, `dualProd_etaMap`, `etaMap_graph`, `wedgePair_commute`, `wedgePair_mul_self`, `sum_wedgePair_pow`, `wedge_graph`, `weil_top` | `tau-track/TauTrack/WeilClasses/PureSpinor.lean` | `[Lean]`, over any commutative ring (uses S46's `pow_sum_eq_factorial_mul_prod`) |
| **Markman's linear algebra, `n = 1, 2, 3`, `d = 1, 2, 3, 4, 7`**: the Clifford relations on `ΛM`; `ℓ = exp(tΘ) = α + tβ` killed by `w_j = ∂_j − t(∂_j ⌟ Θ)`; `W` isotropic, `W ⊕ W̄ = V_K`; `η∂_j = d(∂_j ⌟ Θ)`, `η(∂_j ⌟ Θ) = −∂_j`, `η² = −d`, `(ηu, ηv) = d(u, v)`, `ηw_j = t·w_j`; `Ω = B − dA + tπ = Σ w_{2i−1} ∧ w_{2i}`; **`Λ^{2n}W = Ωⁿ/n!`**; **`T_k(ℓ, ℓ) = 0` for `k ≠ 2n` and `T_{2n}(ℓ, ℓ) = 4ⁿΩⁿ/n!`**; the Weil classes `Re, Im Ωⁿ/n!` integral, primitive, `η* = (−d)ⁿ`; `T_{2n}(α, β) = T_{2n}(β, α)`; **`Re T_{2n}(ℓ, ℓ̄) = 4ⁿ(B + dA)ⁿ/n!`**, `η*(B + dA) = d(B + dA)`; the image of `P ⊗ P` in degree `2n` has dimension 3; `n = 1` on `E × E`: the diagonal's class from its defining integrals, `π = [Δ] − [E × pt] − [pt × E]`, `B = [E × pt]` | `run` (asserts A–F), block G | `scripts/numerics/markman_spinors.py` | `[script]`, exact (standard library) |
| **Extensions on TauCeti's `MixedHodgeStructure`**: `g` acts trivially on the weight-graded pieces (`(g − 1)W_k ⊂ W_{k−1}`) ⟹ `g(W_k) = W_k`, and Deligne's bigrading moved by `g` is a Hodge bigrading for `(W, g·F)`; **the twist `(W, g·F)` is a mixed Hodge structure**; the shear `(x, c) ↦ (x + c·ζ, c)`; `ℤ(m)` through `ofPure`; `W_k(X × Y)_ℂ` is the product; the shear acts trivially on the graded pieces of `X × ℤ(m)` when `ζ ∈ W_{−2m−1}`; **`extension X m ζ`**; its `W` is the product's; **`(x, c) ∈ F^p` iff `x − c·ζ ∈ F^pX` and (`c = 0` for `p > −m`)**; `(ζ, 1) ∈ F^{−m}`; **the morphisms `X → extension → ℤ(m)`**, composite zero; **the shear by `μ` maps `F_ζ` into `F_{ζ′}` iff `ζ′ − ζ − μ ∈ F^{−m}X`**; **for integral `μ` this is `E_z ≅ E_{z′}` of stage 5(a)**, with the period map `X_ℤ → X_ℂ/F^{−m}`; **if `n·ζ` is integral mod `F^{−m}`, the rational shear by `−l/n` splits the extension**; `siegelExtension Z ζ` for every `Z ∈ ℍ_n`, with its `F¹` | `ActsTriviallyOnGraded`, `.map_WC_le`, `.le_map_WC`, `.map_WC_eq`, `.isHodgeBigrading`, `twist`, `twist_WQ`, `twist_F`, `shearC`, `shearC_apply`, `shearC_symm_apply`, `tateMHS`, `prod_WC`, `actsTriviallyOnGraded_shearC`, `extension`, `extension_WQ`, `mem_extension_F`, `mem_extension_F_neg`, `lift_mem_extension_F`, `shearC_map_F_iff`, `extensionInl`, `extensionSnd`, `extensionSnd_comp_extensionInl`, `shearC_rational_split`, `periodMap`, `exists_shear_iff_isExtIso`, `siegelMHS`, `siegelExtension`, `mem_siegelExtension_F_one` | `tau-track/TauTrack/MixedHodge/Extension.lean` | `[Lean]` (uses TauCeti's `ofIsHodgeBigrading`, Deligne's bigrading, `prod`, `tate`) |
| **A point of a torus as an extension**: the period map `p_z(h, n) = p(h) − n·z` of `E_z` on `H × ℤ`; isomorphisms of extensions (identity on `H` and on `ℤ`, compatible with the period maps); the shear `(h, n) ↦ (h + nμ, n)`; **`E_z ≅ E_{z′}` iff `z′ − z ∈ p(H)`**; split iff `z ∈ p(H)`; **an integral lift of 1 killed by the period map exists iff `z ∈ p(H)`**; the class map `L → L/p(H)`, onto, with **equal classes iff isomorphic**; **Baer sum: `p_z(h, n) + p_{z′}(h′, n) = p_{z+z′}(h + h′, n)`**; a map that is the identity on `H_ℂ` carries `ker P` into `ker P′` iff `P′ ∘ φ = P`; **level 11: the extension of `k·((0) − (∞))` splits iff `5 ∣ k`; the class has order exactly 5** | `perExt`, `perExt_apply`, `IsExtIso`, `shear`, `exists_isExtIso_iff`, `exists_isExtIso_zero_iff`, `exists_lift_iff`, `extClass`, `extClass_surjective`, `extClass_eq_iff`, `extClass_eq_zero_iff`, `perExt_add`, `comp_eq_iff_ker`, `cusp_extension_split_iff`, `addOrderOf_extClass_cusp` | `tau-track/TauTrack/MixedHodge/PointExtension.lean` | `[Lean]` (any abelian groups `H`, `L`; the level-11 part uses S35(g)) |
| **Extension classes on 11a1 in coordinates**: `z = aΩ + bω₂`, class `(a, b) ∈ ℝ²/ℤ²`; the cusp: `φ(0) = L(f, 1) = Ω/5`, class `(1/5, 0)`, `n·z` a period iff `5 ∣ n` (`n ≤ 25`); the four Heegner classes: `5(2a + b) ∈ ℤ` (the trace is 5-torsion), no multiple `n ≤ 2000` is a period; **the point of `z₋₇ + z₋₈` is the chord sum `P₋₇ + P₋₈`**, and of `2z₋₇` the tangent double | asserts A–C | `scripts/numerics/point_extensions_11a.py` | `[script]` (mpmath, 50 digits) |
| **The isogeny cycles on `E_i × E_i`**: **`D_φ = a·D₁ + b·D_i`** (the reduced class is linear in `φ = a + bi`); the Gaussian integers of norm `n` as a finite set, `r₂(n)` its size, stable under `φ ↦ −φ`, coordinates summing to 0; `T_n = Σ Γ_φ`, a Hodge class; **`[T_n] = r₂(n)·[E × 0] + n·r₂(n)·[0 × E]`**; **`Δ · T_n = (n + 1)·r₂(n)`**; **`T_m · T_n = (m + n)·r₂(m)·r₂(n)`**; `r₂(0..5) = 1, 4, 4, 0, 4, 8` | `reducedClass_eq`, `gaussNorm`, `mem_gaussNorm`, `r₂`, `neg_mem_gaussNorm`, `sum_fst_gaussNorm`, `sum_snd_gaussNorm`, `isogenyCycle`, `isogenyCycle_mem`, `isogenyCycle_eq`, `diag_mul_isogenyCycle`, `isogenyCycle_mul_isogenyCycle`, `r₂_values` | `tau-track/TauTrack/CyclesOnTori/IsogenyCycles.lean` | `[Lean]` |
| **Isogeny cycles, by enumeration**: `r₂(n)` = coefficient of `θ²` = `4(d₁ − d₃)`; `Δ · T_n` and `T_m · T_n`; `Σφ = 0`, `Σa² = n·r₂(n)/2`, `Σab = 0`; **the sum of `φ²` over primary `φ` of norm `n` is the coefficient of `η(4z)⁶`** | `run` (asserts A–D) | `scripts/numerics/isogeny_cycles.py` | `[script]`, `n ≤ 200` |
| **The spinor module on `ΛM`**: `c(d, v)x = v ∧ x + d ⌟ x`; **`c(p)² = d(v)`** (the hyperbolic form `dualProd`); the algebra map `CliffordAlgebra(dualProd R M) → End(ΛM)`; **`c(p)c(q) + c(q)c(p) = p₁(q₂) + q₁(p₂)`**; if `c(p)s = 0` then `Q(p)·s = 0`; **if `c(p)s = c(q)s = 0` then the pairing of `p, q` kills `s`** (annihilators are isotropic); `c(p)1 = p₂`, so **`1` is annihilated exactly by `M* × 0`**; the graph `{(d, d(b)a − d(a)b)}` is isotropic and **annihilates `1 + a ∧ b`** | `spinorGen`, `spinorGen_apply`, `spinorGen_sq`, `spinorRep`, `spinorRep_ι`, `spinorGen_anticomm`, `smul_eq_zero_of_spinorGen_eq_zero`, `polar_smul_eq_zero_of_spinorGen_eq_zero`, `spinorGen_one`, `spinorGen_one_eq_zero_iff`, `dualProd_graph_wedge`, `spinorGen_one_add_wedge` | `tau-track/TauTrack/WeilClasses/SpinorModule.lean` | `[Lean]`, over any commutative ring |
| **Secant sheaves in `ℚ[Θ]`**: `n = 3`: `ch(I(kΘ)) = (1, k, (k² − m)/2, k³/6 − km/2 + m/3)`, `χ(I(Θ)) = 1 − m` two ways; **secant iff `k = 1`, `m = d + 1`** (`d ≤ 60`, `\|k\| ≤ 30`, `m ≤ 1200`); `d = 1`: `cos Θ + sin Θ`; `d = 4`: `cos 2Θ + ½ sin 2Θ`; `ch(F^∨) = α − β`; the secant line meets `t ↦ exp(tΘ)` only at `t² = −d`; **`n = 2`: `m` points twisted by `kΘ` are secant iff `m = k² + d`; the ideal sheaf of `d` points has `ch = α`**; `n = 1`: everything is secant; genus 4–8: never, for curve-ideal sheaves | `run` (asserts A–F) | `scripts/numerics/secant_sheaf.py` | `[script]`, exact (inputs `[hand]`) |
| **The Abel–Jacobi curve class on every ppav**: the bivector `bivec S = Σ e_i ∧ Se_i`; **`Λ(A)(bivec S) = bivec(ASAᵀ)`**; `bivec J = 2γ`; if `M² = −1` and `MᵀJM = J` then `A = cos θ + sin θ·M` has `AJAᵀ = J`; **`γ` is fixed by the Deligne circle of every such `M`**; `siegelJ Z` (the complex structure of `ℂⁿ/(ℤⁿ + Zℤⁿ)`); **`γ ∈ Hodge` for every `Z ∈ ℍ_n`**; **every divided power `e_d(ν) = γ^d/d!` is Hodge for every `Z`**; `PoincareFormula` (named input) and the integral span of the `γ^d/d!` inside `Alg ∩ Hodge` | `bivec`, `mulVec_single_one_eq_sum`, `map_bivec`, `curveClass`, `J_mulVec_inl`, `J_mulVec_inr`, `bivec_J`, `circle_mul_J_mul_transpose`, `deligneCircle_mulVecLin`, `curveClass_mem_hodge`, `siegelJ`, `curveClass_mem_siegel`, `curveClass_eq_sum_axisClass`, `esymmClass_mem_siegel`, `PoincareFormula`, `poincare_span_le` | `tau-track/TauTrack/CyclesOnTori/AbelJacobiClass.lean` | `[Lean]` |
| **The curve class off the product locus**: at `Z = [[i, 1/2], [1/2, i]]`, `J² = −1`, `J` symplectic; `J_*(a₁ ∧ b₁) = (a₁ ∧ b₂ − a₂ ∧ b₁)/2 ≠ 0`, `J_*(γ) = 0`; at `Z = diag(i, i)` each axis class is killed; `g = 1`: `det J = 1`, `tr J = 0` | `run` (asserts A–E) | `scripts/numerics/curve_class_hodge.py` | `[script]`, exact |
| **Infinite order on the twists of 11a1**: the explicit model `twistModel D` (`= heegnerTwist D`), `Δ = −11⁵(4D)⁶`, elliptic for `D ≠ 0`; twists by `D` and `c²D` agree up to `(U, V) ↦ (c²U, c³V)`; **the two-prime certificate for an integral point of any integral model** (`p, q ∤ Δ`, reductions killed by `m, n`, `gcd(pm, qn) = 1` ⟹ infinite order); **`(36, 484)`, `(−28, 968)`, `(1065, 33517)`, `(769209, 675794317)` have infinite order** on the twists by `−7, −8, −76, −688`; **these twists have positive rank** | `twistModel`, `heegnerTwist_eq_twistModel`, `Δ_twistModel`, `isElliptic_twistModel`, `equation_heegnerTwist_sq_mul`, `twistPoint_scaled`, `not_isOfFinAddOrder_of_certificate`, `finrank_pos_of_not_isOfFinAddOrder`, `nonsingular_twistPoint_neg7`, `twistPoint_neg7`, `not_isOfFinAddOrder_twistPoint_neg7` (and `_neg8`, `_neg76`, `_neg688`), `finrank_heegnerTwist_pos` | `tau-track/TauTrack/BirchSwinnertonDyer/HeegnerInfiniteOrder.lean` | `[Lean]` (uses TauCeti's `not_isOfFinAddOrder_of_coprime` and Mordell–Weil) |
| **Heegner points on 11a1, in Lean**: the four points on `E` over any commutative ring with the square root (`ω² = ω − 2` for `D = −7`), and in the orders `ℤ[ω]`, `ℤ[√−2]`, `ℤ[√−19]`, `ℤ[√−43]`; `heegnerTwist D := curve11a2.quadraticTwistOf 0 (−D)` equals `V² = U³ − 4DU² − 160D²U − 1264D³`; **the twist map `(x, y) ↦ (4Dx, 4Ds(2y + 1))` carries points of `E` to points of the twist** (`s² = D`); a point `(x, −1/2 + ts)` is on `E` when `Dt² = x³ − x² − 10x − 79/4`; the four minus parts on `E`; the twist map sends them to `(4Dx, 8D²t)`; **`(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`, `(769209/16, 675794317/64)` lie on the twists** | `equation_heegner_neg7`, `…_neg8`, `…_neg19`, `…_neg43`, `heegnerTwist`, `heegnerTwist_eq`, `equation_heegnerTwist_iff`, `equation_heegnerTwist_of_equation`, `equation_minus`, `equation_minus_neg7`–`…_neg43`, `twistMap_minus`, `equation_twistPoint_neg7`–`…_neg43`, `twistPoint_eq`, `equation_heegner_neg7_order`–`…_neg43_order` | `tau-track/TauTrack/BirchSwinnertonDyer/HeegnerPoints.lean` | `[Lean]` |
| **Four Heegner points on 11a1, exactly**: 11 splits for the Heegner numbers `2, 7, 19, 43` only; each `P_D` on `E` over `ℚ(√D)`; **trace `P + c(P) = (16, −61) = 2·(5, 5)`** for all four; minus part `Q = (x, −1/2 + t√D)`, `x, t ∈ ℚ`; **twist points `(U, V) = (4Dx, 8D²t)` on `W_D : V² = U³ − 4DU² − 160D²U − 1264D³`**: `(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`, `(769209/16, 675794317/64)`; `nQ ≠ O` for `n ≤ 12`; **two-prime certificates** (twist: `(3, 5)`, `(3, 23)`, `(3, 5)`, `(3, 5)`; over `K` at split primes too); `11² ∣ V` and reduction to the node of `W_D` mod 11 | `run` (asserts A–H) | `scripts/numerics/heegner_twists_11a.py` | `[script]`, exact (standard library) |
| **Heegner points on 11a1, probe**: periods of seven elements of `Γ₀(11)` in `ℤΩ + ℤω₂` (`Ω = 5L(f, 1)`); `z = Ω/5 ↦ (16, −61)`; `φ(τ_D)` for `D = −7, −8, −19` equals `((1 − √−7)/2, −2 − 2√−7)`, `(−3 + √−2, 3 + 3√−2)`, `(−7 + 2√−19, 37 + 2√−19)` to 60 digits; each on the curve exactly | asserts A–D | `scripts/numerics/heegner_points_11a.py` | `[script]` (mpmath; the on-curve check exact) |

## Open problems

- **Stage 13(b): what the comparison does not reach.** It is a statement about TauCeti's abstract Hodge
  structures. Our Hodge classes are circle-invariants in the real exterior algebra `Λ^*V` of a torus, and no Hodge
  structure on `Λ^k V ⊗ ℂ` is built in Lean, so the theorem is not yet applied to them. Construction sheet CS5.
  Conventions: TauCeti's `z` acts on `H^{1,0}` of a weight-one structure by `z⁻¹`, ours by `e^{iθ}`; the set of
  invariants of the whole circle is the same.

- **Stage 13(a): what the named inputs hide.** Two hypotheses stand for three things:
  - the seed (both Weil classes algebraic at one member `P₀`) stands for the sheaf `E` on `X × X̂` whose
    characteristic class involves the Weil classes (stage 6(a): the spinor square, `[script]`, `n ≤ 3`; Markman,
    `[source, P]`);
  - `SemiregularTransport` stands for: that `E` is semiregular (Markman; his proof is special to genus 3 and uses an
    equivariant version, `[source, P]`), and the semiregularity theorem of Buchweitz and Flenner (`[source, S]`; not
    read), which is local, so the family must be connected (an antecedent); the step from local to global (the locus
    where the class is algebraic is a countable union of closed subvarieties) is not modelled.
  - Its antecedent asks for an algebraic seed, not the class of a semiregular sheaf, so for a general class the input
    is the variational Hodge conjecture along `Fam`, more than Buchweitz and Flenner give. The first version (26 Nov
    2026, bd255b4) had no seed at all, which made it the Hodge conjecture for the class along `Fam`; a review caught
    it.
  Also not formalised: the step from one algebraic class in the plane of Weil classes to both, by the action of `K`
  (`[hand]`); the bridge between S47's coordinates (`ℂ^{2n}`, the `K`-determinant) and stage 6(d)'s (`M* ⊕ M`, the
  classes `A`, `B`, `π`); and that the family used here (all conjugates of `J₀` by `K`-linear maps) contains the
  family of Weil type proper (S47).

- **Stage 12: the inputs.** Six in stage 12(a); stage 12(b) proved the torsion order and stages 12(c), 12(d) the
  Tamagawa product. **Four remain, the four the plan names.** What stands behind each:
  - **Modularity** (`a_n(E) = a_n(f)` for all `n`): a theorem (Eichler and Shimura for this curve; `[memory]`). Lean
    has the two sides separately: `E.LFunction` from point counts, `newform11` from the eta product.
  - **Manin constant 1** (`Ω(E) = 5·L(f, 1)`): `[memory]` for the constant. Lean has that `5·L(f, 1)` is `−2πi` times a
    period of `f` and that no smaller multiple is (S35, S36). That the lattice of `f` is the lattice of the curve is
    `[script]` (the Heegner points land on the curve to 60 digits, `heegner_points_11a.py`); it needs `ℂ/Λ ≅ E(ℂ)`.
  - **Rank 0** and **`Ш` trivial**: `[memory]` (descent; Kolyvagin, since `L(E, 1) ≠ 0`). TauCeti defines both
    objects; nothing is computed for this curve.
  - **`∏c_p = 5`**: proved in stages 12(c), 12(d) (`tamagawaProduct_curve11a2_eq_five`); no longer an input.
    Lean note: for `K = ℚ` the generic algebra structure `ℚ → ℚ_v` of a field of characteristic zero competes with
    the completion's own, and the completions are local fields only once `Finite (ℤ ⧸ v)` is an instance;
    `BirchSwinnertonDyer/Tamagawa11.lean` supplies both locally.
  - **`#tors = 5`**: proved in stage 12(b) (`card_torsion_curve11a2`); no longer an input.

- **Stage 11(b): what the index statement leaves out.**
  - The general theorem (in a unimodular lattice, a primitive sublattice and its orthogonal complement have
    isomorphic discriminant groups, and the index of their sum is that order) is not formalised. `index_eq_disc`
    is proved by computing both sides for this family.
  - That `−wedgeZ` is the intersection form (the orientation; `[script]` in S43), and that the transcendental
    lattice of the Fermat quartic is `diag(8, 8)` (`[source, S]`, S43).
  - The isogeny reading in Lean is `index_eq_index_one_mul_sq`, a relation between two indices. That `f^*T(B) = T(A)`
    for the isogeny `f` of degree `N` is `[script]` (`N ≤ 8`, S47 stage 7(c)).

- **Stage 11(a): what the Lean statement leaves out.**
  - It is stated in the whole exterior algebra. That `e_c` lies in the graded piece `Λ^{2c}` is not proved (primitive
    in the algebra implies primitive in the piece, so nothing is lost for the result).
  - That on a very general principally polarised abelian variety the rational Hodge classes are `ℚθ^c` (Mattuck,
    `[memory]`; `[script]` in `integral_wall.py`). With it, `latticeDivPow_saturated` says the integral Hodge classes
    are `ℤ·θ^c/c!`.
  - Whether the primitive class is algebraic is wall W4, untouched: yes on Jacobians (Poincaré's formula, a named
    input of stage 2); for a very general variety of dimension `≥ 4` and `2 ≤ c ≤ g − 1` it is claimed not
    (Engel–de Gaay Fortman–Schreieder, unrefereed).
  - `exp(θ) = Σ_c e_c` (the pure spinor of stage 6(b) is the sum of the divided powers) is `[hand]`.
- **Stage 6(d): what the Lean statement leaves out.**
  - That `−Jᵀ` on `M*` is the complex structure of the dual torus `X̂` (`[memory]`: its tangent space is `H^{0,1}(X)`).
    In Lean `dualJ` is a definition; what is proved about it is `𝕁² = −1` and that it preserves the pairing.
  - The real classes `weilClassRe`, `weilClassIm` against stage 6(b)'s `weil_top`, which lives over a ring containing
    `t`: `weil_pow_eq` is the formula in any such algebra, but the extension of scalars `ℝ → ℂ` of the classes is not
    formalised. `etaMat` is stage 6(b)'s `etaMap` in coordinates (`[hand]`).
  - That these two classes are the Weil classes (a generator of the top exterior power over `K`): stage 6(a),
    `[script]`, `n ≤ 3`, and stage 6(b), `[Lean]`, `Ωⁿ = n!·Λ^{2n}W`.
  - The division by `n!` and integrality: not here (the statement is over `ℝ`).
  - The signature condition for Weil type (each eigenvalue of `η` occurs `n` times on `H^{1,0}`): `[source, P]`.
  - The generalised Kähler reading: `η𝕁 = 𝕁η` is `[Lean]`; positivity of the metric `−𝕁η/√d` is not checked.

- **Stage 10: what the script takes on trust, and what it does not reach.**
  - That `P/6` is the cup product of `H¹(X₀(23), ℤ)`. The script proves it integral and unimodular; S36 proves the
    bilinear relation for it in Lean at level 11 only. If it were another unimodular class `θ_u` (`u` a totally
    positive unit of `ℤ[φ]`), every statement would hold for the copy `ε⁻¹(X)` of the curve, `u = ε²` (`[hand]`).
  - Merel's formula for `T_p` on Manin symbols (`[memory]`; assert C checks it against `q`-expansions at four primes).
  - That the denominator 11 is the order of the divisor class `(0) − (∞)` in `J₀(23)`: Abel's theorem and the
    Hecke-equivariant splitting of Manin and Drinfeld (`[hand]`); Ogg's value is `[memory]`.
  - Rank exactly 2 uses three theorems, all `[memory]`, no source read: Eichler–Shimura (the Frobenius polynomial),
    Tate (classes of divisors over finite fields), and that the Néron–Severi group injects under reduction.
  - The equation of the curve is `[memory]`, checked by point counts at ten primes. The Abel–Jacobi embedding is not
    given in coordinates, and the 3 points of `X ∩ T₂⁻¹(X)` are not located.
  - `L(J, 1)/Ω_J` (expected `1/11`) is not computed. Heegner points on `X₀(23)` are not computed.
  - Nothing here is in Lean.

- **Stage 1: the links that stay `[script]`.**
  - **(HU)** `P_D = φ(τ_D)`: needs the uniformisation `ℂ/Λ_f → E(ℂ)` (60 digits,
    `heegner_points_11a.py`).
  - `Q_D = P_D − c(P_D)` in the group law of `E(ℚ(√D))` (exact, `heegner_twists_11a.py`). Lean has the field
    (`QuadraticAlgebra` over `ℚ`) and the group law; the computation was not formalised.
  - The twist map as a group homomorphism `E(K)⁻ → W_D(ℚ)`, and the group isomorphism between the twists by `D` and
    `c²D`: Lean has both only as maps of solutions of the equations (`equation_heegnerTwist_of_equation`,
    `equation_heegnerTwist_sq_mul`).
  - So "`P_D` has infinite order in `E(K)`" is the Lean theorem about the twist point plus these `[script]` links, not
    one Lean theorem.

- **Stage 2: Poincaré's formula and the curve itself.** That `γ` is the class of the Abel–Jacobi curve when `Z` is a
  period matrix, and that `W_{g−d}` has class `γ^d/d!`, are inputs (`PoincareFormula`; still `[memory]`, no source read).
  A curve of genus `g` with a map to its Jacobian torus is not formalised here. The equivalence "fixed by the circle ⟺ killed by
  the derivation `J_*`" used in the script is `[hand]`.

- **Stage 9: what joins the three fives is not in Lean.**
  - That the group of components of the Néron model is the cokernel of `N` on graded pieces, with `m = v_p(q)`
    (Grothendieck, SGA 7 IX; `[source, S]` from S47's notes). Lean has the three numbers separately.
  - That a curve over `ℚ_p` with split multiplicative reduction is `ℚ_p^×/q^ℤ` with `v_p(q) = v_p(Δ)`. TauCeti has the
    formal Tate curve over `ℤ⟦q⟧` with `Δ = q·(unit)` and a uniformisation file; the link to `curve11a2` is not made.
  - That `tateExtension ζ` is the limit of the Hodge structures of the curves `ℂ/(ℤ + τℤ)` as `Im τ → ∞` (the
    nilpotent orbit; `[memory]`, Schmid). Lean has the object and its monodromy, not the limit.

- **Stage 8(c)(ii): what the Lean statement leaves out.**
  - The value `g(χ) = √5`. Mathlib has `|g(χ)| = √5`; the sign (Gauss) is not used, so the law is stated with `g(χ)`.
  - That `ψ⁻¹ = ψ` for the quadratic character; the statement keeps `ψ⁻¹`.
  - The geometry: that the semicircle between the roots of `Q` closes up to a geodesic of length
    `2·log((3 + √5)/2)` on `X₀(11)`. Lean has the matrix, its fixed points and its period.
  - The other twelve discriminants, and the theorem for all `D` (Waldspurger, Popa): `[script]` and `[memory]`.

- **Stage 8(c)(i): what is behind the law.** `P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)` is `[script]` on 13 discriminants. The
  theorem (Waldspurger; Popa for real quadratic fields) is `[memory]`; no source was read. The reading of
  `5(P_D/Ω)²` through the Birch and Swinnerton-Dyer formula of the twist is not checked. Only class number 1 was
  tested, where the class sum has one or two terms.

- **Stage 8(b): conventions found by experiment.** Zagier's `P_d` is matched by summing over all forms of
  discriminant `−d` (primitive or not) and halving when `37 | d`. This was found from the numbers (his three values
  and the Hecke relation), not read from his text: the OCR of the source does not show the definition for
  non-fundamental `d`. The Hecke relation of weight 3/2 and Waldspurger's theorem are `[memory]`. Stage 8(a)'s
  formula with `(f, f)` is the case of modular degree 1; the form that holds for both curves is
  `L′(E/K, 1)·√|D|·u² = 4·Area(ℂ/Λ_E)·ĥ(P_K)` (`[script]` on both; the reason the degree cancels is `[hand]`).

- **Stage 8(a): what is numerical and what is remembered.** The identity is `[script]` for four points. The theorem
  of Gross and Zagier and the normalisation of its height are `[memory]`: no clean source for the constant was
  obtained (`S48-sources.md`). The relation `ĥ(P_D) = ĥ(R_D)/4` uses stage 1's links (`Q_D = P_D − c(P_D)` goes to `R_D`
  under the twist), which are `[script]`. That `f_D` is a newform of level `11D²` with root number `−1` is `[memory]`
  (the series used assumes it; the agreement to 25 digits is evidence for it).

- **Stage 7(b): the sentence about divisors is a reading.** A compact modular curve with divisors is not formalised here. The
  statement `div u = 5(0) − 5(∞)` is the four theorems read together (`[hand]`): `u` descends to `X₀(11)`; it has no
  zero or pole away from the cusps; in the coordinate `q` at `∞` it is `q⁻⁵·(1 + ⋯)`; and the involution that exchanges
  the cusps sends `u` to `11⁶/u`. That `X₀(11)` has exactly the two cusps `0`, `∞` is `[memory]`.

- **Stage 6(c): what is not shown.** That the 20-dimensional span `G` of products of axis curves and diagonals is
  the whole space of Hodge classes of `E⁴` in degree 4 for a general `E` (`[memory]`); the script shows the
  dimension and the two memberships only.

- **Stage 6(a): what the script takes as given.**
  - `π = Σ ∂_j ∧ x_j` is the first Chern class of the Poincaré bundle up to sign, and `A`, `B` are the classes of the
    polarisation of `X` and of the dual polarisation of `X̂` (`[memory]`).
  - `T` is Orlov's isomorphism `H*(X × X) → H*(X × X̂)` up to normalisation: the source says only that Orlov's map
    is the classical isomorphism of `Spin(V)`-representations (`[P]`); our `T`, with the pairing `β`, is our own
    normalisation of the classical map, and Markman's twist `τ` is taken to be the reversal in `β` (`[hand]`).
  - That the Weil classes are of type `(n, n)`: not in the script (no complex structure enters it); proved in stage 6(d), `[Lean]`, at every `Z`.
  - `Λ^{2n}W = Ωⁿ/n!`, the annihilator of `exp(tΘ)` and the properties of `η` are now `[Lean]` for every `n` (stage
    6(b)). **`T(ℓ, ℓ) = 4ⁿΩⁿ/n!` is `[script]` for `n ≤ 3` only.** In Lean it needs the pairing `β` (the top coefficient
    of a product in `ΛM`) and the map `T`; neither is defined there.

- **Stage 5: what the Lean statements do not contain.**
  - (Done in 5(b): `(X_ℤ × ℤ, W, F)` is a mixed Hodge structure in TauCeti's sense.)
  - Exactness of `X → E_ζ → ℤ(m)` in the abelian category (kernel and cokernel); Lean has the two morphisms and
    that the composite is zero.
  - The group `Ext¹` of TauCeti's category (`ExactStructure.Ext1`, Yoneda, with Baer sum) for the pair
    `(ℤ(m), X)`, and its identification with `X_ℂ/(F^{−m} + X_ℚ)`. Lean has the family `ζ ↦ E_ζ` and the shears between
    its members, not the statement that these are all extensions and all isomorphisms.
  - The rational shear of `shearC_rational_split` as a `Hom` of the category (its rational map and the
    compatibility with `W` are not written; the statement is about `F`).
  - That every extension of `ℤ` by `H` is some `E_z` (`[hand]`: the lattice sequence splits because `ℤ` is free; and
    `M_ℂ/F⁰M_ℂ ≅ H_ℂ/F⁰H_ℂ = L` because `F⁰` meets `H_ℂ` in `F⁰H_ℂ` and maps onto the quotient `ℂ`).
  - That `E_z` is the relative homology `H₁(E, {O, P}; ℤ)` (`[memory]`).
  - The classes of the Heegner points: their `z`-values exist only in the script ((HU) again).
  - Carlson's general theorem, `Ext¹(A, B) = W₀Hom(A, B)_ℂ/(F⁰ + Hom_ℤ)`, is `[memory]`; not used.

## Construction sheets

The three sheets of the plan (§6) were regraded in stage 0(b); the plan holds their full text.
- **CS1.** A cycle for the Weil class off the CM point (W2, W3). **Changed by the sources**: see below.
- **CS2.** The non-split Weil sixfold; the split eightfold `A × B` with `B` on the Shimura curve of discriminant 6
  (`[hand]`; the sixfold-to-fourfold step it imitates is `[P]`).
- **CS3.** Rank two (389a1, generators `(0, 0)` and `(1, 0)`, `[S]`).

### CS1, after the sources: Schoen's cycles are explicit

- **Objects** (`[P]`, van Geemen §7; Schoen 1988, Thm 3.2).
  - A curve `C₃` of genus 3, and a subgroup `G₃` of order 3 in its Jacobian. They define an unramified cyclic triple
    cover `π : C₇ → C₃`, with `C₇` of genus 7 and a covering automorphism `α` of order 3.
  - The **Prym variety** `P`: the connected kernel of the norm map `J(C₇) → J(C₃)`. It has dimension 4, and
    `J(C₇)` is isogenous to `J(C₃) × P`. Through `α`, `ℚ(√−3)` acts on `P`, of Weil type `(2, 2)`, with `det H = 1`.
  - The symmetric products `S⁴C₃` and `S⁴C₇` (unordered 4-tuples of points), and the canonical linear system
    `|K| ≅ ℙ² ⊂ S⁴C₃`: the effective canonical divisors, which is the fibre of the Abel–Jacobi map `S⁴C₃ → Pic⁴(C₃)` over
    the canonical class.
- **Maps.** `S⁴C₇ → T → S⁴C₃`, with `T → S⁴C₃` an unramified cyclic triple cover; and
  `φ : S⁴C₇ → J(C₇) → P` (Abel–Jacobi, then the projection to the Prym).
- **How they interact.** `ℙ²` is simply connected, so its preimage in `T` is three disjoint copies `S₁, S₂, S₃`. Their
  lifts to `S⁴C₇`, pushed forward by `φ`, are three surfaces in `P`. Linear combinations of their classes span the
  Weil classes. The moduli of pairs `(C₃, G₃)` has dimension 6 and maps onto a dense part of the 4-dimensional Weil
  family, so this covers the general member.
- **Why it escapes the additive obstruction** (`[hand]`). The sum `S₁ + S₂ + S₃` is a pull-back and gives a Lefschetz
  class. A single `S_i` is a component, picked out by the covering group; it is not built from curves by addition.
  Milne's own remark is the same point: a push-forward from a general variety need not be Lefschetz (`[P]`).
- **For `ℚ(i)`** (`[P]`, van Geemen 7.4): a cyclic subgroup of order 4 in `J(C_{h+1})` gives a tower of unramified double
  covers `C_{4h+1} → C_{2h+1} → C_{h+1}`. The Prym of the top cover has dimension `2h` and is of Weil type for `ℚ(i)` with
  `det H = 1`. For fourfolds, `h = 2`: `C₉ → C₅ → C₃`.
- **What is missing in our framework.** The classes of the three surfaces as vectors of `Λ⁴H₁(P)` in coordinates. With
  them, "this explicit vector is Schoen's cycle and it is a Weil class" would be a statement we could check exactly.
  Computing them needs the homology of the cover, which S36's Manin-symbol methods do not reach.
- **To read.** van Geemen §7 (three pages); Schoen 1988 §§2–3.

### CS4, from stage 8(b): the form of weight 3/2 itself

- **Objects.** `g = Σ c(d)q^d`, a modular form of weight 3/2 on `Γ₀(148)` in Kohnen's plus space (`c(d) = 0` unless
  `−d` is a square modulo 148). Zagier's theorem: `c(d) = b(d)` (`[source, P, OCR]`). The script gives `b(d)` for
  `d ≤ 150` from the Heegner points; it does not build `g`.
- **Maps.** The Shimura correspondence `g ↦ f` (weight 3/2 to weight 2), under which the Hecke relation
  `c(p²n) = (a_p − χ_{−n}(p))c(n) − p·c(n/p²)` holds (`[script]` for `b`, 15 cases). Waldspurger: `c(d)²` is proportional
  to `√d·L(E_{−d}, 1)` (`[script]` for `b`, 20 cases).
- **How one builds `g`** (`[memory]`). As a difference of theta series of two positive ternary quadratic forms of
  discriminant tied to 37: the forms come from the trace-zero parts of maximal orders in the quaternion algebra
  ramified at 37 and `∞` (Gross, *Heights and the special values of L-series*).
- **What is missing.** The two ternary forms, written down. With them `g` is a finite computation and `c(d) = b(d)`
  can be checked coefficient by coefficient; S47 stage 9(c) did the same kind of comparison for `H(N)`.
- **To read.** Gross (above), §12–13; Zagier's Bonn lecture, the section with the table of `b(d)`.

New sheets are added here as the work meets them: objects in our coordinates, how they interact, what cannot work
and why, what works nearby, what is missing, what to read.

### CS5, from stage 13(b): the Hodge structure on `Λ^k` of a torus

- **Objects, in our coordinates.**
  - `V = H₁(A, ℝ) = ℝ^{2g}` with the complex structure `J` (`siegelJ Z`).
  - `V_ℂ = V^{1,0} ⊕ V^{0,1}`: the eigenspaces of `J` for `i` and `−i`.
  - `Λ^k V_ℂ = ⊕_{a+b=k} Λ^a V^{1,0} ⊗ Λ^b V^{0,1}`: the piece of type `(a, b)`.
  - Our circle `h(θ) = cos θ + sin θ·J`, acting on `Λ^k V` by `Λ^k(h(θ))`.
- **How they interact.** `Λ^k(h(θ))` multiplies the piece of type `(a, b)` by `e^{i(a−b)θ}`. So the vectors fixed by
  the circle are those of type `(a, a)`, and S47's `hodgeSubalgebra J` is the real part of `⊕_a H^{a,a}` (`[source, S]`).
  Stage 13(b) proves exactly this on any TauCeti `HodgeStructureOn` of weight `2k`.
- **What is needed.** One object: a `HodgeStructureOn (Λ^{2k}V_ℂ) ω (2k)` whose `deligneAction` on the circle is
  `Λ^{2k}(h(θ))` (up to `θ ↦ −θ`). Then `mem_piece_iff_circle_fixed` identifies `hodgeSubalgebra J` in degree `2k`
  with the real classes of type `(k, k)`.
- **What cannot work directly.** The exterior power of a Hodge structure is not built here. Mathlib has base change
  for the exterior algebra (`ExteriorAlgebra/BaseChange.lean`).
- **What works nearby.**
  - Degree 2: S47's `isRiemannType_iff_circle` (fixed by the circle iff `E(Jx, Jy) = E(x, y)`); S42 and S43 built `Λ²`
    of the weight-one structure by hand (`k3HodgeStructure`).
  - Classes with a weight: stage 13(a), `fixed_iff_weight_eq_zero`; the Weil form has weight `p − q`.
  - TauCeti has tensor products of Hodge structures with the tensor action
    (`tensorProduct_complexDeligneAction`), the weight-one structure of a torus (`WeightOne/Standard.lean`), and
    images of idempotent morphisms (`Retract.lean`).
- **What is missing.** The `k`-fold tensor power as a `HodgeStructureOn`; the antisymmetriser as an idempotent
  morphism of Hodge structures; the identification of its image with `Λ^k V ⊗ ℂ`; and the check that the action on
  the weight-one structure is our circle.
- **What to read.** Deligne, *Théorie de Hodge II*, §2.1 (Hodge structures as representations of `S`); Milne,
  *Introduction to Shimura varieties*, §2; Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §7.

## Stage 0(a): library scan (26 Nov 2026)

Local: TauCeti at the pin `522d48f` and its Mathlib. Upstream: `gh search code` on `TauCetiProject/TauCeti` and on the
`AxiomMath` organisation; open Mathlib pull requests.

**What exists, by stage.**

| Stage | Needed | Found | Where |
|---|---|---|---|
| 1 | points over a quadratic field | `QuadraticAlgebra/` (`Basic`, `Defs`, `Int`, `Rat`, `Discr`, `NormDeterminant`), `Zsqrtd/` | Mathlib |
| 1 | infinite order of a point | `not_isOfFinAddOrder_of_coprime`: over a Dedekind domain `A`, reduction at two primes of good reduction; `dvd_addOrderOf_reductionHom`; used for `(0, 0)` on 37a1 | TauCeti `EllipticCurve/Affine/Point/InfiniteOrder.lean`, `TorsionReduction.lean`, `MordellWeil/WorkedExamples/Curve37a1.lean` |
| 1 | the curve, the twist | `curve11a2` (= Cremona 11a1), 37a1; `quadraticTwistOf t n` with its invariants (`Δ` scales by `D⁶`) | TauCeti `WorkedExamples.lean`, `QuadraticTwist/Basic.lean` |
| 1, 8 | heights | `CanonicalHeight/` (`Basic`, `Limit`, `Isogeny`), `MordellWeil/NaiveHeight.lean`, `Regulator/` | TauCeti |
| 1 | `ℂ/Λ ≅ E(ℂ)` | the Weierstrass `℘` function only; no uniformisation of a Weierstrass curve | Mathlib `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` |
| 2 | Hodge classes of the Siegel torus | `siegelACS Z`, `siegelHodgeStructure` (ours); `stdForm_circle` on `E_i^g` (S47) | `TauTrack/Siegel/Hodge.lean`, `CyclesOnTori/Divisors.lean` |
| 3, 6 | Clifford modules | `contractLeft`, `changeFormEquiv` (Clifford ≃ exterior, as modules); Clifford modules along algebra maps; highest-weight vectors from isotropic subspaces; `Spin/`, `GSpin/`, `HyperbolicPair.lean` | Mathlib `CliffordAlgebra/Contraction.lean`; TauCeti `CliffordAlgebra/Module/`, `Annihilation.lean` |
| 3, 6 | pure spinors, the spinor variety, `S ⊗ S ≅ Λ*V` | not found | |
| 4 | graphs on `E × E` | `endoGraph`, `reducedClass`, `endoGraph_mul_endoGraph`, `diag_mul_endoGraph` | ours, `CyclesOnTori/Intersections.lean` |
| 5, 9 | mixed Hodge structures | `MixedHodgeStructure` (weight filtration over `ℚ`, Hodge filtration over `ℂ`, purity of graded pieces), morphisms, strictness, Deligne splitting, an abelian category; Tate structures and twists | TauCeti `Geometry/Hodge/Mixed/`, `Tate/` |
| 5, 9 | `Ext¹` of mixed Hodge structures, extension classes | not found | |
| 7 | Frobenius on power series | `PowerSeries.expand` (substitute `Xⁿ`); a Frobenius substitution `f((1 + X)^p − 1)`; **corrected in stage 7(a)**: `f^q = expand q f` over a finite field is `FiniteField.PowerSeries.expand_card`, and `PowerSeries.map_frobenius_expand` in characteristic `p` (the stage-0 scan missed both) | Mathlib `PowerSeries/Expand.lean`; TauCeti `PowerSeries/FrobeniusBasis.lean` |
| 7, 12 | the cusp class | `cuspidalIndex` (Mazur's `n`; `n = 5` at 11); the theorems about the class itself "are not proved here" | TauCeti `EisensteinIdeal/CuspidalIndex.lean`; ours `Manin/Level11Order.lean` proves order exactly 5 |
| 8, 10 | modular symbols | Manin symbols and relations, Hecke operators, the period map and pairing | TauCeti `ModularForms/ModularSymbols/`; ours `Manin/LevelN.lean` |
| 12 | the BSD statement | `WeierstrassCurve.BirchSwinnertonDyer E`, `bsdQuotient` (`Ω·Reg·#Ш·∏c_p/#E_tors²`), real period, Tamagawa numbers (type `I₅` at 11), Selmer groups, Ш for isogenies | TauCeti `BirchSwinnertonDyer/`, `RealPeriod/`, `Tamagawa/`, `TateAlgorithm/`, `GaloisCohomology/` |
| 1, 8 | Heegner points, Gross–Zagier, the modular parametrisation as a map to the curve | **not found**, at the pin or upstream; "Heegner" hits are the class-number-one problem (`ClassNumberOne/HeegnerNumbers.lean`) and one mention in `LegendreQ/Basic.lean` | |
| 3, 13 | Fourier–Mukai, semiregularity | not found (derived categories exist, 139 files) | |
| 8 | half-integral weight forms, Kohnen's plus space, Waldspurger | not found | |

**Upstream and elsewhere** (26 Nov 2026): `gh search code` on `TauCetiProject/TauCeti` for "Heegner point",
"GrossZagier", "modularParametrization", "pureSpinor", "FourierMukai" and "MixedHodgeStructure extension class"
returned only `LegendreQ/Basic.lean`; on `AxiomMath`, only a TeX file; no open Mathlib pull request mentions Heegner.

**Consequences for the design.**
- **Stage 1.** The reduction certificate works over a Dedekind domain, so it can be applied either to the point over
  the ring of integers of `ℚ(√D)` or to the rational point on the quadratic twist. The second needs only `ℤ`; choose
  after writing the twist points in stage 1(a).
- **Stage 3.** Mathlib's `contractLeft` and `changeFormEquiv` give the Clifford action on the exterior algebra;
  the hyperbolic form on `H¹ ⊕ (H¹)*` and the even/odd splitting are to be assembled from them.
- **Stages 5, 9.** Extensions must be built by hand on TauCeti's `MixedHodgeStructure`: a rank-3 lattice with a
  two-step weight filtration.
- **Stage 7.** The Frobenius identity for power series over `ZMod p` is probably a short new lemma on top of
  `PowerSeries.expand`; search by statement before writing it.

## Stage 0(b): sources (26 Nov 2026)

The record is `docs/batches/S48-sources.md`; its §6 is the regrading table. In short:
- **Confirmed** `[P]`: pure spinors and maximal isotropic subspaces; `exp(√−d·Θ)` as the pure spinor of the
  `K`-structure; `ℓ ⊗ τ(ℓ) ↦ ∧^{2n}W` (Markman, Prop. 1.2.1); the secant sheaf `I_{d+1 translates}(Θ)`, which is what
  the plan's hand computation found; Buchweitz–Flenner as quoted; Milne's "direct images of Lefschetz classes are
  Lefschetz" for abelian varieties; Zagier's `b(d) = c(d)` on 37a1 and Gross–Kohnen–Zagier's Theorem C; LMFDB data
  (Manin constant 1 for 11a1; 389a1).
- **Corrected.**
  - The secant sheaf needs `d ≥ 3` in Markman's §1.4. For `ℚ(i)` the plan now takes `d = 4` (five translates).
  - Schoen's method is an explicit construction on Prym varieties, not what the plan first said. CS1 is rewritten
    above.
- **Still `[memory]`**: Carlson's theorem, the Beilinson–Bloch statement, Poincaré's formula, the Gross–Zagier
  constant, Bertolini–Darmon–Prasanna, Zhang. Each is needed only at its own stage (5, 2, 8, statements), and is to be
  read there.
- **Reading method.** Pages were fetched by a tool and read; five PDFs that could not be read that way were
  converted locally with `pdftotext` and searched (treated as data).

## Stage 1(a): four Heegner points on 11a1, exactly (26 Nov 2026)

**Objects.**
- `E`: the elliptic curve `y² + y = x³ − x² − 10x − 20` (Cremona 11a1). For a field `F`, `E(F)` is the set of solutions
  in `F` together with one point `O` at infinity. It is a commutative group (the chord-and-tangent law), with
  `−(x, y) = (x, −y − 1)`.
- `K = ℚ(√D)`, an imaginary quadratic field, with **complex conjugation** `c`, its one non-trivial automorphism.
  `c` acts on `E(K)` coordinate by coordinate, and the points it fixes are `E(ℚ)`.
- `E(ℚ) = ℤ/5`, generated by `(5, 5)` (S35(b) for the point, `[Lean]`; that there is nothing else, LMFDB `[S]`).
- The **Heegner numbers** `1, 2, 3, 7, 11, 19, 43, 67, 163`: the `d` for which `ℚ(√−d)` has class number one.
- The **CM point** `τ_D = (−b + √D)/22` with `b² ≡ D (mod 44)`: a point of the upper half-plane fixed by an element of
  `M₂(ℤ)` of discriminant `D`, with the divisibility that makes it a point of level 11.
- The **quadratic twist** `W_D : V² = U³ − 4DU² − 160D²U − 1264D³`: a second elliptic curve over `ℚ`, isomorphic to `E`
  over `K` and not over `ℚ`.

**Maps.**
- `φ : ℍ → ℂ/Λ_f`, `φ(τ) = Σ (a_n/n)qⁿ`: the level-11 Abel–Jacobi map (S36(d)), followed by the uniformisation
  `ℂ/Λ_f → E(ℂ)`.
- The **trace** `E(K) → E(ℚ)`, `P ↦ P + c(P)`, and the **minus part** `P ↦ P − c(P)`, which lands in
  `E(K)⁻ = {Q : c(Q) = −Q}`. Since `2P = (P + c(P)) + (P − c(P))`, the two parts determine `2P`.
- `E(K)⁻ → W_D(ℚ)`, `(x, −1/2 + t√D) ↦ (4Dx, 8D²t)`: a point with `c(Q) = −Q` has rational `x` and `y + 1/2` a rational
  multiple of `√D`, and it becomes a rational point of the twist.
- **Reduction** `W_D(ℚ) → W_D(𝔽_p)` at a prime `p` of good reduction: a group homomorphism, injective on torsion of order
  prime to `p` (TauCeti, `[Lean]`).

**Result** (`[script]`, `scripts/numerics/heegner_twists_11a.py`, exact, standard library, 0.04 s; the identification
`P_D = φ(τ_D)` is `heegner_points_11a.py`, 60 digits).
- **A.** Among the nine Heegner numbers, 11 splits in `ℚ(√−d)` exactly for `d = 2, 7, 19, 43`.
- **B, C, D.** The four points, their traces and their minus parts:

  | `D` | `P_D` | trace | minus part `Q` | point on `W_D` |
  |---|---|---|---|---|
  | `−7` | `((1 − √−7)/2, −2 − 2√−7)` | `(16, −61)` | `(−9/7, −1/2 + (121/98)√−7)` | `(36, 484)` |
  | `−8` | `(−3 + √−2, 3 + 3√−2)` | `(16, −61)` | `(7/8, −1/2 + (121/64)√−8)` | `(−28, 968)` |
  | `−19` | `(−7 + 2√−19, 37 + 2√−19)` | `(16, −61)` | `(−1065/304, −1/2 + (33517/23104)√−19)` | `(1065/4, 33517/8)` |
  | `−43` | `(53 + 4√−43, −347 − 44√−43)` | `(16, −61)` | `(−769209/2752, −1/2 + (675794317/946688)√−43)` | `(769209/16, 675794317/64)` |

- **The trace is the same torsion point every time**: `(16, −61) = 2·(5, 5)`.
- **F. Infinite order.** For each twist point there are two primes of good reduction whose reductions have orders
  `n_p`, `n_q` with `gcd(p·n_p, q·n_q) = 1`: `(p, n_p; q, n_q) = (3, 3; 5, 7)`, `(3, 5; 23, 23)`, `(3, 3; 5, 5)`,
  `(3, 3; 5, 7)`. A torsion point of order `N > 1` would have a prime `ℓ ∣ N` dividing both `p·n_p` and `q·n_q`. So each
  twist point, each `Q`, and each `P_D` has infinite order. The step from the certificate to "infinite order" is
  TauCeti's theorem `not_isOfFinAddOrder_of_coprime`; applying it in Lean is stage 1(c).
- **H. At the bad prime.** `11²` divides the numerator of `V` in all four cases, and the twist point reduces to the
  singular point (the node) of `W_D` mod 11.

**Worked example** (`D = −7`, `s = √−7`).
- `P = ((1 − s)/2, −2 − 2s)` and `c(P) = ((1 + s)/2, −2 + 2s)`. The chord through them has slope
  `λ = 4s/s = 4`. So `x₃ = λ² + 1 − x₁ − x₂ = 16 + 1 − 1 = 16` and `y₃ = −(4·(16 − x₁) + y₁) − 1 = −61`: the trace is
  `(16, −61)`.
- `−c(P) = ((1 + s)/2, 1 − 2s)`. The chord from `P` has slope `3/s = −3s/7`, with `λ² = −9/7`, so `x(Q) = −9/7`.
- On the twist: `U = 4·(−7)·(−9/7) = 36`, `V = 8·49·(121/98) = 484`, and
  `484² = 234256 = 36³ + 28·36² − 7840·36 + 433552`.
- Mod 3 the point has order 3; mod 5 it has order 7; `gcd(9, 35) = 1`.

**What it means.**
1. These are algebraic cycles (points) made from analytic data: a CM point, pushed through our own modular form.
   Their coordinates are algebraic integers of `K`, and exact arithmetic then confirms everything about them.
2. Each `P_D` splits as a torsion part and a part of infinite order. The torsion part lives on `E` over `ℚ`, which has
   rank 0. The infinite part lives on the twist `W_D`, which therefore has positive rank. This is the pattern BSD
   predicts: `L(E/K, s) = L(E, s)·L(W_D, s)`, the first factor non-zero at 1, the second vanishing there (`[memory]`
   for the sign; stage 8 tests the height formula).
3. The node again. S47 stage 7(e) found every torsion point of 11a1 on the node at 11. The Heegner points' minus
   parts go there too.

**The tandem line.**
- *Twin (Hodge).* The graphs `Γ_φ` on `E_i × E_i`: cycles that exist because of complex multiplication. There the
  curve has CM; here the point `τ_D` has.
- *Special point and transport.* The CM points of class number one; the level-11 Abel–Jacobi map.
- *The split.* Trace and minus part are the two eigenspaces of conjugation on `E(K)`, matching the two factors of
  `L(E/K, s)`. The Heegner point's content is all in the twist factor.
- *The landscape.* The trace is `2·(5, 5)`, a multiple of the cusp class of S35(g), whose order 5 is Mazur's
  `num((11 − 1)/12)`; and `11² ∣ V`.

**For stages 1(b), 1(c)** (design). Work on the twists over `ℚ`: the four rational points and the certificates
above are all the data Lean needs. The statement about `P_D` over `K` then needs the isomorphism `E ≅ W_D` over `K`,
or the certificate at split primes of `K` (also computed: `(23, 25; 79, 9)`, `(3, 5; 59, 11)`, `(5, 5; 157, 11)`,
`(13, 10; 97, 7)`).

## Stage 1(b): the Heegner points and the twist points, in Lean (26 Nov 2026)

**Objects.**
- A **commutative ring** `R` containing a chosen square root: an element `s` with `s² = D`. For `D = −7` we use
  instead `ω` with `ω² = ω − 2`, which is `(1 − √−7)/2`; this avoids dividing by 2, and `ℤ[ω]` is the full ring of
  integers of `ℚ(√−7)`.
- The **base change** `E_R` of `E` to `R`: the same equation, read in `R`. A pair `(x, y)` of elements of `R` *lies on*
  `E_R` when it satisfies the equation (`Affine.Equation`).
- The **quadratic orders** `QuadraticAlgebra ℤ a b` of Mathlib: the ring `ℤ[ω]` with `ω² = a + bω`.
- `heegnerTwist D`: TauCeti's quadratic twist `curve11a2.quadraticTwistOf 0 (−D)`. Its parameters are the trace and
  norm of a generator `θ` of the quadratic extension; here `θ = √D`, of trace 0 and norm `−D`.

**Maps.**
- A ring homomorphism `R → R′` carries points of `E_R` to points of `E_{R′}`. So one statement over an arbitrary ring
  gives the point over `ℤ[ω]`, over `ℚ(√D)`, over `ℂ`, and modulo any prime where the square root exists.
- **The twist map** `E_R → (W_D)_R`, `(x, y) ↦ (4Dx, 4Ds(2y + 1))`, defined when `s² = D`. Over `ℚ(√D)` it is the
  isomorphism of the curve with its twist; over `ℚ` it does not exist, because `s` is not rational.

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/HeegnerPoints.lean` (standard axioms, no `sorry`).
- `equation_heegner_neg7`, `…_neg8`, `…_neg19`, `…_neg43`: **the four Heegner points lie on `E`**, over every
  commutative ring with the square root. Each proof is one identity: the equation's two sides differ by a multiple of
  `s² − D`.
- `equation_heegner_neg7_order`, …: the same points with coordinates in `ℤ[ω]`, `ℤ[√−2]`, `ℤ[√−19]`, `ℤ[√−43]`.
- `heegnerTwist_eq`, `equation_heegnerTwist_iff`: **TauCeti's twist is our `W_D`**,
  `V² = U³ − 4DU² − 160D²U − 1264D³`.
- `equation_heegnerTwist_of_equation`: **the twist map carries points to points.**
- `equation_minus`, `equation_minus_neg7`, …: the four minus parts lie on `E` (over any field of characteristic 0
  with the square root); `twistMap_minus`: the twist map sends `(x, −1/2 + ts)` to the rational pair `(4Dx, 8D²t)`.
- `equation_twistPoint_neg7`, …, `twistPoint_eq`: **`(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`,
  `(769209/16, 675794317/64)` lie on the twists**, and are those images.

**Still `[script]`.**
- **(HU) the Heegner uniformisation**: `P_D = φ(τ_D)`. A map from `ℂ/Λ_f` to `E(ℂ)` is not formalised here
  (`heegner_points_11a.py`, 60 digits).
- That the minus part is `P_D − c(P_D)` in the group law (`heegner_twists_11a.py`, exact). In Lean this needs the
  group law over the field `ℚ(√D)`; the equations above do not use it.

**Worked example** (`D = −8`, `s² = −2`). The point is `(x, y) = (−3 + s, 3 + 3s)`.
- `y² + y = 9 + 18s + 9s² + 3 + 3s = 12 + 21s + 9s²`.
- `x² = 9 − 6s + s²`, `x³ = −27 + 27s − 9s² + s³`, so
  `x³ − x² − 10x − 20 = −26 + 23s − 10s² + s³`.
- The difference is `38 − 2s + 19s² − s³ = (19 − s)(s² + 2)`, which is `0` because `s² = −2`. Lean's proof is the
  line `linear_combination (19 − s) * hs`.

**The tandem line.**
- *Twin (Hodge).* S47's `subtorusClass_mem`: a class given by explicit coordinates, proved to lie where it should by
  an identity. There the object was a Plücker vector and the condition was "Hodge"; here it is a point and the
  condition is the curve's equation.
- *Special point and transport.* Unchanged from 1(a); the transport itself (HU) is the part Lean cannot yet state.
- *The split.* The twist map is the algebraic form of the split: it needs `√D`, so it mixes the two eigenspaces of
  conjugation, and it turns the minus part into rational data.
- *The landscape.* `heegnerTwist` is built on `curve11a2`, the curve of S35.

## Stage 1(c): the twist points have infinite order, in Lean (26 Nov 2026)

**Objects.**
- An **integral model** `W`: a Weierstrass curve with coefficients in `ℤ`, and an **integral point** `(a, b)` on it.
- For a prime `p` not dividing the discriminant `Δ`, the **reduced curve** `W mod p` over `𝔽_p = ℤ/p`, again an
  elliptic curve, with a finite group `W(𝔽_p)` of points.
- A point has **finite order** (is a *torsion* point) if some multiple `N·P`, `N ≥ 1`, is the zero point `O`; otherwise
  **infinite order**. The **rank** of `W(ℚ)` is the number of independent points of infinite order (`W(ℚ)` is finitely
  generated: the Mordell–Weil theorem, `[Lean]` in TauCeti).

**Maps.**
- **Reduction** `W(ℚ) → W(𝔽_p)`: reduce the coordinates mod `p`. It is a group homomorphism, and it is **injective on
  torsion points of order prime to `p`** (Silverman VII.3.1; `[Lean]` in TauCeti).
- The change of model `(U, V) ↦ (c²U, c³V)` from the twist by `D` to the twist by `c²D`
  (`equation_heegnerTwist_sq_mul`). It turns the fractional points for `D = −19, −43` into integral ones.

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/HeegnerInfiniteOrder.lean` (standard axioms, no `sorry`).
- `not_isOfFinAddOrder_of_certificate`: **the certificate, for any integral model and integral point.** If `p`, `q` do
  not divide `Δ`, the reductions are killed by `m`, `n`, and `gcd(p·m, q·n) = 1`, then the point has infinite order.
  (TauCeti proves the general statement over a Dedekind domain; this specialises it to `ℤ` with integer coordinates,
  following its proof for 37a1.)
- `Δ_twistModel`: the twist has `Δ = −11⁵(4D)⁶`, so every prime not dividing `2·11·D` is good.
- **The four points:**

  | twist by | point | `(p, m)` | `(q, n)` | `gcd(pm, qn)` |
  |---|---|---|---|---|
  | `−7` | `(36, 484)` | `(3, 3)` | `(5, 7)` | `gcd(9, 35) = 1` |
  | `−8` | `(−28, 968)` | `(5, 7)` | `(13, 9)` | `gcd(35, 117) = 1` |
  | `−76 = 2²·(−19)` | `(1065, 33517)` | `(3, 3)` | `(5, 5)` | `gcd(9, 25) = 1` |
  | `−688 = 4²·(−43)` | `(769209, 675794317)` | `(3, 3)` | `(5, 7)` | `gcd(9, 35) = 1` |

  Each finite computation (`m·P = O` in `W(𝔽_p)`) is done in Lean's kernel.
- `finrank_heegnerTwist_pos`: **the quadratic twists of 11a1 by `−7`, `−8`, `−19` and `−43` have positive rank**
  (the last two in the models for `−76`, `−688`).

**Worked example** (the twist by `−7`, point `(36, 484)`).
- Mod 3 the curve is `V² = U³ + U² + 2U + 1` and the point is `(0, 1)`. The tangent there has slope 1, so
  `2P = (0, 2) = −P` and `3P = O`: order 3.
- Mod 5 the point is `(1, 4)`, of order 7.
- Suppose the rational point had finite order `N > 1`, and let `ℓ` be a prime dividing `N`. Then a multiple of the
  point has order exactly `ℓ`. If `ℓ ≠ 3`, that multiple survives reduction mod 3, so `ℓ` divides 3; so in any case
  `ℓ ∣ 3·3`. In the same way `ℓ ∣ 5·7`. No prime divides both 9 and 35.
- `[script]`: `#W(𝔽_3) = 3 = 3 + 1 − χ(3)a₃` and `#W(𝔽_5) = 7 = 5 + 1 − χ(5)a₅`, with `a₃ = −1`, `a₅ = 1` the coefficients
  of `η(z)²η(11z)²` and `χ = χ_{−7}`. So the point generates both groups, and the certificate's numbers are read off
  our level-11 form.

**What it means.** The four Heegner points now end in Lean theorems: explicit rational points of infinite order on
four curves, hence four curves of positive rank. For each twist this is the "rank ≥ 1" half of what BSD predicts from
a vanishing `L`-value; the `L`-value side is stage 8.

**The tandem line.**
- *Twin (Hodge).* S47's `fourCurves_gram`: the four curves are independent because a `4 × 4` determinant is `−4 ≠ 0`.
  Both are finite certificates that an explicit cycle is not trivial rationally.
- *Special point and transport.* Reduction mod `p` is a second transport, from `ℚ` to a finite field, and the proof
  uses two special fibres.
- *The split.* The certificate lives entirely on the twist, the minus block of `E(K)`.
- *The landscape.* The group orders `p + 1 − χ_D(p)a_p` come from the level-11 form (`[script]`, for
  `p = 3, 5, 7, 13`); `Δ = −11⁵(4D)⁶` carries the conductor 11.

## Stage 2: the Abel–Jacobi curve class is Hodge on every principally polarised torus (26 Nov 2026)

**Objects.**
- The **Siegel upper half-space** `ℍ_g`: symmetric complex `g × g` matrices `Z = X + iY` with `Y` positive definite.
- The **torus** `A_Z = ℂ^g/(ℤ^g + Zℤ^g)`. Its first homology is `H₁ = ℤ^{2g}`, with basis `a_k` (the `k`-th unit vector)
  and `b_k` (the `k`-th column of `Z`). Every principally polarised abelian variety (ppav) is an `A_Z`.
- The **complex structure** `J_Z` on `H₁ ⊗ ℝ = ℝ^{2g}`: multiplication by `i`, read in the real coordinates
  `(a, b) ↦ a + Zb`. In Lean, `siegelJ Z` (the matrix `Siegel.complexStructure X Y`).
- The **symplectic form** `ω` with `ω(a_k, b_l) = δ_{kl}`: the intersection form of a curve of genus `g`, and the
  polarisation of `A_Z`. Its matrix is Mathlib's `J`.
- The **curve class** `γ = Σ_k a_k ∧ b_k ∈ Λ²H₁`. When `Z` is the period matrix of a curve `C`, the Abel–Jacobi map
  embeds `C` in `A_Z = Jac(C)`, and `γ` is the homology class of the image (the fundamental class of a surface of
  genus `g` is `Σ a_k ∧ b_k`; `[memory]`).
- A class is **Hodge** when every element `cos θ + sin θ·J_Z` of the Deligne circle fixes it (S47 stage 2).

**Maps.**
- A linear map `A` of `H₁ ⊗ ℝ` acts on `Λ²` by `Λ(A)(u ∧ v) = Au ∧ Av`.
- `S ↦ bivec S = Σ_i e_i ∧ Se_i`: from matrices to `Λ²`. It sends the symplectic matrix `J` to `2γ`.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/AbelJacobiClass.lean` (standard axioms, no `sorry`).
- `map_bivec`: **`Λ(A)(bivec S) = bivec(A S Aᵀ)`.** So `Λ(A)` fixes `γ` exactly when `A J Aᵀ = J`: when `A` is
  symplectic.
- `circle_mul_J_mul_transpose`: if `M² = −1` and `M` preserves `ω`, every `cos θ + sin θ·M` is symplectic.
- `curveClass_mem_hodge`, `curveClass_mem_siegel`: **`γ` is a Hodge class of `A_Z` for every `Z ∈ ℍ_g`.** S47 had this
  at the single point `Z = i·1` (`sum_axisClass_mem`).
- `esymmClass_mem_siegel`: **every divided power `γ^d/d!` is a Hodge class, for every `Z`.** These are S47's
  `e_d(ν)`; in particular `γ^{g−1}/(g−1)!` is the class of the theta divisor.
- `PoincareFormula` (a named input: on a Jacobian each `γ^d/d!` is the class of an algebraic cycle, `W_{g−d}`) and
  `poincare_span_le`: under it, the integral span of the `γ^d/d!` consists of classes that are algebraic and Hodge.

**Worked example** (`[script]`, `curve_class_hodge.py`, exact). `g = 2`, `Z = [[i, 1/2], [1/2, i]]`.
- From `i(a + Zb) = a′ + Zb′`: `Ja₁ = b₁ − a₂/2`, `Jb₁ = −(5/4)a₁ + b₂/2`, and the same with 1 and 2 exchanged.
- A class is Hodge iff the derivation `J_*(u ∧ v) = Ju ∧ v + u ∧ Jv` kills it (`[hand]`).
- `J_*(a₁ ∧ b₁) = (b₁ − a₂/2) ∧ b₁ + a₁ ∧ (−(5/4)a₁ + b₂/2) = (a₁ ∧ b₂ − a₂ ∧ b₁)/2 ≠ 0`.
- `J_*(a₂ ∧ b₂) = (a₂ ∧ b₁ − a₁ ∧ b₂)/2`, so `J_*(γ) = 0`.
- At `Z = diag(i, i)` (the product `E_i × E_i`) each of `a₁ ∧ b₁`, `a₂ ∧ b₂` is killed separately.

**What it means.**
1. Off the product locus the single axis curves stop being Hodge classes: there are no axis curves. Their sum
   survives, and on a Jacobian it is a single curve that is not a subtorus. This is wall W1's first non-linear cycle,
   seen at the level of classes.
2. The proof uses no property of `Z` beyond `J_Z² = −1` and `J_Z` symplectic. So `γ`, the theta divisor and every
   `γ^d/d!` are Hodge on the whole 3-dimensional (for `g = 2`), 6-dimensional (for `g = 3`), … family at once. These
   are the classes of S47's integral wall: the integral Hodge classes of a very general ppav.
3. For Markman (plan §2): his secant sheaf is built from this curve in a genus-3 Jacobian, and `[C] = Θ²/2` there is
   `e_1` in our notation.

**The tandem line.**
- *Twin (BSD).* The Heegner point: the image of a special point under an Abel–Jacobi map. Here the cycle is the image
  of the whole curve under the same map.
- *Special point and transport.* None is needed: the class is Hodge on the whole of `ℍ_g`. It is the polarisation in
  dual form, which every member carries.
- *Four curves and the split.* At `Z = diag(i, i)`, `γ = (E × 0) + (0 × E)`: the two block curves. Off the diagonal
  the blocks are not classes of curves any more, but their sum is. The cross terms `a₁ ∧ b₂ − a₂ ∧ b₁` are exactly
  what obstructs the single blocks.
- *The landscape.* For `g = 1` the statement is `det(cos θ + sin θ·J) = 1`; the family is the `τ`-plane of the orbifold.

## Stage 3(a): the secant sheaves, as arithmetic in `ℚ[Θ]` (26 Nov 2026)

**Objects.**
- `X`: a principally polarised abelian variety of dimension `n`, with theta class `Θ ∈ H²(X)`. `∫Θⁿ = n!`, so the class
  of a point is `[pt] = Θⁿ/n!`.
- A **coherent sheaf** on `X`: for us, a line bundle `𝒪(kΘ)`, the structure sheaf `𝒪_Z` of a subvariety `Z` (functions
  on `Z`), or its **ideal sheaf** `I_Z` (functions on `X` vanishing on `Z`). They fit in `0 → I_Z → 𝒪_X → 𝒪_Z → 0`.
- The **Chern character** `ch(F) ∈ H^{ev}(X, ℚ)`: a cohomology class attached to a sheaf, starting with its rank and
  first Chern class. It is additive on exact sequences (`ch(I_Z) = 1 − ch(𝒪_Z)`), and tensoring with `𝒪(kΘ)` multiplies
  it by `exp(kΘ)`. On an abelian variety `χ(F) = ∫ch(F)` (Riemann–Roch with trivial Todd class).
- The even cohomology is the half-spin module `S⁺` (plan §2.2). Inside it, the **pure spinors**
  `exp(±√−d·Θ) = α ± √−d·β`, with `α = Σ(−d)^jΘ^{2j}/(2j)!`, `β = Σ(−d)^jΘ^{2j+1}/(2j+1)!`, and the **secant plane**
  `P = ⟨α, β⟩` (Markman, `[source, P]`).

**Maps.**
- `F ↦ ch(F)`, from sheaves to `S⁺`. A sheaf is **`K`-secant** when its image lies in `P`.
- The dual `F ↦ F^∨` changes the sign of the odd-degree parts of `ch`.

**Result** (`[script]`, `scripts/numerics/secant_sheaf.py`, exact, 4 s). The Chern characters fed in are `[hand]`
(Grothendieck–Riemann–Roch; `ch(𝒪_C) = [C] + (1 − g)[pt]`, `[C] = Θ^{g−1}/(g−1)!` on a Jacobian).
- **A.** `n = 3`, `m` translates of the Abel–Jacobi curve, twisted by `kΘ`:
  `ch = 1 + kΘ + ((k² − m)/2)Θ² + (k³/6 − km/2 + m/3)Θ³`. Cross-check: `χ(I(Θ)) = 1 − m`, also obtained as
  `χ(𝒪(Θ)) − m·χ(𝒪_C(Θ)) = 1 − m·1`.
- **B. The secant condition** holds iff **`k = 1` and `m = d + 1`**: exactly Markman's `F₁ = I_{∪C_i}(Θ)` with `d + 1`
  translates. Then `ch = α + β`. With `m = k² + d` from degree 2, the degree-3 condition is `−2(k − 1)(k² + d) = 0`.
- **C.** `ch(F^∨) = α − β`. The line through `α − β` and `α + β` meets the curve of pure spinors `t ↦ exp(tΘ)` only where
  `t² = −d`: at two conjugate points over `ℚ(√−d)`, never at a rational point. This is his Thm 1.4.1(1) in the
  subring `ℚ[Θ]`.
- **D. `n = 2`** (an abelian surface): `m` points twisted by `kΘ` are secant iff `m = k² + d`, for every `k`. For
  `k = 0`: **the ideal sheaf of `d` points has `ch = 1 − d[pt] = α`.**
- **E. `n = 1`**: `P` is all of `H^{ev}`; every sheaf is secant.
- **F. Genus `≥ 4`**: ideal sheaves of translates of the Abel–Jacobi curve, twisted by `kΘ`, are never secant. The
  `Θ²` coefficient would have to be `−d/2`, and it is `k²/2`. The curve has codimension 2 only in genus 3.

**Worked example** (`n = 3`, `d = 4`, so `K = ℚ(√−4) = ℚ(i)`; five translates).
- `ch(I) = 1 − 5(Θ²/2 − Θ³/3) = 1 − (5/2)Θ² + (5/3)Θ³`.
- Times `exp(Θ) = 1 + Θ + Θ²/2 + Θ³/6`: degree 2 gives `1/2 − 5/2 = −2`; degree 3 gives `1/6 − 5/2 + 5/3 = −2/3`.
- `ch(I(Θ)) = (1 − 2Θ²) + (Θ − (2/3)Θ³) = cos 2Θ + ½ sin 2Θ = α + β`, and `χ = 6·(−2/3) = −4 = 1 − 5`.

**What it means.**
1. Among twisted ideal sheaves of translates of the curve, the secant condition has one solution, and it is
   Markman's. The count `d + 1` is forced by arithmetic in `ℚ[Θ]`.
2. In dimension 2 the secant sheaves are ideal sheaves of **points**. For `ℚ(i)` with `d = 1`: one point on an
   abelian surface. Our fourfold `E_i⁴` is `X × X̂` with `X = E_i × E_i`, so stage 6 can start from a point of
   `E_i × E_i`.

**The tandem line.**
- *Twin (BSD).* A point `P` of an elliptic curve is the line bundle `𝒪(P − O)`: a cycle packaged as a sheaf. Here a
  union of curves (or, for `n = 2`, a set of points) is packaged as an ideal sheaf, so that it can be transported.
- *Special point and transport.* The special point is a Jacobian inside the moduli of threefolds; the transport is
  Orlov's equivalence and the deformation theorem (stages 6, 13).
- *Four curves.* `n = 1` is the case of the four curves: nothing to select, every sheaf is secant.
- *The landscape.* `cos Θ + sin Θ` at `d = 1` has the shape of the Deligne circle `cos θ + sin θ·J`; both are real and
  imaginary parts of an exponential. A formal resemblance only.

## Stage 3(b): the exterior algebra as a spinor module (26 Nov 2026)

**Search first.** TauCeti already has the general theory, found by the scan for this stage:
`RepresentationTheory/Spin/Polarization/CliffordAction.lean` (`spinAction`: the exterior algebra of one isotropic
summand of any polarised quadratic space is a module over the Clifford algebra; wedge, contraction, parity),
`Polarization/Hyperbolic.lean` (the split case `M* × M` with Mathlib's `QuadraticForm.dualProd`),
`HalfSpin/Basic.lean`, `Representation.lean` (surjectivity onto `End`), `Irreducible.lean`. Its spinor module is the
exterior algebra of a submodule copy of `M`. Not found there or in Mathlib: pure spinors, annihilators of spinors, the
spinor variety. So this stage does not rebuild the theory; it writes the same action directly on
`ExteriorAlgebra R M` (which explicit spinors need) and adds the annihilator facts.

**Objects.**
- A module `M` over a commutative ring `R`, its dual `M* = Hom(M, R)`, and `V = M* × M` with the **hyperbolic
  quadratic form** `Q(d, v) = d(v)`. Its bilinear form is `((d, v), (d′, v′)) ↦ d(v′) + d′(v)`.
- The **Clifford algebra** `Cl(V, Q)`: the algebra generated by `V` with the one relation `p·p = Q(p)`.
- The **exterior algebra** `ΛM`, with the wedge product; here it plays the part of the **spinor module** `S`. Its
  elements are *spinors*. Even and odd degrees give the two half-spin modules `S⁺`, `S⁻`.
- In Markman's setting: `M = H¹(X)`, `M* = H¹(X̂)`, `ΛM = H*(X)`, and `V` with the pairing above is his lattice
  (plan §2.2).
- A **pure spinor** is a spinor whose annihilator in `V` is a maximal isotropic subspace (a subspace on which `Q`
  vanishes, of half the dimension).

**Maps.**
- **Creation**: `v ∈ M` acts on `ΛM` by `x ↦ v ∧ x`. **Annihilation**: `d ∈ M*` acts by contraction `x ↦ d ⌟ x`, the
  derivation with `d ⌟ v = d(v)`.
- `c : V → End(ΛM)`, `c(d, v) = (v ∧ ·) + (d ⌟ ·)`, and its extension `spinorRep : Cl(V, Q) → End(ΛM)`.
- The **annihilator** of a spinor `s`: `{p ∈ V : c(p)s = 0}`.

**Result** `[Lean]`, `tau-track/TauTrack/WeilClasses/SpinorModule.lean` (standard axioms, no `sorry`; any commutative ring).
- `spinorGen_sq`: **`c(d, v)² = d(v)`**, so `ΛM` is a module over the Clifford algebra (`spinorRep`).
- `spinorGen_anticomm`: **`c(p)c(q) + c(q)c(p) = p₁(q₂) + q₁(p₂)`**: Markman's pairing.
- `polar_smul_eq_zero_of_spinorGen_eq_zero`: **the annihilator of a spinor is isotropic.** If `c(p)s = c(q)s = 0`,
  the pairing of `p` and `q` kills `s`; over a field, with `s ≠ 0`, it is zero.
- `spinorGen_one_eq_zero_iff`: **the spinor `1` is annihilated exactly by `M* × 0`.** This is Markman's
  `ℓ_{H¹(X̂)} = H⁰(X)` (`[source, P]`).
- `spinorGen_one_add_wedge`, `dualProd_graph_wedge`: **`1 + a ∧ b` is annihilated by the isotropic graph
  `{(d, d(b)a − d(a)b)}`.** Since `(a ∧ b)² = 0`, this spinor is `exp(a ∧ b)`: the first case of his `exp(B)`.

**Worked example** (`M = ℝ²` with basis `a, b` and dual basis `a*, b*`; the case of an elliptic curve, `M = H¹(E)`).
- `ΛM` has basis `1, a, b, a ∧ b`: dimension `4 = 2²`. `S⁺ = ⟨1, a ∧ b⟩ = H⁰ ⊕ H²` and `S⁻ = ⟨a, b⟩ = H¹`.
- `c(a)`: `1 ↦ a`, `b ↦ a ∧ b`, `a ↦ 0`, `a ∧ b ↦ 0`. `c(a*)`: `a ↦ 1`, `a ∧ b ↦ b`, `1 ↦ 0`, `b ↦ 0`.
- `c(a)c(a*) + c(a*)c(a) = 1`: on `1`, the first term is `0` and the second is `c(a*)a = 1`; on `a`, the first is
  `c(a)1 = a` and the second is `0`.
- Annihilators: of `1`, the plane `⟨a*, b*⟩`; of `a ∧ b`, the plane `⟨a, b⟩`; of `1 + t·a ∧ b`, the plane
  `{(d, t(d(b)a − d(a)b))}`. All three are isotropic of half the dimension: pure spinors.
- On the elliptic curve, a sheaf of rank `r` and degree `e` has `ch = r + e·[pt]`, with `[pt] = a ∧ b`. A line bundle
  of degree `t` has `ch = 1 + t[pt] = exp(t[pt])`: **the Chern character of every line bundle is a pure spinor.**

**Physical reading** (analogy; the unpublished notes on physical parallels A12). `ΛM` is the Fock space of fermions with one-particle
space `M`: `1` is the vacuum, wedging creates a particle, contracting removes one, and the Clifford relation is the
canonical anticommutation relation. A pure spinor is a state killed by half of the operators: a vacuum for a
different choice of "particles" (a Bogoliubov vacuum). `exp(a ∧ b)·1` is the vacuum dressed with pairs.

**The tandem line.**
- *Twin (BSD).* On an elliptic curve the point `P` gives the line bundle `𝒪(P)`, with `ch = 1 + [pt]`, a pure spinor.
  But `ch` is the same for every point: the spinor sees the Hodge class and not the point. The point itself is the
  extension class of stage 5. This is "Hom against Ext" inside one small example.
- *Special point and transport.* The Clifford algebra supplies the transport group: derived equivalences of `X` act
  on `H*(X)` through `Spin(V)` (`[source, P]`), and Orlov's equivalence is the isomorphism `S ⊗ S ≅ Λ*V` (stage 6).
- *The split.* `V = M* ⊕ M` is a splitting into two isotropic halves (a polarisation); choosing one half is choosing
  which operators create and which annihilate.
- *The landscape.* The integral classes `γ^d/d!` of stage 2 are the pieces of the pure spinor `exp(γ)` (lead above).

## Stage 4: the isogeny cycles `T_n` on `E_i × E_i` (26 Nov 2026)

**A note on the name.** The plan calls these "Hecke correspondences". The Hecke correspondence `T_n` is a curve in the
product of two copies of the modular curve: the pairs of elliptic curves joined by an isogeny of degree `n`. What we
build is its trace at the CM point `(E_i, E_i)`: the isogenies `E_i → E_i` of degree `n`, drawn as their graphs inside
the surface `E_i × E_i`. We call it the **isogeny cycle** `T_n`.

**Objects.**
- `E = E_i = ℂ/ℤ[i]`. Its **endomorphisms** are the multiplications by Gaussian integers `φ = a + bi`. The **degree** of
  `φ` is the number of points in its kernel, `deg φ = a² + b²` (for `φ ≠ 0`).
- The **graph** `Γ_φ = {(z, φz)} ⊂ E × E`: a curve, with class `endoGraph a b ∈ Λ²H₁` (S47). `Γ₀ = E × 0`, `Γ₁ = Δ`.
- `r₂(n)`: the number of Gaussian integers of norm `n`. `θ(q)² = Σ r₂(n)qⁿ` with `θ = Σ q^{k²}`, the theta series of the
  lattice `ℤ[i]`.
- `T_n = Σ_{deg φ = n} Γ_φ`, a sum of `r₂(n)` curves.
- `D_φ = Γ_φ − (E × 0) − deg φ·(0 × E)`: the part of `Γ_φ` orthogonal to both factors (`reducedClass`, S47).

**Maps.**
- `φ ↦ Γ_φ` from `End(E)` to curves on `E × E`; `φ ↦ D_φ` from `End(E)` to `Λ²H₁`.
- The intersection pairing `Λ² × Λ² → Λ⁴ = ℝ·ω`, with `Γ_φ · Γ_ψ = deg(φ − ψ)` (S47).

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/IsogenyCycles.lean` (standard axioms, no `sorry`).
- `reducedClass_eq`: **`D_φ = a·D₁ + b·D_i`.** The map `φ ↦ D_φ` is linear.
- `isogenyCycle_eq`: **`[T_n] = r₂(n)·[E × 0] + n·r₂(n)·[0 × E]`.** The `D_φ` cancel in pairs `±φ`.
- `diag_mul_isogenyCycle`: **`Δ · T_n = (n + 1)·r₂(n)`**: the total number of fixed points of the endomorphisms of
  degree `n`.
- `isogenyCycle_mul_isogenyCycle`: **`T_m · T_n = (m + n)·r₂(m)·r₂(n)`.**
- `isogenyCycle_mem`: each `T_n` is a Hodge class. `r₂_values`: `r₂(0..5) = 1, 4, 4, 0, 4, 8`.

**The generating series** (`[Lean]` coefficient by coefficient; `[script]` for `θ²`, `isogeny_cycles.py`).
- `Σ_n [T_n]qⁿ = θ²·[E × 0] + (q d/dq θ²)·[0 × E]`, and `Σ_n (Δ · T_n)qⁿ = θ² + q d/dq θ²`.
- `θ²` is a modular form of weight 1 and level 4 (`[memory]`); its derivative is quasi-modular.

**Worked example** (`n = 5`).
- The eight `φ` of norm 5: `±1 ± 2i`, `±2 ± i`. So `r₂(5) = 8`.
- `[T₅] = 8·[E × 0] + 40·[0 × E]`.
- Fixed points: `deg(1 − φ) = (1 − a)² + b²` takes the values `4, 4, 8, 8` (for `a = 1, 1, −1, −1`, `b = ±2`) and
  `2, 2, 10, 10` (for `a = 2, 2, −2, −2`, `b = ±1`). The total is `48 = (5 + 1)·8`.
- `T₅ · T₅ = (5 + 5)·8·8 = 640`.

**What it means.**
1. These are sums of explicit algebraic curves whose classes and intersection numbers are computed in Lean. The
   counting function is the theta series of the endomorphism lattice.
2. The class of `T_n` lies in the plane of the two factors: summing over all `φ` of a given degree loses the
   interesting part `D_φ`. It comes back with a harmonic weight (lead above), and that is where the CM form `η(4z)⁶`
   appears.

**The tandem line.**
- *Twin (BSD).* The Heegner points for varying `D`. By Gross–Kohnen–Zagier their generating series is a modular form
  of weight 3/2 with values in the Mordell–Weil group (`[source, P, OCR]`); here the generating series of the graphs
  is a theta series with values in `Λ²H₁`. Both say: cycles indexed by a quadratic form assemble into a modular form.
- *Special point and transport.* The special point is `E_i` itself; no transport is needed on the fixed surface.
- *Four curves and the split.* `T₀ = E × 0` and `T₁ = Δ + Γ_i + Γ_{−1} + Γ_{−i}` contain three of the four curves. The
  split is the statement of `isogenyCycle_eq`: the block part `r₂(n)([E × 0] + n[0 × E])` survives the sum, the cross
  part `D_φ` does not.
- *The landscape.* `r₂(n) = 4(d₁(n) − d₃(n))` (`[script]`): a divisor sum, like `σ` in stage 1 of S47; `η(4z)⁶` is an eta
  product.

## Stage 5(a): a point of a complex torus as an extension (26 Nov 2026)

**Search first.**
- Mathlib: extensions of groups (`GroupTheory/GroupExtension/`) and `Ext` in abelian categories; nothing with
  filtrations.
- TauCeti: `Geometry/Hodge/Mixed/` has `MixedHodgeStructure`, the category `MixedHodgeStructureCat`, and a proof that
  it is abelian. `CategoryTheory/Exact/YonedaExt/` has the Yoneda `Ext¹` of an exact category, with the Baer sum. No
  `Ext¹` of Hodge structures is computed. "Carlson" occurs only in a book reference (`PeriodDomain.lean`).
- **A fact that shapes 5(b).** The morphisms of `MixedHodgeStructureCat` are rational maps (its docstring: "A morphism
  is still a single rational map"). An `Ext¹` taken in that category is `L/p(H ⊗ ℚ)`: points up to torsion. The cusp
  class below is zero there. The integral statement needs integral isomorphisms, and this stage uses them.
- Source: Carlson's theorem stays `[memory]` (a second search found no readable statement). This stage proves the
  case it needs from the definitions.

**Objects.**
- A **lattice** `H`: a free abelian group of finite rank. For a complex torus `A` it is `H₁(A, ℤ)`. For `E = ℂ/Λ` it is
  `Λ`. (In Lean `H` is any abelian group.)
- A complex vector space `L` and the **period map** `p : H → L`, a homomorphism of groups. The torus is `A = L/p(H)`.
  For `E`: `L = ℂ` and `p` is the inclusion `Λ ⊂ ℂ`.
  - In Hodge terms `H` is a Hodge structure of weight `−1`: `H_ℂ = H^{−1,0} ⊕ H^{0,−1}`, `F⁰H_ℂ = H^{0,−1}`, `L = H_ℂ/F⁰`,
    and `p` is `H → H_ℂ → H_ℂ/F⁰`.
- `ℤ`, with the trivial Hodge structure of weight 0 (type `(0, 0)`), written `ℤ(0)`.
- A **mixed Hodge structure** (Deligne): a lattice `M` with an increasing **weight filtration** `W` (defined over `ℚ`)
  and a decreasing **Hodge filtration** `F` (defined over `ℂ`), such that each quotient `W_k/W_{k−1}` is a Hodge
  structure of weight `k`.
- The **extension `E_z`**, for `z ∈ L`:
  - the lattice `M = H × ℤ`;
  - weights: `W₋₁ = H × 0`, `W₀ = M`, with quotients `H` (weight `−1`) and `ℤ` (weight `0`);
  - the period map `p_z : M → L`, `p_z(h, n) = p(h) − n·z`;
  - the Hodge filtration `F⁰M_ℂ`: the kernel of `p_z` after tensoring with `ℂ`.
- For a point `P = z mod Λ` of `E`, `E_z` is the relative homology `H₁(E, {O, P}; ℤ)` (`[memory]`): `H₁(E) = Λ` together
  with one path from `P` to `O`, which is the element `(0, 1)`. The integral of `dz` along it is `−z`. Another path
  changes `z` by a period.

**Maps.**
- The sequence `0 → H → E_z → ℤ → 0`: `i(h) = (h, 0)`, `π(h, n) = n`.
- An **isomorphism of extensions** `φ : E_z → E_{z′}` (`IsExtIso`): a group isomorphism of `H × ℤ` with `φ ∘ i = i`,
  `π ∘ φ = π`, and `p_{z′} ∘ φ = p_z`.
  - The last condition is "`φ` carries `F⁰` into `F⁰`" (`comp_eq_iff_ker`, linear algebra).
- The **shear** by `μ ∈ H`: `(h, n) ↦ (h + nμ, n)`. It replaces the chosen path by another one.
- The **class map** `extClass p : L → L/p(H)`, `z ↦ z mod p(H)`.

**Result** `[Lean]`, `tau-track/TauTrack/MixedHodge/PointExtension.lean` (standard axioms, no `sorry`).
- `exists_isExtIso_iff`: **`E_z ≅ E_{z′}` iff `z′ − z ∈ p(H)`.**
- `extClass_eq_iff`, `extClass_surjective`: so the isomorphism classes of these extensions are the points of
  `L/p(H) = A`. For an elliptic curve: `Ext¹(ℤ, H₁(E)) = E(ℂ)`, in this model.
- `exists_lift_iff`: **there is an integral element of `F⁰` lifting `1 ∈ ℤ` iff `z ∈ p(H)`**, that is, iff the class is
  zero.
- `perExt_add`: **the Baer sum (the group law on extensions) is the sum of the points**:
  `p_z(h, n) + p_{z′}(h′, n) = p_{z+z′}(h + h′, n)`.
- `cusp_extension_split_iff`, `addOrderOf_extClass_cusp`: **at level 11 the extension of `k·((0) − (∞))` splits iff
  `5 ∣ k`; its class has order exactly 5.** Here `H` is the group of periods of `f = η(z)²η(11z)²` and `z = ∫₀^∞ f`
  (S35(g), `int_mul_mem_periodLattice11_iff`). Lean's periods are `∫ f dz`, the script's divided by `2πi`.

**Proof in two lines.** An isomorphism sends `(0, 1)` to `(μ, 1)` for some `μ ∈ H`. Comparing period maps at `(0, 1)`:
`p(μ) − z′ = −z`. Conversely the shear by `μ` is an isomorphism.

**Worked example** `[script]`, `scripts/numerics/point_extensions_11a.py` (50 digits). `E` is 11a1, `Λ = ℤΩ + ℤω₂`,
`Ω = 1.26920930427955`, `ω₂ = Ω/2 + 1.45881661693850·i`. Write `z = aΩ + bω₂`; the class is `(a, b) ∈ ℝ²/ℤ²`.

| Point | `z` | `(a, b)` mod 1 | Order of the class |
|---|---|---|---|
| cusp `(0)`, the point `(16, −61)` | `Ω/5 = L(f, 1)` | `(1/5, 0)` | 5 (`[Lean]`) |
| `P₋₇` | `−0.507683721712 − 0.405629044516i` | `(0.739026742569, 0.721946514863)` | infinite |
| `P₋₈` | `0.126920930428 − 0.536079610339i` | `(0.283737833842, 0.632524332316)` | infinite |
| `P₋₁₉` | `0.126920930428 − 0.267524433216i` | `(0.191692276503, 0.816615446993)` | infinite |
| `P₋₄₃` | `0.126920930428 − 0.0298895192862i` | `(0.110244440233, 0.979511119534)` | infinite |

- In every Heegner row `2a + b ≡ 1/5 (mod 1)`: `z + z̄ = (2a + b)Ω`, and complex conjugation is `z ↦ z̄`, so the trace
  `P + c(P)` is the cusp class `Ω/5`, the point `(16, −61)` of stage 1(a).
- "Infinite" is: no multiple `n ≤ 2000` is a period (`[script]`; the smallest distance met is `0.0011`); for all `n`
  it is the Lean theorem of stage 1(c) with the link (HU).
- The Baer sum: the point of `z₋₇ + z₋₈` equals the chord sum `P₋₇ + P₋₈` on the curve, and the point of `2z₋₇` equals
  the tangent double, to 40 digits.

**What it means.**
1. A point of the curve and an extension of `ℤ` by `H₁` are the same datum. A Hodge class (stages 2 and 4) is a map
   from `ℤ` into a Hodge structure; a point is an extension of `ℤ` by one. `exists_lift_iff` joins them: the extension
   carries a Hodge class lifting 1 exactly when it is trivial.
2. Torsion points are extensions of finite order. The 5 in `#E(ℚ)_tors = 5` for 11a1 is the order of an extension class
   (`[Lean]`), and that class is the number `L(f, 1)` read modulo periods: `L(f, 1)/Ω = 1/5` is the coordinate `a`.
3. With rational morphisms the torsion disappears. So the rank of `E(ℚ)` is a statement about extensions of rational
   mixed Hodge structures, and the torsion subgroup needs the integral lattice. The two terms of the Birch and
   Swinnerton-Dyer formula sit in different categories.

**Physical reading (an analogy).** A class `(a, b) ∈ ℝ²/ℤ²` is a pair of phases `(e^{2πia}, e^{2πib})`. A flat `U(1)`
connection on a torus is fixed by its two holonomies (the Aharonov–Bohm phases around the two cycles), and the
points of `E` are the degree-zero line bundles on `E`, which are such connections (`[memory]`). In this reading a
split extension has no flux, a torsion point has phases that are roots of unity (the cusp: a fifth root of unity
around one cycle), and a point of infinite order has a phase that never returns to 1. the unpublished notes on physical parallels A13.

**The tandem line.**
- *Twin (Hodge).* A Hodge class is a morphism `ℤ(−p) → H^{2p}`: the group `Hom`. A point is a class in `Ext¹` of the same
  kind of pair. For cycles of higher codimension that are homologous to zero, Griffiths' Abel–Jacobi map produces
  an extension in the same way (`[memory]`); that is where plan C3 and A4 go.
- *Special point and transport.* The classes above are `z = φ(τ)` for a cusp or a CM point `τ`: the extension is carried
  from the modular curve by the parametrisation `φ` (`[script]`, (HU)).
- *Four curves, Heegner points, the split.* The four curves span the Hodge classes of `E_i × E_i`, which are
  `Hom(H₁E, H₁E)` respecting the Hodge structure: the cross terms of the split. A point is the next group, `Ext¹(ℤ, H₁E)`.
  Both are read from one pair (lattice, period map). The Heegner classes have infinite order; their traces are the
  cusp class.
- *The landscape.* The level-11 form supplies everything: its periods are `p`, its integrals to cusps and CM points
  are the `z`, and `L(f, 1)` is the cusp class.

## Stage 5(b): the extension as a mixed Hodge structure in TauCeti's sense (26 Nov 2026)

**Search first.**
- TauCeti `Geometry/Hodge/Mixed/Bigrading.lean`: `IsHodgeBigrading` and `ofIsHodgeBigrading` (a pair of filtrations with
  a bigrading is a mixed Hodge structure), `isHodgeBigrading_deligneSplittingFamily` (every mixed Hodge structure has
  one), `IsHodgeBigrading.prod`. `Mixed/Prod.lean`: the product, with `inl`, `inr`, `fst`, `snd` as morphisms.
  `Tate/Basic.lean`: `tate m`. `Mixed/Basic.lean`: `ofPure`, `tateMixed` (body not exposed, so we use `ofPure` directly).
- Not found: twists by unipotent automorphisms; extensions that are not products.
- Ours: `Siegel/Hodge.lean`, `siegelHodgeStructure Z` (weight 1, for every `Z ∈ ℍ_n`).

**Objects.**
- A **mixed Hodge structure** `X` in TauCeti's form: a lattice `X_ℤ` with its rational and complex versions `X_ℚ`, `X_ℂ`;
  the weight filtration `W_k ⊂ X_ℚ` (increasing); the Hodge filtration `F^p ⊂ X_ℂ` (decreasing); every quotient
  `W_k/W_{k−1}` a Hodge structure of weight `k`. `W_kX_ℂ` is the weight step tensored with `ℂ`.
- **Deligne's bigrading** `I^{p,q} ⊂ X_ℂ`: a direct-sum decomposition `X_ℂ = ⊕ I^{p,q}` with
  `W_k = ⊕_{p+q ≤ k} I^{p,q}` and `F^p = ⊕_{p′ ≥ p} I^{p′,q}`, and with the conjugate of `I^{p,q}` equal to `I^{q,p}` modulo
  `W_{p+q−1}`. It replaces the Hodge decomposition of a pure structure.
- The **Tate structure** `ℤ(m)`: the lattice `ℤ`, of weight `−2m` and type `(−m, −m)`. `ℤ(0)` is the `ℤ` of stage 5(a).
- The **product** `X × ℤ(m)`: the split extension.
- A vector `ζ ∈ W_{−2m−1}X_ℂ`. (If `X` is pure of weight `−2m − 1`, every `ζ ∈ X_ℂ`.)

**Maps.**
- A complex-linear automorphism `g` of `X_ℂ` that **acts trivially on the weight-graded pieces**:
  `(g − 1)W_k ⊂ W_{k−1}` for every `k`. In a basis adapted to `W` it is block upper triangular with identity blocks
  on the diagonal (a **unipotent** matrix).
- The **shear** `s_ζ(x, c) = (x + c·ζ, c)` on `X_ℂ × ℂ`.
- A **morphism** of mixed Hodge structures (TauCeti): a `ℚ`-linear map that preserves `W` and whose complex
  extension preserves `F`.
- The **period map** `X_ℤ → X_ℂ/F^{−m}`.

**Result** `[Lean]`, `tau-track/TauTrack/MixedHodge/Extension.lean` (standard axioms, no `sorry`).
- `twist`: **if `g` acts trivially on the weight-graded pieces of `X`, then `(W, g·F)` is a mixed Hodge structure.**
- `extension X m ζ`: **the mixed Hodge structure on `X_ℤ × ℤ` with `W` that of `X × ℤ(m)` and `F = s_ζ(F_X × F_{ℤ(m)})`.**
  - `mem_extension_F`: `(x, c) ∈ F^p` iff `x − c·ζ ∈ F^pX`, and `c = 0` when `p > −m`.
  - For `m = 0`, `p = 0`: `F⁰` is the kernel of `(x, c) ↦ [x] − c·[ζ]` in `X_ℂ/F⁰`: the period map `p_z` of stage 5(a),
    with `z = [ζ]`.
- `extensionInl`, `extensionSnd`: `X → extension X m ζ → ℤ(m)` are morphisms, with composite zero.
- `shearC_map_F_iff`: **`s_μ` carries `F` of `extension X m ζ` into `F` of `extension X m ζ′` iff
  `ζ′ − ζ − μ ∈ F^{−m}X`.**
- `exists_shear_iff_isExtIso`: **for integral `μ` this is the classification of stage 5(a)**: such a shear exists iff
  `E_z ≅ E_{z′}` there, for the period map `X_ℤ → X_ℂ/F^{−m}`.
- `shearC_rational_split`: **a torsion class splits over `ℚ`.** If `n·ζ − l ∈ F^{−m}` with `l` integral and `n ≠ 0`, the
  shear by `−l/n` carries `F_ζ` into `F₀`.
- `siegelExtension Z ζ`: for every `Z ∈ ℍ_n` and `ζ ∈ ℂ^{2n}`, the extension of `ℤ(−1)` by `H¹` of the torus
  `ℂⁿ/(ℤⁿ + Zℤⁿ)` (weights 1 and 2; `m = −1`).

**Proof of the twist** (the idea). Take Deligne's bigrading `I` of `X` and put `I′ = g(I)`.
- `g(W_k) = W_k`: one inclusion is the hypothesis; the other by induction up the filtration, which starts at 0.
- So `W_k = ⊕_{p+q ≤ k} g(I^{p,q})` and `g·F^p = ⊕_{p′ ≥ p} g(I^{p′,q})`; independence is kept by an isomorphism.
- Conjugation: for `x ∈ I^{p,q}`, `conj(gx) = conj(x) + conj((g − 1)x)`. The last term is in `W_{p+q−1}`. And
  `conj(x) = y + w` with `y ∈ I^{q,p}`, `w ∈ W_{p+q−1}`, and `y = gy − (g − 1)y`.
- TauCeti's `ofIsHodgeBigrading` then gives purity of every graded piece.

**Worked example** (`[hand]`, symbolic; the Lean statements above with `m = 0`). `E = ℂ/(ℤ + ℤτ)`, `X = H₁(E)`, `X_ℂ = ℂ²`
with period map `P(x₁, x₂) = x₁ + τx₂`, so `F⁰X = ℂ·(τ, −1)`. Take `ζ = (z, 0)`, so `P(ζ) = z`.
- On `ℂ³`: `F⁰ = ⟨(τ, −1, 0), (z, 0, 1)⟩`, `W₋₁ = {x₃ = 0}`.
- The bigrading: `I^{0,−1} = ℂ·(τ, −1, 0)`, `I^{−1,0} = ℂ·(τ̄, −1, 0)`, `I^{0,0} = ℂ·(z, 0, 1)`. The conjugate of `(z, 0, 1)` is
  `(z̄, 0, 1) = (z, 0, 1) + (z̄ − z, 0, 0)`, in `I^{0,0} + W₋₁`. The three lines are independent because `τ ≠ τ̄`.
- The cusp class of 11a1 in units of `Ω`: `z = 1/5`. The rational shear by `μ = (−1/5, 0)` sends `(1/5, 0, 1)` to
  `(0, 0, 1)`: the extension splits over `ℚ`. No integral `μ` does (`1/5 ∉ ℤ + ℤτ`): order 5 over `ℤ` (stage 5(a)).

**What it means.**
1. The object of stage 5(a) is a mixed Hodge structure in the library's sense, and the two classifications agree.
2. The mixed Hodge structures with given graded pieces are moved around by the automorphisms that act trivially on
   those pieces. For two pieces `X` and `ℤ(m)` such an automorphism is a shear by `ζ ∈ Hom(ℤ(m), X)_ℂ`, and
   `shearC_map_F_iff` says which `ζ` give the same extension: those differing by `F^{−m}` plus a lattice vector.
   This is the shape of Carlson's formula `X_ℂ/(F^{−m} + X_ℤ)`, proved for this family; the general theorem is `[memory]`.
3. Integral against rational, as theorems: the cusp class has order 5 with integral isomorphisms (5(a)) and is
   trivial with rational ones (`shearC_rational_split`). TauCeti's category has rational morphisms.

**Physical reading.** None beyond stage 5(a) (link A13).

**The tandem line.**
- *Twin (BSD).* The points of stage 5(a) and stage 1: each is now an object of the category in which Hodge classes
  are morphisms. A Hodge class of `E_ζ` lifting the generator is a rational vector `(ζ + f, 1)` with `f ∈ F^{−m}`; it
  exists iff the class is torsion (`[hand]`).
- *Special point and transport.* None used. The family `ζ ↦ E_ζ` over the torus is the object that a transport
  mechanism would move (`[hand]`).
- *Four curves, Heegner points, the split.* `siegelExtension` at `n = 1`, `Z = i` is the curve `E_i`. The split again:
  the diagonal blocks of `g` are the graded pieces `X` and `ℤ(m)`; the extension is the off-diagonal block
  `ζ ∈ Hom(ℤ(m), X)_ℂ`.
- *The landscape.* At level 11, `L(f, 1)/Ω = 1/5` is rational, and that rationality is the splitting over `ℚ`.

## Stage 6(a): Markman's spinor square, exactly, at `n = 1, 2, 3` (26 Nov 2026)

**Objects.**
- `X`: a principally polarised abelian variety of dimension `n`. `M = H¹(X, ℤ)`, with a basis `x₁, …, x_{2n}` in which the
  polarisation class is `Θ = Σ_i x_{2i−1} ∧ x_{2i}`.
- `X̂`: the dual abelian variety. `M* = H¹(X̂, ℤ)`, with the dual basis `∂₁, …, ∂_{2n}`.
- `V = M* ⊕ M = H¹(X × X̂)`, with the pairing `(δ, v) ↦ δ(v)`; `ΛV = H*(X × X̂)`.
- `S = ΛM = H*(X)`: the spinor module of stage 3(b). `(δ, v)` acts by `c(δ, v)s = v ∧ s + δ ⌟ s`.
- `K = ℚ(t)`, `t² = −d` (so `t = √−d`).
- The **pure spinor of the `K`-structure**: `ℓ = exp(tΘ) = α + tβ`, with `α`, `β` rational. Its conjugate is
  `ℓ̄ = α − tβ`. The **secant plane** is `P = ⟨α, β⟩ ⊂ H^{ev}(X, ℚ)`.
- `W ⊂ V_K`: the vectors whose action kills `ℓ`.
- Three classes of degree 2 on `X × X̂`:
  - `A = Θ ∈ Λ²M` (the polarisation of `X`, pulled back);
  - `B = Σ_i ∂_{2i−1} ∧ ∂_{2i} ∈ Λ²M*` (the dual polarisation of `X̂`, pulled back);
  - `π = Σ_j ∂_j ∧ x_j ∈ M* ⊗ M` (the canonical element; the class of the Poincaré bundle).
- `Ω = B − dA + tπ ∈ Λ²V_K` and `h = B + dA`.
- The **Weil classes**. When `K` acts on an abelian variety of dimension `2n` so that `H¹` is a `K`-vector space of
  dimension `2n`, its top exterior power over `K` is a line in `H^{2n}` with coefficients in `K`. The real and
  imaginary parts of a generator are the two Weil classes. Here that line is `Λ^{2n}W`.

**Maps.**
- The **pairing of spinors** `β(s, s′) = ∫_X rev(s) ∧ s′`, where `rev` reverses the order of the factors (the sign
  `(−1)^{k(k−1)/2}` in degree `k`). On even classes it is the Mukai pairing (`[memory]`).
- The **spinor square** `T : S ⊗ S → ΛV`, defined by
  `⟨T_k(s, s′), v₁ ∧ ⋯ ∧ v_k⟩ = β(s, c(v₁)⋯c(v_k)s′)` for orthogonal `v_i`. It is the classical isomorphism
  "spinors ⊗ spinors = forms". On cohomology, Orlov's equivalence `D^b(X × X) → D^b(X × X̂)` is this isomorphism
  (`[P]`, up to normalisation).
- `η : V_ℚ → V_ℚ`, the action of `t`: `η = t` on `W` and `−t` on `W̄`.

**Result** `[script]`, `scripts/numerics/markman_spinors.py` (exact; `n = 1, 2, 3`; `d = 1, 2, 3, 4, 7`).
1. `ℓ` is killed by `w_j = ∂_j − t·(∂_j ⌟ Θ)`, `j = 1, …, 2n`. They span `W`, which is isotropic, and `V_K = W ⊕ W̄`.
2. `η` is rational: `η(∂_j) = d·(∂_j ⌟ Θ)` and `η(∂_j ⌟ Θ) = −∂_j`. `η² = −d`, and `(ηu, ηv) = d·(u, v)`. It exchanges
   `H¹(X)` and `H¹(X̂)`: with `X̂ ≅ X` this is `X ⊗ ℤ[√−d]`.
3. `Ω = Σ_i w_{2i−1} ∧ w_{2i}`, and **`Λ^{2n}W = Ωⁿ/n!`**.
4. **`T(ℓ, ℓ)` lies in degree `2n` only, and `T_{2n}(ℓ, ℓ) = 4ⁿ·Ωⁿ/n!`.** This is Markman's Prop. 1.2.1 at these `n`.
5. So **the Weil classes of `X × X̂` are the real and imaginary parts of `(B − dA + √−d·π)ⁿ/n!`.** They are integral
   and primitive, and `η*` multiplies them by `(−d)ⁿ`.
6. The image of `P ⊗ P` in degree `2n` has dimension 3: the two Weil classes and
   **`Re T_{2n}(ℓ, ℓ̄) = 4ⁿ·hⁿ/n!`**, with `η*h = d·h`.
7. `n = 1`, on `E × E` (`X̂ = X` through `Θ`): `A = [pt × E]`, `B = [E × pt]`, `π = [Δ] − [E × pt] − [pt × E]`. The class of
   the diagonal is found from its defining integrals `∫[Δ] ∧ a(x) ∧ b(y) = ∫_E a ∧ b`.

**Worked example.** Write `R = B − dA`, so `Ω = R + tπ`.

| `n` | Weil class (real part) | Weil class (imaginary part) | third class |
|---|---|---|---|
| 1 | `R = [E × pt] − d·[pt × E]` | `π = [Δ] − [E × pt] − [pt × E]` | `h = [E × pt] + d·[pt × E]` |
| 2 | `(R² − dπ²)/2` | `Rπ` | `h²/2` |
| 3 | `(R³ − 3dRπ²)/6` | `R²π/2 − dπ³/6` | `h³/6` |

For `ℚ(i)` on a sixfold with Markman's `d = 4`: `Re = ((B − 4A)³ − 12(B − 4A)π²)/6`, `Im = (B − 4A)²π/2 − (2/3)π³`.

**What it means.**
1. Markman's mechanism becomes a formula: the square of the pure spinor `exp(√−d·Θ)` is the `n`-th divided power of
   one 2-form with coefficients in `K`.
2. **On `X × X̂` the Weil classes are polynomials in three divisor classes.** So they are Lefschetz classes, and
   algebraic for every `X`, by intersecting divisors (`[hand]`, given the readings of `A`, `B`, `π`). This is the
   special locus of Markman's method.
   - It has dimension `n(n + 1)/2` (the moduli of `X`), inside the family of Weil type of dimension `n²` (`[P]`): the
     codimension is `0, 1, 3` for `n = 1, 2, 3`.
   - Off the locus the Weil classes are no longer polynomials in divisors: on the general member the only divisor
     class is the polarisation (`[memory]`, Weil). A polynomial in divisors is algebraic where it stands but gives
     nothing to carry along. Markman replaces it by a characteristic class of a sheaf that deforms (stage 13).
3. Divided powers again: `Ωⁿ/n!` here, `γ^d/d!` in stage 2 and on S47's integral wall. In each case the 2-form is a
   sum of commuting terms of square zero.
4. At `n = 1` nothing needs to be carried: the locus is the whole family. The plan (§2.5) said the machine "should
   return our four curves"; it returns three (`E × pt`, `pt × E`, `Δ`). The fourth, `Γ_i`, needs complex
   multiplication and is not a Weil class of this action.

**Physical reading (an analogy).** In generalised complex geometry (Hitchin, Gualtieri; `[memory]`) a symplectic form
`ω` on a manifold is encoded by the pure spinor `exp(iω)`, and its annihilator in `(T ⊕ T*) ⊗ ℂ` is the graph
`{v − i·(v ⌟ ω)}`. Our `ℓ = exp(√−d·Θ)` and `W = ⟨∂_j − √−d·(∂_j ⌟ Θ)⟩` are the same formulas on the torus, with
`ω = √d·Θ`. So the `K`-structure `η` on `X × X̂` is the generalised complex structure of symplectic type, and the
pairing `β` is the Mukai pairing of that theory. T-duality, which Orlov's equivalence realises (link A3), exchanges
structures of symplectic and of complex type. the unpublished notes on physical parallels A14.

**The tandem line.**
- *Twin (BSD).* An object defined over `K` and split by the conjugation of `K`. The line `Λ^{2n}W` gives two rational
  classes, its real and imaginary parts. A Heegner point of stage 1 lies in `E(K)` and gives two rational objects: its
  trace (the torsion point) and its minus part (the point on the twist).
- *Special point and transport.* The special locus is `{X × X̂}`, where the classes are explicit. The transport is
  Markman's deformation of a secant sheaf, a named input (stage 13).
- *Four curves, Heegner points, the split.* At `n = 1`: three of the four curves. `A` and `B` are block classes, `π`
  is the cross class, and `Ω = (block) + √−d·(cross)`: the imaginary part of the Weil class is the cross term.
- *The landscape.* The fields used are `ℚ(√−d)` for `d = 1, 2, 3, 7` (class number one) and `d = 4` (Markman's `ℚ(i)`).

## Stage 6(b): the pure spinor `exp(ω)` and `Λ^{2n}W = Ωⁿ/n!`, in Lean, for every `n` (26 Nov 2026)

**Search first.**
- Ours: `WeilClasses/SpinorModule.lean` (`spinorGen`, the case of one factor `1 + a ∧ b`); `CyclesOnTori/MinimalClass.lean`
  (`pow_sum_eq_factorial_mul_prod`: `(Σ x_i)ⁿ = n!·∏ x_i` for commuting `x_i` of square zero);
  `CyclesOnTori/Subvarieties.lean` (commutation of products of two vectors, over `ℝ`).
- Mathlib: `CliffordAlgebra.contractLeft_ι_mul` (contraction is a derivation up to sign);
  `Algebra.isMulCommutative_adjoin` (commuting elements generate a commutative subalgebra).
- TauCeti: the general spinor module (`spinAction`).

**Objects.**
- `R`: any commutative ring. `M`: an `R`-module (`H¹(X)`). `M*`: its dual (`H¹(X̂)`). `ΛM`: the exterior algebra, the
  spinor module. `V = M* × M` with the form `Q(δ, v) = δ(v)`.
- `ω = Σ_i a_i ∧ b_i ∈ Λ²M`, given by the list of pairs `(a_i, b_i)`.
- `exp(ω) = ∏_i (1 + a_i ∧ b_i)` (`expWedge`). The factors commute and each `a_i ∧ b_i` has square zero, so this is the
  exponential series.
- `Θ = Σ_i x_i ∧ y_i`, with vectors `∂x_j, ∂y_j ∈ M*` dual to the `x_i, y_i`.
- In any exterior algebra `ΛV`: vectors `p_i, q_i, r_i, s_i` (`i < n`) and
  `B = Σ p_i ∧ q_i`, `π = Σ (p_i ∧ r_i + q_i ∧ s_i)`, `A = Σ r_i ∧ s_i`.

**Maps.**
- Contraction `δ ⌟ · : ΛM → ΛM` by `δ ∈ M*`. On `ω` it gives the vector `δ ⌟ ω = Σ_i δ(a_i)b_i − δ(b_i)a_i`; as a map
  `M* → M` this is `contrMap`.
- The action `c(δ, v)s = v ∧ s + δ ⌟ s` (`spinorGen`).
- `η(δ, x) = (−f⁻¹x, d·fδ)` on `V`, for `f : M* → M` skew and invertible. With `f = (· ⌟ Θ)` it is the `η` of stage 6(a).

**Result** `[Lean]`, `tau-track/TauTrack/WeilClasses/PureSpinor.lean` (standard axioms, no `sorry`).
- `contractLeft_expWedge`: **`δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`.**
- `spinorGen_expWedge`: **`exp(ω)` is killed by `(δ, −δ ⌟ ω)`, for every `δ`.**
- `dual_contrMap_swap`, `dualProd_graph_expWedge`: the graph `W = {(δ, −δ ⌟ ω)}` is isotropic.
- `spinorGen_expTheta`: **`exp(tΘ)` is killed by `∂x_j − t·y_j` and by `∂y_j + t·x_j`.**
- `etaMap_etaMap`, `dualProd_etaMap`, `etaMap_graph`: **`η² = −d`; `Q(ηv) = d·Q(v)`; `η = t` on `{(δ, −t·fδ)}` when
  `t² = −d`.**
- `sum_wedgePair_pow`: **`(Σ_{i<n} a_i ∧ b_i)ⁿ = n!·(a₁ ∧ b₁ ∧ ⋯ ∧ a_n ∧ b_n)`.**
- `weil_top`: **`(B + t·π + t²·A)ⁿ = n!·∏_i (p_i − t·s_i) ∧ (q_i + t·r_i)`.** With `p_i = ∂x_i`, `q_i = ∂y_i`, `r_i = x_i`,
  `s_i = y_i` and `t² = −d` the left side is `Ωⁿ`, `Ω = B − dA + tπ`, and the product is a generator of `Λ^{2n}W`.

**Proof of the first line.** By induction on the list. If `δ ⌟ s = m ∧ s`, then for one more factor `1 + a ∧ b`:
`δ ⌟ ((1 + a ∧ b)s) = (m + δ(a)b − δ(b)a) ∧ (1 + a ∧ b)s`. The terms that must vanish are `b ∧ a ∧ b` and
`a ∧ a ∧ b`, and `m` passes through `a ∧ b` with two sign changes. It is the rule `(e^f)′ = f′·e^f`.

**Worked example** (`n = 1`, `t² = −d`). `Θ = x ∧ y`, `ℓ = 1 + t·x ∧ y`.
- `∂x ⌟ Θ = y` and `∂y ⌟ Θ = −x`. So `ℓ` is killed by `w₁ = ∂x − t·y` and `w₂ = ∂y + t·x`.
- Check on `w₁`: `c(w₁)ℓ = −t·y ∧ (1 + t·x ∧ y) + ∂x ⌟ (1 + t·x ∧ y) = −t·y + t·y = 0`.
- `w₁ ∧ w₂ = ∂x ∧ ∂y + t·(∂x ∧ x + ∂y ∧ y) + t²·x ∧ y = B + tπ − dA`: the Weil classes `B − dA` and `π` of stage 6(a).
- `η(∂x) = d·y`, `η(y) = −∂x`: `η²(∂x) = −d·∂x`, and `η(w₁) = d·y + t·∂x = t·w₁`.

**What it means.**
1. Three of the script's statements now hold for every `n` and over every commutative ring: the annihilator of the
   pure spinor, the `K`-structure, and `Λ^{2n}W = Ωⁿ/n!`.
2. So the formula "Weil classes of `X × X̂` = real and imaginary parts of `(B − dA + √−d·π)ⁿ/n!`" rests, for every `n`,
   on one definition (the Weil classes are `Λ^{2n}` of the `√−d`-eigenspace of `η`) and these theorems.
3. Still `[script]`, `n ≤ 3`: that the spinor square `T(ℓ, ℓ)` is this class (Markman's Prop. 1.2.1).

**Physical reading.** As in stage 6(a) (link A14). In Fock-space terms (link A12) `exp(ω)` is a vacuum dressed with
pairs, and `(δ, −δ ⌟ ω)` are its annihilation operators: a Bogoliubov transformation of the operators `δ` that kill
the bare vacuum `1`. An analogy.

**The tandem line.**
- *Twin (BSD).* As in stage 6(a): a `K`-line split into two rational classes, like a Heegner point into its trace and
  its minus part.
- *Special point and transport.* None new; the theorems are the linear algebra of the special locus `{X × X̂}`.
- *Four curves, Heegner points, the split.* `weil_top` is the split as an identity: `B` and `A` are the block terms,
  `π` the cross term, and the graph vectors `p − ts`, `q + tr` mix the two blocks through `t`.
- *The landscape.* Divided powers once more: `sum_wedgePair_pow` is the same identity as S46's `γ^g = g!·[pt]`.

## Stage 6(c): two actions of `ℚ(i)` on `E_i⁴`, Markman's and S43's (26 Nov 2026)

**Objects.**
- `E_i⁴`, with `V = H₁(E_i⁴, ℚ) = ℚ⁸` in S43's coordinates: basis `e₁, …, e₈`; the factor `k` carries `(e_k, e_{4+k})`;
  the complex structure is `Je_k = e_{4+k}`; the polarisation class is `θ = Σ_k e_k ∧ e_{4+k}`.
- Curves and their classes in `Λ²V`:
  - the **axis curve** `E_k` (the `k`-th factor): `[E_k] = e_k ∧ e_{4+k}`;
  - the **diagonal** `Δ_ab` in the factors `a, b`; and `D_ab = [Δ_ab] − [E_a] − [E_b] = e_a ∧ e_{4+b} + e_b ∧ e_{4+a}`;
  - for comparison, S43's `Γ_i` (the graph of multiplication by `i`), which exists only because `E_i` has complex
    multiplication.
- An **action of `ℚ(i)`**: an endomorphism of square `−1` that commutes with `J`. Two of them:
  - `M` (S43): multiplication by `(i, i, −i, −i)` on the four factors;
  - `N` (Markman): the swap `(z₁, z₂, z₃, z₄) ↦ (z₃, z₄, −z₁, −z₂)`. It is the `η` of stage 6(a) for `X` = factors 1, 2,
    `X̂` = factors 3, 4, `d = 1`. It is defined on `E⁴` for every elliptic curve `E`.
- The **Weil classes** `w_M`, `w_N ∈ Λ⁴V ⊗ ℚ(i)`: the wedge of the four `i`-eigenvectors of `M`, of `N`.
- `SU(H)`: the maps that commute with the action, preserve the polarisation, and have determinant 1 over `ℚ(i)`. Its
  invariants in `Λ⁴V` are the classes that are Hodge on every member of the family of Weil type (S43 stage 6).

**Maps.**
- The **isogeny** `c : E_i⁴ → E_i⁴`, `(z_k, z_{k+2}) ↦ (z_k + z_{k+2}, i·z_k − i·z_{k+2})` for `k = 1, 2`. It carries one
  action to the other: `N ∘ c = c ∘ M`.
- `Λ⁴(c) : Λ⁴V → Λ⁴V`, the push-forward of classes along `c`.
- The spinor square of stage 6(a), whose image on the secant plane is the "image of `P ⊗ P`".

**Result** `[script]`, `scripts/numerics/markman_ei4.py` (exact, Gaussian rationals).
- A. `M² = N² = −1`; both commute with `J` and preserve the polarisation; `Nc = cM`; `c` multiplies the polarisation
  by 2; `det c = 16`, so `c` is an isogeny of degree 16.
- B. `w_N = Ω²/2` with `Ω = B − A + iπ`, `B = [E₁] + [E₂]`, `A = [E₃] + [E₄]`, `π = D₁₃ + D₂₄`: stage 6(a, b) in these
  coordinates.
- C. **`Λ⁴(c)·w_M = 4·w_N`**, and `Λ²(c)·θ = 2θ`.
- D. **The image of `P ⊗ P` in degree 4 is `⟨θ², Re w_N, Im w_N⟩`, and this is the space of `SU(H_N)`-invariants**
  (dimension 3). `Λ⁴(c)` carries S43's `⟨θ², Re w_M, Im w_M⟩` onto it.
- E. The four Weil classes are Hodge at `J`.
- F. **`w_N` needs no complex multiplication; `w_M` does.** The products of two classes among the axis curves and the
  diagonals span a space `G` of dimension 20. `Re w_N` and `Im w_N` lie in `G`. `Re w_M` and `Im w_M` do not, and
  they are independent modulo `G`.

**Worked example.**
- `Re w_N = ((B − A)² − π²)/2` and `Im w_N = (B − A)·π`, with products taken in `Λ*V` (the Pontryagin product of
  cycles).
- `c` on the pair of factors `(1, 3)`: `e₁ ↦ e₁ + e₇`, `e₅ ↦ e₅ − e₃`, `e₃ ↦ e₁ − e₇`, `e₇ ↦ e₅ + e₃`. As a matrix over
  `ℤ[i]` it is `[[1, 1], [i, −i]]`, of determinant `−2i`; two such blocks give `|−2i|⁴ = 16`.
- S43 wrote `w_M = −(a + ib) ∧ (a′ + ib′)` with `a = [E × 0] + [0 × E] − [Γ_i]`: the `Γ_i` is why `w_M` leaves `G`.

**What it means.**
1. `E_i⁴` lies in two families of Weil type for `ℚ(i)`. They are joined by an isogeny, and the Weil classes
   correspond under it up to the factor 4.
2. The image of `P ⊗ P` is exactly the space of classes that stay Hodge on the whole family (S43 stage 6, C).
   Markman's statement that his class "remains of Hodge-type" under every deformation (`[P]`) is this fact in our
   coordinates, at `n = 2`.
3. Markman's family passes through `E⁴` for every `E`, and there its Weil classes are built from curves that every
   `E⁴` has. S43's family passes through `E_i⁴` only with the help of `Γ_i`. The first is the natural special locus.
4. Stage 6 is complete: the pure spinors, the action of `K`, the Weil classes as `Re, Im Ωⁿ/n!`, the Poincaré class
   as `[Δ] − [E × pt] − [pt × E]`, and `E_i⁴` against S43.

**Physical reading.** None new (links A12, A14).

**The tandem line.**
- *Twin (BSD).* Isogenous curves have the same `L`-function and rank, and the terms of the Birch and
  Swinnerton-Dyer formula change by factors tied to the degree of the isogeny (`[memory]`, Cassels); S35 met this
  for the 5-isogeny of 11a1. Here an isogeny of degree 16 carries one plane of Weil classes to another, with the
  factor 4.
- *Special point and transport.* `E_i⁴` is a special point of two families. The transport `c` is an isogeny: it moves
  classes between families at one point; it does not move along a family.
- *Four curves, Heegner points, the split.* `w_N` uses the axis curves and the diagonals: three of the four kinds of
  curve. `w_M` uses the fourth, `Γ_i`. `B` and `A` are block terms; `π = D₁₃ + D₂₄` is the cross term.
- *The landscape.* The field is `ℚ(i)`, the first of the class-number-one fields.

## Stage 6(d): the Weil classes of `X × X̂` are Hodge classes, for every `Z ∈ ℍ_n` (26 Nov 2026)

Added to the stage table from a parallel line of work, at the author's direction; found unstarted at stage 11 and
carried out here.

**Search first.**
- Ours: stage 2 (`bivec`, `map_bivec`, `curveClass_mem_hodge`, `siegelJ`); S47 (`hodgeSubalgebra`, `deligneCircle`);
  stage 6(b) (`etaMap`, `weil_top`, over a commutative ring containing `t`); `Siegel/ComplexStructure.lean`
  (`complexStructure_mul_self`, `transpose_mul_J_mul_complexStructure`).
- Mathlib: `Matrix.fromBlocks_multiply`, `fromBlocks_mulVec`, `fromBlocks_inj`, `SymplecticGroup.mem_iff`,
  `ExteriorAlgebra.map_comp_map`.

**Objects.**
- `X = ℂⁿ/(ℤⁿ + Zℤⁿ)`. `M = ℝ^{2n}`: its first homology with real coefficients, with the symplectic basis
  `a_k, b_k`. The **complex structure** `J` on `M` is the matrix of multiplication by `i` (`siegelJ Z`). It satisfies
  `J² = −1` and it preserves the symplectic form: `JᵀJ₀J = J₀` (the Riemann condition).
- `X̂`: the dual torus. Its first homology is the dual space `M*`, with the complex structure `−Jᵀ` (the inverse
  transpose of `J`): the one for which the pairing `M* × M → ℝ` is unchanged when the circle acts on both.
- `V = M* ⊕ M`: the first homology of `X × X̂`, of real dimension `4n`, with the complex structure
  `𝕁 = diag(−Jᵀ, J)` (`dualJ`).
- The **Deligne circle** of a complex structure: `h(θ) = cos θ + sin θ·𝕁`. A class in `Λ^*V` is a **Hodge class** when
  every `Λ(h(θ))` fixes it (S47's definition).
- The three classes of stage 6(a): `A = Σ_k x_{a_k} ∧ x_{b_k} ∈ Λ²M` (the polarisation of `X`),
  `B = Σ_k ∂_{a_k} ∧ ∂_{b_k} ∈ Λ²M*` (the dual polarisation), `π = Σ_j ∂_j ∧ x_j ∈ M* ⊗ M` (the class of the Poincaré
  bundle).
- `K = ℚ(√−d)`, and `η`, its action on `V`: `η(∂) = d·(∂ ⌟ Θ)`, `η(∂ ⌟ Θ) = −∂`.
- The **Weil classes**: the two parts `Re_m`, `Im_m` of `(B − dA + √−d·π)^m`. Stage 6(a) uses `m = n`, divided by `n!`.

**Maps.**
- The inclusions `M → V` and `M* → V`. Each commutes with the complex structures.
- `Λ(f)`, the map of exterior algebras induced by a linear map `f`.
- The recursion `Re_{m+1} = R·Re_m − d·π·Im_m`, `Im_{m+1} = R·Im_m + π·Re_m`, with `R = B − dA`.

**Result** `[Lean]`, `tau-track/TauTrack/WeilClasses/HodgeOnProduct.lean` (standard axioms, no `sorry`).
- `map_mem_hodgeSubalgebra`: **a linear map that commutes with the complex structures carries Hodge classes to Hodge
  classes.**
- `classPi_mem`: **`π` is a Hodge class of `X × X̂` whenever `J² = −1`.** No condition on the polarisation: `π` is stage
  2's curve class of the doubled space `M* ⊕ M`, and `𝕁` always preserves the canonical symplectic form of that
  space (`dualJ_symplectic`).
- `classA_mem`, `classB_mem`: **`A` and `B` are Hodge classes when `J` preserves the symplectic form.** They are the
  images of stage 2's class under the two inclusions.
- `weil_pow_eq`: `(R + t·P)^m = Re_m + t·Im_m` in any algebra over a ring containing `t`, with `d = −t²`.
- `weilClass_mem_siegel`: **both Weil classes are Hodge classes of `X × X̂`, for every `Z ∈ ℍ_n`, every `d` and every
  power `m`.**
- `etaMat_mul_self`: `η² = −d`. `etaMat_commute_iff`: **`η𝕁 = 𝕁η` iff `J` preserves the symplectic form.**

**Worked example** (`n = 1`, `E = E_i`, `J = (0 −1; 1 0)`).
- `−Jᵀ = J`, so the circle rotates the plane `⟨∂₁, ∂₂⟩` and the plane `⟨x₁, x₂⟩` by the same angle. With
  `c = cos θ`, `s = sin θ`:
  `π = ∂₁ ∧ x₁ + ∂₂ ∧ x₂ ↦ (c∂₁ + s∂₂) ∧ (cx₁ + sx₂) + (−s∂₁ + c∂₂) ∧ (−sx₁ + cx₂) = (c² + s²)·π = π`.
- `A = x₁ ∧ x₂ ↦ (c² + s²)·x₁ ∧ x₂ = A`, a rotation having determinant 1.
- `m = 1`: `Re₁ = B − dA` and `Im₁ = π`. On `E × E` these are `[E × pt] − d·[pt × E]` and `[Δ] − [E × pt] − [pt × E]`
  (stage 6(a), item 7).
- `m = 2`: `Re₂ = R² − d·π²` and `Im₂ = Rπ + πR = 2Rπ` (`weilRe_two`, `weilIm_two`): twice the entries of stage 6(a)'s
  table, which are divided by `2!`.

**What it means.**
1. It closes the item of stage 6(a): the script had no complex structure in it, so "of type `(n, n)`" was open.
2. Three classes, two reasons. `π` is Hodge for every complex structure on `M`: the pairing between a space and
   its dual does not depend on any choice. `A` and `B` are Hodge because `Θ` is a polarisation.
3. `etaMat_commute_iff` says the same about `K`: `ℚ(√−d)` acts on `X × X̂` by endomorphisms of its Hodge structure
   exactly because `Θ` is a polarisation. With the signature condition (the eigenvalues `√−d` and `−√−d` each
   occur `n` times on `H^{1,0}`; Markman, `[source, P]`, not in Lean) every `X × X̂` is of Weil type for every
   imaginary quadratic field.
4. On this locus the Weil classes are polynomials in three Hodge classes of degree 2, hence Lefschetz classes
   (stage 6(a)). Off it, "Hodge" is S47's `weilClasses_circle_iff` and "algebraic" is Markman's theorem (stage 13).
5. `map_mem_hodgeSubalgebra` is the general form of a transport already used case by case: inclusions here,
   isogenies in S47 stage 7(c).

**Physical reading (an analogy).** the unpublished notes on physical parallels, A14. On `T ⊕ T*` a complex structure `J` gives the
generalised complex structure `diag(J, −Jᵀ)`, and a symplectic form gives one that exchanges `T` and `T*`; here they
are `𝕁` and `η/√d`. A pair of commuting generalised complex structures with a positive product is a generalised
Kähler structure (Gualtieri, `[memory]`). `etaMat_commute_iff` is the commuting half, in Lean; positivity is not
checked.

**The tandem line.**
- *Twin (BSD).* Stage 1: at a CM point the curve has an extra endomorphism `√D`, and the Heegner point is what that
  endomorphism produces. Here `X × X̂` has the extra endomorphism `η = √−d` for every `d`, and the Weil classes are
  what it produces. In both, the special object is the one with more endomorphisms.
- *Special point and transport.* The special locus is `{X × X̂}`, of dimension `n(n + 1)/2` inside the Weil-type
  family of dimension `n²`. The transport inside this stage is `Λ(f)` for a complex-linear `f`; leaving the locus
  is stage 13.
- *Four curves, Heegner points, the split.* At `n = 1`, `A` and `B` are the two axis curves and `π` is the diagonal
  minus the axes. In the split, `A` and `B` are the diagonal blocks (`Λ²M`, `Λ²M*`) and `π` is the cross term
  (`M* ⊗ M`, the identity map of `M`). The cross term is Hodge with no condition; the blocks need the polarisation.
- *The landscape.* It does not enter.

## Stage 7(a): `η(z)²η(11z)² ≡ Δ(z) (mod 11)`, so `τ(n) ≡ a_n (mod 11)` (26 Nov 2026)

**Search first.**
- Ours: `LevelEleven/Integral.lean` (`Rep`: an integer power series represents a function on the unit disc;
  `eta11Series`; `eta11Form_coeff`), `LevelEleven/Basic.lean` (`newform11`), `RamanujanTau/Basic.lean` (`ramanujanTau`,
  defined from `Δ = (E₄³ − E₆²)/1728` through TauCeti's integrality theorem).
- Mathlib: `pentagonalSeries` (Euler's pentagonal number theorem), `ModularForm.discriminant_eq_q_prod`,
  `FiniteField.PowerSeries.expand_card`: `g(q^N) = g(q)^N` over a finite field with `N` elements. The stage-0 scan
  said no such lemma was found; that was wrong, and the scan row is corrected.
- TauCeti: `exists_discriminant_qExpansion_coeff_eq_intCast`.

**Objects.**
- `ℤ⟦q⟧`: power series with integer coefficients. `𝔽₁₁⟦q⟧`: the same with coefficients in the integers modulo 11.
- `P = ∏_{n ≥ 1} (1 − qⁿ)`: Euler's product (Mathlib's `pentagonalSeries`).
- `Δ = q·P²⁴ = Σ τ(n)qⁿ`: the discriminant, of weight 12 and level 1; `τ` is Ramanujan's function.
- `f = q·P(q)²·P(q¹¹)² = Σ a_n qⁿ`: the newform of weight 2 and level 11, the form of the elliptic curve 11a1
  (`newform11`; `a_p = p + 1 − #E(𝔽_p)` for `p ≠ 11`, `[memory]`).

**Maps.**
- **Reduction** `ℤ⟦q⟧ → 𝔽₁₁⟦q⟧`: reduce each coefficient modulo 11. A ring homomorphism.
- **Substitution** `g(q) ↦ g(q¹¹)` (`expand 11`).
- The **Frobenius** `g ↦ g¹¹` of `𝔽₁₁⟦q⟧`. It is additive, and it fixes the coefficients, so it equals the
  substitution: `g(q)¹¹ = g(q¹¹)`.
- The **`q`-expansion**: a modular form `↦` its power series in `q = e^{2πiz}`.

**Result** `[Lean]`, `tau-track/TauTrack/EtaQuotients/Congruence11.lean` (standard axioms, no `sorry`).
- `discriminant_coeff`, `ramanujanTau_eq_coeff`: **the `q`-expansion of `Δ` is the integer series `q·P²⁴`**, so `τ(n)` is
  its `n`-th coefficient.
- `map_deltaSeries`: **`q·P²⁴ = q·P²·P(q¹¹)²` in `𝔽₁₁⟦q⟧`.**
- `ramanujanTau_modEq_newform11`: **`τ(n) ≡ a_n (mod 11)` for every `n`.**

**Proof in one line.** In `𝔽₁₁⟦q⟧`: `P²⁴ = P²·(P¹¹)² = P²·P(q¹¹)²`.

**Worked example** `[script]`, `scripts/numerics/eta_congruence_11.py`.

| `n` | 2 | 3 | 5 | 7 | 11 |
|---|---|---|---|---|---|
| `τ(n)` | −24 | 252 | 4830 | −16744 | 534612 |
| `a_n` | −2 | −1 | 1 | −2 | 1 |
| `(τ(n) − a_n)/11` | −2 | 23 | 439 | −1522 | 48601 |

The congruence holds for all `n ≤ 3000` in the script and for all `n` in Lean. It fails modulo 121 already at `n = 2`.

**What it means.**
1. Modulo 11 the form of weight 12 and level 1 and the form of weight 2 and level 11 are the same series. Trading
   weight for level at the prime of the level is a general fact about forms modulo `p` (Serre, `[memory]`); here it
   is one line.
2. Since `a_p` counts points, `τ(p) ≡ p + 1 − #E(𝔽_p) (mod 11)` for the curve 11a1 and `p ≠ 11` (`[memory]` for the
   point count; the congruence is `[Lean]`). Ramanujan's function modulo 11 is read off an elliptic curve.
3. The landscape now has three congruences in Lean: `τ(n) ≡ σ₁₁(n) (mod 691)`, `a_n ≡ σ*(n) (mod 5)` (S35), and
   `τ(n) ≡ a_n (mod 11)`.
4. A by-product: `τ(n)` is tied to the product `q∏(1 − qⁿ)²⁴` in Lean. Before, it was known there only through `E₄`
   and `E₆`.

**Physical reading (an analogy).** `1/P²⁴` is the generating function of the states of 24 free oscillator towers (the
transverse modes of the bosonic string, `[memory]`). The identity `(1 − qⁿ)¹¹ ≡ 1 − q¹¹ⁿ` says that, counted modulo
11, eleven identical modes at level `n` behave like one mode at level `11n`.

**The tandem line.**
- *Twin (Hodge).* A statement that lives in the integral structure and disappears over `ℚ`. Its twins are S47's
  integral wall (which multiples of an integral Hodge class are algebraic) and the torsion extension of stage 5,
  trivial with rational morphisms.
- *Special point and transport.* The special point is the prime 11, the level. The transport is the Frobenius: it
  carries `q` to `q¹¹`, level 1 to level 11.
- *Four curves, Heegner points, the split.* `f` is the form of 11a1, the curve of the Heegner points of stage 1. So
  `τ(p)` modulo 11 counts points on the curve that carries them.
- *The landscape.* `τ`, 691 and the level-11 form, joined: see item 3.

## Stage 7(b): the function `(η(z)/η(11z))¹²`, with divisor `5(0) − 5(∞)` (26 Nov 2026)

**Search first.** Everything needed is ours, from S35 and S36: `LevelEleven/EtaSq.lean` (`etaSq = η²`, its multiplier
on `SL(2, ℤ)`), `LevelEleven/Invariance.lean` (`etaSq_smul`, `etaSqExp_conjScale`), `LevelEleven/QExpansion.lean`
(`tendsto_tprod_one_sub_pow`), `ElevenFunctionalEquation/Fricke.lean` (`etaSq_S_smul`, `div11`). Mathlib: `eta_ne_zero`.

**Objects.**
- `Γ₀(11)`: the matrices of `SL(2, ℤ)` whose lower-left entry is divisible by 11.
- The **modular curve** `X₀(11)`: the upper half-plane modulo `Γ₀(11)`, with two points added, the **cusps** `∞` and `0`.
  It is a curve of genus 1: the elliptic curve 11a1.
- `η(z) = q^{1/24}∏(1 − qⁿ)`, `q = e^{2πiz}`: Dedekind's eta function. It has no zero on the upper half-plane.
- `u(z) = (η(z)/η(11z))¹²`.
- The **divisor** of a function on a curve: the formal sum of its zeros and poles with their orders. A divisor of
  this kind is called **principal**, and two divisors that differ by one are **linearly equivalent**. The
  **Jacobian** of the curve is the group of divisors of degree 0 modulo the principal ones.
- The **cusp class** `(0) − (∞)`, a divisor of degree 0.

**Maps.**
- `γ ∈ Γ₀(11)` acts by `z ↦ (az + b)/(cz + d)`.
- The **Fricke involution** `z ↦ −1/(11z)`. It normalises `Γ₀(11)` and exchanges the two cusps.
- `q` is the coordinate of `X₀(11)` at the cusp `∞`.

**Result** `[Lean]`, `tau-track/TauTrack/EtaQuotients/Level11Function.lean` (standard axioms, no `sorry`).
- `etaQuot11_smul`: **`u(γz) = u(z)` for every `γ ∈ Γ₀(11)`.** So `u` is a function on `X₀(11)`.
- `etaQuot11_ne_zero`: `u` has no zero on the upper half-plane.
- `etaQuot11_mul_qParam`, `tendsto_etaQuot11_mul_qParam`: **`u·q⁵ = ∏((1 − qⁿ)/(1 − q¹¹ⁿ))¹²`, which tends to 1 at `∞`.**
  A pole of order 5 at `∞`.
- `etaQuot11_S_smul`: **`u(−1/(11z))·u(z) = 11⁶`.** So the pole of order 5 at `∞` is a zero of order 5 at `0`.

Read together (`[hand]`): **`div u = 5(0) − 5(∞)`**, an explicit linear equivalence `5(0) ~ 5(∞)`.

**Proof of the invariance.** `η²(γz)` and `η²(11γz)` pick up the same factor `cz + d` and two roots of unity `χ, χ′`.
S35 proved `χχ′ = 1`. So the quotient picks up `χ/χ′ = χ²`, and its 6th power `χ¹²` is 1.

**Worked example** `[script]`, `scripts/numerics/eta_quotient_11.py`.
- `q⁵u = 1 − 12q + 54q² − 88q³ − 99q⁴ + 540q⁵ − 418q⁶ − 648q⁷ + 594q⁸ + 836q⁹ + 1056q¹⁰ − 4092q¹¹ + ⋯`. Up to `q¹⁰` these
  are the coefficients of `∏(1 − qⁿ)¹²`; the level shows at `q¹¹`.
- `11⁶ = 1771561`. At the fixed point `z = i/√11` of the involution, `u² = 11⁶`, and `u = 11³ = 1331`.
- `u(γz) = u(z)` at three points for `γ = [[1, 0], [11, 1]], [[3, 1], [11, 4]], [[5, −1], [11, −2]], [[10, 1], [−11, −1]]`.

**What it means.**
1. An explicit relation between cycles: 5 times one point is equivalent to 5 times another, and the function that
   shows it is written down. On a curve the cycles are points, and this is the simplest explicit rational
   equivalence in the corpus.
2. So the cusp class has order dividing 5 in the Jacobian. S36 proved by periods that its order is exactly 5
   (`int_mul_mem_periodLattice11_iff`), and stage 5(a) restated that as an extension of order 5. `u` is the reason
   that 5 times the extension splits: a function, where stage 5(b) found only a rational shear.
3. `u` has degree 5 as a map `X₀(11) → ℙ¹`. The curve has genus 1, so no function of degree 1 exists; 5 is the order
   of the torsion point.
4. `u² = Δ(z)/Δ(11z)`: the discriminant against its translate to level 11.

**Physical reading.** None.

**The tandem line.**
- *Twin (Hodge).* Cohomology sees a cycle only up to homological equivalence, and `(0) − (∞)` is zero there. The
  finer relation, rational equivalence, is what the Abel–Jacobi map and the extension classes of stage 5 measure.
  The Hodge-side twin is S47's integral wall: which multiple of a class is algebraic. Here the multiple is 5.
- *Special point and transport.* The special points are the two cusps. The transport is the Fricke involution,
  which carries the behaviour at `∞` to `0`.
- *Four curves, Heegner points, the split.* The traces of the Heegner points of stage 1 are this torsion class
  (`(16, −61) = 2·(5, 5)`; in stage 5(a), `2a + b ≡ 1/5`).
- *The landscape.* The 5 is the 5 of S35's congruence `a_n ≡ σ*(n) (mod 5)`, the numerator of `(11 − 1)/12`
  (`[memory]`, Ogg, Mazur); the 11 is the level; `u²` is a quotient of two copies of `Δ`.

## Stage 8(a): Gross–Zagier on the four Heegner points of 11a1, numerically (26 Nov 2026)

**Objects.**
- `E` = 11a1, with its form `f = η(z)²η(11z)² = Σ a_n qⁿ`; `L(E, s) = Σ a_n n^{−s}`.
- `D ∈ {−7, −8, −19, −43}`, `K = ℚ(√D)`, and the Heegner point `P_D ∈ E(K)` of stage 1.
- The **quadratic twist** `E_D`: the curve `W_D : V² = U³ − 4DU² − 160D²U − 1264D³`. It becomes isomorphic to `E` over `K`.
  Its `L`-function is `L(E_D, s) = Σ a_n χ_D(n) n^{−s}`, with `χ_D` the quadratic character of `K`.
- `R_D ∈ E_D(ℚ)`: the rational point of stage 1, the image of `Q_D = P_D − c(P_D)`.
- `L(E/K, s) = L(E, s)·L(E_D, s)`. Here `L(E, 1) ≠ 0` and `L(E_D, 1) = 0` (the sign of `E_D` is `−1`), so
  `L′(E/K, 1) = L(E, 1)·L′(E_D, 1)`.
- The **canonical height** (Néron–Tate height) `ĥ`: `ĥ(P) = lim h(x(2ⁿP))/4ⁿ`, with `h(a/b) = log max(|a|, |b|)` for a
  fraction in lowest terms. It is a quadratic form: `ĥ(nP) = n²ĥ(P)`, and `ĥ(P) = 0` exactly for torsion points.
- The **Petersson norm** `(f, f) = ∫|f|² dx dy` over a fundamental domain of `Γ₀(11)`. By S36 (`[Lean]`,
  `peterssonInnerCosets_eta11Form`) it is the area of the period lattice: `(f, f) = Ω·Im ω₂/(4π²)`.

**Maps.**
- The twist isomorphism `E → E_D` over `K`. It preserves heights.
- The duplication `x(P) ↦ x(2P) = φ(x)/ψ(x)`, two polynomials of degrees 4 and 3.

**Result** `[script]`, `scripts/numerics/gross_zagier_11a.py` (mpmath, 45 digits).

**`L(E, 1)·L′(E_D, 1)·√|D| = 4π²·(f, f)·ĥ(R_D)`** for the four `D`, to 25 digits. Two other ways to write it:
- `L′(E/K, 1) = (8π²(f, f)/√|D|)·2ĥ(P_D)`, since `ĥ(P_D) = ĥ(Q_D)/4 = ĥ(R_D)/4`. This is the formula of Gross and Zagier
  with class number 1 (`[memory]` for the theorem; `2ĥ` is the height over `K`).
- **`L′(E_D, 1) = (5/2)·Ω_D·ĥ(R_D)`** with `Ω_D = 2·Im ω₂/√|D|`, using `L(E, 1) = Ω/5`.

**Worked example.** `(f, f) = 0.04690014787349518782…`, `L(E, 1) = 0.25384186085591068433…`.

| `D` | `R_D` | `ĥ(R_D)` | `L′(E_D, 1)` |
|---|---|---|---|
| −7 | `(36, 484)` | 0.44454458856795207865 | 1.22556687406888163007 |
| −8 | `(−28, 968)` | 0.73207637260037242777 | 1.88791354720393377512 |
| −19 | `(1065/4, 33517/8)` | 4.49027006690892100877 | 7.51391655667451381339 |
| −43 | `(769209/16, 675794317/64)` | 10.68151463756728330151 | 11.88144653556898546282 |

For `D = −7`: `0.253842 × 1.225567 × √7 = 0.823090`, and `4π² × 0.0469001 × 0.444545 = 0.823090`.

**How the height is computed.** `ĥ(R) = h(x(R)) + Σ_k 4^{−(k+1)}·(μ_∞(x(2^kR)) − log g_k)`.
- `μ_∞(x) = log max(|φ(x)|, |ψ(x)|) − 4·log max(|x|, 1)`: the real part, by iterating the duplication in floating point.
- `g_k`: the common factor cancelled in `φ/ψ`, a product of powers of the primes dividing `2Δ`. It is found by iterating
  modulo high powers of those primes.
- Checks: `ĥ(2R) = 4ĥ(R)` to `10⁻²⁸` with `2R` computed exactly; agreement with exact doubling six times.

**What it means.**
1. The height of an explicit cycle, a point built from a CM point, equals the derivative of an `L`-function times
   the Petersson norm. Each ingredient is ours: the points (stage 1), `(f, f)` as an area (S36, `[Lean]`), the
   `L`-values (script).
2. `L′(E_D, 1) ≠ 0` and the point has infinite order: the analytic and the arithmetic statement, side by side. The
   second is `[Lean]` (stage 1(c)).
3. The 5 again: `L′(E_D, 1) = (5/2)·Ω_D·ĥ(R_D)`, and 5 is `Ω/L(E, 1)`, the order of the torsion point.
4. In the Birch and Swinnerton-Dyer formula for `E_D` the same quantity is `Ω·Reg·#Ш·∏c_p/#tors²`. So `5/2` is that
   product of integers divided by the square of the index of `R_D` in `E_D(ℚ)` (`[hand]`; not computed here).

**Physical reading (an analogy).** The local parts of a canonical height are Green's functions on the curve: the
height of a point is the energy of a configuration of charges, one at the point and one at the origin (`[memory]`,
Néron, Arakelov). The archimedean part `μ_∞` is the term a physicist would call the electrostatic energy on the
complex torus.

**The tandem line.**
- *Twin (Hodge).* An intersection number of two algebraic cycles (stage 4: `Δ · T_n`) pairs cycles through their
  classes. A height pairs cycles whose classes are zero. Beilinson and Bloch conjecture that heights of such cycles
  give derivatives of `L`-functions in every dimension (`[memory]`); Gross–Zagier is the case of points on a curve.
- *Special point and transport.* The CM point `τ_D`, carried to `E` by the modular parametrisation.
- *Four curves, Heegner points, the split.* `P_D` splits into its trace, a torsion point that the height does not
  see, and its minus part `R_D`, which carries all of the height.
- *The landscape.* `(f, f)` is the Petersson norm of the level-11 form; `L(f, 1) = Ω/5` is the cusp class of stage 5.

## Stage 8(b): Heegner points on 37a1 as multiples of `(0, 0)` (26 Nov 2026)

**Objects.**
- `E` = 37a1: `y² + y = x³ − x`. Its group of rational points is infinite cyclic, generated by `P₀ = (0, 0)` (`[S]`).
- Its newform `f = Σ a_n qⁿ` of level 37, with `a_p = p + 1 − #E(𝔽_p)`. The sign of its functional equation is `−1`, so
  `L(E, 1) = 0`.
- The lattice `Λ_E = ℤω₁ + ℤω₂` of the curve, `ω₁ = 2.99345864623196…` real and `ω₂ = 2.45138938198679…·i`.
- `d > 0` with `−d` a square modulo 148: 37 splits or ramifies in `ℚ(√−d)`. There are 38 such `d ≤ 150`.
- The **Heegner points** of discriminant `−d`: `τ = (−b + √−d)/(2a)` for the forms `[a, b, c]` of discriminant `−d` with
  `37 | a` and `b ≡ β (mod 74)`, one for each class of forms; `β` is a fixed square root of `−d` modulo 148.
- `b_prim(d)` and `b(d)`: integers, defined under Result.
- The quadratic twist `E_{−d}` and its `L`-function, as in stage 8(a).

**Maps.**
- The **modular parametrisation** `φ : X₀(37) → E`, `φ(τ) = Σ (a_n/n)qⁿ` followed by `z ↦ (℘(z), (℘′(z) − 1)/2)`. It has
  degree 2: it is the quotient of `X₀(37)` by the involution `w₃₇ : τ ↦ −1/(37τ)` (`[S]` for the degree).
- The class group of discriminant `−d` permutes the Heegner points; summing over it gives a point fixed by it.

**Result** `[script]`, `scripts/numerics/heegner_37a.py` (mpmath, 34 digits).
- A. The periods of `f` along eight elements of `Γ₀(37)` lie in `Λ_E` and generate it.
- B. For each of the 38 `d`: the sum of `φ(τ_j)` over the classes of primitive forms equals `u·b_prim(d)·P₀` for an integer
  `b_prim(d)` (`u = 3, 2` for `d = 3, 4`, else 1). The two choices `±β` give the same point. Then
  **`b(d) = Σ_{c² | d} b_prim(d/c²)`, halved when `37 | d`.**
- C. **Zagier's values are recovered**: `b(67) = 6`, `b(83) = −1`, `b(148) = −3`, with the sign fixed by `b(3) = 1`.
- D. **The Hecke relation of weight 3/2**: `b(p²n) = (a_p − χ_{−n}(p))·b(n) − p·b(n/p²)` for `p = 2, 3`, in all 15 cases
  with `p²n ≤ 150`.
- E. `L′(E, 1) = 2ω₁·ĥ(P₀)`, to 20 digits: the Birch and Swinnerton-Dyer formula for 37a1 with `Ш = 1`.
- F. **`L′(E, 1)·L(E_{−d}, 1)·√d = 4·ω₁|ω₂|·b(d)²·ĥ(P₀)`** for the 20 fundamental `−d ≤ 150` prime to 37, to 15 digits; and
  `L(E_{−d}, 1) = 0` to 18 digits when `b(d) = 0`.

**Worked example.** The table of `b(d)`:

| `d` | 3 | 4 | 7 | 11 | 12 | 16 | 27 | 28 | 36 | 40 | 44 | 47 | 48 | 63 | 64 | 67 | 71 | 75 | 83 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `b(d)` | 1 | 1 | −1 | 1 | −1 | −2 | −3 | 3 | −2 | 2 | −1 | −1 | 0 | 2 | 2 | 6 | 1 | −1 | −1 |

| `d` | 84 | 95 | 99 | 100 | 104 | 107 | 108 | 111 | 112 | 115 | 120 | 123 | 127 | 132 | 136 | 139 | 144 | 147 | 148 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `b(d)` | −1 | 0 | −4 | −3 | 0 | 0 | 3 | 1 | −4 | −6 | −2 | 3 | 1 | 3 | 4 | 0 | 4 | −2 | −3 |

- `ĥ(P₀) = 0.05111140823996884023…`, `L′(E, 1) = 0.30599977383405230182…`, and `2ω₁ĥ(P₀)` is the same number.
- `d = 12`: the primitive forms give `−2·P₀`; the imprimitive form `2·[1, 1, 1]` adds `b(3) = 1`; so `b(12) = −1`. The
  Hecke relation says `b(12) = (a₂ − χ₋₃(2))·b(3) = (−2 + 1)·1 = −1`.
- `d = 67` (class number 1): the single Heegner point maps to `6·P₀ = (6, 14)`.

**What it means.**
1. The Heegner points for all `d` lie on one line, `ℤ·P₀`, and their positions `b(d)` satisfy the relations of the
   coefficients of a modular form of weight 3/2. This is the statement of Gross, Kohnen and Zagier, seen in numbers;
   their theorem and Zagier's `b(d) = c(d)` are `[source]`.
2. `b(d)² ∝ √d·L(E_{−d}, 1)`: the square of the position of a point is a central `L`-value. The point is zero exactly
   when the `L`-value is.
3. The identity of stage 8(a) in the form that holds for both curves: `L′(E/K, 1)·√|D|·u² = 4·Area(ℂ/Λ_E)·ĥ(P_K)`.
4. The form `g` itself is not built here. Sheet CS4 names the objects.

**Physical reading.** None.

**The tandem line.**
- *Twin (Hodge).* Stage 4: the classes of the isogeny cycles `T_n`, generated by a theta series with values in `Λ²H₁`.
  Here the cycles are points, indexed by `d`, and their generating series `Σ b(d)q^d·P₀` is a form of weight 3/2 with
  values in `E(ℚ) ⊗ ℚ`. Kudla's programme treats both as one statement (`[memory]`).
- *Special point and transport.* CM points of every discriminant, carried by `φ`. The class group averages them
  into a rational point.
- *Four curves, Heegner points, the split.* On 11a1 (rank 0) a Heegner point split into a torsion trace and a minus
  part on the twist. On 37a1 (rank 1) the roles are exchanged: the trace is the point `b(d)·P₀` of infinite order, and
  the twist carries the `L`-value.
- *The landscape.* S47 stage 9(c) compared Cohen's `H(r, N)`, coefficients of a form of half-integral weight, with
  `L`-values. This is the same comparison one weight lower, with points in place of numbers.

## Stage 8(c)(i): geodesic periods on `X₀(11)`, the real-quadratic twin (26 Nov 2026)

The script was written in a parallel line of work, on the author's question about Ramanujan, secants and geodesics,
and was added at the author's direction (stage row 8(c)). This entry records it. The lead "The geodesic twin" above
has the notes of that work.

**Objects.**
- `f = η(z)²η(11z)²` and its period lattice `Λ = ℤΩ + ℤω₂` (`Ω = 5L(f, 1)`, `ω₂ = Ω/2 + 1.4588…i`).
- `D > 0`, a fundamental discriminant in which 11 splits, and `K = ℚ(√D)`, a **real** quadratic field.
- An indefinite form `Q = [11, b, c]` with `b² − 44c = D`. It has two real roots. The semicircle in the upper
  half-plane that joins them is a **geodesic** (a straight line of hyperbolic geometry).
- The **automorph** `γ_Q ∈ Γ₀(11)`: the matrix built from the least solution `(t, u)` of Pell's equation
  `t² − Du² = 4`. It maps the semicircle to itself, sliding every point along it by the same distance. So the image
  of the semicircle in `X₀(11)` closes up: a **closed geodesic**.
- **Narrow classes.** For these `D` the class number is 1. If the fundamental unit has norm `−1` there is one closed
  geodesic; if it has norm `+1` there are two, from `Q` and `Q′ = [−11, b, −c]`.
- The twist `E_D` of 11a1, with `L(E_D, s) = L(f ⊗ χ_D, s)`. Its sign is `+1`, so `L(E_D, 1)` can be non-zero.

**Maps.**
- The **period map** `Γ₀(11) → Λ`, `γ ↦ φ(γτ) − φ(τ) = 2πi∫_τ^{γτ} f dz`. It does not depend on `τ` and is a homomorphism
  (`[Lean]`: `period11`, `period11_mul`). It is the map `p : H → L` of stage 5(a), with `H = H₁(X₀(11), ℤ)`.
- `Q ↦ p(Q) = p(γ_Q)`: the integral of `f` once round the closed geodesic. It pairs the homology class of the geodesic
  with `f`.
- The class sum `P_D`: `p(Q)`, or `p(Q) + p(Q′)`.

**Result** `[script]`, `scripts/numerics/geodesic_periods_11a.py` (mpmath, 30 digits), for
`D = 5, 12, 37, 53, 56, 69, 92, 93, 133, 141, 152, 188, 213`:
- `p(Q) = mΩ + nω₂` with integers `m, n`.
- Unit of norm `−1`: `p(Q)` is real. Norm `+1`: `p(Q′)` is the complex conjugate of `p(Q)`.
- `P_D` is an integer multiple of `Ω`, and **`P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)`**. With `L(f, 1) = Ω/5`:
  **`L(E_D, 1)·√D/Ω = 5·(P_D/Ω)²`**, to `10⁻¹¹` (the errors found are below `1.1 × 10⁻¹²`).

Also in the script, from the same question: `Σ_n sech(πn) = θ(e^{−π})² = √2·ϖ/π = 1.18034059901609…` (25 digits), and
the secant Dirichlet series `Σ sec(πn√r)/n²` at `r = 2, 6` against `−π²/3`, `2π²/3` (to `10⁻⁴`; `[memory]` for the
values).

**Worked example.**

| `D` | 5 | 12 | 37 | 53 | 56 | 69 | 92 | 93 | 133 | 141 | 152 | 188 | 213 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `P_D/Ω` | 1 | 1 | 1 | 2 | −2 | 3 | 1 | −1 | 2 | −2 | 2 | 2 | 1 |
| `L(E_D, 1)√D/Ω` | 5 | 5 | 5 | 20 | 20 | 45 | 5 | 5 | 20 | 20 | 20 | 20 | 5 |

- `D = 5`: `Q = [11, 7, 1]`, with roots `(−7 ± √5)/22`. Pell: `3² − 5·1² = 4`. `γ_Q = [[−2, −1], [11, 5]]`, of trace 3.
  `p(Q) = Ω`: the closed geodesic is the real cycle of the torus `ℂ/Λ`.
- `D = 69`: `p(Q) = 2Ω − ω₂`, `p(Q′) = 2Ω − ω̄₂`, and `P_D = 4Ω − 2·Re ω₂ = 3Ω`.

**What it means.**
1. For `D > 0` the explicit cycle is a closed curve on `X₀(11)`, not a point. Its period is a vector of the lattice,
   with integer coordinates. It is an explicit element of `H₁`, the lattice of stage 5.
2. The square of that integer is a central `L`-value. For `D < 0` (stage 8(a)) the height of a point was a derivative
   `L′`; for `D > 0` the square of a period is a value `L`.
3. The same 5 appears: `L(E_D, 1)·√D/Ω = 5·(integer)²`.
4. The theorem behind the law (Waldspurger; Popa) is `[memory]`.

**Physical reading (an analogy).** Closed geodesics on a hyperbolic surface are the periodic orbits of a free
particle on it, and Selberg's trace formula relates their lengths to the spectrum of the Laplacian (`[memory]`). The
length of the geodesic of `Q` is `2·log((t + u√D)/2)`. S45 worked with the shortest closed geodesic (the systole) and
the same Laplacian.

**The tandem line.**
- *Twin.* The Heegner point of stages 1 and 8(a): `D < 0`, a CM point, a point of `E(K)`, `L′`, an extension class.
  Here: `D > 0`, a closed geodesic, a period in `Λ`, `L`, a class in `H₁`. On the Hodge side the twin of a period is the
  pairing of a homology class with a differential form: the definition of the Hodge structure itself.
- *Special point and transport.* The real quadratic irrationals, roots of `Q`; the same map `φ`.
- *Four curves, Heegner points, the split.* For a unit of norm `+1` the two geodesics have conjugate periods. Their
  sum is real, as the trace of a Heegner point was rational; their difference is a multiple of `Im ω₂`.
- *The landscape.* `θ²`, the generating series of `r₂` in stage 4, is `Σ sech`: Ramanujan's side of the author's question.

## Stage 8(c)(ii): the geodesic of discriminant 5 in Lean, with the law (26 Nov 2026)

**Search first.** Everything is in S36 (`TauTrack/Manin/`):
- `Level11.lean`: `period11 γ = ∫_{i∞}^{γ(i∞)} f`, a homomorphism on `Γ₀(11)` (`period11_mul`); `γ₀ = (6 1; 11 2)` with
  `period11 γ₀ = 5·I₀` (`five_mul_cuspIntegral`); `I₀ = L(f, 1)/(−2πi)` (`cuspIntegral_zero_infty_eq_L`).
- `Level11Order.lean`: the Manin symbols `x j` and their table `x_values`; `sym_eq_of_dvd_sub` (the symbol of a matrix
  from its bottom row).
- `Level11Twist.lean`: the Birch–Manin formula `gaussSum_mul_twistL_eq`; `Level11TwistThree.lean`: the twist by the
  character mod 3, the template followed here.

**Objects.**
- `f = η(z)²η(11z)²`, and `I₀ = ∫₀^{i∞} f(z) dz`. `L(f, 1) = −2πi·I₀`. `w = x 3`, the second generator of the period lattice.
- `Q = [11, 7, 1]`, the form `11x² + 7xy + y²` of discriminant 5, and its automorph `γ = (−2 −1; 11 5) ∈ Γ₀(11)`.
- The cusps `a/5`, `a = 1, …, 4`.
- `χ`: the quadratic character modulo 5 (`χ(1) = χ(4) = 1`, `χ(2) = χ(3) = −1`); in Lean, any character `ψ` mod 5 with
  `ψ(2) = −1`. Its **Gauss sum** `g(χ) = Σ_a χ(a)e^{2πia/5}`; `|g(χ)| = √5`.
- The twist `f ⊗ χ = Σ χ(n)a_n qⁿ` and `L(f ⊗ χ, 1)` (`twistL`; it is the `L`-function of the curve `E₅`).

**Maps.**
- `period11 : Γ₀(11) → ℂ`, the period map of stage 5(a), in the normalisation without `2πi`.
- A **Manin symbol**: the integral of `f` along the geodesic from `M·0` to `M·∞` for `M ∈ SL(2, ℤ)`. It depends only on
  the bottom row of `M` modulo 11, and there are twelve values `x 0, …, x 10, x ∞`.
- Birch–Manin: `g(χ)·L(f ⊗ χ, 1) = 2πi·Σ_a χ(a)·∫₀^{a/5} f`.

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/GeodesicFive.lean` (standard axioms, no `sorry`).
- `geodesicFive_form`, `geodesicFive_fixed`, `geodesicFive_roots`: `γ` preserves `Q`; its fixed points are the roots of
  `Q`, the numbers with `(22z + 7)² = 5`.
- `period11_geodesicFive`: **the period of `f` along `γ` is `−5·I₀`.**
- `two_pi_I_mul_period11_geodesicFive`: **`2πi·period = 5·L(f, 1)`**, which is the real period `Ω`.
- `cuspIntegral_zero_one_fifth` and three more: `∫₀^{a/5} f = −5I₀, 10I₀ + w, 5I₀ − w, −5I₀` for `a = 1, 2, 3, 4`.
- `gaussSum_mul_twistL_five_eq_L`: **`g(χ)·L(f ⊗ χ, 1) = 25·L(f, 1)`.**
- `geodesicFive_law`: **`(2πi·period)² = L(f, 1)·g(χ)·L(f ⊗ χ, 1)`.** With `g(χ) = √5` this is the law
  `P₅² = √5·L(f, 1)·L(f ⊗ χ₅, 1)` that the script tests.

**Proof.**
- The period. `γ(∞) = −2/11`, and `γ₀⁻¹ = (2 −1; −11 6)` has the same cusp. So `period11 γ = period11 γ₀⁻¹ = −period11 γ₀
  = −5I₀`.
- The four cusps, by paths through cusps joined by matrices of `SL(2, ℤ)`:
  `0 → 1/5`; `0 → 1/2 → 2/5`; `0 → 1/2 → 3/5`; `0 → 1 → 4/5`. Each step is a Manin symbol, read from `x_values`.
- The sum: `(−5I₀) − (10I₀ + w) − (5I₀ − w) + (−5I₀) = −25I₀`. The complex period `w` cancels.
- The law: `(5L)² = L·25L`.

**Worked example** (numbers `[script]`, `geodesic_periods_11a.py`, `gross_zagier_11a.py`). `L(f, 1) = 0.25384186…`,
`Ω = 5L(f, 1) = 1.26920930…`. The period of the geodesic is `Ω`. `g(χ)·L(f ⊗ χ, 1) = 25·L(f, 1) = 6.34604652…`, so
`L(E₅, 1) = 6.34604652…/√5 = 2.83803828…`, and `L(E₅, 1)·√5/Ω = 5`, the first column of the table of stage 8(c)(i).

**What it means.**
1. One case of the law of stage 8(c)(i) is a theorem in Lean, with no numerical input.
2. The proof shows why the square appears at `D = 5`: the geodesic's period is `5L(f, 1)`, and the twisted value is
   `25L(f, 1)/g(χ)`. Both come from the same lattice vector `5I₀`.
3. The method is finite for each `D`: a matrix, a few Manin symbols, one sum. It does not give the law for all `D`.

**Physical reading.** As in stage 8(c)(i).

**The tandem line.**
- *Twin.* Stage 1(b, c) put the Heegner points of four imaginary fields into Lean. This puts the geodesic of one
  real field there, with its `L`-value. On the Hodge side the twin is stage 2: a class given explicitly and its
  pairing computed.
- *Special point and transport.* The cusp `−2/11`, shared by `γ` and `γ₀⁻¹`: the period of a closed geodesic is a sum
  of integrals between cusps (a modular symbol).
- *Four curves, Heegner points, the split.* The real loop `5I₀` carries everything here; the complex period `w`
  cancels in the sum over `a`. An even character sees the real part of the lattice (S35(i) said the same for odd
  characters and the other part).
- *The landscape.* The 5 of the level-11 form again: `period11 γ₀ = 5I₀` was Manin's relation at `p = 2`,
  `1 + 2 − a₂ = 5`.

## Stage 9: the Tate parameter as an extension class (26 Nov 2026)

**Search first.**
- Ours: stage 5 (`MixedHodge/PointExtension.lean`: `exists_isExtIso_iff`, `shear`; `MixedHodge/Extension.lean`: `extension`,
  `shearC_map_F_iff`, `tateMHS`); S47 `CyclesOnTori/Degenerations.lean` (`N² = 0`, `N : Gr₂ ≅ Gr₀` over a field).
- TauCeti: `EllipticCurve/TateCurve/` (the Tate curve over `ℤ⟦q⟧`, `Δ = q·(unit)`, `j = 1/q + 744 + ⋯`, a
  uniformisation); `TateAlgorithm/WorkedExamples.lean` (`tateLocalIndex_curve11a2_11`: local index 5, type `I₅`);
  `WorkedExamples.lean` (`Δ_curve11a2 : Δ = −11⁵`). No extension classes; no monodromy of the Tate curve.
- Mathlib: `Complex.exp_eq_exp_iff_exists_int`, `Int.index_zmultiples`.

**Objects.**
- **Tate's form of an elliptic curve**: `ℂ^×/q^ℤ` for `0 < |q| < 1`. With `q = e^{2πiτ}` it is the curve `ℂ/(ℤ + τℤ)`: the map
  `z ↦ e^{2πiz}` identifies them. `q` is the **Tate parameter** (the nome of the classical theory).
- Its `H₁`: the loop `a` round `0` in `ℂ^×` (the **vanishing cycle**: it shrinks as `q → 0`) and a path `b` from `1` to `q`.
- `ℤ(1)`: the Tate structure of weight `−2`. Here it is the lattice `ℤ·a`.
- `ℤ(0)`: weight 0. Here `ℤ·b`.
- The extension `E_ζ` of `ℤ(0)` by `ℤ(1)` (stage 5): the lattice `ℤ × ℤ` with period map `(k, n) ↦ k − n·ζ`, where
  `ζ = log q/(2πi)`. It has the same lattice and period map as `H₁` of the curve with `τ = ζ`; what differs is the
  weight filtration, which puts the vanishing cycle in weight `−2`.
- The **monodromy**: going once round `q = 0` changes `log q` by `2πi`, so `ζ ↦ ζ + 1`. If the family is parametrised
  by `t` with `q = tᵐ`, going once round `t = 0` gives `ζ ↦ ζ + m`.
- The **group of components** `Φ_p` of a curve over `ℚ_p` with bad reduction, and its order, the **Tamagawa number**
  `c_p`, a factor in the Birch and Swinnerton-Dyer formula.

**Maps.**
- `ζ ↦ q = e^{2πiζ}`, from `ℂ/ℤ` onto `ℂ^×`.
- The monodromy on the lattice: `T(h, n) = (h + m·n, n)`, the shear by `m` of stage 5. `N = T − 1`, `N(h, n) = (m·n, 0)`.
- `N` on graded pieces: `Gr₀ = ℤ → ℤ(1) = ℤ`, multiplication by `m`.

**Result** `[Lean]`, `tau-track/TauTrack/MixedHodge/TateParameter.lean` (standard axioms, no `sorry`).
- `exists_isExtIso_tate_iff`: **`E_ζ ≅ E_{ζ′}` iff `e^{2πiζ} = e^{2πiζ′}`.** With `exists_tateParam_eq` (every `q ≠ 0` occurs):
  `Ext¹(ℤ, ℤ(1)) = ℂ/ℤ = ℂ^×`, and the class is the Tate parameter.
- `tateExtension ζ`, `tateExtension_shear_iff`: the same on TauCeti's `MixedHodgeStructure` (weights `−2` and `0`): an
  integral shear respects the Hodge filtrations iff the parameters agree.
- `shear_eq_add_monoN`, `monoN_monoN`: **the monodromy is `1 + N` with `N² = 0`**, and it is the shear by `m`.
- `monodromy_isExtIso`, `tateParam_add_int`: **the monodromy is an isomorphism of extensions `E_ζ → E_{ζ+m}`, and `q` is
  unchanged.** `ζ = log q/(2πi)` is many-valued; the class `q` is not.
- `index_range_grN`: **on graded pieces `N` is multiplication by `m`; its cokernel has order `|m|`.**
- `level11_three_fives`: for 11a1 at the prime 11: `Δ = −11⁵`; the local index (type `I₅`) is 5; the cokernel of `N₅`
  has order 5.

**Worked example.**
- `E_i = ℂ/(ℤ + iℤ)`: `ζ = i`, `q = e^{−2π}`. The curve `ℂ/(ℤ + (i + 1)ℤ)` is the same curve, and `q` is the same number.
- 11a1 at `p = 11`: `c₄ = 496` and `Δ = −11⁵` (`[Lean]`, TauCeti), so `j = 496³/(−11⁵)` has `v₁₁(j) = −5`. For a Tate
  curve `j = 1/q + 744 + ⋯`, so `v₁₁(q) = 5` (`[hand]`). The monodromy is `N₅`, with cokernel `ℤ/5`; and `c₁₁ = 5`.

**What it means.**
1. The `q` of every `q`-expansion in the corpus is an extension class: the class of `ℤ(0)` by `ℤ(1)` at the cusp.
2. S47 stage 6 had `N : Gr₂ ≅ Gr₀` over a field. Over `ℤ` it is not an isomorphism: it is multiplication by `m`, and
   its cokernel is a finite group of order `m`. That finite group is what the integers add to the rational picture.
3. The link with `c_p = v_p(q)`: for a curve with split multiplicative reduction, `m = v_p(q)` and the cokernel is the
   group of components (`[source, S]`). At 11 for 11a1 the three numbers are 5, each `[Lean]`; the theorem that joins
   them is not.
4. The Birch and Swinnerton-Dyer formula for 11a1 reads `L(E, 1)/Ω = c₁₁·#Ш/#tors² = 5·1/25 = 1/5`. Two of the fives
   are now objects of this file and of stage 5(a): a cokernel of `N` and the order of an extension class. Stage 12
   states the formula.

**Physical reading (an analogy).** `ζ ↦ ζ + 1` is the transformation `T : τ ↦ τ + 1` of the modular group, a Dehn twist of
the torus along the vanishing cycle (`[memory]`). A partition function written in `q = e^{2πiτ}` is invariant under it
for the same reason the extension class is: it depends on the class, not on `τ`.

**The tandem line.**
- *Twin (Hodge).* S47 stage 6: which cycle classes survive a degeneration (those fixed by `1 + N`). Here the
  degenerating structure itself is classified, by `q`, and `N` is its monodromy.
- *Special point and transport.* The special point is the cusp `q = 0`. The transport is the monodromy round it.
- *Four curves, Heegner points, the split.* `N` is an off-diagonal block, from `Gr₀` to `ℤ(1)`: the extension lives in
  the cross term, as in stage 5(b). In S47's pinch of `E_i × E_i` the vanishing cycle was `e₂`, and the block curves
  survived.
- *The landscape.* `q` is the variable of `Δ = q∏(1 − qⁿ)²⁴` and of the level-11 form; the 5 of 11a1 appears a third
  time, as `v₁₁(q)`.

## Stage 10: `X₀(23)` inside its Jacobian, exactly (26 Nov 2026)

**Search first.**
- Ours: `scripts/numerics/level23_siegel.py` (S36(e)): the same symbols in floating point, the period matrix, the
  pairing as `6 ×` a unimodular form. `TauTrack/Manin/` has Manin symbols and the bilinear relation in Lean at level 11
  only. Stage 5(a): the cusp class at level 11, of order 5.
- TauCeti: modular symbols at level one only (`LevelOne/PeriodPolynomial`, `TraceFormula/HeckeSymbol`); a remark in
  `WeilDivisor/Degree/Image/Basic.lean` that no Néron–Severi construction is built.
- So the stage is a script, as planned: `scripts/numerics/x0_23_exact.py`, standard library, integers only, 0.1 s.

**Objects.**
- `X = X₀(23)`: the modular curve of level 23, a compact Riemann surface of genus 2 with two cusps, `0` and `∞`. Its
  holomorphic differentials are `f(z)dz` for `f ∈ S₂(Γ₀(23))`, with basis `f₁ = η(z)²η(23z)² = q² − 2q³ − q⁴ + ⋯` and
  `f₂ = η(z)η(23z)·θ_Q(z) = q + q² − 3q³ − ⋯`, `Q = x² + xy + 6y²`. An equation (`[memory]`, checked in assert J):
  `y² = (x³ − x + 1)(x³ − 8x² + 3x − 7)`.
- `H¹ = H¹(X, ℤ)`: a lattice of rank 4, with the cup product `θ`, alternating and unimodular.
- `J = J₀(23)`, the **Jacobian** of `X`: the complex torus (differentials)\* / `H₁(X, ℤ)`, of dimension 2. `H₁(J) = H₁(X)`.
- The **Abel–Jacobi map** `X → J`, `x ↦ ∫_∞^x`. It embeds the curve in its Jacobian. In genus 2 the image is a divisor,
  the **theta divisor**, and its class is `θ` (Riemann; Poincaré's formula of stage 2; `[memory]`).
- The **Néron–Severi group** `NS(J)`: curves on the surface `J` up to algebraic equivalence. By Lefschetz's theorem
  it is the group of integral alternating forms on the lattice that are invariant under the complex structure: the
  integral Hodge classes of degree 2. Its rank is the **Picard number**.
- **Manin symbols** (S36): the 24 points `x = (c : d)` of `ℙ¹(𝔽₂₃)`; `x` stands for the path `{g·0, g·∞}`, `g` a matrix
  with bottom row `(c, d)`.
- `M*`: the integer functions `v` on the 24 symbols with `v(x) + v(xS) = 0` and `v(x) + v(xR) + v(xR²) = 0`. It is the
  dual of the homology of `X` relative to the cusps.
- `δ ∈ M*`, `δ(c : d) = [c = 0] − [d = 0]`: the boundary of a path, as the coefficient of the cusp `∞`.
- `ℤ[φ]`, `φ = (1 + √5)/2`: the integers of `ℚ(√5)`. An abelian surface on which it acts has **real multiplication**.

**Maps.**
- `H¹ = M*/ℤδ`: functions modulo the boundary.
- The pairing `P(u, v) = Σ_x u(xR)v(x) − u(x)v(xR)` on `M*` (S36's formula for the Riemann bilinear relation), and
  `θ = P/6`.
- The Hecke operators on `M*`: `(T_p v)(x) = Σ v(x·m)` over Merel's matrices `m = (a b; c d)`, `ad − bc = p`,
  `a > b ≥ 0`, `d > c ≥ 0` (`[memory]`; checked against `q`-expansions in assert C).
- `a ↦ θ_a = θ(a·, ·)`, from `ℤ[T₂]` to alternating forms on `H¹`.
- The intersection number of two such forms: `(E · E′) = Pf(E + E′) − Pf(E) − Pf(E′)`, the Pfaffian normalised by
  `Pf(θ) = 1`. So `(E · E) = 2·Pf(E)`.
- Reduction modulo a prime `p ≠ 23`, and the Frobenius of `J` over `𝔽_p`, with characteristic polynomial
  `P_p(x) = (x² − a_p x + p)(x² − a_p′x + p)`, where `a_p, a_p′` are the two eigenvalues of `T_p` (Eichler–Shimura,
  `[memory]`). Write `t_p = a_p + a_p′`, `n_p = a_p a_p′`.

**Result** `[script]`, exact (asserts A–J).
1. **The lattice.** `M*` has rank 5. `δ ∈ M*`, and `δ` is in the radical of `P`. On `H¹` the form `P/6` is integral and
   unimodular.
2. **The Hecke action.** `T_p` preserves `M*`; `T_pδ = (p + 1)δ`; the `T_p` commute and are self-adjoint for `P`
   (`p = 2, 3, 5, 7`). On `S₂` (60 exact coefficients) the characteristic polynomial of `T_p` is `x² + x − 1`, `x² − 5`,
   `x² + 2x − 4`, `x² − 2x − 4`, and the same polynomial annihilates `T_p` on `H¹`.
   **`T₂² + T₂ − 1 = 0`: `J` has real multiplication by `ℤ[φ]`.** Also `T₃ = −1 − 2T₂`.
3. **The cusp class has order 11.** `(T₂² + T₂ − 1)v = n_v·δ` for every `v ∈ M*`. On `δ` it is `3² + 3 − 1 = 11`; on the
   rest of a basis `n_v = 1, 0, 3, −1`. So the part of the path `{0, ∞}` in `H₁(X, ℚ)` has denominator exactly 11.
4. **Two classes in `NS(J)`, carried by two curves.** `θ` and `θ_p = θ(T_p·, ·)` are integral alternating forms, with
   `θ·θ = 2`, `θ·θ_p = t_p`, `θ_p·θ_p = 2n_p`. For `p = 2` the Gram matrix is `[[2, −1], [−1, −2]]`, of determinant `−5`.
   `T₂` has norm `−1`, so it is an automorphism of `J`. `θ(T₂·, T₂·) = θ − θ₂`: this is the class of `T₂⁻¹(X)`, a
   second copy of the curve inside `J`. The two copies have Gram matrix `[[2, 3], [3, 2]]`: each has self-intersection
   `2 = 2g − 2`, and they meet in 3 points, counted with multiplicity.
5. **No further classes.** For `p = 2, 5, 7`, with `α, β` roots of the two factors of `P_p`: `α^m + ᾱ^m ∉ ℚ` for
   `1 ≤ m ≤ 30`, so neither `α/β` nor `α/β̄` is a root of unity (a root of unity in a field of degree at most 8 has
   order at most 30). Exactly two of the six products of pairs of Frobenius eigenvalues are `p` times a root of unity.
   By Tate's theorem `J` mod `p` has Picard number 2 over `𝔽̄_p`, and the Picard number does not drop under
   reduction (both `[memory]`). So **`NS(J)` has rank 2, and `NS(J) = ℤθ ⊕ ℤθ₂`**: `−5` is squarefree, so this lattice
   has no larger integral lattice of the same rank around it.
6. **11 again.** `#J(𝔽_p) = P_p(1) = Nm(p + 1 − a_p) = 11, 11, 44, 44` for `p = 2, 3, 5, 7`; the gcd over `p = 3, 5, 7` is 11.
7. **`τ(n) ≡ c(n) (mod 23)`** for `n ≤ 400`, where `η(z)η(23z) = Σ c(n)qⁿ` is the form of weight one inside `f₂`
   (Wilton's congruence; the proof is the Frobenius argument of stage 7(a) with 23 for 11).
8. The equation `y² = (x³ − x + 1)(x³ − 8x² + 3x − 7)` has `p + 1 − t_p` points over `𝔽_p` for
   `p = 3, 5, 7, 11, 13, 17, 19, 29, 31, 37`: `4, 8, 6, 18, 8, 12, 24, 36, 32, 36`.

**Worked example.** In the script's basis `b₁, …, b₄` of `H¹`:

```
θ  = [[0, 1, −1, −1], [−1, 0, 1, 1], [1, −1, 0, −1], [1, −1, 1, 0]]        Pf = 1·(−1) − (−1)·1 + (−1)·1 = −1
T₂ = [[1, 2, 1, 1], [−1, −2, 0, −1], [1, 1, −1, 0], [0, −1, −1, 0]]       trace −2 = 2·t₂
θ₂ = [[0, −1, 2, 0], [1, 0, −2, −1], [−2, 2, 0, 1], [0, 1, −1, 0]]         Pf = (−1)·1 − 2·(−1) + 0·(−2) = 1
```

- Normalised by `Pf(θ)`: `θ₂·θ₂ = 2·(1/(−1)) = −2 = 2·Nm(T₂)`.
- The cusp: `(T₂² + T₂ − 1)b₃ = 3δ` and `(T₂² + T₂ − 1)δ = 11δ`, so `b₃ − (3/11)δ` is killed. The complement of `δ` that the
  Hecke operators preserve needs the denominator 11.
- `p = 2`: `P₂(x) = x⁴ + x³ + 3x² + 2x + 4`, `P₂(1) = 11`. Over `𝔽₂` the Jacobian has 11 points: the multiples of the
  cusp class.
- `p = 3`: `a₃ = ±√5`, `P₃(x) = x⁴ + x² + 9`, and the roots of the two factors are `α, ᾱ` and `−α, −ᾱ`. Then
  `α·(−ᾱ) = −3`: two more classes appear, defined over `𝔽₉`. Over `𝔽₉` the Frobenius polynomial is `(x² + x + 9)²`: the
  surface becomes isogenous to `E′ × E′` for a curve `E′` with 11 points over `𝔽₉`, and the Picard number is 4
  (`[hand]`, with Tate's theorems).

**What it means.**
1. One matrix carries both sides. `T₂` satisfies `x² + x − 1` on `H¹`: this gives the second class and the second
   curve. On `δ` it is `3`, and `3² + 3 − 1 = 11`: this gives the torsion.
2. `NS(J) ≅ ℤ[φ]`, `a ↦ θ_a`, with `θ_a·θ_b = tr(a·b′)` (`b′` the conjugate) and `θ_a·θ_a = 2·Nm(a)`. The signature is
   `(1, 1)`, as the Hodge index theorem requires. The classes of self-intersection 2 are the `θ_u` with `u` a totally
   positive unit, `u = ε²`: the copies `ε⁻¹(X)` of the curve under the automorphisms of `J` (`[hand]`, from 4 and 5).
3. Every Hodge class of degree 2 on `J₀(23)` is an integer combination of two curves that can be named: `X` and
   `T₂⁻¹(X)`. That such classes are algebraic is Lefschetz's theorem; the script adds the two curves and that there
   are no other classes.
4. The order 11 is the numerator of `(23 − 1)/12` (Ogg, `[memory]`). At level 11 the order was 5, the numerator of
   `10/12` (stage 5(a), `[Lean]`). Torsion injects into `J(𝔽_p)` for odd `p ≠ 23` (`[memory]`), so by 6 the rational
   torsion of `J` is exactly this group of order 11 (`[hand]`).
5. The Birch and Swinnerton-Dyer formula for `J₀(23)` would read `L(J, 1)/Ω_J = c₂₃·#Ш/#tors² = 11·1/11² = 1/11`
   (`c₂₃ = 11`, rank 0, `Ш` trivial: `[memory]`; not computed here).
6. Modulo 3 the surface has more cycles than in characteristic 0. Tate classes of a special fibre need not lift,
   as Hodge classes of a special member of a family need not spread.

**Physical reading (an analogy).** `T₂` is a linear automorphism of the 4-torus `J` with eigenvalues `0.618…` and
`−1.618…`: it stretches one complex direction and shrinks the other. `T₂⁻² = T₂ + 2` satisfies `x² − 3x + 1`, the
characteristic polynomial of Arnold's cat map `(2 1; 1 1)`, the standard model of a chaotic map of a torus; on the
lattice `H¹ ≅ ℤ[φ]²` it is two copies of that map (`[hand]`). Quantised cat maps have Hecke operators of their own
(Kurlberg–Rudnick, `[memory]`). Here the cat map is a Hecke operator, and it is holomorphic.
the unpublished notes on physical parallels, A15.

**The tandem line.**
- *Twin (BSD).* The Hodge side is `NS(J)`, of rank 2, with its two curves. The side of Birch and Swinnerton-Dyer is the
  torsion class of order 11 and the counts `#J(𝔽_p) ≡ 0 (mod 11)`. Both come from `T₂`: its minimal polynomial, and the
  value of that polynomial at the Eisenstein eigenvalue 3.
- *Special point and transport.* The special points are the cusps: `∞` is the base of the Abel–Jacobi map and `0` is
  the point of order 11. The transport is the unit `T₂`, which carries the curve to its second copy; and Frobenius at
  `p = 2, 5, 7`, which bounds the classes from above.
- *Four curves, Heegner points, the split.* On `E_i × E_i` four curves span `NS`, of rank 4. `J₀(23)` is simple, and
  two curves span `NS`, of rank 2. Modulo 3 it becomes `E′ × E′` up to isogeny and the rank is 4 again: the four
  curves return in the special fibre. In the split, `J` has no blocks; the cross term is the endomorphism `T₂`,
  and `θ₂` is its class. Heegner points on `X₀(23)` were not computed (`D = −7` satisfies the Heegner condition:
  `−7 ≡ 4² mod 23`).
- *The landscape.* `f₁ = η(z)²η(23z)²` is the sibling of the level-11 form. `Δ ≡ η(z)η(23z) (mod 23)`, so `τ(p)` mod 23
  is read from a form of weight one. The Eisenstein primes so far: 691 at level 1 and weight 12; 5 at level 11; 11 at
  level 23.

## Stage 11(a): `θ^c/c!` is a primitive vector of the lattice `Λ^{2c}(ℤ^{2g})` (26 Nov 2026)

**Search first.**
- Ours: S46 `esymmF`, `pow_sum_eq_factorial_mul_esymm` (commutative rings); S47 `esymmClass`, `esymmF_mul_esymmF`,
  `curve_closure` (all in `Λ^*ℝ^{2g}`); stage 2 `esymmClass_mem_siegel`; stage 6(b) `wedgePair_commute`,
  `wedgePair_mul_self`; S43 `CyclesOnTori/NeronSeveriProduct.lean` (an integral `Λ²ℤ⁴` as `ℤ⁶`, for stage 11(b)).
- Mathlib: `CliffordAlgebra.contractLeft`, `contractLeft_ι_mul`, `ExteriorAlgebra.algebraMapInv`, `lift`;
  `Module.Basis.exteriorPower` (a basis of `Λⁿ` indexed by subsets, needing an order on the index set; not used:
  the contraction argument needs no ordering); `AddSubgroup.index_eq_natAbs_det` (for 11(b)).

**Objects.**
- The lattice `Λ = H₁(A, ℤ) = ℤ^{2g}` of a principally polarised abelian variety, with a symplectic basis
  `a₁, b₁, …, a_g, b_g`.
- The **integral exterior algebra** `Λ^*Λ` over `ℤ`. It is a free abelian group, and there is no division in it. S47
  and stage 2 worked in `Λ^*ℝ^{2g}`, where every non-zero class is a multiple of every other on its line.
  - Read on `H₁`, it is the homology ring `H_*(A, ℤ)` with the Pontryagin product; the class below is then the curve
    class `γ` of stage 2, and `γ^c/c!` is the class of `W_c` on a Jacobian.
  - Read on the dual lattice `H¹`, it is the cohomology ring with the cup product, and the class is the
    polarisation `θ`. The algebra is the same; Poincaré duality exchanges degree `c` with `g − c`. The entry writes `θ`.
- The pair classes `ν_k = a_k ∧ b_k`. They commute and have square zero. `θ = Σ ν_k`.
- The **divided power** `e_c = Σ_{|S| = c} ∏_{k ∈ S} ν_k`. It satisfies `θ^c = c!·e_c`, so `e_c = θ^c/c!`, and it has
  integer coefficients.
- A vector `v` of a lattice is **primitive** if `v = m·x` with `x` in the lattice forces `m = ±1`.
- The coordinate functionals `α_k, β_k` dual to `a_k, b_k`.
- The **contraction** (interior product) `δ ⌟ ·` by a functional `δ`: the map of degree `−1` with
  `δ ⌟ (v ∧ x) = δ(v)·x − v ∧ (δ ⌟ x)`.

**Maps.**
- `D_k = β_k ⌟ (α_k ⌟ ·)`, of degree `−2`.
- `φ = (degree 0 part) ∘ D_{k_c} ∘ ⋯ ∘ D_{k_1}`: a linear functional on the exterior algebra. It reads the coefficient
  of `ν_{k_1} ⋯ ν_{k_c}`.
- `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}`, the ring homomorphism that sends a lattice vector to itself.

**Result** `[Lean]`, `tau-track/TauTrack/WeilClasses/IntegralClasses.lean` (standard axioms, no `sorry`). The first part holds
over any commutative ring `R`, for vectors `a_k, b_k` with dual functionals (`DualFrame`).
- `sum_pow_eq_factorial_smul_divPowL`: **`(Σ ν_k)^m = m!·e_m`**, for commuting classes of square zero in any ring.
- `lower_divPowL`: **`D_k e_{m+1}(k :: l) = e_m(l)`**: `D_k` acts on these classes as `∂/∂ν_k`.
- `exists_dual_divPowL_eq_one`: **for `c ≤ g` there is a linear functional `φ` with `φ(e_c) = 1`.**
- `isUnit_of_divPowL_eq_smul`: **`e_c` is primitive.** Over `ℤ` (`latticeDivPow_primitive`): `e_c = m·x ⟹ m = ±1`.
- `latticeDivPow_saturated`: if `n·x = m·e_c` with `x` integral then `n ∣ m`. The rational line through `θ^c` meets
  the lattice in `ℤ·θ^c/c!`.
- `dvd_factorial_of_latticeTheta_pow`: **if `θ^c = m·x` then `m ∣ c!`.** `θ^c` is divisible by `c!` and by nothing more.
- `latticeToReal_divPow`: the ring map to `Λ^*ℝ^{2g}` sends `e_c` to S47's `esymmClass g c`.
- `latticeDivPow_hodge`: so **`θ^c/c!` is an integral Hodge class at every `Z ∈ ℍ_g`** (stage 2), and it is primitive.

**Worked example** (`g = 3`, `c = 2`).
- `e₂ = ν₁ν₂ + ν₁ν₃ + ν₂ν₃` and `θ² = 2e₂`.
- `D₁e₂ = ν₂ + ν₃` (the terms containing `ν₁`, with `ν₁` removed). `D₂(ν₂ + ν₃) = 1`. So `φ = D₂ ∘ D₁` has `φ(e₂) = 1`.
- If `e₂ = m·x` then `1 = m·φ(x)`, so `m = ±1`. If `θ² = m·x` then `2 = m·φ(x)`, so `m ∣ 2`: `θ²` is divisible by 2 and
  not by 4.
- In the top degree, `e₃ = ν₁ν₂ν₃` is the class of a point, and `θ³ = 6e₃`: the degree of `θ³` is `3! = 6`.

**What it means.**
1. Wall W4 listed primitivity of `θ^c/c!` as `[script]`, because our classes lived over `ℝ`. It is now `[Lean]`, in
   every dimension, with the lattice and the real classes joined by a ring map.
2. With Mattuck's theorem (`[memory]`) the integral Hodge classes of a very general principally polarised abelian
   variety are exactly `ℤ·θ^c/c!` in each degree. The integral Hodge question for such a variety is one question
   per degree: is this primitive vector algebraic?
3. S47's `curve_closure` produced `gcd(c!, m^k k!)·e_k` from a curve of class `m·γ`. That gcd is an index in the
   lattice `ℤ·e_k`, and it now means what it says: the number of the smallest algebraic multiple found, of a vector
   that cannot be divided.
4. `Σ_c e_c = ∏(1 + ν_k) = exp(θ)`, the pure spinor of stage 6(b) (`[hand]`). Each component of that spinor is a
   primitive integral class.

**Physical reading (an analogy).** Integral classes are the allowed values of a quantised flux, and a primitive
class is one flux quantum in its direction. For a line bundle with first Chern class `θ` the Chern character is
`exp(θ)`, whose components `θ^c/c!` are the charges of a brane wrapping the whole torus (`[memory]`): the `1/c!` does
not make them fractional, which is the statement `θ^c = c!·e_c`. the unpublished notes on physical parallels, A11.

**The tandem line.**
- *Twin (BSD).* A primitive vector is the lattice form of a generator of `E(ℚ)`. On 37a1 the Heegner construction
  gave `b(d)·P₀` with `P₀` the generator (stage 8(b)); here the construction `θ^c` gives `c!·e_c`. In both the
  natural construction lands on a multiple, and the question is whether the generator itself is reached.
- *Special point and transport.* No special point: these are the classes that are Hodge at every `Z`. The transport
  is the Deligne circle of `Z` acting on `Λ^*ℝ^{2g}`, which fixes the image of `e_c`.
- *Four curves, Heegner points, the split.* On `E_i × E_i`, `ν₁, ν₂` are the classes of `E × 0` and `0 × E`, `e₁ = θ`
  is their sum and `e₂` is the class of a point. `θ` and its divided powers are sums over the blocks: they are on
  the theta side of the split and contain no cross term.
- *The landscape.* `exp(θ)` is the pure spinor behind Markman's sheaves (stage 6); the level-11 form does not enter.

## Stage 11(b): S43's gap 64 as an index: `Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²` (26 Nov 2026)

**Search first.**
- Ours: S43 `CyclesOnTori/NeronSeveriProduct.lean` (`mem_hodgeClasses_N`, `perp_hodgeClasses_iff`, `tN₁`, `tN₂`, `wedgeZ_tN`, all on the
  integral lattice `ℤ⁶`); S47 `CyclesOnTori/Isogenies.lean` (`eight_mul_eight_eq_sixty_four`: the arithmetic `8·8 = (2·2)·4²`; the Gram matrices
  through the projection formula, over `ℝ`).
- Mathlib: `AddSubgroup.index_ker` (the index of a kernel is the size of the image),
  `QuotientAddGroup.quotientKerEquivOfSurjective`, `ZMod.intCast_zmod_eq_zero_iff_dvd`;
  `AddSubgroup.index_eq_natAbs_det` (index as a determinant of a basis; not needed).

**Objects.**
- `A = E_i × E_{Ni}`, with `H₁ = ℤ⁴`: `e₁, e₃` belong to the first factor and `e₂, e₄` to the second.
- `H²(A, ℤ) = Λ²ℤ⁴ = ℤ⁶`, with coordinates `x₁₂, x₁₃, x₁₄, x₃₄, x₂₄, x₂₃`, and the wedge pairing (the intersection form
  up to sign).
- The **Néron–Severi lattice** `NS`: the Hodge classes. In coordinates: `x₁₂ = N·x₃₄` and `x₂₃ = N·x₁₄`. Rank 4.
- The **transcendental lattice** `T`: the classes orthogonal to `NS`. It is `ℤt₁ ⊕ ℤt₂` with `t₁ = e₃₄ − N e₁₂`,
  `t₂ = e₁₄ − N e₂₃`, and Gram matrix `diag(2N, 2N)`. Rank 2.
- `NS ⊕ T`: a subgroup of `H²` of rank 6, so of finite index. The quotient `H²/(NS ⊕ T)` is the **glue group**
  (the discriminant group of `T`): it measures how far `H²` is from splitting into an algebraic and a transcendental
  part over `ℤ`.

**Maps.**
- The **glue map** `H² → ℤ/2N × ℤ/2N`, `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)`.
- The isogeny `E_i × E_{Ni} → E_i × E_i` of degree `N` (S47 stage 7(c)).

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/GlueIndex.lean` (standard axioms, no `sorry`), for every `N ≥ 1`.
- `mem_nsLattice_iff_hodge`, `mem_trLattice_iff_perp`: the two subgroups are S43's Hodge classes and their
  orthogonal complement.
- `nsLattice_inf_trLattice`: `NS ∩ T = 0`.
- `ker_glue`: **the kernel of the glue map is `NS ⊕ T`.** `glue_surjective`: it is onto.
- `glueEquiv`: **`H²/(NS ⊕ T) ≅ (ℤ/2N)²`.**
- `index_ns_sup_tr`: **`[H² : NS ⊕ T] = 4N²`.** `index_eq_disc`: it is the determinant of the Gram matrix of `T`.
- `index_eq_index_one_mul_sq`: the index at `N` is the index at `N = 1` times `N²`.
- `gap_sixty_four_index`: **64 at `N = 4`.** Also 16 at `N = 2` and 4 at `N = 1`.

**Worked example** (`N = 4`, the partner of the Fermat quartic).
- `n₁ = 4e₁₂ + e₃₄ ∈ NS` and `t₁ = e₃₄ − 4e₁₂ ∈ T`. Then `n₁ − t₁ = 8e₁₂` and `n₁ + t₁ = 2e₃₄`.
- The glue map sends `e₁₂` to `(1, 0)`, of order 8: `8e₁₂` lies in `NS ⊕ T` and no smaller multiple does.
  It sends `e₃₄` to `(4, 0)`, of order 2.
- So `e₁₂ = n₁/8 − t₁/8`: an integral class whose algebraic part `n₁/8` is not integral.
- The quotient is `(ℤ/8)²`, of order 64.

**What it means.**
1. S47 had the number as arithmetic, `8·8 = (2·2)·4²`. It is now an index of subgroups of `H²(A, ℤ)`, with the
   quotient group named.
2. `64 = 4·4²` in Lean: the 4 is the index for `E_i × E_i` (the group `(ℤ/2)²`), and `4² = N²` is the square of the
   degree of the isogeny.
3. Every integral class is `x = x_NS + x_T` with denominators dividing `2N`. The glue group records the
   denominators. It is not a failure of the Hodge conjecture: in degree 2 every integral Hodge class is algebraic
   (Lefschetz, `[source, S]`).
4. With 11(a): two statements about division in a lattice. `θ^c/c!` cannot be divided at all; `e₁₂` cannot be split
   into algebraic and transcendental parts, and `2N·e₁₂` can.

**Physical reading (an analogy).** the unpublished notes on physical parallels, A8: an isogeny is a quotient by a finite group of
translations, a free orbifold; it leaves the rational charges alone and changes the charge lattice by a finite
index. The glue group is where that shows.

**The tandem line.**
- *Twin (BSD).* The finite groups of the Birch and Swinnerton-Dyer formula (torsion, components, `Ш`) are invisible
  to rational data in the same way, and an isogeny moves them: the three curves of conductor 11 differ by
  isogenies of degree 5, and stage 9's cokernel of `N_m` has order `|m|`. Here the isogeny of degree `N` multiplies
  the glue by `N²`.
- *Special point and transport.* The special point is the CM point: the period of `T` is `[1 : i]` (S43,
  `omegaN_eq_T`). The transport is the isogeny of degree `N`.
- *Four curves, Heegner points, the split.* The glue map reads only the four cross coordinates `x₁₂, x₃₄, x₂₃, x₁₄`;
  the block classes `e₁₃, e₂₄` (the two factors) are in its kernel. The cross terms have rank 4: half is Hodge
  (`N e₁₂ + e₃₄`, `e₁₄ + N e₂₃`, the part that graphs of maps between the factors contribute) and half is `T`. The glue is the index of that splitting.
- *The landscape.* At `N = 4`, `T = diag(8, 8)` is the transcendental lattice of the Fermat quartic, whose point
  counts carry `η(4z)⁶` (S43).

## Stage 12(a): the Birch and Swinnerton-Dyer conjecture for 11a1, from six named inputs (26 Nov 2026)

Stages 12(b)–(d) later proved the torsion and Tamagawa inputs. `BSDInputs11` now has four fields; this entry
records the six of the day.

**Search first.**
- TauCeti:
  - `BirchSwinnertonDyer/Statement.lean`: `WeierstrassCurve.BirchSwinnertonDyer`, stated for every analytic
    continuation of the Dirichlet series of `E` to a connected open set containing `s = 1`;
  - `Quotient.lean`: `bsdQuotient = Ω·Reg·#Ш·∏c_p/#tors²`;
  - `NumberTheory/LSeries/Continuation.lean`, `EntireExtension.lean`: `IsContinuationOn`, `eqOn_of_subset`,
    `HasEntireExtension`;
  - `ModularForms/LFunction/Basic.lean`: the Dirichlet series of a cusp form is `ModularForm.L` on `Re s > k/2 + 1`;
  - `Regulator/Basic.lean`: the regulator is 1 in rank 0; `WorkedExamples.lean`: `curve11a2` (the LMFDB label of 11a1);
  - `Tamagawa/Product.lean` (no worked product), `Affine/Point/TorsionReduction.lean`,
    `TateAlgorithm/WorkedExamples.lean` (index 5 at 11).
- Mathlib: `ModularForm.L`, `CuspForm.differentiable_L`, `WeierstrassCurve.LFunction`.
- Ours: `newform11_spec`; `L_one_eq_two_pi_integral`, `L_one_pos` (`ElevenFunctionalEquation/CentralValue.lean`); S36
  `five_mul_L_eq`; S35 `int_mul_mem_periodLattice11_iff`; `ElevenFive/Torsion.lean` (a point of order 5).

**Objects.**
- `E`: the curve 11a1, `y² + y = x³ − x² − 10x − 20`, over `ℚ`.
- `E(ℚ)`: its group of rational points (the **Mordell–Weil group**). It is finitely generated: `ℤ^r ⊕` a finite
  group. `r` is the **rank**; the finite group is the **torsion subgroup**.
- The **`L`-series** `L(E, s) = Σ a_n n^{−s}`, built from the numbers of points modulo primes:
  `a_p = p + 1 − #E(𝔽_p)`. It converges for `Re s > 3/2`; the conjecture is about `s = 1`.
- A **continuation** of the series: an analytic function on a connected open set that agrees with the series where
  the series converges (TauCeti's `IsContinuationOn`).
- `f = η(z)²η(11z)² = Σ a_n(f)qⁿ`, the cusp form of level 11, and `L(f, s)`, an entire function (Mathlib's
  `ModularForm.L`).
- The **Birch–Swinnerton-Dyer quotient** `Ω·Reg·#Ш·∏c_p/#tors²`, with:
  - `Ω`, the **real period**: the integral of the invariant differential of the minimal equation over `E(ℝ)`;
  - `Reg`, the **regulator**: the determinant of the height pairing on a basis of `E(ℚ)` modulo torsion (1 in rank 0);
  - `Ш`, the **Shafarevich–Tate group**: the twisted forms of `E` that have a point over `ℝ` and over every `ℚ_p`,
    up to isomorphism;
  - `c_p`, the **Tamagawa number** at `p`: the number of components of the reduction at `p` that carry rational
    points (stage 9: at 11 it is 5, the cokernel of the monodromy).
- The **Manin constant** `c`: the modular parametrisation `φ : X₀(11) → E` pulls the invariant differential back to
  `c·2πi·f(z)dz`.

**Maps.**
- `F ↦ F(1)` and `F ↦` its order of vanishing at 1, for a continuation `F`.
- The comparison of two continuations on a common domain (the identity theorem).

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/Curve11.lean` (standard axioms, no `sorry`), conditional.
- `BSDInputs11`: the six inputs, as the fields of one structure (table below).
- `isContinuation_eqOn`: under modularity, **every continuation of `L(E, s)` agrees with `L(f, s)` on its domain.**
- `Lf_one_ne_zero`: `L(f, 1) ≠ 0`, unconditionally.
- `bsdQuotient_eq`: under the other five inputs, **the quotient is `Ω·1·1·5/5² = L(f, 1)`.**
- `birchSwinnertonDyer_11a1`: **the six inputs imply TauCeti's `WeierstrassCurve.BirchSwinnertonDyer` for 11a1**:
  for every continuation, the order of vanishing at 1 is the rank, and the leading coefficient is the quotient.

| Input | Statement in Lean | Behind it |
|---|---|---|
| modularity | `E.LFunction n = newform11 n` for all `n` | a theorem (Eichler, Shimura), `[memory]` |
| Manin constant 1 | `Ω(E) = 5·L(f, 1)` | `[memory]`; `5·L(f, 1)` is a period of `f` and no smaller multiple is, `[Lean]` (S35, S36) |
| rank 0 | `finrank ℤ E(ℚ) = 0` | `[memory]` |
| `Ш` trivial | `Nat.card Ш = 1` | `[memory]` |
| `∏c_p = 5` | `tamagawaProduct = 5` | **proved in stages 12(c), 12(d)**; no longer an input |
| `#tors = 5` | `Nat.card torsion = 5` | **proved in stage 12(b)**; no longer an input |

**Worked example** (the numbers; `[script]`, `geodesic_periods_11a.py`, `gross_zagier_11a.py`).
- `L(f, 1) = 0.25384186085591…` and `Ω = 5·L(f, 1) = 1.26920930427955…`.
- The quotient: `Ω·1·1·5/25 = Ω/5 = 0.25384186085591… = L(f, 1)`.
- The order of vanishing at 1 is 0, the rank.

**What it means.**
1. The statement is TauCeti's, unchanged. What Lean checks is the assembly: that any continuation is forced to be
   `L(f, s)`, that `L(f, 1) ≠ 0`, and the arithmetic `5/5²`.
2. Given the other inputs, the formula for 11a1 is the single equation `Ω(E) = 5·L(f, 1)`. The 5 on the right is the
   order of the cusp class (stage 5(a), `[Lean]`); the fives on the left are `c₁₁` (stage 9) and the torsion point,
   and `5·1/5² = 1/5`.
3. "Rank 0" is not independent of the rest: `L(E, 1) ≠ 0` implies rank 0 and `Ш` finite (Kolyvagin, with
   Gross–Zagier; `[memory]`). Lean has `L(f, 1) > 0`; the implication is not formalised here.
4. Two of the six inputs are finite computations (the Tamagawa product and the torsion order). They are inputs
   because they are not yet assembled here; the other four are theorems of a different order.

**The tandem line.**
- *Twin (Hodge).* S43's `HodgeConjectureFor` and stage 13: a library statement, named inputs, and a Lean assembly.
  The finite groups here (`Ш`, torsion, components) are the twins of the glue group and the primitive classes of
  stage 11: integral data that rational statements do not see.
- *Special point and transport.* The special point is the cusp `0` of `X₀(11)`: its image is the point of order 5,
  and `L(f, 1)` is the integral of `f` from `0` to `∞`. The transport is the modular parametrisation, which is the
  modularity input.
- *Four curves, Heegner points, the split.* In rank 0 the Heegner points must be torsion after the trace, and they
  are: the trace is `(16, −61) = 2·(5, 5)` (stage 1(a)). They have infinite order on the twists, where the rank is 1
  (stage 1(c)) and the formula is Gross–Zagier (stage 8(a)).
- *The landscape.* `f` is the level-11 form of the whole programme; `1 + p − a_p ≡ 0 (mod 5)` (S35) is the same 5.

## Stage 12(b): the rational torsion of 11a1 has order 5 (26 Nov 2026)

**Search first.**
- TauCeti: `Affine/Point/TorsionReduction.lean` (`card_torsion_dvd_card_reduction`: at good reduction with small
  ramification, the torsion order divides the number of points of the reduced curve); `IntegralReduction.lean`
  (`isElliptic_integralModel_baseChange`, `card_point_reduction_baseChange`: the reduced curve has as many points as
  the equation over `ZMod p`); `PointCount.lean`; the worked example
  `MordellWeil/WorkedExamples/X3SubXAddOne/Torsion.lean` (a torsion-free curve, by two primes), used as the template.
- Ours: `ElevenFive/Torsion.lean`: `P11 = (5, 5)` with `addOrderOf_P = 5`, on the same curve term
  (`E11 F = curve11a2.baseChange F`).

**Objects.**
- `E(ℚ)_tors`: the rational points of finite order.
- For a prime `p` not dividing `Δ = −11⁵`: the same equation over `𝔽_p` is an elliptic curve, and `E(𝔽_p)` is a finite
  group. `p` is a prime of **good reduction**.
- The kernel of reduction: the points whose `x`-coordinate has `p` in its denominator. They reduce to the point at
  infinity. This kernel is the **formal group** at `p`; it has no torsion when `p` is odd (and unramified).

**Maps.**
- **Reduction modulo `p`**, `E(ℚ) → E(𝔽_p)`: clear denominators and reduce the coordinates. It is a group
  homomorphism (TauCeti's `reductionHom`).

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/Torsion11.lean` (standard axioms, no `sorry`).
- `card_point_curve11a2_zmod_three`: **`#E(𝔽₃) = 5`** (counted by the kernel).
- `card_torsion_dvd_five`: reduction modulo 3 is injective on the torsion subgroup, so its order divides 5.
- `five_dvd_card_torsion`: `(5, 5)` has order 5 (S35), so 5 divides it.
- `card_torsion_curve11a2`: **`#E(ℚ)_tors = 5`.**
- `BSDInputs11` (stage 12(a)) loses its torsion field: `birchSwinnertonDyer_11a1` now has five inputs.

**Worked example** (`[script]`, `scripts/numerics/torsion_11a_mod3.py`, exact).
- Over `𝔽₃` the equation is `y² + y = x³ − x² − x + 1`. `x = 0`: no `y`. `x = 1`: `y = 0, 2`. `x = 2`: `y = 0, 2`. With
  the point at infinity: 5 points.
- So `a₃ = 3 + 1 − 5 = −1`, the coefficient of `q³` in `f = q − 2q² − q³ + ⋯`.
- The five torsion points `O, (5, 5), (16, −61), (16, 60), (5, −6)` reduce to `O, (2, 2), (1, 2), (1, 0), (2, 0)`:
  all of `E(𝔽₃)`, each once.
- `#E(𝔽_p) = 5, 5, 5, 10, 10, 20, 20, 25` for `p = 2, 3, 5, 7, 13, 17, 19, 23`: always a multiple of 5.

**What it means.**
1. One of the two finite computations of stage 12(a) is done. Of the five inputs that remain, four are theorems of
   a different order (modularity, the Manin constant, rank 0, `Ш`), and one is the Tamagawa product.
2. No general theorem on torsion (Mazur's) is used: one prime of good reduction and one point suffice.
3. `5 | #E(𝔽_p)` for every `p ≠ 11` was S35's congruence `a_p ≡ p + 1 (mod 5)` for the form `f`. For the curve it is
   this injection of the point of order 5. Modularity is what makes the two statements the same.

**The tandem line.**
- *Twin (Hodge).* Stage 10: the Néron–Severi rank of `J₀(23)` is at most 2 by Frobenius at `p = 2, 5, 7`, and at
  least 2 by two explicit curves. Here the torsion is at most 5 by reduction at `p = 3`, and at least 5 by an
  explicit point. In both a special fibre bounds from above and an explicit object bounds from below.
- *Special point and transport.* The special point is `(5, 5)`, the image of the cusp `0` (stages 5(a), 7(b)). The
  transport is reduction modulo 3.
- *Four curves, Heegner points, the split.* The trace of each Heegner point of stage 1 is `(16, −61) = 2·(5, 5)`, an
  element of this group.
- *The landscape.* `a₃(f) = −1`; and the 5 of `1 + p − a_p ≡ 0 (mod 5)`.

## Stage 12(c): the Tamagawa product of 11a1 is its factor at 11 (26 Nov 2026)

**Search first.**
- TauCeti: `Tamagawa/Product.lean` (`tamagawaNumberAt`, defined over the completion `v.adicCompletion ℚ`;
  `tamagawaProduct_eq_prod`; `tamagawaNumberAt_eq_one_of_hasGoodReduction`); `MinimalModel/AlmostEverywhere.lean`
  (good reduction at almost all completions: the recipe followed here, at each prime); `MinimalModel/Basic.lean`
  (`hasGoodReduction_iff_isUnit_integralModel_Δ`); `AdicValuation/ValuativeRel.lean`
  (`isUnit_integer_adicCompletion_iff_valuation_eq_one`); `Tamagawa/Local.lean` (`tamagawaNumber_eq_tateLocalIndex`).
  Its worked reduction types (`TateAlgorithm/WorkedExamples.lean`) are over the localisation of `ℤ` at `p`, not the
  completion; there is no worked Tamagawa product.
- Mathlib: `isIntegral_of_exists_lift`, `HeightOneSpectrum.valuation_eq_one_iff_notMem`.

**Objects.**
- `ℚ_p`, the **completion** of `ℚ` at the prime `p` (the `p`-adic numbers), and `ℤ_p`, its ring of integers.
- `E₀(ℚ_p) ⊂ E(ℚ_p)`: the points whose reduction modulo `p` is a nonsingular point of the reduced curve.
- The **Tamagawa number** `c_p = [E(ℚ_p) : E₀(ℚ_p)]`. (Equivalently the number of components of the reduction that
  carry rational points; stage 9.)
- **Good reduction** at `p`: the discriminant of the minimal equation is a unit of `ℤ_p`. Then the reduced curve
  has no singular point, `E₀ = E`, and `c_p = 1`.
- The **Tamagawa product** `∏_p c_p`, a finite product.

**Maps.**
- `ℚ → ℚ_p`, carrying the equation of `E` to an equation over `ℚ_p`.
- Reduction `ℤ_p → 𝔽_p`.

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean` (standard axioms, no `sorry`).
- `tamagawaNumberAt_curve11a2_of_notMem`: **`c_v = 1` at every prime `v` not containing 11.**
- `eq_primeEleven_of_mem`: `(11)` is the only prime of `ℤ` containing 11.
- `tamagawaProduct_curve11a2`: **`∏_v c_v = c₁₁`.**
- `BSDInputs11`: the field `tamagawa` (the product is 5) is replaced by `tamagawaAtEleven` (`c₁₁ = 5`).

**Worked example** (`[script]`, block D of `scripts/numerics/torsion_11a_mod3.py`; the invariants are also TauCeti's
`Δ_curve11a2`, `c₄_curve11a2`).
- `Δ = −11⁵ = −161051`. It is not divisible by 2, 3, 5, 7, 13, …: a unit in each `ℤ_p`, `p ≠ 11`. So `c_p = 1` there.
- At 11: `c₄ = 496 = 2⁴·31` is a unit, so the reduction has a node (multiplicative reduction), of type `I₅` since
  `v₁₁(Δ) = 5`. The two tangents at the node are rational when `T² − 14` has a root modulo 11, and `5² = 25 ≡ 14`.
  So the type is split, and the expected value is `c₁₁ = 5`.

**What it means.**
1. The fifth input shrinks from a product over all primes to one local number.
2. What remains for `c₁₁ = 5` is transport: TauCeti's certificate holds over any discrete valuation ring in which 11
   is a uniformiser; it has to be applied to the integers of `ℚ₁₁` in the form TauCeti's Tamagawa number uses.
3. With stage 12(b): the two "finite computations" of stage 12(a) are now one local statement at one prime.

**The tandem line.**
- *Twin (Hodge).* Stage 9 and S47 stage 6: the group of components is the cokernel of the monodromy `N` on graded
  pieces, of order 5 at 11. Where the reduction is good there is no vanishing cycle and no monodromy, and `c_p = 1`.
  So `∏c_p = c₁₁` says the family degenerates at 11 only.
- *Special point and transport.* The special fibre is the one at 11, a nodal cubic. The transport is the base change
  `ℚ → ℚ_p`.
- *Four curves, Heegner points, the split.* The twist points of the Heegner points reduce to the node modulo 11
  (stage 1(a)).
- *The landscape.* `Δ = −11⁵`; `a₁₁(f) = 1`, the mark of split multiplicative reduction.

## Stage 12(d): the Tamagawa number of 11a1 at 11 is 5; four inputs remain (26 Nov 2026)

**Search first.** As stage 12(c), and:
- TauCeti: `Tamagawa/Local.lean` (`tamagawaNumber_smul`: invariance under a change of variables;
  `tamagawaNumber_eq_tateLocalIndex`: over a Henselian valuation ring, the local index of Tate's algorithm is the
  Tamagawa number); `TateAlgorithm/Terminal.lean` (`isTateTerminal_map_iff`); `TateAlgorithm/WorkedExamples.lean`
  (`tateLocalIndex_curve11a2_11`; the helper that carries a certificate from `ℤ` to a discrete valuation ring is
  private, so its argument is repeated here); `Data/Nat/Prime/IntCast.lean` (`pow_dvd_intCast_iff`);
  `IntegralModel.lean` (`integralModel_eq_of_baseChange_eq`); `AdicValuation/ValuativeRel.lean`
  (`mem_maximalIdeal_integer_pow_iff`).
- Mathlib: `intValuation_singleton`, `valuedAdicCompletion_eq_valuation'`, `IsDiscreteValuationRing.exists_irreducible`.

**Objects.**
- `ℤ₁₁ ⊂ ℚ₁₁`: the integers of the completion. It is a **discrete valuation ring**: every non-zero element is a unit
  times a power of one element, a **uniformiser**.
- **Tate's algorithm**: a finite list of divisibility tests on the coefficients of an integral equation, with
  changes of variables between them. It stops at a **Kodaira symbol** (`I₀`, `I_n`, `II`, …), which names the
  reduction, and it reports the local index.
- The change of variables `(u, r, s, t) = (1, 5, 0, 5)`: `x = x′ + 5`, `y = y′ + 5`.

**Maps.**
- `ℤ → ℤ₁₁`. It reflects divisibility by powers of 11, so the tests of the algorithm can be read over `ℤ`.
- The change of variables, which does not change the Tamagawa number.

**Result** `[Lean]`, `tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean` (standard axioms, no `sorry`).
- `irreducible_eleven_integer`: **11 is a uniformiser of the integers of `ℚ₁₁`.**
- `isTateTerminal_curve11a2_integer`: **over that ring Tate's algorithm stops at `I₅`** on the changed equation.
- `tamagawaNumberAt_curve11a2_primeEleven`: **`c₁₁ = 5`.**
- `tamagawaProduct_curve11a2_eq_five`: **`∏_p c_p = 5`.**
- `BSDInputs11` has four fields, and `birchSwinnertonDyer_11a1 : BSDInputs11 → E.BirchSwinnertonDyer` stands with
  **modularity, Manin constant 1, rank 0, `Ш` trivial**: the four inputs of the plan.

**Worked example** (`[script]`, block E of `scripts/numerics/torsion_11a_mod3.py`).
- After `x = x′ + 5`, `y = y′ + 5` the equation is `y² + 11y = x³ + 14x² + 55x`.
- Modulo 11 it is `y² = x²(x + 3)`: a node at the origin, with tangents `y = ±5x` (`5² = 25 ≡ 3`). The tangents are
  rational, so the node is split.
- `v₁₁(Δ) = 5`, so the type is `I₅`, and the index of a split `I_n` is `n`: `c₁₁ = 5`.
- The change of variables moves the torsion point `(5, 5)` to the origin: the point of order 5 reduces to the node.

**What it means.**
1. Stage 12 stands as the plan asked. Everything in the quotient `Ω·Reg·#Ш·∏c_p/#tors²` for 11a1 that is a finite
   computation is `[Lean]`: the regulator in rank 0 (TauCeti), the torsion order, the Tamagawa product; and so are
   `L(f, 1) ≠ 0` and the continuation argument. What is assumed is four theorems of the literature.
2. The point of order 5 does not have nonsingular reduction at 11, so it is not in `E₀(ℚ₁₁)`; the quotient
   `E(ℚ₁₁)/E₀(ℚ₁₁)` has order 5 (`[Lean]`) and this point generates it (`[hand]`). The 5 of the torsion and the 5 of
   the Tamagawa number are one point seen twice.
3. Stage 9's `level11_three_fives` had the local index as a number attached to an equation over any ring. It is now
   TauCeti's Tamagawa number of the curve over `ℚ₁₁`.

**The tandem line.**
- *Twin (Hodge).* Stage 9: near the fibre at 11 the curve is the Tate curve `ℚ₁₁^×/q^ℤ` with `v₁₁(q) = 5`, the
  monodromy is `N₅`, and its cokernel on graded pieces has order 5. That cokernel is this group of components
  (`[source, S]`).
- *Special point and transport.* The special point is the node of the fibre at 11, the reduction of `(5, 5)`, which
  is the image of the cusp `0`. The transport is `ℤ → ℤ₁₁`.
- *Four curves, Heegner points, the split.* The twist points of the Heegner points also reduce to the node modulo
  11 (stage 1(a)).
- *The landscape.* `Δ = −11⁵`; `a₁₁(f) = 1` for split multiplicative reduction.

## Stage 13(a): the shape of Markman's theorem, with semiregularity as a named input (26 Nov 2026)

**Search first.**
- Ours: S47 `WeilClasses/Family.lean` (`weilForm`, `Jfam`, `Jreal`, `weilClasses_circle_iff`, `det_circleMat_Jfam_eq_exp`);
  S47 `CyclesOnTori/Divisors.lean` (`isRiemannType_iff_circle`: circle-invariance in degree 2 is `E(Jx, Jy) = E(x, y)`); S43
  `HodgeConjectureFor` (the algebraic classes as an input); stages 6(a), 6(d) (the Weil classes of `X × X̂`).
- TauCeti has `Geometry/Hodge/DeligneTorus.lean` (the Deligne torus acting on an abstract Hodge structure,
  compatible with tensor products), which is the tool for 13(b).

**Objects.**
- An abelian variety of **Weil type**: `K = ℚ(√−d)` acts on `A`, and `H₁(A, ℚ)` is a `K`-vector space of dimension `p + q`.
  Over `ℝ` the space is `ℂ^{p+q}`.
- The **signature** `(p, q)`: on the tangent space, `√−d` has the eigenvalue `+√−d` with multiplicity `p` and `−√−d` with
  multiplicity `q`.
- The **family**: the complex structures `J` that commute with `K`, of the given signature. It is connected, of
  dimension `pq`.
- The **Weil classes**: the real and imaginary parts of the `K`-determinant `ω`, classes of degree `p + q`.
- A class is **Hodge at a member** when the Deligne circle of that member's `J` fixes it.
- `Alg(J)`: the classes of algebraic cycles on the member `J`. A parameter.
- A coherent sheaf `E` at one member is **semiregular** when the semiregularity map
  `Ext²(E, E) → ⊕_q H^{q+2}(Ω^q)` is injective. `Ext²(E, E)` holds the obstructions to deforming `E`; the map sends
  an obstruction to the obstruction for the class of `E` to stay of Hodge type. Injective means: the only
  obstruction to moving `E` is its class leaving type `(p, p)` (`[source, S]`).
- The **semiregularity theorem** (Bloch; Buchweitz and Flenner): a semiregular sheaf deforms along every direction
  in which its class stays a Hodge class.

**Maps.**
- The Deligne circle `h(θ) = cos θ + sin θ·J` of each member.
- The **weight** of a complex-valued class `φ`: the integer `w` with `φ(h(θ)v) = e^{iwθ}·φ(v)`. A class of type `(a, b)`
  has weight `a − b`.

**Result** `[Lean]`, `tau-track/TauTrack/WeilSeed/MarkmanShape.lean` (standard axioms, no `sorry`).
- `isHodgeAt_weil_iff`: the two Weil classes are Hodge at a member iff `p = q` (S47, restated for classes).
- `weilForm_weight`: **the `K`-determinant has weight `p − q` at every member.**
- `fixed_iff_weight_eq_zero`: **a non-zero class of weight `w` is fixed by the circle iff `w = 0`.**
- `SemiregularTransport Fam Alg φ`: **the named input.** If `Fam` is connected, `φ` is algebraic at one member of
  `Fam` and Hodge at every member, then `φ` is algebraic at every member of `Fam`. (Seed and connectedness added after
  review, 26 Nov 2026; the first version had neither.)
- `semiregularTransport_hodge`, `semiregularTransport_empty`: the input holds when the algebraic classes are the Hodge
  classes, and holds when there are no algebraic classes; so it makes nothing algebraic without the seed.
- `weil_algebraic_of_semiregularTransport`: **for signature `(n, n)`, if the two Weil classes are algebraic at one
  member and have semiregular transport along a connected family, they are algebraic at every member.** Lean
  discharges "Hodge at every member".
- `not_weil_algebraic_of_ne`: for `p ≠ q`, if algebraic classes are Hodge classes, the two Weil classes are not both
  algebraic at any member.

**Worked example.**
- `p = q = 1`, `J₀ = diag(i, −i)`: the circle multiplies the first coordinate by `e^{iθ}` and the second by `e^{−iθ}`.
  `ω(v₁, v₂) = det` is multiplied by `e^{iθ}·e^{−iθ} = 1`. Weight 0: Hodge.
- `p = 2`, `q = 0`, `J₀ = diag(i, i)`: `ω` is multiplied by `e^{2iθ}`. At `θ = π/2` it changes sign. Weight 2: not Hodge.
- Markman's case is `p = q = 3` (sixfolds): the family has dimension 9, and the special members `X × X̂` form a
  locus of dimension `3·4/2 = 6` (`[source, P]`).

**What it means.**
1. The two sides of Markman's argument are now separate in Lean. The Hodge side is a theorem on the whole family.
   The algebraic side is one hypothesis per class.
2. The hypothesis has to be about one class. For every class it would say "algebraic at one member and Hodge
   everywhere implies algebraic everywhere", which is the variational Hodge conjecture.
3. At the special member no sheaf is needed for algebraicity: on `X × X̂` the Weil classes are polynomials in three
   divisor classes (stages 6(a), 6(d)). The sheaf is needed to move. A polynomial in divisors has nothing to carry.
4. The signature condition is not technical. Off `(n, n)` the classes have non-zero weight, so they are not Hodge
   and cannot be algebraic.

**Physical reading (an analogy).** the unpublished notes on physical parallels, A11. A sheaf is a brane and its class is its charge. The
class staying of type `(p, p)` is the charge staying allowed as the background changes. Semiregularity says the
brane has no other reason to fail: if the charge survives, so does the brane.

**The tandem line.**
- *Twin (BSD).* Stage 12: TauCeti's statement, four named inputs, a Lean assembly. Here: Markman's statement, one
  named input, a Lean assembly. In both the input is the transport: modularity carries CM points to rational
  points; semiregularity carries a sheaf across the family.
- *Special point and transport.* The special member is `X × X̂`. The transport is the deformation of a semiregular
  sheaf.
- *Four curves, Heegner points, the split.* At `n = 1` the special member is `E × E` and the Weil classes are
  combinations of the classes of three of the four curves, `E × pt`, `pt × E` and `Δ` (stage 6(a)). The `K`-determinant mixes the blocks: it is a cross-term class.
- *The landscape.* It does not enter.

## Stage 13(b): fixed by the circle is the same as type `(k, k)` (26 Nov 2026)

**Search first.**
- TauCeti:
  - `Geometry/Hodge/Decomposition.lean`: `HodgeStructureOn W ω n`, its pieces `hs.piece p = H^{p, n−p}`, the projections
    `hs.proj`, `pieceSMul`, `mem_of_proj_mem`;
  - `Geometry/Hodge/DeligneTorus.lean`: `deligneAction` (the real points of the Deligne torus acting on `W`), with
    `z` acting on `H^{p, n−p}` by `z^{−p}·z̄^{p−n}`; `mem_piece_iff_complexDeligneAction_mu` (the pieces are the
    eigenspaces of the cocharacter `μ`), whose proof is the template used here;
  - no statement about the circle, or about Hodge classes as invariants.
- Ours: S47 `hodgeSubalgebra` (the circle on `Λ^*V` over `ℝ`), `isRiemannType_iff_circle` (degree 2); stage 13(a).
- Mathlib: `Complex.exp_pi_mul_I`.

**Objects.**
- A **pure Hodge structure of weight `n`** on a complex vector space `W` with a conjugation: a decomposition
  `W = ⊕_p H^{p, n−p}` whose pieces are exchanged by the conjugation, `conj H^{p,q} = H^{q,p}`. (`W` is the
  complexification of a real space; the conjugation is complex conjugation.)
- A vector **of type `(p, q)`**: one that lies in `H^{p,q}`. A **Hodge class** of a structure of weight `2k`, in the
  classical sense: a real (rational, integral) vector of type `(k, k)`.
- The **Deligne torus** `S`: the group `ℂ^×`, regarded as an algebraic group over `ℝ`. Its real points are `ℂ^×`. A
  Hodge structure is the same thing as a representation of `S`: `z` acts on `H^{p,q}` by `z^{−p}·z̄^{−q}`.
- The **circle** `{z : z·z̄ = 1}` inside `S(ℝ)`.

**Maps.**
- The action `S(ℝ) → GL(W)` (TauCeti's `deligneAction`).
- The projections `W → H^{p,q}`.

**Result** `[Lean]`, `tau-track/TauTrack/HodgeStructures/CircleType.lean` (standard axioms, no `sorry`).
- `deligneAction_circle_of_mem`: in weight `2k`, a point `z` of the circle acts on `H^{p, 2k−p}` by `z^{2(k−p)}`.
- `mem_piece_iff_circle_fixed`: **`x ∈ H^{k,k}` iff every point of the circle fixes `x`.**

**Worked example** (weight 2, `k = 1`: the second cohomology of a complex torus of dimension 2).
- The pieces are `H^{2,0}`, `H^{1,1}`, `H^{0,2}`, and `z` on the circle acts on them by `z^{−2}`, `1`, `z²`.
- At `z = i`: `−1`, `1`, `−1`. So `H^{1,1}` is fixed, and a vector with a component in `H^{2,0}` or `H^{0,2}` is not.
- The proof uses, for each `q ≠ k`, the point `z = e^{iπ/m}` with `m = 2(k − q)`. For `q = 2`: `m = −2`, `z = −i`, and
  `z^m = (−i)^{−2} = −1`.

**What it means.**
1. The definition of Hodge class used through S47 and S48 (fixed by the Deligne circle) and the classical one
   (type `(k, k)`) agree, on every abstract Hodge structure of even weight. This is queue row 12 at the level of
   TauCeti's Hodge structures.
2. It is not yet applied to our classes: the Hodge structure on `Λ^{2k}` of a torus is not built in Lean. That is
   one construction, stated in CS5.
3. It matches stage 13(a): a vector of type `(p, q)` has weight `±(p − q)` under the circle, and the fixed ones are
   those of weight 0.

**Physical reading (an analogy).** The circle is a `U(1)` symmetry and `p − q` is the charge of a state of type
`(p, q)` (`[memory]`: in an `N = 2` superconformal theory the Hodge numbers `h^{p,q}` count states by a pair of `U(1)`
charges). Hodge classes are the neutral states.

**The tandem line.**
- *Twin (BSD).* A rational point is a point fixed by the Galois group; a Tate class is a class fixed by Frobenius
  (stage 10); a Hodge class is a class fixed by the circle. Three kinds of cycle, each defined as the invariants of
  a symmetry.
- *Special point and transport.* None: the statement holds for every Hodge structure.
- *Four curves, Heegner points, the split.* On `E_i × E_i` (weight 2) the classes of the four curves are of type
  `(1, 1)`, fixed by the circle (S47, `fourCurves_mem`). The transcendental part is `H^{2,0} ⊕ H^{0,2}`, on which the
  circle acts by `z^{∓2}`.
- *The landscape.* It does not enter.
