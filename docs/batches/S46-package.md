# The boundary of `A_g`: Siegel's Φ, the Schottky form and the four curves (S43–S46)

26 November 2026. A self-contained account of roadmap rows S43–S46, organised around the boundary of the moduli space
`A_g` of principally polarised abelian varieties. Rows S41 (flux quanta and poles on the Fermat quartic) and S42 (from
Dirichlet to Hecke, Artin and Deligne) are background; pointers are in §12. Records: `docs/batches/S43-progress.md`,
`docs/batches/S44-progress.md`, `docs/batches/S45-progress.md`, `docs/batches/S46-progress.md`; numerics: `docs/NUMERICS.md`; proof outlines:
`docs/PROOF-OUTLINES.md`; terms: `docs/DICTIONARY.md` §5–§9 (§9: the categorical dictionary).

**Grades.** `[Lean]` proved in Lean in `tau-track/` with no `sorry`; `[script]` asserted by a script in `scripts/numerics/`
that has been run and exits 0; `[source, P]` read in the source itself; `[source, S]` stated in a secondary account;
`[memory]` not checked; `[hand]` our own argument, not formalised. The
result of Engel, de Gaay Fortman and Schreieder (arXiv:2507.15704) is unrefereed as far as we checked and is cited as
*claimed* throughout.

---

## 1. The setting

A principally polarised abelian variety (ppav) of dimension `g` with a symplectic basis of `H₁` is a point `Z = X + iY` of
the **Siegel upper half-space** `ℍ_g` (complex symmetric, `Y` positive definite): `A_Z = ℂ^g/(ℤ^g + Zℤ^g)`. Changing the
basis is the action of `Sp(2g, ℤ)`, and `A_g = Sp(2g, ℤ)\ℍ_g`. A **Siegel modular form** of weight `k` is a holomorphic
`F` on `ℍ_g` with `F(γZ) = det(CZ + D)^k F(Z)`; it has a **Fourier expansion** `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`,
`⟨M, Z⟩ = ∑ M_ij Z_ij`, over integral `M`, supported on positive semidefinite `M` with even diagonal, and `F` is
determined by its coefficients (the q-expansion principle) `[Lean: Siegel/Form.lean, FourierExpansion.lean,
FourierUnique.lean, rows S2–S5]`. An even unimodular lattice `L` of rank `2k` gives the **theta series**
`Θ_L(Z) = ∑_{v ∈ L^g} e^{πi tr(Gram(v) Z)}`, a form of weight `k` in every degree `[Lean: Siegel/ThetaModular.lean]`,
with `Θ_{L⊕M} = Θ_L Θ_M` `[Lean: siegelTheta_orthSum]`.

**Fact (S43, 25 Nov 2026): four curves give everything.** On `E_i × E_i` (`E_i = ℂ/ℤ[i]`) the classes of `E × 0`,
`0 × E`, the diagonal `Δ` and the graph `Γ_i` of multiplication by `i` span the integral Hodge classes of `H²`, over `ℤ`
`[Lean: CyclesOnTori/Subtori.lean, span_fourCurves_eq_hodgeClasses_hodgeI]`.

**Fact (S44–S45, 25 Nov 2026): the split.** Theta series see the diagonal blocks of a period matrix
(`Θ_L(diag(Z₁, Z₂)) = Θ_L(Z₁)Θ_L(Z₂)`), while the Hodge classes of a product that are not products live in the cross
terms `Hom(A₁, A₂)`, which the coupling `Z₁₂` joins `[Lean: Schottky/BlockSplit.lean; S44 Schottky/ProductPrinciple.lean]`.

## 2. Two ways to reach the boundary, dual in Fourier coefficients

- **The split** sets the coupling to zero: `Z = diag(Z₁, Z₂)` is the product `A₁ × A₂`, an interior point of `A_g`.
- **The pinch** sends a diagonal entry to `i∞`: `diag(Z′, it)`, `t → ∞`, degenerates the last factor to a nodal curve.
  **Siegel's operator** `(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))` is restriction to the boundary stratum `A_{g−1}` of the
  Satake compactification `A_g^* = A_g ⊔ A_{g−1} ⊔ ⋯ ⊔ A₀` (van der Geer §5 and §11; Ghitza–Mullane `[source, P]`).

**Theorem (Siegel's Φ in every degree; S46 stage 1, 26 Nov 2026)** `[Lean: Siegel/SiegelPhiN.lean, SiegelPhiNForm.lean,
SiegelPhiNHom.lean, CornerCompletion.lean]`. For a form `F` of degree `n + 1`, `F(diag(Z′, it))` converges to
`∑_{M′} a(diag(M′, 0)) e^{πi⟨M′, Z′⟩}`, and this is a Siegel modular form `ΦF` of degree `n` (`SiegelModularForm.phi`,
`tendsto_phi`). Φ is linear and multiplicative, `Φ(c) = c`, its coefficients are `a_{ΦF}(M) = a_F(diag(M, 0))`
(`coeff_phi`), and **its kernel is exactly the cusp forms** (`phi_eq_zero_iff_isCusp'`; the converse direction uses the
Smith normal form to move every singular positive semidefinite `M` to one with a zero corner).

**Theorem (the Fourier duality; S46 stage 4)** `[Lean: Schottky/FourierDictionary.lean]`. At `diag(Z₁, Z₂)` the exponent is
`⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩`: the split forgets the off-diagonal block `M₁₂` of the index (`fpair_fromBlocks_diag`,
`hasSum_fromBlocks`), while the pinch keeps only the indices `diag(M, 0)` (`coeff_phi_eq`). For theta series `M` is a
Gram matrix, so the split forgets the inner products *between* the blocks of vectors, and the pinch forgets the vectors of
the pinched block. Both keep diagonal-block information: theta's side of the split.

How the coupling switches the Schottky form on `[script: split_dictionary.py]`: at a product of `r` blocks, `J` vanishes to
order exactly `2r` in the coupling (3 + 1 and 2 + 2: order 4; 2 + 1 + 1: order 6; four elliptic curves, `E_i⁴` included:
order 8), and at 2 + 2 the leading coefficient is `κ(det C₁₂)²`, `κ = 1.066`. This is an observation; the heuristic reading
is in `docs/batches/S46-progress.md` stage 4.

## 3. Genus 1: the cusp

The modular curve `A₁ = SL(2, ℤ)\ℍ` has one cusp, the Tate curve's node (`q = e^{2πiτ} → 0`).

- **Φ in degree 1 is the value at the cusp.** Along every degeneration `τ + it`, a modular form tends to its constant
  term `a(0)` `[Lean: Schottky/MatroidBlindness.lean, tendsto_degen with B = 1]`.
- **The node.** The discriminant of the Tate curve is `Δ(q) = q∏(1 − qⁿ)²⁴`, with a simple zero at `q = 0`; the
  `q = 0` fibre has one node, found by its Hessian; the monodromy is the transvection about the pinched cycle
  `[script: systole_squeeze.py; S45 stage 5]`. The systole is `sys = 2π/log(1/|q|)` on the fundamental domain
  `[Lean: Systole/Squeeze.lean]`, its minimum `0` at the cusp.
- **Kronecker's constant.** `E*(τ, s) = π/(s − 1) + 2π(γ − log 2) − π log det′Δ_τ + O(s − 1)`, where
  `(det′Δ_τ)⁶ = y⁶|Δ(τ)|` for the flat torus of area 1 (Kronecker; Lang ch. 20; Osgood–Phillips–Sarnak 1988
  `[source, S]`; `[script: systole_epstein.py]` at five points). The constant term is `−π log det′Δ` up to the universal
  `2π(γ − log 2)`.
- **The Epstein zeta function is a smooth systole**: `E*(τ, s)^{−1/s} → sys(τ)` and `sys^s E* →` the number of shortest
  vectors (6 at ρ, 4 at i) `[Lean: Systole/Epstein.lean]`.
- **The reflection lines are gradient lines** (S46 stage 6(b)) `[Lean: Schottky/ReflectionLines.lean]`. `E*(−τ̄, s) = E*(τ, s)`,
  and the same for `−1 − τ̄` and `1/τ̄`. So for every `s > 1` the normal derivative of `E*` vanishes on the three sides of
  the fundamental domain: `x = 0` (from i to the cusp), `x = −1/2` (from ρ to the cusp) and `|τ| = 1` (from i to ρ). These
  geodesics are flow lines, and the same argument holds for every `PGL(2, ℤ)`-invariant smooth function `[hand]`.
- **The Morse–Smale picture** `[script: cusp_flow.py]`.
  - `det′Δ` has its maximum at ρ (Hessian of `log y⁶|Δ|` is `−4·1` there), a saddle at i and its minimum at the cusp;
    `E*(·, 2)` is the other way round.
  - Every flow line from 200 random starts ends at ρ or at the cusp.
  - The separatrices are `x = 0` and the arc. The line `x = −1/2` is a flow line but not a separatrix, which corrects
    the brief of S46.
  - Morse counts: `2 = χ(S²)` on the coarse curve, where i is a regular point. On the orbifold,
    `1/3 − 1/2 + 1 = 5/6 = −(π/3)/(2π) + 1`.
  - A generic flow line is not a geodesic (it leaves the geodesic through its ends by 0.27). The geodesics from the cusp
    to the critical points are flow lines because they are reflection lines.
- **What the cusp determines.**
  - Forms: everything, by the q-expansion principle `[Lean]`.
  - Hodge structures near the cusp: the nilpotent orbit, up to an exponentially small error (Schmid 1973
    `[source, S]`). In genus 1 the orbit is exact `[hand]`.
  - Cycles: not by themselves.

## 4. Φ as an inverse system; theta as a cone

**Theorem (S46 stages 2 and 8, 26 Nov 2026)** `[Lean: Siegel/SiegelPhiTheta.lean, SiegelPhiTower.lean]`.
- `ΦΘ_L^{(n+1)} = Θ_L^{(n)}` for every even unimodular `L`, in every degree (`phi_thetaModularForm`). The proof: the
  split `Θ_L(diag(Z, it)) = Θ_L(Z)Θ_L(it)` and `Θ_L(it) → 1`.
- With the degrees realised as `tower (m + 1) = tower m ⊕ Fin 1`:
  - **the inverse limit `lim_m M_k^{(m)}` of Φ**, with its universal property (`towerLimit`, `lift`, `proj_lift`,
    `lift_unique`);
  - **the theta cone**: each lattice is one element `(Θ_L^{(m)})_m` of the limit (`thetaLimit`);
  - **exactness of `0 → S_k^{(n+1)} → M_k^{(n+1)} →Φ M_k^{(n)}`** (`ker_phiₗ`).

  With `Θ_{L⊕M} = Θ_LΘ_M` this is the categorical statement the author asked for (25 Nov 2026): **the theta maps form a
  cone from the monoid of lattices under `⊕` to the inverse system of graded rings of Siegel modular forms**,
  multiplicatively in each degree.
- **The genus of birth, for any two lattices of the same rank.** The difference of their theta series in degree `n + 1`
  is a cusp form iff they agree in degree `n` (`isCusp_thetaDiff_iff`). Agreement passes down the tower, so the degrees
  of agreement are an initial segment (`thetaLimit_eq_of_le`). At the first degree of difference, the difference is a
  non-zero cusp form (`isCusp_thetaLimit_sub_succ`).

## 5. The Schottky form: the first cusp form of the tower, one lift from Δ

`J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}`, weight 8.

- **Theorem (S46 stage 3, 26 Nov 2026)** `[Lean: Schottky/CuspForm.lean]`. `ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`; `J⁽¹⁾ = 0`; `J⁽ⁿ⁺¹⁾` is a cusp
  form iff `J⁽ⁿ⁾ = 0`; so `J⁽²⁾` is a cusp form, and **`J⁽⁴⁾` is a cusp form** given S44's named hypothesis `J⁽³⁾ = 0`.
  That hypothesis is the theorem of Witt (`g = 2`) and of Igusa and Kneser (`g = 3`) `[source, S]`; it is not
  formalised.
- **Born in degree 4** `[script: schottky_birth.py]`. The representation numbers of `E₈ ⊕ E₈` and `D₁₆⁺` agree at every
  root Gram matrix of degree `≤ 3`. In degree 4 they differ: at `D₄` by `5160960 = 2¹⁰·7!`, and at `A₄`, `A₃ + A₁`,
  `A₂ + A₂`, `A₂ + A₁²`, `A₁⁴` by `−1, 2, 6, −12, 40` times that.
- **Its zeros** (Igusa 1981, through van der Geer §15 `[source, P]`). In `A₄`, `J` vanishes exactly on the closure of the
  Jacobian locus.
- **One lift from Δ.** `J` is the **Ikeda lift** of Ramanujan's `Δ` (van der Geer, Ex. 21.2 `[source, P]`; `Δ ∈ S₁₂`
  lifts to degree 4 and weight 8). So the cusp form whose simple zero is the node of genus 1 (§3) and the form that
  detects Jacobians in genus 4 are one lift apart.
- **The Siegel–Weil split** (S46 stage 8) `[script: siegel_weil_mass.py; mass formula and Siegel's Hauptsatz
  [source, S]]`.
  - The genus has mass `691/277667181515243520000 = 1/(2|W(E₈)|²) + 1/(2¹⁵·16!)`, with numerator 691 from `B₁₂`.
  - The weights are `286/691` and `405/691`, so `Θ_{E₈⊕E₈} = E₈^{(g)} + (405/691)J` and `Θ_{D₁₆⁺} = E₈^{(g)} − (286/691)J`
    for `g ≤ 6`. This is an Eisenstein cone plus the cusp form born at 4.
  - In degree 4 the Eisenstein coefficients have denominator exactly 691, so `691E₈^{(4)} ≡ −405J (mod 691)`. This
    congruence is of the shape of Ramanujan's, `[hand]` from the identity; that such congruences for Ikeda lifts have
    been studied is `[memory]`.

## 6. The minimal class: effective ⊂ algebraic ⊂ Hodge

For `(A, θ)` of dimension `g` the **minimal class** is `γ_θ = θ^{g−1}/(g−1)!`, of degree `θ·γ_θ = g`.

- **Theorem (S46 stage 5)** `[Lean: CyclesOnTori/MinimalClass.lean]`. For commuting square-zero `x_i`, `(∑ x_i)^m = m!·e_m(x)`. So on
  a product of elliptic curves `γ_θ = ∑_i ∏_{j≠i} ω_j` is the sum of the axis curves (the identification
  `ω_i = pr_i^*[pt]` is `[hand]`). On `E_i × E_i`, **`θ = [E × 0] + [0 × E]`**, `[Δ] = θ + δ_Δ` and `[Γ_i] = θ + δ_Γ`,
  with independent cross parts `δ_Δ`, `δ_Γ`. The four curves split two and two: the minimal class on theta's side, the
  cross terms on Hodge's side.
- **Poincaré's formula** `[source, S]`: the Abel–Jacobi curve has class `γ_θ`.
- **Matsusaka–Ran** (Matsusaka 1959, Ran 1981 `[source, S]`): `γ_θ` is effective iff `(A, θ)` is a Jacobian or a product of
  Jacobians.
- **In dimension 4** (`[hand]` from Igusa and Matsusaka–Ran; the closure of the Jacobian locus as the compact-type
  Jacobians is `[memory]`): `J(Z) = 0` iff the minimal class of `A_Z` is effective.
- **The ladder** (Beckmann–de Gaay Fortman 2023 `[source, P]`).
  - Algebraicity of `γ_θ` is equivalent to the integral Hodge conjecture for one-cycles.
  - It holds for products of Jacobians.
  - On Pryms, `2γ_θ` is algebraic.
- **Claimed** (Engel–de Gaay Fortman–Schreieder, unrefereed, `[source, P]`): on a very general ppav of dimension `g ≥ 4`,
  `γ_θ` is not algebraic. For `g ∈ {4, 5}` the algebraic classes in codimension `2 ≤ c ≤ g − 1` are exactly
  `2ℤ·θ^c/c!`.
- **Up to 3 / at 4.** Every ppav of dimension `≤ 3` is a Jacobian or a product of Jacobians `[memory]`, so `γ_θ` is
  effective there; this matches `ΦJ⁽⁴⁾ = J⁽³⁾ = 0`. In dimension 4, `J` switches on exactly where effectivity fails, and
  (claimed) generically algebraicity fails too.

## 7. What a pinch does to the four curves

**Limiting mixed Hodge structures** (S46 stage 6(a)) `[script: pinch_four_curves.py, exact]`. For a degeneration
`Z + τB` the monodromy is `b ↦ b + Ba`. Its weight filtration on `H₂(E_i × E_i)`, together with invariance, decides
which classes survive as Hodge classes of the limit (the theorem of the fixed part, Deligne `[source, S]`).

| Degeneration | What survives |
|---|---|
| One factor pinched (Φ) | the two block classes and θ; the cross classes drop to weight 1, the face of `Hom(E, 𝔾_m) = 0` |
| Both factors pinched together | the blocks, `Δ` and θ |
| The diagonal cycle pinched | `Δ` and θ |
| A rank-2 coupled degeneration | θ only |

No pinch keeps both graphs. `Γ_i` survives the simultaneous pinch transported by `1 × [i]`, which corrects the statement
in the brief of S46 that no pinch reaches it.

**The product locus is a reflection locus** (S46 stage 6(b)) `[Lean: Schottky/ProductLocusReflection.lean]`.
- `Z ↦ DZD`, `D = diag(1, −1)`, negates the coupling and fixes exactly the block-diagonal matrices, and
  `F(DZD) = (−1)^{k|m|}F(Z)`.
- **A form of odd weight vanishes on the product locus**, and in genus 2 also on `Z₁₁ = Z₂₂` (the swap). These are the
  Humbert surfaces `H₁` and `H₄`; that they make up the divisor of `χ₃₅` is `[memory]`.
- In even weight the coupling derivative vanishes on the product locus.
- `[script]`: the four-curve point `diag(i, i)` is a forced critical point of `det(Y)⁴|Θ_{E₈}|²`.

## 8. The obstruction at 4, found at the boundary

**Matroids** (S46 stage 7(a)) `[script: matroid_obstruction.py, exact; with Euler, Whitney and Tutte, [source, S]]`.
- A multivariable Mumford degeneration has a monodromy form `∑_e t_e x_e x_eᵀ` and a matroid, the matroid of the
  vectors `x_e`.
- Degenerations of curves give exactly the cographic matroids, those of dual graphs (claimed paper, §1.3
  `[source, P]`).
- `M(K₅)` is regular of rank 4 (totally unimodular; its circuits are the 37 cycles of `K₅`; 125 bases) and not cographic
  (`K₅` is not planar). Its monodromy form is `5·Gram(A₄^*)`.
- By Tutte's excluded minors (ranks 4 and 5), every regular matroid of rank `≤ 3` is cographic. This inference is ours.
- **The first non-cographic regular matroid has rank 4**, and the claimed theorem uses `M(K₅)` in dimension 4.
- The minimal-class curve `E ∪ E` degenerates with a cographic matroid (two loops and a bridge), and its components
  survive.

**Φ does not see the matroid** `[Lean: Schottky/MatroidBlindness.lean, tendsto_degen]`. Along every maximal degeneration `Z + itB`
with `B > 0`, every Siegel modular form tends to `a(0)`, whatever `B` is. The Satake boundary keeps the toric rank only;
the claimed obstruction lives in the toroidal boundary, which keeps the cone.

## 9. Weil classes at the boundary

(S46 stage 7(b)) `[script: weil_boundary.py, exact over ℚ(i)]`. S43's family has `K = ℚ(i)` with signature `(2, 2)` and
`H = diag(1, 1, −1, −1)`, discriminant 1: the split case of Schoen and van Geemen.
- Its Weil classes are monodromy invariant and of weight 4 under every `K`-stable pinch. They are invariant because the
  monodromy is `K`-linear and unipotent, so `det_K = 1`.
- **At the pinch of an isotropic `K`-line** the limit from `E_i⁴` has `Gr₁ = H₁(E_i × E_i)` with `K` acting by
  `(i, −i)`, which is S43's surface. The fourfold's Weil class factors as a Tate class times S43's surface Weil classes:
  `[E × 0] + [0 × E] − [Γ_i]` and `[Δ] − [E × 0] − [0 × E]` `[Lean: CyclesOnTori/WeilClassesOnSurface.lean]`. On the boundary, the Weil
  classes become the four curves.
- At the pinch of an isotropic `K`-plane the limit is purely Tate.
- A non-`K`-linear pinch moves the Weil classes.

This proves nothing about the interior. The Hodge conjecture for abelian fourfolds is **Markman's theorem**
(arXiv:2502.03415, Cor. 1.6.1 `[source, P]`), proved by a degeneration that stays inside the Weil locus, with Schoen
(1988, 1998) and van Geemen (1996) as earlier cases of this family `[source, S]`. Open: a Mumford degeneration with this
monodromy; the polarisation of the limit; Brosnan's statement that Weil fourfold families meet the boundary
(`[source, P]` in the source check made before the batch, not re-read).

## 10. The motif: up to 3 / at 4

| Form | Up to 3 | At 4 | Grade |
|---|---|---|---|
| Theta series of `E₈ ⊕ E₈`, `D₁₆⁺` | equal (`J = 0`) | differ; `J` born in `ker Φ` | `[Lean]` + `[script]` + `[source, S]` |
| The minimal class | always effective | effective iff `J = 0`; generically not algebraic (claimed) | `[source]` + `[hand]` |
| Regular matroids | all cographic | `M(K₅)`, the first that is not | `[script]` + `[source, S]` + `[hand]` |
| Moduli count | `dim A_g = 3g − 3 + (g − 2)(g − 3)/2`, defect 0 at `g = 2, 3` | defect 1 | `[Lean: S44]` |

## 11. What is proved, by whom, and at which grade

- **Formalised here** (`[Lean]`, `tau-track/`, about 2000 lines for S46; build passing, no `sorry` outside the Palomar
  challenge files):
  - Φ in every degree with `ker Φ = cusp forms` (Siegel; Klingen's book);
  - `ΦΘ = Θ`, the inverse limit and the theta cone;
  - the genus of birth;
  - `J` as a cusp form, conditional on degree 3 (the condition is Igusa and Kneser);
  - the Fourier duality;
  - the square-zero multinomial identity and the four curves in Plücker coordinates;
  - the reflection lines of `E*`;
  - the reflection locus of the split and odd-weight vanishing;
  - the blindness of Φ.

  All of this is classical mathematics; the formalisation is the corpus's.
- **Computed here** (`[script]`):
  - the genus of birth of `(E₈ ⊕ E₈, D₁₆⁺)` and the coefficients of `J`;
  - the order `2r` in the coupling;
  - the limiting mixed Hodge structures of the four curves;
  - the Morse–Smale picture;
  - the matroid facts;
  - the Weil classes at the boundary;
  - the mass and the Siegel–Weil weights.
- **From the literature**:
  - Φ and the Satake compactification (Siegel, Satake, Baily–Borel, Klingen);
  - the Schottky form and its divisor (Schottky, Igusa);
  - the Ikeda lift (Ikeda; van der Geer);
  - Matsusaka–Ran;
  - Beckmann–de Gaay Fortman;
  - the claimed theorem of Engel–de Gaay Fortman–Schreieder;
  - Markman's theorem;
  - Schmid, Cattani–Deligne–Kaplan;
  - Kronecker, Osgood–Phillips–Sarnak;
  - Witten's Morse theory;
  - Siegel's mass formula and Hauptsatz;
  - Tutte, Whitney.

**Open, as recorded.**
- The agreement of the general Φ with the corpus's degree-two `siegelPhi` (needs the transport of forms along index
  equivalences).
- The degree-3 equality `J⁽³⁾ = 0` in Lean.
- A formula for the coefficients of `J` from those of `Δ`.
- Three items of stage 7(b).
- The polarisation of the limit mixed Hodge structures.
- (The categorical entries proposed in a side study were written as `docs/DICTIONARY.md` §9.)

## 12. Pointers

- **S41** (`docs/batches/S41-progress.md`): the pole of `L(H⁴(X × X), s)` on the Fermat quartic counts algebraic classes (the
  Tate side of the same question).
- **S42** (`docs/batches/S42-progress.md`): the Epstein zeta function read through Hecke characters; `E₈ ⊕ E₈` against `D₁₆⁺` in
  degree 1.
- **S43** (Hodge test-beds, the four curves), **S44** (the Schottky form, after three), **S45** (the systole as a Morse
  function on `M₁`, the Epstein zeta function as its smoothing): `docs/batches/S43-progress.md`, `docs/batches/S44-progress.md`,
  `docs/batches/S45-progress.md`.
- Lean:
  - `tau-track/TauTrack/Siegel/SiegelPhiN.lean`, `SiegelPhiNForm.lean`, `SiegelPhiNHom.lean`, `CornerCompletion.lean`,
    `SiegelPhiTheta.lean`, `SiegelPhiTower.lean`;
  - `tau-track/TauTrack/Schottky/CuspForm.lean`, `Schottky/FourierDictionary.lean`, `CyclesOnTori/MinimalClass.lean`, `Schottky/ReflectionLines.lean`,
    `Schottky/ProductLocusReflection.lean`, `Schottky/MatroidBlindness.lean`.
- Scripts: `schottky_birth.py`, `split_dictionary.py`, `pinch_four_curves.py`, `cusp_flow.py`,
  `matroid_obstruction.py`, `weil_boundary.py`, `siegel_weil_mass.py`.
