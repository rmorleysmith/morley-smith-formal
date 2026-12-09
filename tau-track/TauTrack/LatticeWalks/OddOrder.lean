module

public import TauTrack.LatticeWalks.CoisoWalk

/-!
# Ribet's lemma for an isotropic plane: the odd-order criterion

Lattice walks (`docs/LATTICE-WALKS.md` §9), after `LatticeWalks/CoisoWalk.lean`. There the walk ends, in every residue
characteristic, at a lattice whose reduction has no **coisotropic** stable complement to the plane,
and `LatticeWalks/SiegelCharTwo.lean` shows that "coisotropic" cannot be dropped in general when `2 = 0` in `k`.
Here it is dropped when the residual action on the plane, with the multiplier, factors through a
finite group of order invertible in `k` (odd order when `2 = 0`): averaging over that group turns
any stable complement into a coisotropic one.

* `exists_equivariant_sub_transpose`: **averaging with a multiplier.** For a finite group `Γ` of
  order invertible in a field `k`, a homomorphism `α : Γ → M_l(k)` and a character `μ`, every
  alternating `Δ` with `α(γ)Δα(γ)ᵀ = μ(γ)Δ` is `Y − Yᵀ` for a `Y` with the same property: average
  `μ(γ)⁻¹α(γ)Uα(γ)ᵀ` for the strictly upper part `U` of `Δ`. No `½` is used.
* `sylvester_cols`: the splitting expression of `(ξ Z)`, column block by column block.
* `resSplitCo_of_resSplit`: on a lattice of the right type, a stable complement gives a
  coisotropic one when the residual action on the plane and the multiplier factor through such a
  `Γ`. The defect `ζ − ζᵀ − ϖ̄ᵉξJ̄₀⁻¹ξᵀ` of a stable complement is alternating and equivariant
  (`corner_step`), so averaging removes it.
* `isotropic_ribet_of_card`, `isotropic_ribet_of_odd`: **Ribet's lemma for an isotropic plane, the
  odd-order criterion.** The lattice of `isotropic_ribet_co` has **non-split** reduction.
* `isoMonoidOne`, `isotropic_ribet_of_card_witness`, `isotropic_ribet_of_card_witness_genusThree`:
  the congruence monoid with trivial reduction on the plane satisfies every hypothesis (`Γ`
  trivial), in every residue characteristic. Only the plane and the multiplier enter `Γ`; the
  reduction may act on the middle by a group of even order.
* `isotropic_ribet_of_hom`: the same through any homomorphism to a finite group; only the order of
  the **image** matters.
* `planeRes`, `planeImage`, `isotropic_ribet_galois`: **Galois form.** For a group `H`, `ρ ⊗ K`
  absolutely irreducible, a finite residue field and a multiplier character, the lattice is
  non-split as soon as `p` does not divide the order of the residual image of the plane and the
  multiplier.
* `isotropic_ribet_diagonal`: if the residual action on the plane is **diagonal** (a sum of
  characters), there is no condition at all: characters land in `kˣ`, of order `q − 1` prime to
  `p` (`natCast_card_diag_ne_zero`).
* `isotropic_ribet_field`: if the plane is a line over a finite field `k'` and the residual action
  is a character to `k'ˣ` (complex multiplication at an inert prime: a nonsplit Cartan), again no
  condition: `(q' − 1)(q − 1)` is `1` in `k`.
* `resSplitCo_of_resSplit_subsingleton`, `isotropic_ribet_subsingleton`: for a **line**, every
  stable complement is coisotropic (`1 × 1` alternating matrices vanish), so the conclusion is
  non-split over any residue field; this is why `klingen_ribet` needed no condition on `2`.

Without the multiplier, the averaging is TauCeti's
`Representation.exists_mem_invariantForms_sub_flip_eq` (an invariant form `B₀ − B₀.flip` is
`B − B.flip` for an invariant `B` when `|G|` is invertible), the step behind
`finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible`; the
argument is Maschke's.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.OddOrder

open TauTrack.LatticeWalks.SiegelWalk
open TauTrack.LatticeWalks.IsotropicWalk
open TauTrack.LatticeWalks.CoisoWalk

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-! ## Averaging with a multiplier -/

section Average

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ] [Fintype Γ]

/-- **Averaging with a multiplier, in every characteristic.** If `|Γ|` is invertible in `k`, an
alternating `Δ` with `α(γ)Δα(γ)ᵀ = μ(γ)Δ` for all `γ` is `Y − Yᵀ` for some `Y` with
`α(γ)Yα(γ)ᵀ = μ(γ)Y` for all `γ`: `Y = |Γ|⁻¹ Σ_γ μ(γ)⁻¹α(γ)Uα(γ)ᵀ` with `U` the strictly upper part
of `Δ`. -/
theorem exists_equivariant_sub_transpose [LinearOrder I] (hΓ : (Fintype.card Γ : k) ≠ 0)
    (α : Γ →* Matrix I I k) (μ : Γ →* kˣ) {Δ : Matrix I I k}
    (hΔ : ∀ γ, α γ * Δ * (α γ)ᵀ = (μ γ : k) • Δ) (hΔt : Δᵀ = -Δ) (hΔd : ∀ i, Δ i i = 0) :
    ∃ Y : Matrix I I k, (∀ γ, α γ * Y * (α γ)ᵀ = (μ γ : k) • Y) ∧ Y - Yᵀ = Δ := by
  set U := upperPart Δ with hUdef
  have hU : U - Uᵀ = Δ := upperPart_sub_transpose hΔt hΔd
  set F : Γ → Matrix I I k := fun γ => (μ γ : k)⁻¹ • (α γ * U * (α γ)ᵀ) with hF
  refine ⟨(Fintype.card Γ : k)⁻¹ • ∑ γ, F γ, fun g => ?_, ?_⟩
  · have hFg : ∀ γ, α g * F γ * (α g)ᵀ = (μ g : k) • F (Equiv.mulLeft g γ) := fun γ => by
      simp only [hF, Equiv.coe_mulLeft, map_mul, Units.val_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, transpose_mul, Matrix.mul_assoc]
      congr 1
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (μ g).ne_zero, one_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [hFg]
    rw [← Finset.smul_sum, Equiv.sum_comp (Equiv.mulLeft g) F, smul_comm]
  · have hFt : ∀ γ, F γ - (F γ)ᵀ = Δ := fun γ => by
      have hμ : (μ γ : k)⁻¹ * (μ γ : k) = 1 := inv_mul_cancel₀ (μ γ).ne_zero
      simp only [hF, transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← smul_sub, ← Matrix.mul_sub, ← Matrix.sub_mul, hU, ← Matrix.mul_assoc, hΔ γ,
        smul_smul, hμ, one_smul]
    rw [transpose_smul, transpose_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [hFt, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hΓ, one_smul]

end Average

/-! ## The splitting expression in columns -/

omit [DecidableEq I] [DecidableEq W] in
/-- The splitting expression of `(ξ Z)` against `(α β; · D)`, column block by column block. -/
theorem sylvester_cols {R : Type*} [CommRing R] (β : Matrix I (W ⊕ I) R) (α : Matrix I I R)
    (D : Matrix (W ⊕ I) (W ⊕ I) R) (ξ : Matrix I W R) (Z : Matrix I I R) :
    β + α * fromCols ξ Z - fromCols ξ Z * D =
      fromCols (β.toCols₁ + α * ξ - (ξ * D.toBlocks₁₁ + Z * D.toBlocks₂₁))
        (β.toCols₂ + α * Z - (ξ * D.toBlocks₁₂ + Z * D.toBlocks₂₂)) := by
  conv_lhs => rw [← fromCols_toCols β, ← fromBlocks_toBlocks D]
  rw [mul_fromCols, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp

/-! ## From a stable complement to a coisotropic one -/

omit [Monoid G] [DecidableEq W] in
/-- **The field step.** Over `k`, let `(a β; · D)` (one for each `g`) have `D₂₁ = 0` and
`aᵀD₂₂ = c`, with `a` and `c` factoring through a finite group `Γ` of order invertible in `k`. If
`(ξ ζ)` and `(ξ ζᵀ + tq)`, `q = ξKξᵀ` with `K` alternating, are both stable complements, then so
is `(ξ Z)` for some `Z` with `Z − Zᵀ = tq`. -/
theorem exists_co_of_two {k : Type*} [Field k] [LinearOrder I] {Γ : Type*} [Group Γ]
    [Fintype Γ] (hΓ : (Fintype.card Γ : k) ≠ 0) {a : G → Matrix I I k}
    {β : G → Matrix I (W ⊕ I) k} {D : G → Matrix (W ⊕ I) (W ⊕ I) k} {c : G → k}
    (hc : ∀ g, c g ≠ 0) (hd : ∀ g, (D g).toBlocks₂₁ = 0)
    (hαδ : ∀ g, (a g)ᵀ * (D g).toBlocks₂₂ = c g • 1) {π : G → Γ}
    (hπ : Function.Surjective π) (α : Γ →* Matrix I I k) (μ : Γ →* kˣ)
    (hα : ∀ g, a g = α (π g)) (hμ : ∀ g, c g = μ (π g)) {K : Matrix W W k} (hKt : Kᵀ = -K)
    (hKd : ∀ i, K i i = 0) (t : k) {ξ : Matrix I W k} {ζ : Matrix I I k}
    (h₁ : ∀ g, β g + a g * fromCols ξ ζ - fromCols ξ ζ * D g = 0)
    (h₂ : ∀ g, β g + a g * fromCols ξ (ζᵀ + t • (ξ * K * ξᵀ)) -
      fromCols ξ (ζᵀ + t • (ξ * K * ξᵀ)) * D g = 0) :
    ∃ Z : Matrix I I k, (∀ g, β g + a g * fromCols ξ Z - fromCols ξ Z * D g = 0) ∧
      Z - Zᵀ - t • (ξ * K * ξᵀ) = 0 := by
  set q := ξ * K * ξᵀ with hq
  set Δ := ζ - (ζᵀ + t • q) with hΔdef
  have hδα : ∀ g, (D g).toBlocks₂₂ * (a g)ᵀ = c g • 1 := fun g => by
    have h : ((c g)⁻¹ • (D g).toBlocks₂₂) * (a g)ᵀ = 1 := by
      rw [mul_eq_one_comm, Matrix.mul_smul, hαδ g, smul_smul, inv_mul_cancel₀ (hc g), one_smul]
    calc (D g).toBlocks₂₂ * (a g)ᵀ = c g • (((c g)⁻¹ • (D g).toBlocks₂₂) * (a g)ᵀ) := by
          rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ (hc g), one_smul]
      _ = c g • 1 := by rw [h]
  have hI : ∀ g Z, β g + a g * fromCols ξ Z - fromCols ξ Z * D g = 0 ↔
      (β g).toCols₁ + a g * ξ - ξ * (D g).toBlocks₁₁ = 0 ∧
      (β g).toCols₂ + a g * Z - (ξ * (D g).toBlocks₁₂ + Z * (D g).toBlocks₂₂) = 0 :=
    fun g Z => by
      rw [sylvester_cols, hd g, Matrix.mul_zero, add_zero, ← fromCols_zero, fromCols_inj.eq_iff]
  -- the difference of the two complements is equivariant and alternating
  have hΔ : ∀ g, a g * Δ = Δ * (D g).toBlocks₂₂ := fun g => by
    have e1 := ((hI g ζ).mp (h₁ g)).2
    have e2 := ((hI g _).mp (h₂ g)).2
    rw [hΔdef, Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := module) e1 - e2
  have hqt : qᵀ = -q := by
    rw [hq, transpose_mul, transpose_mul, transpose_transpose, hKt, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have hΔt : Δᵀ = -Δ := by
    rw [hΔdef, transpose_sub, transpose_add, transpose_transpose, transpose_smul, hqt, smul_neg]
    abel
  have hΔd : ∀ i, Δ i i = 0 := fun i => by
    have hqd : q i i = 0 := diag_quad_alt hKt hKd ξ i
    simp only [hΔdef, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
      hqd, smul_zero, add_zero, sub_self]
  have hΓΔ : ∀ γ, α γ * Δ * (α γ)ᵀ = (μ γ : k) • Δ := fun γ => by
    obtain ⟨g, rfl⟩ := hπ γ
    rw [← hα g, ← hμ g, hΔ g, Matrix.mul_assoc, hδα g, Matrix.mul_smul, Matrix.mul_one]
  -- average it away
  obtain ⟨Y, hYeq, hYt⟩ := exists_equivariant_sub_transpose hΓ α μ hΓΔ hΔt hΔd
  have hY : ∀ g, a g * Y = Y * (D g).toBlocks₂₂ := fun g => by
    have h := hYeq (π g)
    rw [← hα g, ← hμ g] at h
    have h' := congrArg (· * (D g).toBlocks₂₂) h
    simp only [Matrix.mul_assoc, hαδ g, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h'
    exact (smul_right_inj (hc g)).mp h'
  refine ⟨ζ - Y, fun g => ?_, ?_⟩
  · obtain ⟨hW, hI₁⟩ := (hI g ζ).mp (h₁ g)
    refine (hI g _).mpr ⟨hW, ?_⟩
    rw [Matrix.mul_sub, Matrix.sub_mul, hY g]
    linear_combination (norm := module) hI₁
  · rw [hΔdef] at hYt
    rw [transpose_sub]
    linear_combination (norm := module) -hYt

omit [Monoid G] in
/-- **A stable complement gives a coisotropic one** when the residual action on the plane and the
multiplier factor through a finite group `Γ` of order invertible in `k`. On a lattice of the right
type, with stable complement `(ξ ζ)`, `corner_step` gives a second one `(ξ ζᵀ + ϖ̄ᵉq)`,
`q = ξJ̄₀⁻¹ξᵀ`; their difference `Δ = ζ − ζᵀ − ϖ̄ᵉq` is alternating with `ᾱΔ = Δδ̄`, that is
`ᾱΔᾱᵀ = c̄Δ`. Averaging (`exists_equivariant_sub_transpose`) gives `Y` with `Y − Yᵀ = Δ` and
`ᾱY = Yδ̄`, and `(ξ ζ − Y)` is a coisotropic stable complement. -/
theorem resSplitCo_of_resSplit (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0) {e : ℕ}
    {σ : G → Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O} {ν : G → Oˣ}
    (hC : ∀ g, ∃ C' : Matrix (W ⊕ I) I O, (σ g).toBlocks₂₁ = ϖ ^ e • C' ∧
      C'.map (residue O) = 0)
    (hσ : ∀ g, (σ g)ᵀ * iForm J₀ (ϖ ^ e) * σ g = (ν g : O) • iForm J₀ (ϖ ^ e))
    {Γ : Type*} [Group Γ] [Fintype Γ] (hΓ : (Fintype.card Γ : ResidueField O) ≠ 0)
    {π : G → Γ} (hπ : Function.Surjective π) (α : Γ →* Matrix I I (ResidueField O))
    (μ : Γ →* (ResidueField O)ˣ) (hα : ∀ g, (σ g).toBlocks₁₁.map (residue O) = α (π g))
    (hμ : ∀ g, residue O (ν g : O) = μ (π g)) (hs : ResSplit σ) : ResSplitCo ϖ e J₀ σ := by
  obtain ⟨X, hX⟩ := hs
  have hKt : (J₀⁻¹.map (residue O))ᵀ = -J₀⁻¹.map (residue O) := by
    rw [← transpose_map, inv_transpose_of_alt hJ₀ hJt, Matrix.map_neg _ (map_neg _)]
  have hKd : ∀ i, J₀⁻¹.map (residue O) i i = 0 := fun i => by
    rw [map_apply, inv_diag_of_alt hJ₀ hJt hJd i, map_zero]
  have hc : ∀ g, residue O (ν g : O) ≠ 0 := fun g => ((ν g).isUnit.map (residue O)).ne_zero
  have hrel : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      ((σ g).toBlocks₁₁.map (residue O))ᵀ * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
        residue O (ν g : O) • 1 := fun g => by
    obtain ⟨C', hC₁, hC₂⟩ := hC g
    obtain ⟨hd, hαδ, -⟩ := para_rel hϖ hJ₀ hC₁ hC₂ (hσ g)
    exact ⟨hd, hαδ⟩
  have hX₁ : ∀ g, (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) *
      fromCols X.toCols₁ X.toCols₂ -
        fromCols X.toCols₁ X.toCols₂ * (σ g).toBlocks₂₂.map (residue O) = 0 := fun g => by
    rw [fromCols_toCols]
    exact hX g
  obtain ⟨Z, hZ, hZc⟩ := exists_co_of_two hΓ hc (fun g => (hrel g).1) (fun g => (hrel g).2) hπ
    α μ hα hμ hKt hKd (residue O (ϖ ^ e)) hX₁ fun g => by
      obtain ⟨C', hC₁, hC₂⟩ := hC g
      exact corner_step hϖ hJ₀ hJt hC₁ hC₂ (hσ g) (hX₁ g)
  refine ⟨fromCols X.toCols₁ Z, hZ, ?_⟩
  rw [toCols₁_fromCols, toCols₂_fromCols]
  exact hZc

/-! ## Ribet's lemma for an isotropic plane: the odd-order criterion -/

/-- **Ribet's lemma for an isotropic plane, the odd-order criterion.** Under the hypotheses of
`isotropic_ribet_co` (every residue characteristic), suppose the residual action of `ρ` on the
plane and the residual multiplier factor through a finite group `Γ` of order invertible in `k`.
Then the lattice of `isotropic_ribet_co` has **non-split** reduction: no stable complement to the
plane at all. -/
theorem isotropic_ribet_of_card (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ))
    {Γ : Type*} [Group Γ] [Fintype Γ] (hΓ : (Fintype.card Γ : ResidueField O) ≠ 0)
    {π : G → Γ} (hπ : Function.Surjective π) (α : Γ →* Matrix I I (ResidueField O))
    (μ : Γ →* (ResidueField O)ˣ) (hα : ∀ g, (ρ g).toBlocks₁₁.map (residue O) = α (π g))
    (hμ : ∀ g, residue O (ν g : O) = μ (π g)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  obtain ⟨e, P, σ, h⟩ := isotropic_ribet_co hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ j₀ hspan
  refine ⟨e, P, σ, h, fun hs => h.2.2.2.2.2.1 ?_⟩
  exact resSplitCo_of_resSplit hϖ hJ₀ hJt hJd (fun g => (h.2.2.2.2.1 g).2.2) h.2.2.2.1 hΓ hπ α μ
    (fun g => by rw [(h.2.2.2.2.1 g).2.1, hα g]) hμ hs

/-- **The odd-order criterion in residue characteristic two.** When `2 = 0` in `k` and the
residual action on the plane, with the multiplier, factors through a finite group of **odd**
order, the lattice of `isotropic_ribet_co` has non-split reduction. -/
theorem isotropic_ribet_of_odd (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) = 0)
    [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ))
    {Γ : Type*} [Group Γ] [Fintype Γ] (hodd : Odd (Fintype.card Γ))
    {π : G → Γ} (hπ : Function.Surjective π) (α : Γ →* Matrix I I (ResidueField O))
    (μ : Γ →* (ResidueField O)ˣ) (hα : ∀ g, (ρ g).toBlocks₁₁.map (residue O) = α (π g))
    (hμ : ∀ g, residue O (ν g : O) = μ (π g)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  have hΓ : (Fintype.card Γ : ResidueField O) ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
    exact one_ne_zero
  exact isotropic_ribet_of_card hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ j₀ hspan hΓ hπ α μ hα hμ

/-! ## Witness: trivial reduction on the plane -/

variable (O) in
/-- **The congruence monoid with trivial reduction on the plane**: the `M` of `isoMonoid` with
`M̄₁₁ = 1`. The reduction may act on the middle `W` by any symplectic matrix. -/
def isoMonoidOne (J₀ : Matrix W W O) :
    Submonoid (Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) where
  carrier := {M | M ∈ isoMonoid O J₀ ∧ M.toBlocks₁₁.map (residue O) = 1}
  one_mem' := ⟨(isoMonoid O J₀).one_mem, by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨(isoMonoid O J₀).mul_mem hM.1 hN.1, ?_⟩
    have e : (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ + M.toBlocks₁₂ * N.toBlocks₂₁ := by
      conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N]
      rw [fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    rw [e, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hM.2, hN.2, hN.1.2,
      Matrix.mul_zero, add_zero, Matrix.one_mul]

/-- **The witness, odd-order form, every residue characteristic.** The congruence monoid with
trivial reduction on the plane satisfies every hypothesis of `isotropic_ribet_of_card` with `Γ`
trivial: it has a lattice of type `(1, …, 1, ϖᵉ, …, ϖᵉ)` on which it acts symplectically with
**non-split** reduction, also when `2 = 0` in `k`. -/
theorem isotropic_ribet_of_card_witness (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0) (i₀ : I) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : isoMonoidOne O (I := I) J₀ →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ (isoMonoidOne O J₀).subtype (fun _ => 1) e P σ ∧
        ¬ ResSplit σ := by
  have hmem : (fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 :
      Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) ∈ isoMonoidOne O J₀ :=
    ⟨⟨transvection_symplectic J₀ i₀, by simp⟩, by
      rw [toBlocks_fromBlocks₁₁, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have h1 : fromBlocks 0 (single i₀ (Sum.inr i₀) (1 : O)) 0 0 =
      fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 -
        (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) := by
    rw [show (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) = fromBlocks 1 0 0 1 from
      fromBlocks_one.symm, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  have hspan : (1 : O) • fromBlocks 0 (single i₀ (Sum.inr i₀) 1) 0 0 ∈
      Submodule.span O (Set.range (isoMonoidOne O (I := I) J₀).subtype) := by
    rw [one_smul, h1]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩)
      (Submodule.subset_span ⟨1, by simp⟩)
  exact isotropic_ribet_of_card hϖ hJ₀ hJt hJd _ _ (fun g => by simpa using g.2.1.1)
    (fun g => g.2.1.2) one_ne_zero i₀ (Sum.inr i₀) hspan (Γ := Unit) (by simp)
    (π := fun _ => ()) (fun _ => ⟨1, rfl⟩) 1 1 (fun g => by rw [MonoidHom.one_apply]; exact g.2.2)
    (fun g => by simp)

/-- **Genus three, odd-order form** (`r = 2`, `J₀ = (0 1; −1 0)`), every residue characteristic,
the `2`-adic case included. -/
theorem isotropic_ribet_of_card_witness_genusThree (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (P : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) O)
      (σ : isoMonoidOne O (I := Fin 2) !![0, 1; -1, 0] →*
        Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) O),
      IsotropicRibetCoAt ϖ !![0, 1; -1, 0] (isoMonoidOne O !![0, 1; -1, 0]).subtype (fun _ => 1)
        e P σ ∧ ¬ ResSplit σ :=
  isotropic_ribet_of_card_witness hϖ KlingenWalk.genusTwo_J₀.1 KlingenWalk.genusTwo_J₀.2.1
    (fun i => by fin_cases i <;> rfl) 0

/-! ## Corollaries: groups, Galois images, diagonal planes, lines -/

section Corollaries

variable {H : Type*} [Group H]

/-- If `n ∣ N` and `N ≠ 0` in `k`, then `n ≠ 0` in `k`. For the order of an image. -/
theorem natCast_card_range_ne_zero {k : Type*} [Field k] {Γ : Type*} [Group Γ] [Finite Γ]
    (φ : H →* Γ) (h : (Nat.card Γ : k) ≠ 0) : (Nat.card φ.range : k) ≠ 0 := by
  obtain ⟨t, ht⟩ := Subgroup.card_subgroup_dvd_card φ.range
  intro h0
  apply h
  rw [ht, Nat.cast_mul, h0, zero_mul]

/-- **The odd-order criterion through a homomorphism.** If the residual plane action and the
residual multiplier factor through a homomorphism `φ` of groups to a finite group, it is enough
that the **image** of `φ` has order invertible in `k`. -/
theorem isotropic_ribet_of_hom (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : H → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ))
    {Γ : Type*} [Group Γ] [Finite Γ] (φ : H →* Γ)
    (hΓ : (Nat.card φ.range : ResidueField O) ≠ 0) (α : Γ →* Matrix I I (ResidueField O))
    (μ : Γ →* (ResidueField O)ˣ) (hα : ∀ g, (ρ g).toBlocks₁₁.map (residue O) = α (φ g))
    (hμ : ∀ g, residue O (ν g : O) = μ (φ g)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  have : Fintype φ.range := Fintype.ofFinite _
  exact isotropic_ribet_of_card hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ j₀ hspan
    (by rwa [Fintype.card_eq_nat_card]) φ.rangeRestrict_surjective (α.comp φ.range.subtype)
    (μ.comp φ.range.subtype) (fun g => by simp [hα g]) (fun g => by simp [hμ g])

variable (O) in
/-- **The residual action on the plane**, `g ↦ ρ̄₁₁(g)`: multiplicative because `C̄ = 0`. -/
def planeRes (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) : G →* Matrix I I (ResidueField O) where
  toFun g := (ρ g).toBlocks₁₁.map (residue O)
  map_one' := by
    rw [map_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
      Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' g h := by
    have e : (ρ g * ρ h).toBlocks₁₁ =
        (ρ g).toBlocks₁₁ * (ρ h).toBlocks₁₁ + (ρ g).toBlocks₁₂ * (ρ h).toBlocks₂₁ := by
      conv_lhs => rw [← fromBlocks_toBlocks (ρ g), ← fromBlocks_toBlocks (ρ h)]
      rw [fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    rw [map_mul, e, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hc h,
      Matrix.mul_zero, add_zero]

/-- **The residual image of the plane and the multiplier**, `g ↦ (ρ̄₁₁(g), ν̄(g))` in
`GL_I(k) × kˣ`. -/
noncomputable def planeImage (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : H →* Oˣ)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) :
    H →* (Matrix I I (ResidueField O))ˣ × (ResidueField O)ˣ :=
  (planeRes O ρ hc).toHomUnits.prod ((Units.map (residue O).toMonoidHom).comp ν)

/-- **Ribet's lemma for an isotropic plane, Galois form.** Let `H` be a group (a Galois group),
`ρ : H → GSp(O)` with `ρ ⊗ K` absolutely irreducible (`K[ρ(H)] = M(K)`), multiplier a character
`ν`, and reduction stabilising an isotropic plane. If the residue field is finite and its
characteristic does not divide the order of the residual image of the plane and the multiplier
(`planeImage`), then there is a lattice of type `(1, …, 1, ϖᵉ, …, ϖᵉ)`, with the same
multiplier, whose reduction is a **non-split** extension. This holds in every residue
characteristic, `2` included; the residual image is automatically finite. -/
theorem isotropic_ribet_galois (hϖ : Irreducible ϖ) [Finite (ResidueField O)]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [Nonempty I] [LinearOrder I]
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : H →* Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤)
    (hp : ¬ ringChar (ResidueField O) ∣ Nat.card (planeImage ρ ν hc).range) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact isotropic_ribet_of_hom hϖ hJ₀ hJt hJd ρ ν hsym hc hb i (Sum.inr i) (hspan _)
    (planeImage ρ ν hc) ((CharP.cast_eq_zero_iff _ (ringChar _) _).not.mpr hp)
    ((Units.coeHom _).comp (MonoidHom.fst _ _)) (MonoidHom.snd _ _) (fun _ => rfl)
    (fun _ => rfl)

omit [DecidableEq I] in
/-- In a finite field `k`, `|(kˣ)^I × kˣ| = (q − 1)^{|I| + 1}` is `±1` in `k`, so not `0`. -/
theorem natCast_card_diag_ne_zero {k : Type*} [Field k] [Finite k] :
    (Nat.card ((I → kˣ) × kˣ) : k) ≠ 0 := by
  have hq : (Nat.card k : k) = 0 := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    simp
  have hk : ((Nat.card kˣ : ℕ) : k) = -1 := by
    rw [Nat.card_units, Nat.cast_sub Nat.card_pos, Nat.cast_one, hq, zero_sub]
  rw [Nat.card_prod, Nat.card_pi, Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow,
    hk]
  simp

variable (O) in
/-- The diagonal entries of a diagonal residual plane action, each a character to `kˣ`. -/
noncomputable def diagUnits (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (hdiag : ∀ g i j, i ≠ j → residue O ((ρ g).toBlocks₁₁ i j) = 0) (i : I) :
    H →* (ResidueField O)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => planeRes O ρ hc g i i
      map_one' := by rw [map_one, one_apply_eq]
      map_mul' := fun g h => by
        rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single i]
        · intro j _ hj
          change residue O ((ρ g).toBlocks₁₁ i j) * _ = 0
          rw [hdiag g i j (Ne.symm hj), zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi }

/-- `(d, c) ↦ diag(d)`, from `(kˣ)^I × kˣ` to `M_I(k)`. -/
def diagMat {k : Type*} [Field k] : (I → kˣ) × kˣ →* Matrix I I k where
  toFun x := diagonal fun i => (x.1 i : k)
  map_one' := by simp
  map_mul' x y := by simp [diagonal_mul_diagonal]

/-- **Ribet's lemma for an isotropic plane on which the reduction is diagonal**, Galois form.
If the residue field is finite and the residual action on the plane is diagonal (a sum of
characters), the lattice of `isotropic_ribet_co` has **non-split** reduction, in **every**
residue characteristic with no further condition: the plane characters and the multiplier take
values in `kˣ`, of order `q − 1` prime to `p`. -/
theorem isotropic_ribet_diagonal (hϖ : Irreducible ϖ) [Finite (ResidueField O)]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [Nonempty I] [LinearOrder I]
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : H →* Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤)
    (hdiag : ∀ g i j, i ≠ j → residue O ((ρ g).toBlocks₁₁ i j) = 0) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set φ : H →* (I → (ResidueField O)ˣ) × (ResidueField O)ˣ :=
    (MonoidHom.pi (diagUnits O ρ hc hdiag)).prod ((Units.map (residue O).toMonoidHom).comp ν)
  refine isotropic_ribet_of_hom hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ (Sum.inr i₀) (hspan _) φ
    (natCast_card_range_ne_zero φ natCast_card_diag_ne_zero) diagMat (MonoidHom.snd _ _)
    (fun g => ?_) (fun _ => rfl)
  change _ = diagonal fun i => planeRes O ρ hc g i i
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq]
    rfl
  · rw [diagonal_apply_ne _ hij, map_apply]
    exact hdiag g i j hij

/-- **Ribet's lemma when the plane is a line over a finite field `k'`** (the shape of complex
multiplication at an inert prime: a nonsplit Cartan), Galois form. Let `k'` be a finite field
acting on the plane through `ι : k' → M_I(k)`, and let the residual plane action be `ι ∘ χ` for a
character `χ : H → k'ˣ`. Then the lattice of `isotropic_ribet_co` has **non-split** reduction, in
every residue characteristic: `|k'ˣ × kˣ| = (q' − 1)(q − 1)` is `1` in `k`. -/
theorem isotropic_ribet_field (hϖ : Irreducible ϖ) [Finite (ResidueField O)]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [Nonempty I] [LinearOrder I]
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : H →* Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤)
    {k' : Type*} [Field k'] [Finite k'] (ι : k' →+* Matrix I I (ResidueField O))
    (χ : H →* k'ˣ) (hχ : ∀ g, (ρ g).toBlocks₁₁.map (residue O) = ι (χ g)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : H →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  -- `|k'|` and `|k|` vanish in `k`
  have hq' : (Nat.card k' : k') = 0 := by
    have := Fintype.ofFinite k'
    rw [Nat.card_eq_fintype_card]
    simp
  have hq'k : (Nat.card k' : ResidueField O) = 0 := by
    have e := congrArg (fun M : Matrix I I (ResidueField O) => M i₀ i₀)
      (map_natCast ι (Nat.card k'))
    simp only [hq', map_zero, Matrix.zero_apply] at e
    rw [e.trans (Matrix.natCast_apply ..)]
    simp
  have hq : (Nat.card (ResidueField O) : ResidueField O) = 0 := by
    have := Fintype.ofFinite (ResidueField O)
    rw [Nat.card_eq_fintype_card]
    simp
  have hcard : (Nat.card (k'ˣ × (ResidueField O)ˣ) : ResidueField O) ≠ 0 := by
    rw [Nat.card_prod, Nat.card_units, Nat.card_units, Nat.cast_mul, Nat.cast_sub Nat.card_pos,
      Nat.cast_sub Nat.card_pos, hq'k, hq]
    simp
  exact isotropic_ribet_of_hom hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ (Sum.inr i₀) (hspan _)
    (χ.prod ((Units.map (residue O).toMonoidHom).comp ν)) (natCast_card_range_ne_zero _ hcard)
    ((ι.toMonoidHom.comp (Units.coeHom k')).comp (MonoidHom.fst _ _)) (MonoidHom.snd _ _)
    (fun g => hχ g) (fun _ => rfl)

end Corollaries

omit [Monoid G] [DecidableEq I] in
/-- **For a line every stable complement is coisotropic**: with one plane index, `ζ − ζᵀ = 0`
and `ξJ̄₀⁻¹ξᵀ` has zero diagonal. -/
theorem resSplitCo_of_resSplit_subsingleton [Subsingleton I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0) {e : ℕ}
    {σ : G → Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O} (hs : ResSplit σ) : ResSplitCo ϖ e J₀ σ := by
  obtain ⟨X, hX⟩ := hs
  have hKt : (J₀⁻¹.map (residue O))ᵀ = -J₀⁻¹.map (residue O) := by
    rw [← transpose_map, inv_transpose_of_alt hJ₀ hJt, Matrix.map_neg _ (map_neg _)]
  have hKd : ∀ i, J₀⁻¹.map (residue O) i i = 0 := fun i => by
    rw [map_apply, inv_diag_of_alt hJ₀ hJt hJd i, map_zero]
  refine ⟨X, hX, ?_⟩
  ext i j
  obtain rfl := Subsingleton.elim i j
  rw [Matrix.sub_apply, Matrix.sub_apply, transpose_apply, sub_self, Matrix.smul_apply,
    diag_quad_alt hKt hKd, smul_zero, sub_zero, Matrix.zero_apply]

/-- **Ribet's lemma for an isotropic line, in every residue characteristic, from the isotropic
walk**: the lattice of `isotropic_ribet_co` has non-split reduction when the plane is a line.
This is the shape of `klingen_ribet`, which needed no condition on `2` for this reason. -/
theorem isotropic_ribet_subsingleton (hϖ : Irreducible ϖ) [LinearOrder I] [Subsingleton I]
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  obtain ⟨e, P, σ, h⟩ := isotropic_ribet_co hϖ hJ₀ hJt hJd ρ ν hsym hc hb i₀ j₀ hspan
  exact ⟨e, P, σ, h, fun hs => h.2.2.2.2.2.1 (resSplitCo_of_resSplit_subsingleton hJ₀ hJt hJd hs)⟩

end TauTrack.LatticeWalks.OddOrder
