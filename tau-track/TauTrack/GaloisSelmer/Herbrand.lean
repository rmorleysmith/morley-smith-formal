module

public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Smoothing
public import Mathlib.Tactic.NormNum.Prime
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity

/-!
# Eigenspaces of the cyclotomic class group killed by Stickelberger (S74 §3g)

Let `K` be the `m`-th cyclotomic field and `f : Cl(K) → κ` an additive map that is `χ`-equivariant:
`f([σ 𝔞]) = χ(σ) f([𝔞])`. TauCeti's Stickelberger theorem says that the ideal
`∏_σ (σ⁻¹ 𝔞) ^ ⌊b c(σ) / m⌋` is principal for `b` prime to `m`. Applying `f` gives

  `(∑_σ ⌊b c(σ) / m⌋ χ(σ)⁻¹) · f([𝔞]) = 0`,

so `f = 0` as soon as the **Stickelberger scalar** `∑_σ ⌊b c(σ) / m⌋ χ(σ)⁻¹` is nonzero
(`eq_zero_of_stickelbergerScalar_ne_zero`). This is the mechanism of Herbrand's theorem: for
`χ = ω^{1−k}` the scalar is `(b − b^k) B_k / k` modulo `ℓ` up to a unit.

For `m = ℓ ∈ {13, 61}` and `χ = ω^{±3}` the scalar at `b = 2` is computed and is nonzero, so the
`ω³`- and `ω⁻³`-parts of the class group of `ℚ(μ_ℓ)` vanish
(`cyclotomic13_eigen_eq_zero`, `cyclotomic61_eigen_eq_zero`). Herbrand's theorem gets the same
result from `13 ∤ B₁₀`, `13 ∤ B₄`, `61 ∤ B₅₈`, `61 ∤ B₄`.
-/

@[expose] public section

open NumberField IsCyclotomicExtension.Rat
open scoped Pointwise nonZeroDivisors

namespace TauTrack.GaloisSelmer

section Stickelberger

variable {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
  {κ : Type*} [CommRing κ]

theorem smul_mem_nonZeroDivisors_ideal (σ : Gal(K/ℚ)) {I : Ideal (𝓞 K)}
    (hI : I ∈ (Ideal (𝓞 K))⁰) : σ • I ∈ (Ideal (𝓞 K))⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero] at hI ⊢
  intro h
  apply hI
  have := congrArg (σ⁻¹ • ·) h
  simpa [smul_smul] using this

variable (m) in
/-- **The Stickelberger scalar** `∑_σ ⌊b c(σ) / m⌋ χ(σ)⁻¹` by which the positively smoothed
Stickelberger element `(b − σ_b) θ` acts on a `χ`-eigenvector. -/
noncomputable def stickelbergerScalar (b : ℕ) (χ : Gal(K/ℚ) →* κˣ) : κ :=
  ∑ σ : Gal(K/ℚ), ((b * (galEquivZMod m K σ : ZMod m).val / m : ℕ) : κ) * ((χ σ)⁻¹ : κˣ)

/-- **Stickelberger kills every eigenvector with nonzero scalar.** If `f : Cl(K) → κ` is additive
and `χ`-equivariant, and the Stickelberger scalar of `b` (prime to `m`) is nonzero, then `f = 0`. -/
theorem eq_zero_of_stickelbergerScalar_ne_zero [NoZeroDivisors κ] (hm : 2 ≤ m) {b : ℕ} (hb : b.Coprime m)
    (χ : Gal(K/ℚ) →* κˣ) (f : Additive (ClassGroup (𝓞 K)) →+ κ)
    (hf : ∀ (σ : Gal(K/ℚ)) (I : (Ideal (𝓞 K))⁰),
      f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ideal σ I.2⟩)) =
        χ σ * f (Additive.ofMul (ClassGroup.mk0 I)))
    (hs : stickelbergerScalar m b χ ≠ 0) : f = 0 := by
  ext x
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective (Additive.toMul x)
  set n : Gal(K/ℚ) → ℕ := fun σ ↦ b * (galEquivZMod m K σ : ZMod m).val / m
  let J : Gal(K/ℚ) → (Ideal (𝓞 K))⁰ := fun σ ↦
    ⟨σ⁻¹ • I.1, smul_mem_nonZeroDivisors_ideal σ⁻¹ I.2⟩
  have hP : ClassGroup.mk0 (∏ σ, J σ ^ n σ) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    convert Ideal.isPrincipal_prod_inv_smul_pow_mul_div hm hb I.1 using 1
    simp [J, n]
  have key := congrArg (fun c ↦ f (Additive.ofMul c)) hP
  simp only [map_prod, map_pow, ofMul_prod, ofMul_pow, map_sum, map_nsmul, ofMul_one,
    map_zero] at key
  have hJ (σ : Gal(K/ℚ)) : f (Additive.ofMul (ClassGroup.mk0 (J σ))) =
      ((χ σ)⁻¹ : κˣ) * f (Additive.ofMul (ClassGroup.mk0 I)) := by
    have h := hf σ (J σ)
    have hσ : (⟨σ • (J σ).1, smul_mem_nonZeroDivisors_ideal σ (J σ).2⟩ : (Ideal (𝓞 K))⁰) = I :=
      Subtype.ext (by simp [J, smul_smul])
    rw [hσ] at h
    rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp only [hJ, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul] at key
  exact (mul_eq_zero.1 key).resolve_left hs

variable (m) in
/-- The Stickelberger scalar of a character pulled back from `(ℤ/m)ˣ`, as a sum over residues. -/
theorem stickelbergerScalar_comp_galEquivZMod (b : ℕ) (ψ : (ZMod m)ˣ →* κˣ) :
    stickelbergerScalar m b (ψ.comp (galEquivZMod m K).toMonoidHom) =
      ∑ a : (ZMod m)ˣ, ((b * (a : ZMod m).val / m : ℕ) : κ) * ((ψ a)⁻¹ : κˣ) :=
  Fintype.sum_equiv (galEquivZMod m K).toEquiv _ _ fun _ ↦ rfl

end Stickelberger

/-! ## The `ω^{±3}` parts at `ℓ = 13` and `ℓ = 61` -/

section Examples

/-- The character `a ↦ a^j` of `Gal(ℚ(μ_ℓ)/ℚ) ≅ (ℤ/ℓ)ˣ`, i.e. `ω^j`. -/
noncomputable abbrev cycloGalPow (ℓ : ℕ) [NeZero ℓ] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] (j : ℕ) : Gal(K/ℚ) →* (ZMod ℓ)ˣ :=
  (powMonoidHom j).comp (galEquivZMod ℓ K).toMonoidHom

theorem stickelbergerScalar_thirteen_three :
    ∑ a : (ZMod 13)ˣ, ((2 * (a : ZMod 13).val / 13 : ℕ) : ZMod 13) * ((a ^ 3)⁻¹ : (ZMod 13)ˣ) ≠ 0 := by
  decide +kernel

theorem stickelbergerScalar_thirteen_nine :
    ∑ a : (ZMod 13)ˣ, ((2 * (a : ZMod 13).val / 13 : ℕ) : ZMod 13) * ((a ^ 9)⁻¹ : (ZMod 13)ˣ) ≠ 0 := by
  decide +kernel

theorem stickelbergerScalar_sixtyOne_three :
    ∑ a : (ZMod 61)ˣ, ((2 * (a : ZMod 61).val / 61 : ℕ) : ZMod 61) * ((a ^ 3)⁻¹ : (ZMod 61)ˣ) ≠ 0 := by
  decide +kernel

theorem stickelbergerScalar_sixtyOne_fiftySeven :
    ∑ a : (ZMod 61)ˣ, ((2 * (a : ZMod 61).val / 61 : ℕ) : ZMod 61) * ((a ^ 57)⁻¹ : (ZMod 61)ˣ) ≠ 0 := by
  decide +kernel

variable {K : Type*} [Field K] [NumberField K]

/-- **The `ω³` and `ω⁻³ = ω⁹` parts of the class group of `ℚ(μ₁₃)` vanish**: every additive map
`Cl(ℚ(μ₁₃)) → 𝔽₁₃` that is `ω^j`-equivariant, `j ∈ {3, 9}`, is zero. Herbrand: `13 ∤ B₁₀, B₄`. -/
theorem cyclotomic13_eigen_eq_zero [IsCyclotomicExtension {13} ℚ K] {j : ℕ} (hj : j = 3 ∨ j = 9)
    (f : Additive (ClassGroup (𝓞 K)) →+ ZMod 13)
    (hf : ∀ (σ : Gal(K/ℚ)) (I : (Ideal (𝓞 K))⁰),
      f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ideal σ I.2⟩)) =
        cycloGalPow 13 K j σ * f (Additive.ofMul (ClassGroup.mk0 I))) :
    f = 0 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine eq_zero_of_stickelbergerScalar_ne_zero (m := 13) (by norm_num) (b := 2) (by norm_num) (cycloGalPow 13 K j) f hf ?_
  rw [stickelbergerScalar_comp_galEquivZMod]
  simp only [powMonoidHom_apply]
  rcases hj with rfl | rfl
  exacts [stickelbergerScalar_thirteen_three, stickelbergerScalar_thirteen_nine]

/-- **The `ω³` and `ω⁻³ = ω⁵⁷` parts of the class group of `ℚ(μ₆₁)` vanish.** Herbrand:
`61 ∤ B₅₈, B₄`. -/
theorem cyclotomic61_eigen_eq_zero [IsCyclotomicExtension {61} ℚ K] {j : ℕ} (hj : j = 3 ∨ j = 57)
    (f : Additive (ClassGroup (𝓞 K)) →+ ZMod 61)
    (hf : ∀ (σ : Gal(K/ℚ)) (I : (Ideal (𝓞 K))⁰),
      f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ideal σ I.2⟩)) =
        cycloGalPow 61 K j σ * f (Additive.ofMul (ClassGroup.mk0 I))) :
    f = 0 := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  refine eq_zero_of_stickelbergerScalar_ne_zero (m := 61) (by norm_num) (b := 2) (by norm_num) (cycloGalPow 61 K j) f hf ?_
  rw [stickelbergerScalar_comp_galEquivZMod]
  simp only [powMonoidHom_apply]
  rcases hj with rfl | rfl
  exacts [stickelbergerScalar_sixtyOne_three, stickelbergerScalar_sixtyOne_fiftySeven]

end Examples

end TauTrack.GaloisSelmer
