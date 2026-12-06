module

public import TauTrack.SerreDerivative.RankinCohen
import Mathlib.Tactic

/-!
# The modular Hessian of any modular form is a cusp form

For `f` of weight `k` for `SL(2, ℤ)`, the modular Hessian

  `H(f) = k · f · D²f − (k + 1) · (Df)²`

is a cusp form of weight `2k + 4` (`hessianForm`). In `Hessian.lean` this was shown only for
polynomials in `E₄`, `E₆`, through the `sl₂` relations; here it is proved from the transformation
law of `D`, for every modular form.

With `κ_γ(z) = (2πi)⁻¹ c/(cz + d)` (`kap`):

* `D_kap`: `D κ = −κ²`.
* `D_slash_of_invariant'`: `(Df) ∣[k+2] γ = Df + k κ f`.
* `D_D_slash_of_invariant`: `(D²f) ∣[k+4] γ = D²f + (2k + 2) κ Df + k (k + 1) κ² f`.
  Proof: apply the law of `D` to `Df ∣[k+2] γ = Df + k κ f` and use `D κ = −κ²`.
* `hessianFun_slash`: **`H(f) ∣[2k+4] γ = H(f)`**: the terms in `κ` and `κ²` cancel.
* `hessianForm_E₄`: `H(E₄) = 960 Δ`, `hessianForm_E₆`: `H(E₆) = −3024 E₄ Δ`, now as identities
  of cusp forms of weights 12 and 16.

The second Rankin–Cohen bracket of `f` with itself is `[f, f]₂ = (k + 1) · H(f)` (for `E₄`:
`5 · 960 Δ = 4800 Δ`). Classical (references for the Rankin–Cohen brackets in `RankinCohen.lean`).
The transformation law of `D` is Mathlib's `normalizedDerivOfComplex_SL_slash`, through
`D_slash_of_invariant` of `RankinCohen.lean`.

Batch S23(b) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries Derivative Filter Topology
open scoped Real Manifold MatrixGroups

namespace TauTrack

/-- `κ_γ(z) = (2πi)⁻¹ c/(cz + d)`. -/
noncomputable def kap (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / denom γ z)

theorem hasDerivAt_kap (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (kap γ ∘ ofComplex)
      ((2 * π * Complex.I)⁻¹ * (-((γ 1 0 : ℂ) * (γ 1 0 : ℂ)) / denom γ z ^ 2)) (z : ℂ) := by
  have hne : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    have := denom_ne_zero γ z
    rwa [ModularGroup.denom_apply] at this
  have h2 : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) (z : ℂ) := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have h3 := ((hasDerivAt_const (z : ℂ) (γ 1 0 : ℂ)).div h2 hne).const_mul (2 * π * Complex.I)⁻¹
  have heq : kap γ ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun w : ℂ =>
      (2 * π * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, kap, ofComplex_apply_of_im_pos hw]
    rfl
  have h4 := h3.congr_of_eventuallyEq heq
  convert h4 using 1
  rw [ModularGroup.denom_apply]
  ring

theorem mdifferentiable_kap (γ : SL(2, ℤ)) : MDiff (kap γ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have := (hasDerivAt_kap γ ⟨w, hw⟩).differentiableAt
  exact this.differentiableWithinAt

/-- `D κ = −κ²`. -/
theorem D_kap (γ : SL(2, ℤ)) (z : ℍ) : D (kap γ) z = -(kap γ z) ^ 2 := by
  have hne := denom_ne_zero γ z
  change (2 * π * Complex.I)⁻¹ * deriv (kap γ ∘ ofComplex) (z : ℂ) = _
  rw [(hasDerivAt_kap γ z).deriv, kap]
  field_simp

/-- `(Df) ∣[k+2] γ = Df + k κ f`. -/
theorem D_slash_of_invariant' {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) {γ : SL(2, ℤ)}
    (h : f ∣[k] γ = f) : D f ∣[k + 2] γ = D f + (k : ℂ) • (kap γ * f) := by
  rw [D_slash_of_invariant hf h]
  congr 1
  funext z
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, kap]
  ring

/-- `(D²f) ∣[k+4] γ = D²f + (2k + 2) κ Df + k (k + 1) κ² f`. -/
theorem D_D_slash_of_invariant {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) {γ : SL(2, ℤ)}
    (h : f ∣[k] γ = f) (z : ℍ) :
    (D (D f) ∣[k + 2 + 2] γ) z = D (D f) z + (2 * (k : ℂ) + 2) * kap γ z * D f z +
      (k : ℂ) * ((k : ℂ) + 1) * kap γ z ^ 2 * f z := by
  have hDf : MDiff (D f) := normalizedDerivOfComplex_mdifferentiable hf
  have hκ := mdifferentiable_kap γ
  have h1 := normalizedDerivOfComplex_SL_slash (k := k + 2) hDf (γ := γ)
  rw [D_slash_of_invariant' hf h] at h1
  have h2 : D (D f + (k : ℂ) • (kap γ * f)) =
      D (D f) + (k : ℂ) • (D (kap γ) * f + kap γ * D f) := by
    rw [normalizedDerivOfComplex_add _ _ hDf ((hκ.mul hf).const_smul _),
      normalizedDerivOfComplex_smul _ _ (hκ.mul hf), normalizedDerivOfComplex_mul _ _ hκ hf]
  rw [h2] at h1
  have h3 := congrFun h1 z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, D_kap] at h3
  have e : (2 * π * Complex.I)⁻¹ * ((γ 1 0 : ℂ) / denom γ z) = kap γ z := rfl
  push_cast at h3
  linear_combination -h3 + ((k : ℂ) + 2) * (D f z + k * (kap γ z * f z)) * e

/-- The modular Hessian `H(f) = k f D²f − (k + 1) (Df)²` as a function. -/
noncomputable def hessianFun (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (k : ℂ) • (f * D (D f)) - ((k : ℂ) + 1) • (D f * D f)

theorem hessianFun_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    hessianFun k f z = k * (f z * D (D f) z) - ((k : ℂ) + 1) * (D f z * D f z) := rfl

/-- **The modular Hessian is invariant of weight `2k + 4`.** -/
theorem hessianFun_slash {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) {γ : SL(2, ℤ)}
    (h : f ∣[k] γ = f) : hessianFun k f ∣[2 * k + 4] γ = hessianFun k f := by
  have e1 : (f * D (D f)) ∣[2 * k + 4] γ = f ∣[k] γ * (D (D f) ∣[k + 2 + 2] γ) := by
    rw [show 2 * k + 4 = k + (k + 2 + 2) by ring]
    exact mul_slash_SL2 k (k + 2 + 2) γ f (D (D f))
  have e2 : (D f * D f) ∣[2 * k + 4] γ = D f ∣[k + 2] γ * (D f ∣[k + 2] γ) := by
    rw [show 2 * k + 4 = (k + 2) + (k + 2) by ring]
    exact mul_slash_SL2 (k + 2) (k + 2) γ (D f) (D f)
  unfold hessianFun
  rw [SlashAction.sub_slash, smul_slash_SL, smul_slash_SL, e1, e2, h,
    D_slash_of_invariant' hf h]
  funext z
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul,
    D_D_slash_of_invariant hf h z]
  ring

theorem mdifferentiable_hessianFun {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (hessianFun k f) := by
  have hDf : MDiff (D f) := normalizedDerivOfComplex_mdifferentiable hf
  exact ((hf.mul (normalizedDerivOfComplex_mdifferentiable hDf)).const_smul _).sub
    ((hDf.mul hDf).const_smul _)

theorem isZeroAtImInfty_hessianFun {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f)
    (hfb : IsBoundedAtImInfty f) : IsZeroAtImInfty (hessianFun k f) := by
  have hDf : MDiff (D f) := normalizedDerivOfComplex_mdifferentiable hf
  have hDz : IsZeroAtImInfty (D f) := isZeroAtImInfty_normalizedDerivOfComplex hf hfb
  have hDb : IsBoundedAtImInfty (D f) := isBoundedAtImInfty_normalizedDerivOfComplex hf hfb
  have h1 : IsZeroAtImInfty (f * D (D f)) :=
    hfb.mul_zeroAtFilter (isZeroAtImInfty_normalizedDerivOfComplex hDf hDb)
  have h2 : IsZeroAtImInfty (D f * D f) := hDb.mul_zeroAtFilter hDz
  have h3 := (h1.smul (k : ℂ)).add (h2.smul ((k : ℂ) + 1)).neg
  rw [← sub_eq_add_neg] at h3
  exact h3

theorem hessianFun_slash_modularForm {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    hessianFun k (⇑f) ∣[2 * k + 4] γ = hessianFun k (⇑f) :=
  hessianFun_slash (f := ⇑f) f.holo' (SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)

/-- **The modular Hessian of a modular form of weight `k` is a cusp form of weight `2k + 4`.** -/
noncomputable def hessianForm {k : ℤ} (f : ModularForm 𝒮ℒ k) : CuspForm 𝒮ℒ (2 * k + 4) where
  toFun := hessianFun k (⇑f)
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact hessianFun_slash_modularForm f γ
  holo' := mdifferentiable_hessianFun (f := ⇑f) f.holo'
  zero_at_cusps' := by
    intro c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have h := hessianFun_slash_modularForm f γ
    rw [h]
    exact isZeroAtImInfty_hessianFun (f := ⇑f) f.holo' (ModularFormClass.bdd_at_infty f)

theorem hessianForm_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    hessianForm f z = k * (f z * D (D (⇑f)) z) - ((k : ℂ) + 1) * (D (⇑f) z * D (⇑f) z) := rfl

/-- **`H(E₄) = 960 Δ`** as a cusp form of weight 12. -/
theorem hessianForm_E₄ (z : ℍ) : hessianForm E₄ z = 960 * discriminant z := by
  rw [hessianForm_apply, ← hessian_E₄ z]
  push_cast
  ring

/-- **`H(E₆) = −3024 E₄ Δ`** as a cusp form of weight 16. -/
theorem hessianForm_E₆ (z : ℍ) : hessianForm E₆ z = -3024 * (E₄ z * discriminant z) := by
  rw [hessianForm_apply, ← hessian_E₆ z]
  push_cast
  ring

end TauTrack
