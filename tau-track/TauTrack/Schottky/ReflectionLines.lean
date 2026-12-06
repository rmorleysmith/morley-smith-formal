module

public import TauTrack.Systole.Epstein
import Mathlib.Tactic

/-!
# The reflection lines are gradient lines of every invariant function

The modular group `SL(2, ℤ)` is normalised by the orientation-reversing reflections of the upper half-plane. The three
sides of the standard fundamental domain are fixed lines of three of them:

* `x = 0`, from `i` up to the cusp, fixed by `τ ↦ −τ̄` (`reflect`);
* `x = −1/2`, from `ρ` up to the cusp, fixed by `τ ↦ −1 − τ̄ = T⁻¹(−τ̄)`;
* the arc `|τ| = 1`, from `i` to `ρ`, fixed by `τ ↦ 1/τ̄ = S(−τ̄)`.

If a differentiable function `F` is invariant under a map `m` that fixes `z₀`, the chain rule gives `L ∘ R = L` for the
derivatives `L = DF(z₀)`, `R = Dm(z₀)` (`comp_fderiv_eq_of_eventuallyEq`; this generalises
`fderiv_eq_zero_of_comp_eq` of `Systole/Epstein.lean` from a complex multiplier to any real-linear derivative), so
`L` kills every `v` with `R v = −v` (`apply_eq_zero_of_comp_eq_of_neg`). For a reflection, `R` is the reflection of the
tangent plane in the fixed line, and the `(−1)`-eigenvector is the normal: **the derivative of an invariant function
vanishes in the normal direction along the fixed line, so the gradient is tangent to it, and the fixed line is a
gradient flow line.**

* `realEisenstein_reflect`: **`E*(−τ̄, s) = E*(τ, s)`** (the term of `(c, d)` goes to the term of `(−c, d)`), and with
  `realEisenstein_smul` the other two reflections (`realEisenstein_reflectHalf`, `realEisenstein_reflectArc`).
* `fderiv_realEisenstein_re_zero`, `fderiv_realEisenstein_re_neg_half`: **`∂E*/∂x = 0` on `x = 0` and on `x = −1/2`**,
  for every `s > 1`;
* `fderiv_realEisenstein_arc`: **the radial derivative `D E*(τ)(τ) = 0` on `|τ| = 1`**.

So the three sides of the fundamental domain are gradient lines of `E*(·, s)` for every `s > 1`: the geodesics from the
cusp to `i` and to `ρ`, and from `i` to `ρ`. The same argument applies to every smooth function invariant under the
extended modular group `PGL(2, ℤ)` (for example `det′Δ = (y⁶|Δ|²)^{1/12}`, `[hand]`; `Δ(−τ̄) = conj Δ(τ)` because its
`q`-coefficients are real).

S46 stage 6(b) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

namespace TauTrack.Schottky

open UpperHalfPlane ModularGroup Complex Filter Topology TauTrack.Systole
open scoped MatrixGroups

/-! ## The chain rule at a fixed point -/

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The chain rule at a fixed point**: if `F ∘ m = F` near `z₀` and `m z₀ = z₀`, then `DF(z₀) ∘ Dm(z₀) = DF(z₀)`. -/
theorem comp_fderiv_eq_of_eventuallyEq {F : E → G} {L : E →L[𝕜] G} {m : E → E} {R : E →L[𝕜] E} {z₀ : E}
    (hF : HasFDerivAt F L z₀) (hm : HasFDerivAt m R z₀) (hmz : m z₀ = z₀) (hinv : F ∘ m =ᶠ[𝓝 z₀] F) :
    L.comp R = L := by
  have hF' : HasFDerivAt F L (m z₀) := by rw [hmz]; exact hF
  exact (hF'.comp z₀ hm).unique (hF.congr_of_eventuallyEq hinv)

end General

/-- **The derivative kills the `(−1)`-eigenvectors**: `L ∘ R = L` and `R v = −v` give `L v = 0`. -/
theorem apply_eq_zero_of_comp_eq_of_neg {𝕜 : Type*} [RCLike 𝕜] {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {L : E →L[𝕜] G} {R : E →L[𝕜] E}
    (h : L.comp R = L) {v : E} (hv : R v = -v) : L v = 0 := by
  have h1 := congrArg (fun T : E →L[𝕜] G => T v) h
  simp only [ContinuousLinearMap.comp_apply, hv, map_neg] at h1
  have h2 : (2 : 𝕜) • L v = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## The three reflections -/

/-- The reflection `τ ↦ −τ̄` of the upper half-plane in the imaginary axis. -/
def reflect (τ : ℍ) : ℍ := ⟨-(starRingEnd ℂ) (τ : ℂ), by simpa using τ.im_pos⟩

theorem coe_reflect (τ : ℍ) : ((reflect τ : ℍ) : ℂ) = -(starRingEnd ℂ) (τ : ℂ) := rfl

theorem im_reflect (τ : ℍ) : (reflect τ).im = τ.im := by
  change ((reflect τ : ℍ) : ℂ).im = (τ : ℂ).im
  simp [coe_reflect]

/-- `(c, d) ↦ (−c, d)`, an involution of `ℤ²`. -/
def negFirst : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun x := ![-x 0, x 1]
  invFun x := ![-x 0, x 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

/-- The term of `(c, d)` at `−τ̄` is the term of `(−c, d)` at `τ`: `|c(−τ̄) + d| = |conj(−cτ + d)|`. -/
theorem epsteinTerm_reflect (s : ℝ) (τ : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s (reflect τ) x = epsteinTerm s τ (negFirst x) := by
  unfold epsteinTerm
  have hn : ‖(x 0 : ℂ) * ((reflect τ : ℍ) : ℂ) + (x 1 : ℂ)‖ =
      ‖((negFirst x 0 : ℤ) : ℂ) * (τ : ℂ) + ((negFirst x 1 : ℤ) : ℂ)‖ := by
    rw [← Complex.norm_conj]
    congr 1
    simp only [coe_reflect, negFirst, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_mul, map_neg, map_intCast, Complex.conj_conj, Int.cast_neg]
    ring
  rw [im_reflect, hn]

/-- **`E*(−τ̄, s) = E*(τ, s)`.** -/
theorem realEisenstein_reflect (s : ℝ) (τ : ℍ) : realEisenstein s (reflect τ) = realEisenstein s τ := by
  unfold realEisenstein
  simp_rw [epsteinTerm_reflect]
  exact negFirst.tsum_eq (epsteinTerm s τ)

/-- The reflection in `x = −1/2`: `τ ↦ −1 − τ̄ = T⁻¹(−τ̄)`. -/
theorem coe_reflectHalf (τ : ℍ) :
    (((ModularGroup.T ^ (-1 : ℤ)) • reflect τ : ℍ) : ℂ) = -1 - (starRingEnd ℂ) (τ : ℂ) := by
  rw [modular_T_zpow_smul, coe_vadd, coe_reflect]
  push_cast
  ring

/-- **`E*(−1 − τ̄, s) = E*(τ, s)`.** -/
theorem realEisenstein_reflectHalf (s : ℝ) (τ : ℍ) :
    realEisenstein s ((ModularGroup.T ^ (-1 : ℤ)) • reflect τ) = realEisenstein s τ := by
  rw [realEisenstein_smul, realEisenstein_reflect]

/-- The reflection in the unit circle: `τ ↦ 1/τ̄ = S(−τ̄)`. -/
theorem coe_reflectArc (τ : ℍ) :
    ((ModularGroup.S • reflect τ : ℍ) : ℂ) = ((starRingEnd ℂ) (τ : ℂ))⁻¹ := by
  rw [modular_S_smul]
  show (-((reflect τ : ℍ) : ℂ))⁻¹ = _
  rw [coe_reflect, neg_neg]

/-- **`E*(1/τ̄, s) = E*(τ, s)`.** -/
theorem realEisenstein_reflectArc (s : ℝ) (τ : ℍ) :
    realEisenstein s (ModularGroup.S • reflect τ) = realEisenstein s τ := by
  rw [realEisenstein_smul, realEisenstein_reflect]

/-! ## The normal derivative vanishes on the three lines -/

/-- `w ↦ −w̄` has real derivative `−conj`. -/
theorem hasFDerivAt_neg_conj (z : ℂ) :
    HasFDerivAt (fun w : ℂ => -conjCLE w) (-(conjCLE : ℂ →L[ℝ] ℂ)) z :=
  conjCLE.hasFDerivAt.neg

/-- **`∂E*/∂x = 0` on the imaginary axis** (the side from `i` to the cusp), for every `s > 1`. -/
theorem fderiv_realEisenstein_re_zero {s : ℝ} (hs : 1 < s) (τ : ℍ) (hτ : τ.re = 0) :
    fderiv ℝ (fun w : ℂ => realEisenstein s (ofComplex w)) (τ : ℂ) 1 = 0 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realEisenstein hs τ
  rw [hL.fderiv]
  refine apply_eq_zero_of_comp_eq_of_neg (comp_fderiv_eq_of_eventuallyEq hL (hasFDerivAt_neg_conj _) ?_ ?_) ?_
  · apply Complex.ext <;> simp
    linarith
  · filter_upwards [eventually_im_pos τ] with w hw
    have hc : -conjCLE w = ((reflect ⟨w, hw⟩ : ℍ) : ℂ) := by rw [coe_reflect, conjCLE_apply]
    simp only [Function.comp_apply]
    rw [hc, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact realEisenstein_reflect s _
  · simp

/-- **`∂E*/∂x = 0` on the line `x = −1/2`** (the side from `ρ` to the cusp), for every `s > 1`. -/
theorem fderiv_realEisenstein_re_neg_half {s : ℝ} (hs : 1 < s) (τ : ℍ) (hτ : τ.re = -1 / 2) :
    fderiv ℝ (fun w : ℂ => realEisenstein s (ofComplex w)) (τ : ℂ) 1 = 0 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realEisenstein hs τ
  rw [hL.fderiv]
  have hm : HasFDerivAt (fun w : ℂ => -1 - conjCLE w) (-(conjCLE : ℂ →L[ℝ] ℂ)) (τ : ℂ) :=
    conjCLE.hasFDerivAt.const_sub (-1)
  refine apply_eq_zero_of_comp_eq_of_neg (comp_fderiv_eq_of_eventuallyEq hL hm ?_ ?_) ?_
  · apply Complex.ext <;> simp
    linarith
  · filter_upwards [eventually_im_pos τ] with w hw
    have hc : -1 - conjCLE w = (((ModularGroup.T ^ (-1 : ℤ)) • reflect ⟨w, hw⟩ : ℍ) : ℂ) := by
      rw [coe_reflectHalf, conjCLE_apply]
    simp only [Function.comp_apply]
    rw [hc, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact realEisenstein_reflectHalf s _
  · simp

/-- `conj τ · τ = 1` on the unit circle. -/
theorem conj_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- **The radial derivative of `E*` vanishes on the arc `|τ| = 1`** (the side from `i` to `ρ`): `D E*(τ)(τ) = 0`,
for every `s > 1`. -/
theorem fderiv_realEisenstein_arc {s : ℝ} (hs : 1 < s) (τ : ℍ) (hτ : ‖(τ : ℂ)‖ = 1) :
    fderiv ℝ (fun w : ℂ => realEisenstein s (ofComplex w)) (τ : ℂ) (τ : ℂ) = 0 := by
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_realEisenstein hs τ
  rw [hL.fderiv]
  set c : ℂ := (starRingEnd ℂ) (τ : ℂ) with hcdef
  have hcz : c * (τ : ℂ) = 1 := conj_mul_self_of_norm_eq_one hτ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcz
  have hcinv : c⁻¹ = (τ : ℂ) := inv_eq_of_mul_eq_one_right hcz
  -- `w ↦ (w̄)⁻¹`, the composite of `conj` and the inverse
  have hinv' : HasFDerivAt (fun u : ℂ => u⁻¹)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(c ^ 2)⁻¹)).restrictScalars ℝ)) c :=
    (hasDerivAt_inv hc0).hasFDerivAt.restrictScalars ℝ
  have hm := hinv'.comp (τ : ℂ) (conjCLE.hasFDerivAt (x := (τ : ℂ)))
  refine apply_eq_zero_of_comp_eq_of_neg (comp_fderiv_eq_of_eventuallyEq hL hm ?_ ?_) ?_
  · show (conjCLE (τ : ℂ))⁻¹ = (τ : ℂ)
    rw [conjCLE_apply]; exact hcinv
  · filter_upwards [eventually_im_pos τ] with w hw
    have hc : (conjCLE w)⁻¹ = ((ModularGroup.S • reflect ⟨w, hw⟩ : ℍ) : ℂ) := by
      rw [coe_reflectArc, conjCLE_apply]
    simp only [Function.comp_apply]
    rw [hc, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact realEisenstein_reflectArc s _
  · -- `R τ = τ̄ · (−τ̄⁻²) = −τ̄⁻¹ = −τ`
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      conjCLE_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, ← hcdef]
    rw [show c * -(c ^ 2)⁻¹ = -c⁻¹ by field_simp, hcinv]

end TauTrack.Schottky
