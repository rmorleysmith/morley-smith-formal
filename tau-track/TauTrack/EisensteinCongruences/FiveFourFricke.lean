module

public import TauTrack.EisensteinCongruences.FiveFourCongruence
public import TauTrack.ElevenFunctionalEquation.Fricke

/-!
# 5.4.a.a: Fricke eigenvalue `+1` and root number `+1`

Level 5 (`docs/LATTICE-WALKS.md` §1), the companion of
`EisensteinCongruences/ElevenFourFricke.lean`. For `f = η(z)⁴η(5z)⁴`:

* `g5_S_smul`: with `G(z) = η(z)²η(5z)²`, `G(−1/w) = −(w²/5)·G(w/5)`, from `η(−1/u)² = −iuη(u)²`
  (`etaSq_S_smul`) at `u = w` and `u = w/5`.
* `f5_fricke`: hence **`f(−1/(5z)) = 25z⁴·f(z)`**, since `f = G²`.
* `normalizedFrickeOperatorCusp_f5`: **the Fricke eigenvalue of 5.4.a.a is `+1`** (the normalizer is
  `√5^{2−4} = 1/5`).
* `frickeCompletedL_f5_four_sub`: **`Λ₅(4 − s) = Λ₅(s)`**, root number `i⁴·(+1) = +1`.

As at level 11, `a₅ = −5 = −5^{k/2−1}·ε₅` with `ε₅ = +1`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex
open scoped MatrixGroups Real

namespace TauTrack.EisensteinCongruences.FiveFour

open TauTrack TauTrack.EtaQuotients

/-- `w ↦ w/5` on `ℍ`, as the action of `diag(5, 1)⁻¹`. -/
noncomputable def div5 (w : ℍ) : ℍ := (scaleGL 5)⁻¹ • w

theorem coe_div5 (w : ℍ) : (div5 w : ℂ) = w / 5 := by
  have h := coe_scaleGL_smul (d := 5) (div5 w)
  rw [div5, smul_inv_smul] at h
  rw [div5]
  conv_rhs => rw [h]
  push_cast
  ring

theorem scaleGL_smul_S_smul5 (w : ℍ) : scaleGL 5 • (S • w) = S • div5 w := by
  apply UpperHalfPlane.ext
  simp only [coe_scaleGL_smul, modular_S_smul, UpperHalfPlane.coe_mk]
  rw [coe_div5]
  have := w.ne_zero
  push_cast
  field_simp

theorem scaleGL_smul_div5 (w : ℍ) : scaleGL 5 • div5 w = w := smul_inv_smul _ _

/-- `G(z) = η(z)²η(5z)²`. -/
noncomputable def g5 (z : ℍ) : ℂ := etaSq z * etaSq (scaleGL 5 • z)

/-- `f = G²`. -/
theorem f5_eq_sq (z : ℍ) : f5 z = g5 z ^ 2 := by
  rw [show f5 z = etaPairCuspForm 5 4 h54 z from congrFun coe_f5 z, etaPairCuspForm_apply, g5,
    etaSq, etaSq, coe_scaleGL_smul]
  push_cast
  ring

/-- **The Fricke relation** for `G`: `G(−1/w) = −(w²/5)·G(w/5)`. -/
theorem g5_S_smul (w : ℍ) : g5 (S • w) = -((w : ℂ) ^ 2 / 5) * g5 (div5 w) := by
  rw [g5, g5, scaleGL_smul_S_smul5, scaleGL_smul_div5, etaSq_S_smul, etaSq_S_smul, coe_div5]
  linear_combination ((w : ℂ) ^ 2 / 5 * etaSq w * etaSq (div5 w)) * Complex.I_sq

/-- `G(−1/(5z)) = −5z²·G(z)`. -/
theorem g5_frickeGL_smul (z : ℍ) : g5 (frickeGL ℝ 5 • z) = -(5 * (z : ℂ) ^ 2) * g5 z := by
  rw [frickeGL_smul_eq_S_smul, g5_S_smul]
  set w : ℍ := (⟨((5 : ℕ) : ℝ), Nat.cast_pos.mpr (NeZero.pos 5)⟩ : {r : ℝ // 0 < r}) • z
  have hw : (w : ℂ) = 5 * z := by
    simp only [w, coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  have hd : div5 w = z := by
    apply UpperHalfPlane.ext
    rw [coe_div5, hw]
    ring
  rw [hd, hw]
  ring

/-- **`f(−1/(5z)) = 25z⁴·f(z)`**. -/
theorem f5_fricke (z : ℍ) : f5 (frickeGL ℝ 5 • z) = 25 * (z : ℂ) ^ 4 * f5 z := by
  rw [f5_eq_sq, f5_eq_sq, g5_frickeGL_smul]
  ring

/-- `f` on `Γ₁(5)`. -/
noncomputable def f5₁ : CuspForm ((Gamma1 5).map (mapGL ℝ)) 4 :=
  CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 5)) f5

/-- **The Fricke eigenvalue of 5.4.a.a is `+1`**: `W₅ f = f`. -/
theorem normalizedFrickeOperatorCusp_f5 :
    normalizedFrickeOperatorCusp 4 f5₁ = (1 : ℂ) • f5₁ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ 5).det : ℝ) := val_det_frickeGL_pos
  have hcoe : ⇑f5₁ = ⇑f5 := rfl
  have hσ : σ (frickeGL ℝ 5) = .refl ℝ ℂ := by simp only [σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 5) z = 5 * z := by simp [denom]
  have hN : atkinLehnerNormalizer 5 4 = 1 / 5 := by
    rw [atkinLehnerNormalizer_def, show (2 - 4 : ℤ) = -2 by norm_num, zpow_neg, zpow_two,
      ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hN, FunLike.coe_smul, Pi.smul_apply, hcoe, ModularForm.slash_apply,
    f5_fricke, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- **The functional equation of 5.4.a.a, root number `+1`**: `Λ₅(4 − s) = Λ₅(s)` for the
completed `L`-function `Λ₅(s) = 5^{s/2}(2π)^{−s}Γ(s)L(f, s)`. -/
theorem frickeCompletedL_f5_four_sub (s : ℂ) :
    CuspForm.frickeCompletedL f5₁ ((5 : ℕ).toPNat (NeZero.pos 5)) (4 - s) =
      CuspForm.frickeCompletedL f5₁ ((5 : ℕ).toPNat (NeZero.pos 5)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    f5₁ normalizedFrickeOperatorCusp_f5 s
  rw [show ((4 : ℤ) : ℂ) = 4 by norm_num] at h
  rw [h]
  have : I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, I_sq]
    norm_num
  simp [this]

end TauTrack.EisensteinCongruences.FiveFour
