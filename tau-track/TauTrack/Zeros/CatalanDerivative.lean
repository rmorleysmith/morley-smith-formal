module

public import TauTrack.Zeros.TwoSquares
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

/-!
# Catalan's constant as a derivative: `G = (π/2) L′(−1, χ₄)`

`L(s, χ₄)` vanishes at `s = −1` (`LFunction_chiFour_neg_one`). Its derivative there is

  `L′(−1, χ₄) = (2/π) L(2, χ₄)` (`deriv_LFunction_chiFour_neg_one`),

that is `G = (π/2) L′(−1, χ₄)` for Catalan's constant `G = L(2, χ₄) = ∑ (−1)^k/(2k+1)²`
(`LFunction_chiFour_two_eq_deriv`).

## Proof

Mathlib's functional equation for a primitive character `χ` modulo `N`
(`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`) is
`Λ(1 − s, χ) = N^{s − 1/2} ε(χ) Λ(s, χ⁻¹)`, where `L(s, χ) = Λ(s, χ)/Γ_ℝ(s + 1)` for `χ` odd and
`ε(χ)` is the root number.

* `chiFour_isPrimitive`: `χ₄` is primitive (it does not factor through level `2`, because
  `χ₄(−1) = −1` while `−1 ≡ 1 mod 2`).
* `gaussSum_chiFour`: the Gauss sum is `∑ χ₄(a) e^{2πi a/4} = i − (−i) = 2i`, so
  `rootNumber_chiFour`: `ε(χ₄) = 2i/(i·√4) = 1`.
* `completedLFunction_chiFour_neg_one`: `Λ(−1) = 4^{3/2} Λ(2) = 8 Γ_ℝ(3) L(2) = (4/π) L(2)`.
* `hasDerivAt_inv_Gammaℝ_zero`: `1/Γ_ℝ` has derivative `1/2` at `0` (from the residue `2` of
  `Γ_ℝ` at `0`).
* Then `L = Λ · (1/Γ_ℝ(· + 1))` and `1/Γ_ℝ(0) = 0` give `L′(−1) = Λ(−1)/2`.

Batch S22(d) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex DirichletCharacter Filter Topology

namespace TauTrack

theorem chiFour_isQuadratic : chiFour.IsQuadratic := ZMod.isQuadratic_χ₄.comp _

theorem chiFour_inv : chiFour⁻¹ = chiFour := chiFour_isQuadratic.inv

theorem chiFour_ne_one : chiFour ≠ 1 := by
  intro h
  have h1 := chiFour_odd
  rw [DirichletCharacter.Odd, h] at h1
  have h2 : (1 : DirichletCharacter ℂ 4) (-1) = 1 := by
    have hu : IsUnit (-1 : ZMod 4) := isUnit_one.neg
    exact MulChar.one_apply hu
  rw [h2] at h1
  norm_num at h1

/-- **`χ₄` is primitive.** -/
theorem chiFour_isPrimitive : chiFour.IsPrimitive := by
  rw [isPrimitive_def]
  have hdvd := conductor_dvd_level chiFour
  have hne := conductor_ne_zero chiFour
  by_contra hcon
  have h2 : conductor chiFour ∣ 2 := by
    have hle : conductor chiFour ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    generalize conductor chiFour = c at *
    interval_cases c <;> simp_all
  have hf : FactorsThrough chiFour 2 :=
    FactorsThrough.mono chiFour (factorsThrough_conductor chiFour) h2 (by norm_num)
  rw [factorsThrough_iff_ker_unitsMap (by norm_num : 2 ∣ 4)] at hf
  have hmem : (-1 : (ZMod 4)ˣ) ∈ (ZMod.unitsMap (by norm_num : 2 ∣ 4)).ker := by
    rw [MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  have h1 := hf hmem
  rw [MonoidHom.mem_ker] at h1
  have h3 : chiFour ((-1 : (ZMod 4)ˣ) : ZMod 4) = 1 := by
    rw [← MulChar.coe_toUnitHom, h1]
    rfl
  have h4 := chiFour_odd
  rw [DirichletCharacter.Odd] at h4
  have h5 : (((-1 : (ZMod 4)ˣ) : ZMod 4)) = -1 := by simp
  rw [h5, h4] at h3
  norm_num at h3

/-- **The Gauss sum of `χ₄` is `2i`.** -/
theorem gaussSum_chiFour : gaussSum chiFour ZMod.stdAddChar = 2 * I := by
  have e1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    have h := ZMod.stdAddChar_coe (N := 4) 1
    rw [show ((1 : ℤ) : ZMod 4) = 1 by simp] at h
    rw [h]
    have : (2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) = Real.pi / 2 * I := by
      push_cast
      ring
    rw [this, exp_pi_div_two_mul_I]
  have e3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    have h := ZMod.stdAddChar_coe (N := 4) 3
    rw [show ((3 : ℤ) : ZMod 4) = 3 by rfl] at h
    rw [h]
    have : (2 * (Real.pi : ℂ) * I * ((3 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
        Real.pi * I + Real.pi / 2 * I := by
      push_cast
      ring
    rw [this, Complex.exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]
    ring
  have c0 : chiFour (0 : ZMod 4) = 0 := by
    change ((ZMod.χ₄ (0 : ZMod 4) : ℤ) : ℂ) = 0
    simp
  have c1 : chiFour (1 : ZMod 4) = 1 := by
    change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℂ) = 1
    simp
  have c2 : chiFour (2 : ZMod 4) = 0 := by
    have h : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
    change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) = 0
    rw [h]
    simp
  have c3 : chiFour (3 : ZMod 4) = -1 := by
    have h : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
    rw [h]
    simp
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [gaussSum, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, c0, c1, c2, c3, e1, e3]
  ring

theorem four_cpow (t : ℝ) : (4 : ℂ) ^ (t : ℂ) = (((2 : ℝ) ^ (2 * t) : ℝ) : ℂ) := by
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h4, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- **The root number of `χ₄` is `1`.** -/
theorem rootNumber_chiFour : rootNumber chiFour = 1 := by
  rw [rootNumber, gaussSum_chiFour, ite_eq_right chiFour_odd.not_even, pow_one]
  have h : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    have := four_cpow (1 / 2)
    norm_num at this
    simpa using this
  rw [h]
  field_simp

theorem Gammaℝ_three : Gammaℝ 3 = 1 / (2 * Real.pi) := by
  have h := Gammaℝ_add_two (s := 1) one_ne_zero
  rw [Gammaℝ_one] at h
  rw [show (3 : ℂ) = 1 + 2 by norm_num, h]
  ring

/-- `Λ(2, χ₄) = L(2, χ₄)/(2π)`. -/
theorem completedLFunction_chiFour_two :
    completedLFunction chiFour 2 = chiFour.LFunction 2 / (2 * Real.pi) := by
  have h := LFunction_eq_completed_div_gammaFactor chiFour 2 (Or.inr (by norm_num))
  rw [chiFour_odd.gammaFactor_def, show (2 : ℂ) + 1 = 3 by norm_num, Gammaℝ_three] at h
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **`Λ(−1, χ₄) = (4/π) L(2, χ₄)`**, from the functional equation. -/
theorem completedLFunction_chiFour_neg_one :
    completedLFunction chiFour (-1) = 4 / Real.pi * chiFour.LFunction 2 := by
  have h := chiFour_isPrimitive.completedLFunction_one_sub 2
  rw [chiFour_inv, rootNumber_chiFour, completedLFunction_chiFour_two,
    show (1 : ℂ) - 2 = -1 by norm_num] at h
  have h8 : ((4 : ℕ) : ℂ) ^ ((2 : ℂ) - 1 / 2) = 8 := by
    have := four_cpow (3 / 2)
    norm_num at this
    rw [show ((2 : ℂ) - 1 / 2) = (3 / 2 : ℂ) by norm_num]
    simpa using this
  rw [h8] at h
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **`1/Γ_ℝ` has derivative `1/2` at `0`.** -/
theorem hasDerivAt_inv_Gammaℝ_zero : HasDerivAt (fun s : ℂ => (Gammaℝ s)⁻¹) (1 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h0 : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have e : slope (fun s : ℂ => (Gammaℝ s)⁻¹) 0 = fun s => (s * Gammaℝ s)⁻¹ := by
    funext s
    rw [slope_def_field, h0, inv_zero, sub_zero, sub_zero, mul_inv, div_eq_mul_inv, mul_comm]
  rw [e, one_div]
  exact Gammaℝ_residue_zero.inv₀ two_ne_zero

/-- **`L′(−1, χ₄) = (2/π) L(2, χ₄)`.** -/
theorem hasDerivAt_LFunction_chiFour_neg_one :
    HasDerivAt chiFour.LFunction (2 / Real.pi * chiFour.LFunction 2) (-1) := by
  have hL : chiFour.LFunction =
      fun s => completedLFunction chiFour s * (Gammaℝ (s + 1))⁻¹ := by
    funext s
    rw [LFunction_eq_completed_div_gammaFactor chiFour s (Or.inr (by norm_num)),
      chiFour_odd.gammaFactor_def, div_eq_mul_inv]
  have h1 : HasDerivAt (completedLFunction chiFour) (deriv (completedLFunction chiFour) (-1))
      (-1) := (differentiable_completedLFunction chiFour_ne_one (-1)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (1 / 2) (-1) := by
    have h := hasDerivAt_inv_Gammaℝ_zero
    rw [show (0 : ℂ) = -1 + 1 by norm_num] at h
    exact h.comp_add_const (-1) 1
  have h3 := h1.mul h2
  have h0 : Gammaℝ (-1 + 1) = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrFun hL s)
  rw [h0, inv_zero, mul_zero, zero_add, completedLFunction_chiFour_neg_one]
  ring

theorem deriv_LFunction_chiFour_neg_one :
    deriv chiFour.LFunction (-1) = 2 / Real.pi * chiFour.LFunction 2 :=
  hasDerivAt_LFunction_chiFour_neg_one.deriv

/-- **Catalan's constant is `(π/2) L′(−1, χ₄)`**: `L(2, χ₄) = (π/2) L′(−1, χ₄)`. -/
theorem LFunction_chiFour_two_eq_deriv :
    chiFour.LFunction 2 = Real.pi / 2 * deriv chiFour.LFunction (-1) := by
  rw [deriv_LFunction_chiFour_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end TauTrack
