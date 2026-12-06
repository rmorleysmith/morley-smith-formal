module

public import TauTrack.Zeros.CatalanDerivative
public import TauTrack.Zeros.EisensteinLattice
import Mathlib.Tactic

/-!
# `L′(−1, χ)` for a primitive odd character; the hexagonal case

For a primitive odd Dirichlet character `χ` modulo `N`, `L(−1, χ) = 0` and

  `L′(−1, χ) = N^{3/2} ε(χ) L(2, χ⁻¹) / (4π)` (`hasDerivAt_LFunction_neg_one_of_odd`),

where `ε(χ)` is the root number. The proof is the one for `χ₄` in `CatalanDerivative.lean`:
`L = Λ · (1/Γ_ℝ(· + 1))`, the functional equation `Λ(−1, χ) = N^{3/2} ε(χ) Λ(2, χ⁻¹)`,
`Λ(2, χ⁻¹) = Γ_ℝ(3) L(2, χ⁻¹) = L(2, χ⁻¹)/(2π)`, and `(1/Γ_ℝ)′(0) = 1/2`.

For the character `χ₋₃` of the Eisenstein integers:

* `chiThree_isPrimitive`, `gaussSum_chiThree` (`= i√3`), `rootNumber_chiThree` (`= 1`);
* `deriv_LFunction_chiThree_neg_one`: **`L′(−1, χ₋₃) = (3√3/(4π)) L(2, χ₋₃)`**.

The functional equation is Mathlib's `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`.

Batch S22(d) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex DirichletCharacter Filter Topology

namespace TauTrack

/-- **`L′(−1, χ) = N^{3/2} ε(χ) L(2, χ⁻¹)/(4π)`** for a primitive odd character modulo `N`. -/
theorem hasDerivAt_LFunction_neg_one_of_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    HasDerivAt χ.LFunction
      ((N : ℂ) ^ ((2 : ℂ) - 1 / 2) * rootNumber χ * LFunction χ⁻¹ 2 / (4 * Real.pi)) (-1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : (χ⁻¹).Odd := by
    have h := hodd
    rw [DirichletCharacter.Odd] at h ⊢
    rw [MulChar.inv_apply_eq_inv', h]
    norm_num
  have hΛ2 : completedLFunction χ⁻¹ 2 = LFunction χ⁻¹ 2 / (2 * Real.pi) := by
    have h := LFunction_eq_completed_div_gammaFactor χ⁻¹ 2 (Or.inl two_ne_zero)
    rw [hinv.gammaFactor_def, show (2 : ℂ) + 1 = 3 by norm_num, Gammaℝ_three] at h
    rw [h]
    field_simp
  have hΛ : completedLFunction χ (-1) =
      (N : ℂ) ^ ((2 : ℂ) - 1 / 2) * rootNumber χ * (LFunction χ⁻¹ 2 / (2 * Real.pi)) := by
    have h := hχ.completedLFunction_one_sub 2
    rwa [hΛ2, show (1 : ℂ) - 2 = -1 by norm_num] at h
  have hev : χ.LFunction =ᶠ[𝓝 (-1)]
      fun s => completedLFunction χ s * (Gammaℝ (s + 1))⁻¹ := by
    have hmem : {s : ℂ | s ≠ 0} ∈ 𝓝 (-1 : ℂ) := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs), hodd.gammaFactor_def,
      div_eq_mul_inv]
  have h1 : HasDerivAt (completedLFunction χ) (deriv (completedLFunction χ) (-1)) (-1) :=
    (differentiableAt_completedLFunction χ (-1) (Or.inl (by norm_num))
      (Or.inl (by norm_num))).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (1 / 2) (-1) := by
    have h := hasDerivAt_inv_Gammaℝ_zero
    rw [show (0 : ℂ) = -1 + 1 by norm_num] at h
    exact h.comp_add_const (-1) 1
  have h3 := h1.mul h2
  have h0 : Gammaℝ (-1 + 1) = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq hev
  rw [h0, inv_zero, mul_zero, zero_add, hΛ]
  field_simp
  ring

/-! ## The character `χ₋₃` -/

theorem chiThree_apply (a : ZMod 3) :
    chiThree a = ((quadraticChar (ZMod 3) a : ℤ) : ℂ) := rfl

theorem chiThree_odd : chiThree.Odd := by
  have h : quadraticChar (ZMod 3) (-1 : ZMod 3) = -1 := by decide
  rw [DirichletCharacter.Odd, chiThree_apply, h]
  simp

theorem chiThree_isQuadratic : chiThree.IsQuadratic := (quadraticChar_isQuadratic (ZMod 3)).comp _

theorem chiThree_inv : chiThree⁻¹ = chiThree := chiThree_isQuadratic.inv

theorem chiThree_ne_one : chiThree ≠ 1 := by
  intro h
  have h1 := chiThree_odd
  rw [DirichletCharacter.Odd, h] at h1
  have h2 : (1 : DirichletCharacter ℂ 3) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [h2] at h1
  norm_num at h1

/-- **`χ₋₃` is primitive.** -/
theorem chiThree_isPrimitive : chiThree.IsPrimitive := by
  rw [isPrimitive_def]
  rcases (Nat.prime_three.eq_one_or_self_of_dvd _ (conductor_dvd_level chiThree)) with h | h
  · exact absurd (eq_one_iff_conductor_eq_one.mpr h) chiThree_ne_one
  · exact h

theorem exp_two_pi_div_three_mul_I :
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- **The Gauss sum of `χ₋₃` is `i√3`.** -/
theorem gaussSum_chiThree :
    gaussSum chiThree ZMod.stdAddChar = I * ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have e1 : ZMod.stdAddChar (1 : ZMod 3) = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    have h := ZMod.stdAddChar_coe (N := 3) 1
    rw [show ((1 : ℤ) : ZMod 3) = 1 by simp] at h
    rw [h, ← exp_two_pi_div_three_mul_I]
    congr 1
    push_cast
    ring
  have e2 : ZMod.stdAddChar (2 : ZMod 3) = -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    rw [show (2 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul, e1]
    push_cast
    linear_combination (-(1 : ℂ) / 4) * hsq + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * I_sq
  have c0 : chiThree (0 : ZMod 3) = 0 := by
    have h : quadraticChar (ZMod 3) (0 : ZMod 3) = 0 := by decide
    rw [chiThree_apply, h]
    simp
  have c1 : chiThree (1 : ZMod 3) = 1 := by
    have h : quadraticChar (ZMod 3) (1 : ZMod 3) = 1 := by decide
    rw [chiThree_apply, h]
    simp
  have c2 : chiThree (2 : ZMod 3) = -1 := by
    have h : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by decide
    rw [chiThree_apply, h]
    simp
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [gaussSum, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, c0, c1, c2, e1, e2]
  push_cast
  ring

theorem three_cpow_half : ((3 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- **The root number of `χ₋₃` is `1`.** -/
theorem rootNumber_chiThree : rootNumber chiThree = 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [rootNumber, gaussSum_chiThree, ite_eq_right chiThree_odd.not_even, pow_one,
    three_cpow_half]
  field_simp

/-- **`L′(−1, χ₋₃) = (3√3/(4π)) L(2, χ₋₃)`.** -/
theorem deriv_LFunction_chiThree_neg_one :
    deriv chiThree.LFunction (-1) =
      3 * ((Real.sqrt 3 : ℝ) : ℂ) / (4 * Real.pi) * chiThree.LFunction 2 := by
  have h := (hasDerivAt_LFunction_neg_one_of_odd chiThree_isPrimitive chiThree_odd).deriv
  have h3 : ((3 : ℕ) : ℂ) ^ ((2 : ℂ) - 1 / 2) = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [show ((2 : ℂ) - 1 / 2) = 1 + 1 / 2 by norm_num,
      Complex.cpow_add _ _ (by norm_num : ((3 : ℕ) : ℂ) ≠ 0), Complex.cpow_one, three_cpow_half]
    norm_num
  rw [h, h3, rootNumber_chiThree, chiThree_inv]
  ring

end TauTrack
