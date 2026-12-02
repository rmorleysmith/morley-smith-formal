module

public import TauTrack.Cohomology.BinaryPairing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-!
# Haberland's formula: the algebraic half

Haberland's formula (Paşol–Popa, arXiv 1202.5802, Theorem 3.2(a), after Haberland 1983 and
Kohnen–Zagier 1984) says that for cusp forms `f, g` of weight `k = w + 2` on `SL(2, ℤ)`

`6 C_k (f, g) = {ρ_f, ρ̄_g}`, `C_k = −(2i)^{k−1}`, `{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩`.

Stokes' theorem on the standard fundamental domain (with the vertical sides paired by `T` and
the two halves of the arc by `S`) reduces it to

`C_k (f, g) = −conj ⟨ρ̄_f, R_ρ − R_i⟩`,

where `R_z = ∫_z^{i∞} g(t) (t − X)^w dt` is the vector-valued Eichler integral of `g`, taken at
the two elliptic points `i` and `ρ = e^{2πi/3}` (`docs/PROOF-OUTLINES.md`, S34(c)). The
transformation law of `R` under `S` and `T` gives the two relations

`R_i = (R_i − ρ_g) ∣ S`, `R_ρ = (R_ρ ∣ T⁻¹ − ρ_g) ∣ S`,

since `S i = i` and `S T ρ = ρ`. This file proves the algebra that turns them into the bracket:

* `two_mul_pairing_of_fixed_S`: at `i`, whose stabiliser has order 2, `2⟨P, R_i⟩ = ⟨P, ρ⟩`;
* `three_mul_pairing_of_fixed_W`: at `ρ`, whose stabiliser has order 3,
  `3⟨P, R_ρ⟩ = ⟨P, ρ⟩ + ⟨P ∣ T⁻¹, ρ⟩`;
* `pairing_T_add_pairing_T`: `⟨P ∣ T, Q⟩ + ⟨P, Q ∣ T⟩ = ⟨P, Q⟩` for a period polynomial `P`
  and `Q ∣ S = −Q`;
* `six_mul_pairing_sub`: `6⟨P, R_ρ − R_i⟩ = −{P, ρ}`.

So the `6` in Haberland's formula is `2 · 3`, the orders of the stabilisers of the two cone
points of the orbifold `SL(2, ℤ)\ℍ`.
-/

@[expose] public section

open Matrix MulOpposite MvPolynomial ModularGroup
open scoped MatrixGroups

namespace TauTrack.Cohomology

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

variable (K w) in
/-- The right action `P ↦ P ∣ γ` of `SL(2, ℤ)` on binary forms of degree `w`. -/
noncomputable def sl (γ : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) K w →ₗ[K] homogeneousSubmodule (Fin 2) K w :=
  TauCeti.binaryFormRep K w (op (γ : Matrix (Fin 2) (Fin 2) ℤ))

omit [CharZero K] in
theorem sl_mul (γ δ : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) K w) :
    sl K w (γ * δ) P = sl K w δ (sl K w γ P) := by
  simp only [sl, Matrix.SpecialLinearGroup.coe_mul]
  exact TauCeti.binaryFormRep_op_mul_apply _ _ P

omit [CharZero K] in
theorem sl_one (P : homogeneousSubmodule (Fin 2) K w) : sl K w 1 P = P := by
  simp [sl]

omit [CharZero K] in
theorem sl_neg (hw : Even w) (γ : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) K w) :
    sl K w (-γ) P = sl K w γ P := by
  simp only [sl, Matrix.SpecialLinearGroup.coe_neg, TauCeti.binaryFormRep_op_neg_of_even hw]

theorem pairing_sl (γ : SL(2, ℤ)) (P Q : homogeneousSubmodule (Fin 2) K w) :
    invariantPairing K w (sl K w γ P) (sl K w γ Q) = invariantPairing K w P Q :=
  invariantPairing_SL γ P Q

theorem S_mul_S_SL : (S * S : SL(2, ℤ)) = -1 :=
  ModularGroup.S_mul_S_eq

omit [CharZero K] in
theorem sl_S_S (hw : Even w) (P : homogeneousSubmodule (Fin 2) K w) :
    sl K w S (sl K w S P) = P := by
  rw [← sl_mul, S_mul_S_SL, sl_neg hw, sl_one]

/-- `⟨P, Q ∣ T⟩ = ⟨P ∣ T⁻¹, Q⟩`. -/
theorem pairing_sl_T_right (P Q : homogeneousSubmodule (Fin 2) K w) :
    invariantPairing K w P (sl K w T Q) = invariantPairing K w (sl K w T⁻¹ P) Q := by
  rw [← pairing_sl T⁻¹, ← sl_mul, mul_inv_cancel, sl_one]

/-! ## Evaluation at points -/

theorem eq_of_eval {P Q : homogeneousSubmodule (Fin 2) K w}
    (h : ∀ x y : K, eval ![x, y] (P : MvPolynomial (Fin 2) K) =
      eval ![x, y] (Q : MvPolynomial (Fin 2) K)) : P = Q := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  exact h _ _

/-- `W = T⁻¹ S` fixes `ρ = e^{2πi/3}`; it generates the stabiliser of `ρ` modulo `±1`. -/
def stabRho : SL(2, ℤ) := T⁻¹ * S

theorem coe_stabRho : (stabRho : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
  rw [stabRho, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [CharZero K] in
theorem eval_sl_stabRho (Q : homogeneousSubmodule (Fin 2) K w) (x y : K) :
    eval ![x, y] (sl K w stabRho Q : MvPolynomial (Fin 2) K) =
      eval ![-x - y, x] (Q : MvPolynomial (Fin 2) K) := by
  rw [sl, eval_binaryFormRep, coe_stabRho]
  refine congrArg (fun v => eval v (Q : MvPolynomial (Fin 2) K)) ?_
  ext i
  fin_cases i <;> simp <;> ring

theorem sl_stabRho_three (Q : homogeneousSubmodule (Fin 2) K w) :
    sl K w stabRho (sl K w stabRho (sl K w stabRho Q)) = Q := by
  refine eq_of_eval fun x y => ?_
  simp only [eval_sl_stabRho]
  refine congrArg (fun v => eval v (Q : MvPolynomial (Fin 2) K)) ?_
  ext i
  fin_cases i <;> simp <;> ring

/-- A period polynomial satisfies `P + P ∣ W + P ∣ W² = 0` for `W = T⁻¹ S`. -/
theorem stabRho_relation {P : homogeneousSubmodule (Fin 2) K w}
    (hP : P ∈ TauCeti.periodPolynomials K w) :
    P + sl K w stabRho P + sl K w stabRho (sl K w stabRho P) = 0 := by
  refine eq_of_eval fun x y => ?_
  simp only [Submodule.coe_add, map_add, Submodule.coe_zero, map_zero, eval_sl_stabRho]
  have e1 := eval_add_eval_S hP x y
  have e2 := eval_add_eval_S hP x (x + y)
  have e3 := eval_add_eval_S hP y (-x - y)
  have e4 := eval_add_eval_U hP (x + y) y
  have h2 : (-(x + y) : K) = -x - y := by ring
  have h3 : (-(-x - y) : K) = x + y := by ring
  have h4 : (x + y - y : K) = x := by ring
  have h5 : (-(-x - y) - x : K) = y := by ring
  rw [h2] at e2
  rw [h3] at e3
  rw [h4] at e4
  rw [h5]
  linear_combination e1 + e2 + e3 - e4

/-! ## The algebra at the two elliptic points -/

/-- **At `i`.** If `P ∣ S = −P` and `R = (R − ρ) ∣ S`, then `2⟨P, R⟩ = ⟨P, ρ⟩`. -/
theorem two_mul_pairing_of_fixed_S (hw : Even w) {P R ρ : homogeneousSubmodule (Fin 2) K w}
    (hP : sl K w S P = -P) (hR : R = sl K w S (R - ρ)) :
    2 * invariantPairing K w P R = invariantPairing K w P ρ := by
  have h1 := congrArg (invariantPairing K w P) hR
  have h2 : invariantPairing K w P (sl K w S (R - ρ)) =
      invariantPairing K w (sl K w S P) (sl K w S (sl K w S (R - ρ))) := (pairing_sl S _ _).symm
  rw [sl_S_S hw, hP] at h2
  have h := h1.trans h2
  simp only [map_neg, map_sub, LinearMap.neg_apply] at h
  linear_combination h

/-- **At `ρ`.** If `P` is a period polynomial and `R = (R ∣ T⁻¹ − ρ) ∣ S`, then
`3⟨P, R⟩ = ⟨P, ρ⟩ + ⟨P ∣ T⁻¹, ρ⟩`. -/
theorem three_mul_pairing_of_fixed_W (hw : Even w) {P R ρ : homogeneousSubmodule (Fin 2) K w}
    (hP : P ∈ TauCeti.periodPolynomials K w) (hR : R = sl K w S (sl K w T⁻¹ R - ρ)) :
    3 * invariantPairing K w P R =
      invariantPairing K w P ρ + invariantPairing K w (sl K w T⁻¹ P) ρ := by
  have hS : sl K w S P = -P := eq_neg_of_add_eq_zero_right
    (TauCeti.mem_periodPolynomials_iff.mp hP).1
  have hW : ∀ X, sl K w S (sl K w T⁻¹ X) = sl K w stabRho X := fun X => by
    rw [stabRho, sl_mul]
  rw [map_sub, hW] at hR
  -- the three pairings `a = ⟨P, R⟩`, `b = ⟨P ∣ W, R⟩`, `c = ⟨P ∣ W², R⟩`
  have hrel := congrArg (fun X => invariantPairing K w X R) (stabRho_relation hP)
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at hrel
  -- `a = c + ⟨P, ρ⟩`
  have ha := congrArg (invariantPairing K w P) hR
  rw [map_sub] at ha
  have hc : invariantPairing K w P (sl K w stabRho R) =
      invariantPairing K w (sl K w stabRho (sl K w stabRho P)) R := by
    conv_lhs => rw [← sl_stabRho_three P]
    exact pairing_sl _ _ _
  have hp : invariantPairing K w P (sl K w S ρ) = -invariantPairing K w P ρ := by
    rw [← pairing_sl S, sl_S_S hw, hS, map_neg, LinearMap.neg_apply]
  rw [hc, hp] at ha
  -- `b = a − ⟨P ∣ T⁻¹, ρ⟩`
  have hb := congrArg (invariantPairing K w (sl K w stabRho P)) hR
  rw [map_sub, pairing_sl] at hb
  have ht : invariantPairing K w (sl K w stabRho P) (sl K w S ρ) =
      invariantPairing K w (sl K w T⁻¹ P) ρ := by
    rw [← pairing_sl S, sl_S_S hw, ← sl_mul, stabRho, mul_assoc, S_mul_S_SL, mul_neg, mul_one,
      sl_neg hw]
  rw [ht] at hb
  linear_combination hrel + ha - hb

/-- `⟨P ∣ T, Q⟩ + ⟨P, Q ∣ T⟩ = ⟨P, Q⟩` for a period polynomial `P` and `Q ∣ S = −Q`. -/
theorem pairing_T_add_pairing_T (hw : Even w) {P Q : homogeneousSubmodule (Fin 2) K w}
    (hP : P ∈ TauCeti.periodPolynomials K w) (hQ : sl K w S Q = -Q) :
    invariantPairing K w (sl K w T P) Q + invariantPairing K w P (sl K w T Q) =
      invariantPairing K w P Q := by
  have hS : sl K w S P = -P := eq_neg_of_add_eq_zero_right
    (TauCeti.mem_periodPolynomials_iff.mp hP).1
  have hU : P + sl K w (T * S) P + sl K w (T * S) (sl K w (T * S) P) = 0 :=
    (TauCeti.mem_periodPolynomials_iff.mp hP).2
  have hU3 : ∀ X, sl K w (T * S) (sl K w (T * S) (sl K w (T * S) X)) = X := fun X => by
    have := LinearMap.congr_fun (TauCeti.binaryFormRep_U_pow_three_of_even (R := K) hw) X
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self] at this
    exact this
  have f1 : invariantPairing K w (sl K w T P) Q =
      -invariantPairing K w (sl K w (T * S) P) Q := by
    rw [← pairing_sl S, ← sl_mul, hQ, map_neg]
  have f2 : invariantPairing K w P (sl K w T Q) =
      -invariantPairing K w (sl K w (T * S) (sl K w (T * S) P)) Q := by
    rw [← pairing_sl S, ← sl_mul, hS, map_neg, LinearMap.neg_apply, neg_inj]
    conv_lhs => rw [← hU3 P]
    exact pairing_sl _ _ _
  have hrel := congrArg (fun X => invariantPairing K w X Q) hU
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at hrel
  rw [f1, f2]
  linear_combination -hrel

/-- **The algebraic half of Haberland's formula.** If `P` is a period polynomial, `ρ ∣ S = −ρ`,
`R₁ = (R₁ − ρ) ∣ S` and `R₂ = (R₂ ∣ T⁻¹ − ρ) ∣ S`, then `6⟨P, R₂ − R₁⟩ = −{P, ρ}`. -/
theorem six_mul_pairing_sub (hw : Even w) {P ρ R₁ R₂ : homogeneousSubmodule (Fin 2) K w}
    (hP : P ∈ TauCeti.periodPolynomials K w) (hρ : sl K w S ρ = -ρ)
    (hR₁ : R₁ = sl K w S (R₁ - ρ)) (hR₂ : R₂ = sl K w S (sl K w T⁻¹ R₂ - ρ)) :
    6 * invariantPairing K w P (R₂ - R₁) = -bracket K w P ρ := by
  have hS : sl K w S P = -P := eq_neg_of_add_eq_zero_right
    (TauCeti.mem_periodPolynomials_iff.mp hP).1
  have h1 := two_mul_pairing_of_fixed_S hw hS hR₁
  have h2 := three_mul_pairing_of_fixed_W hw hP hR₂
  have h3 := pairing_T_add_pairing_T hw hP hρ
  rw [pairing_sl_T_right] at h3
  rw [bracket_apply, map_sub]
  change 6 * (invariantPairing K w P R₂ - invariantPairing K w P R₁) =
    -(invariantPairing K w (sl K w T P) ρ - invariantPairing K w (sl K w T⁻¹ P) ρ)
  linear_combination 2 * h2 - 3 * h1 + h3

end TauTrack.Cohomology
