module

public import TauTrack.Cohomology.BinaryPairing
import Mathlib.Tactic

/-!
# Two period polynomials of degree 10 and their bracket

Over a field `K` of characteristic zero:

* `tenEven K = X²Y²(X² − Y²)³` and
  `tenOddScaled K = 43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)` are period polynomials
  (`tenEven_mem`, `tenOddScaled_mem`). `tenOddScaled` is defined as an integer combination of tenth
  powers of linear forms, so that the reproducing property of the invariant pairing computes
  brackets with it.
* `bracket_tenEven_tenOddScaled`: `{tenEven, tenOddScaled} = −6 · 43545600`.

Batch S31(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

@[expose] public section
open Matrix MulOpposite MvPolynomial ModularGroup
open scoped MatrixGroups

namespace TauTrack.Cohomology

variable (K : Type*) [Field K] [CharZero K]

/-- `X²Y²(X² − Y²)³`, a binary form of degree `10`. -/
noncomputable def tenEven : homogeneousSubmodule (Fin 2) K 10 :=
  ⟨X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 - X 1 ^ 2) ^ 3,
    ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 1 2)).mul
      (((isHomogeneous_X_pow 0 2).sub (isHomogeneous_X_pow 1 2)).pow 3)⟩

/-- `43545600 · (4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹)`, written as an integer combination of
tenth powers of the linear forms `Y ∓ tX`, `t = 1, …, 5`. -/
noncomputable def tenOddScaled : homogeneousSubmodule (Fin 2) K 10 :=
  (-18456438 : K) • (TauCeti.linearFormPow K 10 1 1 - TauCeti.linearFormPow K 10 1 (-1)) +
    (7193472 : K) • (TauCeti.linearFormPow K 10 1 2 - TauCeti.linearFormPow K 10 1 (-2)) +
    (-1947753 : K) • (TauCeti.linearFormPow K 10 1 3 - TauCeti.linearFormPow K 10 1 (-3)) +
    (334912 : K) • (TauCeti.linearFormPow K 10 1 4 - TauCeti.linearFormPow K 10 1 (-4)) +
    (-27203 : K) • (TauCeti.linearFormPow K 10 1 5 - TauCeti.linearFormPow K 10 1 (-5))

omit [CharZero K] in
theorem coe_tenEven :
    (tenEven K : MvPolynomial (Fin 2) K) = X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 - X 1 ^ 2) ^ 3 :=
  rfl

omit [CharZero K] in
theorem coe_tenOddScaled :
    (tenOddScaled K : MvPolynomial (Fin 2) K) =
      43545600 * (4 * X 0 ^ 9 * X 1 - 25 * X 0 ^ 7 * X 1 ^ 3 + 42 * X 0 ^ 5 * X 1 ^ 5 -
        25 * X 0 ^ 3 * X 1 ^ 7 + 4 * X 0 * X 1 ^ 9) := by
  simp only [tenOddScaled, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
    TauCeti.coe_linearFormPow, smul_eq_C_mul, map_neg, map_one, map_ofNat]
  ring

omit [CharZero K] in
theorem coe_T_mul_S :
    ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {K}

omit [CharZero K] in
/-- The action of an explicit integer matrix on a polynomial in `X`, `Y`. -/
theorem coe_binaryFormRep_explicit {w : ℕ} (a b c d : ℤ) (P : homogeneousSubmodule (Fin 2) K w) :
    (TauCeti.binaryFormRep K w (op !![a, b; c, d]) P : MvPolynomial (Fin 2) K) =
      aeval (fun i : Fin 2 => if i = 0 then (C (a : K) * X 0 + C (b : K) * X 1 : MvPolynomial (Fin 2) K)
        else C (c : K) * X 0 + C (d : K) * X 1) (P : MvPolynomial (Fin 2) K) := by
  rw [TauCeti.coe_binaryFormRep_apply, MvPolynomial.linearSubst_eq_aeval]
  have hf : (fun i : Fin 2 => ∑ j, C ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.cast : ℤ → K) i j) * (X j : MvPolynomial (Fin 2) K)) =
      fun i : Fin 2 => if i = 0 then (C (a : K) * X 0 + C (b : K) * X 1 : MvPolynomial (Fin 2) K)
        else C (c : K) * X 0 + C (d : K) * X 1 := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  rw [hf]

variable (K)

omit [CharZero K] in
theorem tenEven_mem : tenEven K ∈ TauCeti.periodPolynomials K 10 := by
  rw [TauCeti.mem_periodPolynomials_iff, coe_T_mul_S, ModularGroup.coe_S]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [Submodule.coe_add, coe_binaryFormRep_explicit, coe_tenEven, Submodule.coe_zero,
      map_mul, map_pow, map_sub, aeval_X]
    simp
    ring
  · simp only [Submodule.coe_add, coe_binaryFormRep_explicit, coe_tenEven, Submodule.coe_zero,
      map_mul, map_pow, map_sub, aeval_X]
    simp
    ring

omit [CharZero K] in
theorem tenOddScaled_mem : tenOddScaled K ∈ TauCeti.periodPolynomials K 10 := by
  rw [TauCeti.mem_periodPolynomials_iff, coe_T_mul_S, ModularGroup.coe_S]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [Submodule.coe_add, coe_binaryFormRep_explicit, coe_tenOddScaled, Submodule.coe_zero,
      map_mul, map_pow, map_sub, map_add, map_ofNat, aeval_X]
    simp
    ring
  · simp only [Submodule.coe_add, coe_binaryFormRep_explicit, coe_tenOddScaled, Submodule.coe_zero,
      map_mul, map_pow, map_sub, map_add, map_ofNat, aeval_X]
    simp
    ring

omit [CharZero K] in
theorem eval_tenEven (x y : K) :
    eval ![x, y] (tenEven K : MvPolynomial (Fin 2) K) = x ^ 2 * y ^ 2 * (x ^ 2 - y ^ 2) ^ 3 := by
  simp [coe_tenEven]

/-- `⟨tenEven ∣ T − tenEven ∣ T⁻¹, (Y − tX)^{10}⟩`, by the reproducing property. -/
theorem pairing_tenEven_linearFormPow (t : K) :
    invariantPairing K 10
        ((TauCeti.binaryFormRep K 10 (op (T : Matrix (Fin 2) (Fin 2) ℤ)) -
          TauCeti.binaryFormRep K 10 (op ((T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)))
            (tenEven K))
        (TauCeti.linearFormPow K 10 1 t) =
      (1 + t) ^ 2 * t ^ 2 * ((1 + t) ^ 2 - t ^ 2) ^ 3 -
        (1 - t) ^ 2 * t ^ 2 * ((1 - t) ^ 2 - t ^ 2) ^ 3 := by
  have h := invariantPairing_linearFormPow
    ((TauCeti.binaryFormRep K 10 (op (T : Matrix (Fin 2) (Fin 2) ℤ)) -
      TauCeti.binaryFormRep K 10 (op ((T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)))
        (tenEven K)) ![1, t]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, LinearMap.sub_apply, Submodule.coe_sub, map_sub, eval_binaryFormRep, eval_binaryFormRep,
    eval_tenEven, eval_tenEven]
  simp only [ModularGroup.coe_T, ModularGroup.coe_T_inv]
  simp
  ring

/-- **`{tenEven, tenOddScaled} = −6 · 43545600`.** -/
theorem bracket_tenEven_tenOddScaled :
    bracket K 10 (tenEven K) (tenOddScaled K) = -261273600 := by
  rw [bracket, LinearMap.comp_apply]
  simp only [tenOddScaled, map_add, map_sub, map_smul, smul_eq_mul, pairing_tenEven_linearFormPow]
  norm_num

end TauTrack.Cohomology
