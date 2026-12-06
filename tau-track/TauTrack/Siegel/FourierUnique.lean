module

public import TauTrack.Siegel.FourierExpansion
import Mathlib.Tactic

/-!
# The Fourier coefficients of a Siegel modular form: uniqueness and the `GL(n, ℤ)` law (stage E)

* `SiegelModularForm.coeff_eq_of_hasSum`: **uniqueness**. If `b` is supported on symmetric
  matrices and `F(Z₀ + S) = ∑_M b(M) e^{πi ⟨M, Z₀ + S⟩}` for all real symmetric `S`, absolutely
  convergent, then `b = a`.
* `SiegelModularForm.coeff_conj`: **`a(Vᵀ M V) = det(V)^k a(M)`** for `V ∈ GL(n, ℤ)`. This follows
  from `F(U Z Uᵀ) = det(V)^k F(Z)` (`VU = 1`) and uniqueness, since
  `⟨Vᵀ M V, U Z Uᵀ⟩ = ⟨M, Z⟩`.

Batch S4, stage E (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex MeasureTheory
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-- For `M` symmetric, `⟨M, X + Xᵀ⟩ = 2 ∑ M_ij x_ij`. -/
theorem fpair_cx_symOf {M : Matrix n n ℤ} (hM : M.IsSymm) (x : n × n → ℝ) :
    fpair M (cx (symOf x)) = 2 * ∑ p : n × n, (M p.1 p.2 : ℂ) * x p := by
  rw [Fintype.sum_prod_type]
  simp only [fpair, cx, symOf, Matrix.map_apply, Matrix.of_apply]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  have : ∑ i, ∑ j, (M i j : ℂ) * (x (j, i) : ℂ) = ∑ i, ∑ j, (M i j : ℂ) * (x (i, j) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM.apply i j]
  rw [this]
  ring

/-- **Uniqueness of the Fourier coefficients.** -/
theorem SiegelModularForm.coeff_eq_of_hasSum (F : SiegelModularForm n k)
    {b : Matrix n n ℤ → ℂ} (hb : ∀ M, ¬ M.IsSymm → b M = 0) {Z : Matrix n n ℂ}
    (hZ : IsSiegel Z) (hs : Summable fun M => ‖b M * cexp (π * I * fpair M Z)‖)
    (h : ∀ x : n × n → ℝ,
      HasSum (fun M => b M * cexp (π * I * fpair M (Z + cx (symOf x)))) (slice F Z x))
    (M : Matrix n n ℤ) : F.coeff M = b M := by
  let e : Matrix n n ℤ ≃ (n × n → ℤ) := (Equiv.curry n n ℤ).symm
  have he : ∀ (M : Matrix n n ℤ) (p : n × n), e M p = M p.1 p.2 := fun _ _ => rfl
  let c : (n × n → ℤ) → ℂ := fun m => b (e.symm m) * cexp (π * I * fpair (e.symm m) Z)
  have hc : Summable fun m => ‖c m‖ :=
    (e.symm.summable_iff (f := fun M => ‖b M * cexp (π * I * fpair M Z)‖)).mpr hs
  have hx : ∀ x : n × n → ℝ,
      HasSum (fun m => c m * cexp (2 * π * I * ∑ p, (m p : ℂ) * x p)) (slice F Z x) := by
    intro x
    rw [← e.hasSum_iff]
    convert h x using 1
    funext M
    simp only [Function.comp_apply, c, Equiv.symm_apply_apply, he]
    by_cases hM : M.IsSymm
    · rw [fpair_add, fpair_cx_symOf hM, mul_add, Complex.exp_add, ← mul_assoc]
      congr 2
      ring
    · rw [hb M hM, zero_mul, zero_mul, zero_mul]
  have key := mFourierCoeff_torusLift_eq_of_hasSum (F.slice_add_int hZ)
    (continuous_slice F.holo hZ) hc hx (e M)
  have h1 : fc F Z M = b M * cexp (π * I * fpair M Z) := by
    change UnitAddTorus.mFourierCoeff (torusLift (slice F Z)) (e M) = _
    simpa only [c, Equiv.symm_apply_apply] using key
  rw [F.fc_eq hZ] at h1
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1

/-! ## The action of `GL(n, ℤ)` on the coefficients -/

theorem isSymm_conj {S : Matrix n n ℤ} (hS : S.IsSymm) (U : Matrix n n ℤ) :
    (Uᵀ * S * U).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- `M ↦ Vᵀ M V` as a bijection of the integral matrices, for `V U = 1`. -/
def conjEquiv (U V : Matrix n n ℤ) (hVU : V * U = 1) : Matrix n n ℤ ≃ Matrix n n ℤ where
  toFun M := Vᵀ * M * V
  invFun M := Uᵀ * M * U
  left_inv M := by
    have h : Uᵀ * Vᵀ = 1 := by rw [← transpose_mul, hVU, transpose_one]
    calc Uᵀ * (Vᵀ * M * V) * U = (Uᵀ * Vᵀ) * M * (V * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h, hVU, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
    have h : Vᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUV, transpose_one]
    calc Vᵀ * (Uᵀ * M * U) * V = (Vᵀ * Uᵀ) * M * (U * V) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h, hUV, Matrix.one_mul, Matrix.mul_one]

/-- `⟨Vᵀ M V, U P Uᵀ⟩ = ⟨M, P⟩` for `V U = 1`. -/
theorem fpair_conj (U V : Matrix n n ℤ) (hVU : V * U = 1) (M : Matrix n n ℤ)
    (P : Matrix n n ℂ) : fpair (Vᵀ * M * V) (ci U * P * (ci U)ᵀ) = fpair M P := by
  have h1 : ci V * ci U = 1 := by rw [← ci_mul, hVU, ci_one]
  have h2 : (ci U)ᵀ * (ci V)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have e : (ci (Vᵀ * M * V))ᵀ = (ci V)ᵀ * ((ci M)ᵀ * ci V) := by
    rw [ci_mul, ci_mul, ci_transpose, transpose_mul, transpose_mul, transpose_transpose]
  rw [fpair_eq_trace, fpair_eq_trace, e]
  calc ((ci V)ᵀ * ((ci M)ᵀ * ci V) * (ci U * P * (ci U)ᵀ)).trace
      = ((ci V)ᵀ * ((ci M)ᵀ * (ci V * ci U) * P) * (ci U)ᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((ci U)ᵀ * ((ci V)ᵀ * ((ci M)ᵀ * (ci V * ci U) * P))).trace := Matrix.trace_mul_comm _ _
    _ = ((ci M)ᵀ * P).trace := by
        rw [← Matrix.mul_assoc, h2, h1, Matrix.one_mul, Matrix.mul_one]

/-- **The `GL(n, ℤ)` law for the Fourier coefficients**: `a(Vᵀ M V) = det(V)^k a(M)` for
`V U = 1`. -/
theorem SiegelModularForm.coeff_conj (F : SiegelModularForm n k) (U V : Matrix n n ℤ)
    (hVU : V * U = 1) (M : Matrix n n ℤ) :
    F.coeff (Vᵀ * M * V) = (V.det : ℂ) ^ k * F.coeff M := by
  have hdet : (V.det : ℂ) ^ k * (V.det : ℂ) ^ k = 1 := by
    have h1 : V.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
    have h2 : (V.det : ℂ) * (V.det : ℂ) = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> norm_num
    rw [← mul_zpow, h2, _root_.one_zpow]
  -- the expansion with the transformed coefficients, at every point
  have hP : ∀ P : SiegelUpperHalfSpace n,
      HasSum (fun M => (V.det : ℂ) ^ k * F.coeff (Vᵀ * M * V) * cexp (π * I * fpair M P.1)) (F P) ∧
      Summable fun M => ‖(V.det : ℂ) ^ k * F.coeff (Vᵀ * M * V) * cexp (π * I * fpair M P.1)‖ := by
    intro P
    have hQ := smul_gU_val P U V hVU
    have hF := F.map_gU P U V hVU
    have hterm : ∀ M : Matrix n n ℤ,
        F.coeff (Vᵀ * M * V) * cexp (π * I * fpair (Vᵀ * M * V) (ofInt (gU U V hVU) • P).1) =
          F.coeff (Vᵀ * M * V) * cexp (π * I * fpair M P.1) := by
      intro M
      rw [hQ, fpair_conj U V hVU]
    constructor
    · have h1 := ((conjEquiv U V hVU).hasSum_iff).mpr (F.hasSum_fourier (ofInt (gU U V hVU) • P))
      have h2 := h1.mul_left ((V.det : ℂ) ^ k)
      rw [hF, ← mul_assoc, hdet, one_mul] at h2
      convert h2 using 1
      funext M
      rw [mul_assoc]
      exact congrArg _ (hterm M).symm
    · have h1 := ((conjEquiv U V hVU).summable_iff).mpr
        (F.summable_norm_fourier (ofInt (gU U V hVU) • P).2)
      have h2 := h1.mul_left ‖(V.det : ℂ) ^ k‖
      convert h2 using 1
      funext M
      rw [mul_assoc, norm_mul]
      exact congrArg _ (congrArg _ (hterm M).symm)
  have hb : ∀ M : Matrix n n ℤ, ¬ M.IsSymm → (V.det : ℂ) ^ k * F.coeff (Vᵀ * M * V) = 0 := by
    intro M hM
    rw [F.coeff_eq_zero_of_not_isSymm, mul_zero]
    intro hs
    apply hM
    have := isSymm_conj hs U
    rwa [show Uᵀ * (Vᵀ * M * V) * U = M from (conjEquiv U V hVU).left_inv M] at this
  have huniq := F.coeff_eq_of_hasSum hb isSiegel_basePoint
    (hP ⟨_, isSiegel_basePoint⟩).2
    (fun x => by
      rw [slice_eq F isSiegel_basePoint]
      exact (hP ⟨_, isSiegel_add_cx isSiegel_basePoint (symOf_isSymm x)⟩).1) M
  linear_combination (-(V.det : ℂ) ^ k) * huniq - (F.coeff (Vᵀ * M * V)) * hdet

end TauTrack.Siegel
