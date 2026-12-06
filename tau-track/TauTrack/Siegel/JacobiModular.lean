module

public import TauTrack.Siegel.FourierJacobi
import Mathlib.Tactic

/-!
# The modular law of the Fourier–Jacobi coefficients

`SL(2, ℤ)` sits in `Sp(4, ℤ)` acting on the first variable (`jacobiEmbed`). For
`γ = (p q; r s)` it sends

  `(τ, z, τ') ↦ ((pτ + q)/(rτ + s), z/(rτ + s), τ' − r z²/(rτ + s))`

with automorphy factor `rτ + s` (`act_jacobiEmbed`, `j_jacobiEmbed`). Comparing the
Fourier–Jacobi expansions of the two sides of `F(γ·Z) = (rτ + s)^k F(Z)` in the variable `τ'`:

* `SiegelModularForm.fjCoeff_modular`:
  **`φ_c((pτ+q)/(rτ+s), z/(rτ+s)) = (rτ+s)^k e^{πi c · r z²/(rτ+s)} φ_c(τ, z)`.**

* `SiegelModularForm.fjCoeff_inv`: the case `τ ↦ −1/τ`:
  `φ_c(−1/τ, z/τ) = τ^k e^{πi c z²/τ} φ_c(τ, z)`.
* `fjCoeff_zero_eq`: `φ_0(τ, z)` does not depend on `z`.

With the periods and the elliptic law of `FourierJacobi.lean` these are the transformation laws
of a Jacobi form of weight `k` and index `m = c/2`.

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- `SL(2, ℤ)` inside `Sp(4, ℤ)`, acting on the first variable:
`(p q; r s) ↦ (p 0 q 0; 0 1 0 0; r 0 s 0; 0 0 0 1)`. -/
def jacobiEmbed (p q r s : ℤ) (h : p * s - q * r = 1) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![p, 0; 0, 1] !![q, 0; 0, 0] !![r, 0; 0, 0] !![s, 0; 0, 1],
    SymplecticGroup.fromBlocks_mem_iff.mpr
      ⟨by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm],
       by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm],
       by
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith)⟩⟩

theorem den_jacobiEmbed (p q r s : ℤ) (h : p * s - q * r = 1) (τ z τ' : ℂ) :
    den (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] = !![r * τ + s, r * z; 0, 1] := by
  rw [jacobiEmbed, den_ofInt_fromBlocks]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ci, Matrix.mul_apply, Fin.sum_univ_two]

theorem num_jacobiEmbed (p q r s : ℤ) (h : p * s - q * r = 1) (τ z τ' : ℂ) :
    num (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] = !![p * τ + q, p * z; z, τ'] := by
  rw [jacobiEmbed, num_ofInt_fromBlocks]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ci, Matrix.mul_apply, Fin.sum_univ_two]

/-- The automorphy factor of the embedded `SL(2, ℤ)` is `rτ + s`. -/
theorem j_jacobiEmbed (p q r s : ℤ) (h : p * s - q * r = 1) (τ z τ' : ℂ) :
    j (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] = r * τ + s := by
  rw [j, den_jacobiEmbed, Matrix.det_fin_two]
  simp

theorem jacobi_den_ne_zero (p q r s : ℤ) (h : p * s - q * r = 1) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) : (r : ℂ) * τ + s ≠ 0 := by
  rw [← j_jacobiEmbed p q r s h τ z τ']
  exact j_ne_zero (ofInt (jacobiEmbed p q r s h)).2 hZ

/-- **The action of the embedded `SL(2, ℤ)` on `ℍ₂`.** -/
theorem act_jacobiEmbed (p q r s : ℤ) (h : p * s - q * r = 1) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    act (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] =
      !![(p * τ + q) / (r * τ + s), z / (r * τ + s);
         z / (r * τ + s), τ' - r * z ^ 2 / (r * τ + s)] := by
  have hne := jacobi_den_ne_zero p q r s h hZ
  have hC : (p : ℂ) * s - q * r = 1 := by exact_mod_cast h
  have hden : IsUnit (den (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ']) :=
    isUnit_den (ofInt (jacobiEmbed p q r s h)).2 hZ
  have key : (!![(p * τ + q) / (r * τ + s), z / (r * τ + s);
      z / (r * τ + s), τ' - r * z ^ 2 / (r * τ + s)] : Matrix (Fin 2) (Fin 2) ℂ) *
      den (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] =
      num (ofInt (jacobiEmbed p q r s h)).1 !![τ, z; z, τ'] := by
    rw [den_jacobiEmbed, num_jacobiEmbed, Matrix.mul_fin_two]
    have e00 : (p * τ + q) / (r * τ + s) * (r * τ + s) + z / (r * τ + s) * 0 = p * τ + q := by
      rw [div_mul_cancel₀ _ hne, mul_zero, add_zero]
    have e01 : (p * τ + q) / (r * τ + s) * (r * z) + z / (r * τ + s) * 1 = p * z := by
      have : (p * τ + q) / (r * τ + s) * (r * z) + z / (r * τ + s) * 1 =
          ((p * τ + q) * (r * z) + z) / (r * τ + s) := by ring
      rw [this, div_eq_iff hne]
      linear_combination (-z) * hC
    have e10 : z / (r * τ + s) * (r * τ + s) + (τ' - r * z ^ 2 / (r * τ + s)) * 0 = z := by
      rw [div_mul_cancel₀ _ hne, mul_zero, add_zero]
    have e11 : z / (r * τ + s) * (r * z) + (τ' - r * z ^ 2 / (r * τ + s)) * 1 = τ' := by
      ring
    rw [e00, e01, e10, e11]
  rw [act, ← key, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hden), Matrix.mul_one]

/-- **The transformation law of a Siegel modular form of degree two under the embedded
`SL(2, ℤ)`.** -/
theorem SiegelModularForm.map_jacobiEmbed (F : SiegelModularForm (Fin 2) k) (p q r s : ℤ)
    (h : p * s - q * r = 1) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ hW : IsSiegel (!![(p * τ + q) / (r * τ + s), z / (r * τ + s);
        z / (r * τ + s), τ' - r * z ^ 2 / (r * τ + s)] : Matrix (Fin 2) (Fin 2) ℂ),
      F ⟨_, hW⟩ = ((r : ℂ) * τ + s) ^ k * F ⟨_, hZ⟩ := by
  let P : SiegelUpperHalfSpace (Fin 2) := ⟨_, hZ⟩
  have hval : (ofInt (jacobiEmbed p q r s h) • P).1 = _ := act_jacobiEmbed p q r s h hZ
  have hW := (ofInt (jacobiEmbed p q r s h) • P).2
  rw [hval] at hW
  refine ⟨hW, ?_⟩
  have hF := F.map_smul (jacobiEmbed p q r s h) P
  have hpt : ofInt (jacobiEmbed p q r s h) • P = ⟨_, hW⟩ := Subtype.ext hval
  rw [hpt, j_jacobiEmbed] at hF
  exact hF

/-- **The modular law of the Fourier–Jacobi coefficients**: for `(p q; r s) ∈ SL(2, ℤ)` and
`Im τ > 0`,
`φ_c((pτ+q)/(rτ+s), z/(rτ+s)) = (rτ+s)^k e^{πi c · r z²/(rτ+s)} φ_c(τ, z)`. -/
theorem SiegelModularForm.fjCoeff_modular (F : SiegelModularForm (Fin 2) k) (c : ℤ)
    (p q r s : ℤ) (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff F c ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ k * cexp (π * I * c * (r * z ^ 2 / (r * τ + s))) * fjCoeff F c τ z := by
  -- a height `t` at which `(τ z; z x + it)` lies in `ℍ₂` for every real `x`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z.im ^ 2 < τ.im * t := by
    refine ⟨z.im ^ 2 / τ.im + 1, ?_⟩
    have h2 : τ.im * (z.im ^ 2 / τ.im + 1) = z.im ^ 2 + τ.im := by field_simp
    rw [h2]
    linarith
  have hZ : ∀ x : ℝ, IsSiegel (!![τ, z; z, (x : ℂ) + t * I] : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x => isSiegel_two hτ (by simpa using ht)
  have key := eq_of_hasSum_cexp_int
    (α := fun c : ℤ => fjCoeff F c ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) *
      cexp (-(π * I * c * (r * z ^ 2 / (r * τ + s)))))
    (β := fun c : ℤ => ((r : ℂ) * τ + s) ^ k * fjCoeff F c τ z)
    (g := fun x : ℝ => ((r : ℂ) * τ + s) ^ k * F ⟨_, hZ x⟩) t ?_ ?_ ?_ ?_ c
  · beta_reduce at key
    have hc : cexp (-(π * I * c * (r * z ^ 2 / (r * τ + s)))) *
        cexp (π * I * c * (r * z ^ 2 / (r * τ + s))) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination (cexp (π * I * c * (r * z ^ 2 / (r * τ + s)))) * key -
      (fjCoeff F c ((p * τ + q) / (r * τ + s)) (z / (r * τ + s))) * hc
  · -- absolute convergence on the left
    obtain ⟨hW, -⟩ := F.map_jacobiEmbed p q r s h (hZ 0)
    refine (F.summable_norm_fourierJacobi hW).congr fun c => ?_
    have e : cexp (-(π * I * c * (r * z ^ 2 / (r * τ + s)))) * cexp (π * I * (c * (t * I))) =
        cexp (π * I * (c * (((0 : ℝ) : ℂ) + t * I - r * z ^ 2 / (r * τ + s)))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    congr 1
    linear_combination (-fjCoeff F c ((p * τ + q) / (r * τ + s)) (z / (r * τ + s))) * e
  · -- absolute convergence on the right
    have h1 := (F.summable_norm_fourierJacobi (hZ 0)).mul_left ‖((r : ℂ) * τ + s) ^ k‖
    refine h1.congr fun c => ?_
    have e : cexp (π * I * (c * (((0 : ℝ) : ℂ) + t * I))) = cexp (π * I * (c * (t * I))) := by
      rw [Complex.ofReal_zero, zero_add]
    rw [← norm_mul, e]
    congr 1
    ring
  · -- the expansion of `F(γ·Z)`
    intro x
    obtain ⟨hW, hF⟩ := F.map_jacobiEmbed p q r s h (hZ x)
    have h1 := F.hasSum_fourierJacobi hW
    rw [hF] at h1
    convert h1 using 1
    funext c
    have e : cexp (-(π * I * c * (r * z ^ 2 / (r * τ + s)))) * cexp (π * I * (c * (x + t * I))) =
        cexp (π * I * (c * ((x : ℂ) + t * I - r * z ^ 2 / (r * τ + s)))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    linear_combination (fjCoeff F c ((p * τ + q) / (r * τ + s)) (z / (r * τ + s))) * e
  · -- the expansion of `(rτ + s)^k F(Z)`
    intro x
    have h1 := (F.hasSum_fourierJacobi (hZ x)).mul_left (((r : ℂ) * τ + s) ^ k)
    convert h1 using 1
    funext c
    ring

/-- **The inversion law**: `φ_c(−1/τ, z/τ) = τ^k e^{πi c z²/τ} φ_c(τ, z)`. -/
theorem SiegelModularForm.fjCoeff_inv (F : SiegelModularForm (Fin 2) k) (c : ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff F c (-1 / τ) (z / τ) = τ ^ k * cexp (π * I * c * (z ^ 2 / τ)) * fjCoeff F c τ z := by
  have h := F.fjCoeff_modular c 0 (-1) 1 0 (by norm_num) hτ z
  simpa using h

/-! ## The constant Fourier–Jacobi coefficient -/

/-- A positive semidefinite integral `2 × 2` matrix with `M₁₁ = 0` has `M₀₁ = 0`. -/
theorem apply_zero_one_eq_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hs : M.IsSymm)
    (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef) (h11 : M 1 1 = 0) : M 0 1 = 0 := by
  have h10 : M 1 0 = M 0 1 := hs.apply 0 1
  have key : ∀ y : ℝ, 0 ≤ (M 0 0 : ℝ) + 2 * (M 0 1 : ℝ) * y := by
    intro y
    have h := hM.dotProduct_mulVec_nonneg ![1, y]
    simp [dotProduct, mulVec, Fin.sum_univ_two, h10, h11] at h
    linarith
  by_contra hne
  have hne' : (M 0 1 : ℝ) ≠ 0 := by exact_mod_cast hne
  have h := key (-((M 0 0 : ℝ) + 1) / (2 * (M 0 1 : ℝ)))
  have e : (M 0 0 : ℝ) + 2 * (M 0 1 : ℝ) * (-((M 0 0 : ℝ) + 1) / (2 * (M 0 1 : ℝ))) = -1 := by
    field_simp
    ring
  rw [e] at h
  linarith

/-- **The constant Fourier–Jacobi coefficient does not depend on `z`.** Its terms have
`M = (a 0; 0 0)`. As a function of `τ` it is the image of `F` under Siegel's `Φ` operator. -/
theorem fjCoeff_zero_eq (F : SiegelModularForm (Fin 2) k) (τ z : ℂ) :
    fjCoeff F 0 τ z = fjCoeff F 0 τ 0 := by
  unfold fjCoeff
  refine tsum_congr fun M => ?_
  by_cases ha : F.coeff M.1 = 0
  · rw [ha, zero_mul, zero_mul]
  · have hs := F.isSymm_of_coeff_ne_zero ha
    have h01 := apply_zero_one_eq_zero hs (F.posSemidef_of_coeff_ne_zero ha) M.2
    have h10 : M.1 1 0 = 0 := by rw [hs.apply 0 1, h01]
    unfold fjTerm
    rw [h01, h10]
    simp

end TauTrack.Siegel
