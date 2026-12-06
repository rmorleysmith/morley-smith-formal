module

public import TauTrack.Siegel.FourierUnique
import Mathlib.Tactic

/-!
# The Fourier–Jacobi expansion in degree two

Write a point of `ℍ₂` as `Z = (τ z; z τ')`. For an integral matrix `M`,

  `⟨M, Z⟩ = M₀₀ τ + (M₀₁ + M₁₀) z + M₁₁ τ'`.

Collect the terms of the Fourier expansion of a Siegel modular form `F` of degree two with a
fixed lower right entry `M₁₁ = c`:

  `fjCoeff F c τ z = ∑_{M₁₁ = c} a(M) e^{πi (M₀₀ τ + (M₀₁ + M₁₀) z)}`.

* `SiegelModularForm.hasSum_fourierJacobi`: **`F(τ, z, τ') = ∑_c φ_c(τ, z) e^{πi c τ'}`**.
* `fjCoeff_eq_zero_of_odd`, `fjCoeff_eq_zero_of_neg`: only even `c ≥ 0` occur. With `c = 2m`
  this is the usual `∑_{m ≥ 0} φ_m(τ, z) e^{2πi m τ'}`.
* `fjCoeff_add_one_left`, `fjCoeff_add_one_right`: `φ_c` has period `1` in `τ` and in `z`.
* `SiegelModularForm.fjCoeff_add_int_mul`: **the elliptic law**
  `φ_c(τ, z + λτ) = e^{−πi c (λ² τ + 2λ z)} φ_c(τ, z)` for `λ ∈ ℤ`.

* `SiegelModularForm.swap_two`, `SiegelModularForm.coeff_swap`: **exchange of the two variables**,
  `F(τ', z, τ) = (−1)^k F(τ, z, τ')` and `a(c, b; b, a) = (−1)^k a(a, b; b, c)`.

The three laws for `φ_c` are the transformation laws of a Jacobi form of index `m = c/2` under the
Heisenberg part of the Jacobi group. The elliptic law comes from the `GL(2, ℤ)` law for the
coefficients with the shear `V = (1 0; λ 1)`, which preserves the entry `M₁₁`.

Batch S5, first part, and S17(b) (Siegel track, `docs/ROADMAP.md`; outline in
`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-! ## Points of `ℍ₂` -/

theorem posDef_two {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [star_trivial]
    have e : v ⬝ᵥ (!![a, b; b, d] *ᵥ v) = a * v 0 ^ 2 + 2 * b * v 0 * v 1 + d * v 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    by_cases hy : v 1 = 0
    · have hx : v 0 ≠ 0 := by
        intro hx
        apply hv
        ext i
        fin_cases i
        · exact hx
        · exact hy
      rw [hy]
      have : 0 < v 0 ^ 2 := by positivity
      nlinarith
    · have h1 : 0 < (a * d - b ^ 2) * v 1 ^ 2 := by
        have : 0 < v 1 ^ 2 := by positivity
        exact mul_pos (by linarith) this
      have h2 : a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + d * v 1 ^ 2) =
          (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * v 1 ^ 2 := by ring
      have h3 : 0 < a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + d * v 1 ^ 2) := by
        rw [h2]
        positivity
      exact (mul_pos_iff_of_pos_left ha).mp h3

/-- `(τ z; z τ')` is in `ℍ₂` when `Im τ > 0` and `(Im z)² < Im τ · Im τ'`. -/
theorem isSiegel_two {τ z τ' : ℂ} (hτ : 0 < τ.im) (h : z.im ^ 2 < τ.im * τ'.im) :
    IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have e : (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im =
        !![τ.im, z.im; z.im, τ'.im] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    exact posDef_two hτ h

/-- Every `(τ, z)` with `Im τ > 0` is completed to a point of `ℍ₂`. -/
theorem exists_isSiegel_two {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∃ τ' : ℂ, IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨I * ((z.im ^ 2 / τ.im + 1 : ℝ) : ℂ), isSiegel_two hτ ?_⟩
  have h1 : (I * ((z.im ^ 2 / τ.im + 1 : ℝ) : ℂ)).im = z.im ^ 2 / τ.im + 1 := by
    rw [Complex.I_mul_im, Complex.ofReal_re]
  have h2 : τ.im * (z.im ^ 2 / τ.im + 1) = z.im ^ 2 + τ.im := by
    field_simp
  rw [h1, h2]
  linarith

theorem im_pos_of_isSiegel_two {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) : 0 < τ.im := by
  have := hZ.2.diag_pos (i := 0)
  simpa using this

/-! ## The pairing in degree two -/

theorem fpair_two (M : Matrix (Fin 2) (Fin 2) ℤ) (τ z τ' : ℂ) :
    fpair M !![τ, z; z, τ'] = M 0 0 * τ + (M 0 1 + M 1 0) * z + M 1 1 * τ' := by
  simp [fpair, Fin.sum_univ_two]
  ring

/-- The part of the exponential `e^{πi ⟨M, Z⟩}` that does not involve `τ'`. -/
noncomputable def fjTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ z : ℂ) : ℂ :=
  cexp (π * I * (M 0 0 * τ + (M 0 1 + M 1 0) * z))

theorem cexp_fpair_two (M : Matrix (Fin 2) (Fin 2) ℤ) (τ z τ' : ℂ) :
    cexp (π * I * fpair M !![τ, z; z, τ']) = fjTerm M τ z * cexp (π * I * (M 1 1 * τ')) := by
  rw [fpair_two, fjTerm, ← Complex.exp_add]
  congr 1
  ring

/-! ## The Fourier–Jacobi coefficients -/

/-- **The Fourier–Jacobi coefficient** `φ_c(τ, z) = ∑_{M₁₁ = c} a(M) e^{πi (M₀₀ τ + 2 M₀₁ z)}` of
a Siegel modular form of degree two. In the usual notation `φ_m = fjCoeff F (2m)`. -/
noncomputable def fjCoeff (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ z : ℂ) : ℂ :=
  ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, F.coeff M.1 * fjTerm M.1 τ z

/-- The series defining `φ_c` converges for `Im τ > 0`. -/
theorem summable_fjCoeff (F : SiegelModularForm (Fin 2) k) (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      F.coeff M.1 * fjTerm M.1 τ z := by
  obtain ⟨τ', hZ⟩ := exists_isSiegel_two hτ z
  have hs := ((F.summable_norm_fourier hZ).of_norm).comp_injective
    (Subtype.val_injective (p := fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1 = c))
  have h2 := hs.mul_right (cexp (-(π * I * (c * τ'))))
  refine h2.congr fun M => ?_
  simp only [Function.comp_apply]
  rw [cexp_fpair_two, M.2, mul_assoc, mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- **The Fourier–Jacobi expansion**: `F(τ, z, τ') = ∑_c φ_c(τ, z) e^{πi c τ'}`. -/
theorem SiegelModularForm.hasSum_fourierJacobi (F : SiegelModularForm (Fin 2) k) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    HasSum (fun c : ℤ => fjCoeff F c τ z * cexp (π * I * (c * τ'))) (F ⟨_, hZ⟩) := by
  have hτ := im_pos_of_isSiegel_two hZ
  let e := Equiv.sigmaFiberEquiv (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1)
  have h' := (e.hasSum_iff).mpr (F.hasSum_fourier ⟨_, hZ⟩)
  refine h'.sigma fun c => ?_
  have h1 := ((summable_fjCoeff F c hτ z).hasSum).mul_right (cexp (π * I * (c * τ')))
  convert h1 using 1
  · funext M
    change F.coeff M.1 * cexp (π * I * fpair M.1 !![τ, z; z, τ']) = _
    rw [cexp_fpair_two, M.2]
    ring
  · rfl

/-- The Fourier–Jacobi expansion converges absolutely. -/
theorem SiegelModularForm.summable_norm_fourierJacobi (F : SiegelModularForm (Fin 2) k)
    {τ z τ' : ℂ} (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    Summable fun c : ℤ => ‖fjCoeff F c τ z * cexp (π * I * (c * τ'))‖ := by
  let e := Equiv.sigmaFiberEquiv (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1)
  have hn : Summable fun s : (Σ c : ℤ, {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}) =>
      ‖F.coeff (e s) * cexp (π * I * fpair (e s) !![τ, z; z, τ'])‖ :=
    (e.summable_iff).mpr (F.summable_norm_fourier hZ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_) hn.sigma
  have h1 : fjCoeff F c τ z * cexp (π * I * (c * τ')) =
      ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
        F.coeff M.1 * cexp (π * I * fpair M.1 !![τ, z; z, τ']) := by
    unfold fjCoeff
    rw [← tsum_mul_right]
    refine tsum_congr fun M => ?_
    rw [cexp_fpair_two, M.2]
    ring
  rw [h1]
  exact norm_tsum_le_tsum_norm (hn.sigma_factor c)

theorem fjCoeff_eq_zero_of_odd (F : SiegelModularForm (Fin 2) k) {c : ℤ} (hc : Odd c)
    (τ z : ℂ) : fjCoeff F c τ z = 0 := by
  have h : ∀ M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
      F.coeff M.1 * fjTerm M.1 τ z = 0 := fun M => by
    rw [F.coeff_eq_zero_of_odd (i := 1) (by rw [M.2]; exact hc), zero_mul]
  simp only [fjCoeff, h, tsum_zero]

theorem fjCoeff_eq_zero_of_neg (F : SiegelModularForm (Fin 2) k) {c : ℤ} (hc : c < 0)
    (τ z : ℂ) : fjCoeff F c τ z = 0 := by
  have h : ∀ M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
      F.coeff M.1 * fjTerm M.1 τ z = 0 := fun M => by
    have h0 : F.coeff M.1 = 0 := by
      by_contra hne
      have := (F.posSemidef_of_coeff_ne_zero hne).diag_nonneg (i := 1)
      rw [Matrix.map_apply, M.2] at this
      have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
      linarith
    rw [h0, zero_mul]
  simp only [fjCoeff, h, tsum_zero]

/-- `φ_c` has period `1` in `z`. -/
theorem fjCoeff_add_one_right (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ z : ℂ) :
    fjCoeff F c τ (z + 1) = fjCoeff F c τ z := by
  unfold fjCoeff
  refine tsum_congr fun M => ?_
  by_cases hM : M.1.IsSymm
  · congr 1
    unfold fjTerm
    have h10 : M.1 1 0 = M.1 0 1 := hM.apply 0 1
    have : π * I * ((M.1 0 0 : ℂ) * τ + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * (z + 1)) =
        π * I * ((M.1 0 0 : ℂ) * τ + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * z) +
          (M.1 0 1 : ℤ) * (2 * π * I) := by
      rw [h10]
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [F.coeff_eq_zero_of_not_isSymm hM, zero_mul, zero_mul]

/-- `φ_c` has period `1` in `τ`. -/
theorem fjCoeff_add_one_left (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ z : ℂ) :
    fjCoeff F c (τ + 1) z = fjCoeff F c τ z := by
  unfold fjCoeff
  refine tsum_congr fun M => ?_
  by_cases he : Even (M.1 0 0)
  · congr 1
    unfold fjTerm
    obtain ⟨r, hr⟩ := he
    have : π * I * ((M.1 0 0 : ℂ) * (τ + 1) + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * z) =
        π * I * ((M.1 0 0 : ℂ) * τ + ((M.1 0 1 : ℂ) + (M.1 1 0 : ℂ)) * z) +
          (r : ℤ) * (2 * π * I) := by
      rw [hr]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [F.coeff_eq_zero_of_odd (Int.not_even_iff_odd.mp he), zero_mul, zero_mul]

/-! ## The elliptic law -/

/-- The shear `(1 0; λ 1)`. -/
def shearV (l : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; l, 1]

theorem shearV_mul (l : ℤ) : shearV l * shearV (-l) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearV, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_shearV (l : ℤ) : (shearV l).det = 1 := by
  simp [shearV, Matrix.det_fin_two]

theorem shear_conj_00 (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((shearV l)ᵀ * M * shearV l) 0 0 = M 0 0 + (M 0 1 + M 1 0) * l + M 1 1 * l ^ 2 := by
  simp [shearV, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem shear_conj_01 (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((shearV l)ᵀ * M * shearV l) 0 1 = M 0 1 + l * M 1 1 := by
  simp [shearV, Matrix.mul_apply, Fin.sum_univ_two]

theorem shear_conj_10 (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((shearV l)ᵀ * M * shearV l) 1 0 = M 1 0 + l * M 1 1 := by
  simp [shearV, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem shear_conj_11 (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((shearV l)ᵀ * M * shearV l) 1 1 = M 1 1 := by
  simp [shearV, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The elliptic transformation law of the Fourier–Jacobi coefficients**:
`φ_c(τ, z + λτ) = e^{−πi c (λ² τ + 2λ z)} φ_c(τ, z)` for `λ ∈ ℤ`. With `c = 2m` this is the law
of a Jacobi form of index `m`. -/
theorem SiegelModularForm.fjCoeff_add_int_mul (F : SiegelModularForm (Fin 2) k) (c l : ℤ)
    (τ z : ℂ) :
    fjCoeff F c τ (z + l * τ) =
      cexp (-(π * I * c * (l ^ 2 * τ + 2 * l * z))) * fjCoeff F c τ z := by
  let E : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} ≃
      {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} :=
    (conjEquiv (shearV (-l)) (shearV l) (shearV_mul l)).subtypeEquiv fun M => by
      change M 1 1 = c ↔ ((shearV l)ᵀ * M * shearV l) 1 1 = c
      rw [shear_conj_11]
  unfold fjCoeff
  rw [← tsum_mul_left,
    ← E.tsum_eq (fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      cexp (-(π * I * c * (l ^ 2 * τ + 2 * l * z))) * (F.coeff M.1 * fjTerm M.1 τ z))]
  refine tsum_congr fun M => ?_
  have hE : (E M).1 = (shearV l)ᵀ * M.1 * shearV l := rfl
  rw [hE, F.coeff_conj (shearV (-l)) (shearV l) (shearV_mul l), det_shearV, Int.cast_one,
    _root_.one_zpow, one_mul]
  have ht : fjTerm ((shearV l)ᵀ * M.1 * shearV l) τ z =
      fjTerm M.1 τ (z + l * τ) * cexp (π * I * c * (l ^ 2 * τ + 2 * l * z)) := by
    have hc' : ((M.1 1 1 : ℤ) : ℂ) = (c : ℂ) := by rw [M.2]
    unfold fjTerm
    rw [← Complex.exp_add, shear_conj_00, shear_conj_01, shear_conj_10]
    congr 1
    push_cast
    rw [hc']
    ring
  rw [ht]
  have hc : cexp (-(π * I * c * (l ^ 2 * τ + 2 * l * z))) *
      cexp (π * I * c * (l ^ 2 * τ + 2 * l * z)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-(F.coeff M.1 * fjTerm M.1 τ (z + l * τ))) * hc

/-! ## Exchange of `τ` and `τ'` -/

/-- The exchange matrix `(0 1; 1 0)`. -/
def swapV : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem swapV_mul : swapV * swapV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapV, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_swapV : swapV.det = -1 := by
  simp [swapV, Matrix.det_fin_two]

theorem swap_conj (M : Matrix (Fin 2) (Fin 2) ℤ) :
    swapVᵀ * M * swapV = !![M 1 1, M 1 0; M 0 1, M 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapV, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Exchange of the two variables on the coefficients**:
`a(M₁₁, M₁₀; M₀₁, M₀₀) = (−1)^k a(M)`. -/
theorem SiegelModularForm.coeff_swap (F : SiegelModularForm (Fin 2) k)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    F.coeff !![M 1 1, M 1 0; M 0 1, M 0 0] = (-1 : ℂ) ^ k * F.coeff M := by
  have h := F.coeff_conj swapV swapV swapV_mul M
  rw [swap_conj, det_swapV] at h
  simpa using h

theorem swap_point (τ z τ' : ℂ) :
    ci swapV * (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ) * (ci swapV)ᵀ = !![τ', z; z, τ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ci, swapV, Matrix.mul_apply, Fin.sum_univ_two]

theorem isSiegel_swap {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    IsSiegel (!![τ', z; z, τ] : Matrix (Fin 2) (Fin 2) ℂ) := by
  let P : SiegelUpperHalfSpace (Fin 2) := ⟨_, hZ⟩
  have h := (ofInt (gU swapV swapV swapV_mul) • P).2
  rwa [smul_gU_val, swap_point] at h

/-- **Exchange of the two variables**: `F(τ', z, τ) = (−1)^k F(τ, z, τ')`. -/
theorem SiegelModularForm.swap_two (F : SiegelModularForm (Fin 2) k) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    F ⟨_, isSiegel_swap hZ⟩ = (-1 : ℂ) ^ k * F ⟨_, hZ⟩ := by
  let P : SiegelUpperHalfSpace (Fin 2) := ⟨_, hZ⟩
  have h := F.map_gU P swapV swapV swapV_mul
  have hp : ofInt (gU swapV swapV swapV_mul) • P = ⟨_, isSiegel_swap hZ⟩ :=
    Subtype.ext (by rw [smul_gU_val, swap_point])
  rw [hp, det_swapV] at h
  simpa using h

end TauTrack.Siegel
