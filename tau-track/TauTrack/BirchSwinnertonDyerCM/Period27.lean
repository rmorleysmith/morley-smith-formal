module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauTrack.BirchSwinnertonDyerCM.Curve27Local

/-!
# The real period of `y² + y = x³` (27a3): `Ω = √3·Γ(1/3)³/(2π)`

Input C of BSD for 27a3 (`BSDInputs27.realPeriod` in `BirchSwinnertonDyerCM/Curve27.lean`), discharged.

* `realPeriod27`: **`E27Q.minimalRealPeriod = √3·Γ(1/3)³/(2π)`**.

The steps:

* `isGlobalMinimal_E27Q`: the equation is globally minimal (`Δ = −27` is not divisible by a twelfth
  power), so TauCeti's `IsGlobalMinimal.minimalRealPeriod_eq` gives the real period of this
  equation.
* `eval_Ψ₂Sq_E27Q`: its two-torsion polynomial is `4x³ + 1 = 4(x + c)((x − c/2)² + 3c²/4)` with
  `c = 2^{−2/3}` (`cOm`), one real root; TauCeti's `realPeriod_eq_integral_of_one_real_root` gives
  `Ω = 2∫_{−c}^∞ dx/√(4x³ + 1)`.
* `integral_inv_sqrt_cubic_neg`: `∫_{−c}^0 = c·Β(1/3, 1/2)/3` (the substitution `x = −c·s`, then
  TauCeti's `integral_one_sub_rpow_rpow`).
* `integral_Ioi_inv_sqrt_cubic`: `∫_0^∞ = c·Β(1/3, 1/6)/3` (the substitution `x = c·t`, then
  `u = t³` by Mathlib's `integral_comp_rpow_Ioi` in TauCeti's Euler's second beta integral
  `integral_rpow_mul_one_add_rpow`).
* `beta_sum_eq`: `(2c/3)·(Β(1/3, 1/2) + Β(1/3, 1/6)) = √3·Γ(1/3)³/(2π)`, by the reflection formula
  at `1/3` and the duplication formula at `1/6` and `1/3` (Mathlib's
  `Real.Gamma_mul_Gamma_one_sub`, `Real.Gamma_mul_Gamma_add_half`).

The real period, its integral form, the minimal model and the real beta integrals are TauCeti's;
the Gamma function identities and the changes of variables are Mathlib's. The value is classical
(a period of the hexagonal lattice; Chowla–Selberg). `BirchSwinnertonDyerCM/Period27Lattice.lean` records that the complex
period lattice of the same curve is preserved by the sixth roots of unity.

Checked numerically by `scripts/numerics/s56_period27.py` (`Ω = 5.29991625085634987…`).
S56 stage 6 (the unpublished plan of S56).
-/

@[expose] public section

open Real MeasureTheory Set ProbabilityTheory

namespace TauTrack.BirchSwinnertonDyerCM

/-! ### The Gamma identity -/

/-- `2^{1/3}`. -/
noncomputable def cbrtTwo : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem cbrtTwo_pos : 0 < cbrtTwo := Real.rpow_pos_of_pos two_pos _

theorem cbrtTwo_cube : cbrtTwo ^ 3 = 2 := by
  rw [cbrtTwo, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem two_rpow_two_thirds : (2 : ℝ) ^ (2 / 3 : ℝ) = cbrtTwo ^ 2 := by
  rw [cbrtTwo, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Reflection at `1/3`. -/
theorem Gamma_third_mul_two_thirds : Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / √3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at h
  rw [h]
  field_simp

/-- Duplication at `1/6`. -/
theorem Gamma_sixth_mul_two_thirds :
    Gamma (1 / 6) * Gamma (2 / 3) = Gamma (1 / 3) * cbrtTwo ^ 2 * √π := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num, show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, two_rpow_two_thirds] at h
  exact h

/-- Duplication at `1/3`. -/
theorem Gamma_third_mul_five_sixths :
    Gamma (1 / 3) * Gamma (5 / 6) = Gamma (2 / 3) * cbrtTwo * √π := by
  have h := Real.Gamma_mul_Gamma_add_half (1 / 3)
  rw [show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num, show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h
  exact h

/-- **The Gamma identity**: `(2/(3·2^{2/3}))·(Β(1/3, 1/2) + Β(1/3, 1/6)) = √3·Γ(1/3)³/(2π)`. -/
theorem beta_sum_eq :
    2 / (3 * cbrtTwo ^ 2) * (beta (1 / 3) (1 / 2) + beta (1 / 3) (1 / 6)) =
      √3 * Gamma (1 / 3) ^ 3 / (2 * π) := by
  have hd := cbrtTwo_pos
  have hd3 := cbrtTwo_cube
  have hG : 0 < Gamma (1 / 3) := Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Gamma (2 / 3) := Gamma_pos_of_pos (by norm_num)
  have hG6 : 0 < Gamma (1 / 6) := Gamma_pos_of_pos (by norm_num)
  have hG56 : 0 < Gamma (5 / 6) := Gamma_pos_of_pos (by norm_num)
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs3sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 := Gamma_third_mul_two_thirds
  have h2 := Gamma_sixth_mul_two_thirds
  have h3 := Gamma_third_mul_five_sixths
  have hb1 : beta (1 / 3) (1 / 2) = Gamma (1 / 3) ^ 2 / (Gamma (2 / 3) * cbrtTwo) := by
    rw [beta, show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num, Real.Gamma_one_half_eq,
      div_eq_div_iff hG56.ne' (by positivity)]
    linear_combination (-Gamma (1 / 3)) * h3
  have hb2 : beta (1 / 3) (1 / 6) = Gamma (1 / 3) ^ 2 * cbrtTwo ^ 2 / Gamma (2 / 3) := by
    rw [beta, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      div_eq_div_iff hsp.ne' hG2.ne']
    linear_combination (Gamma (1 / 3)) * h2
  have hG2' : Gamma (2 / 3) = 2 * π / (√3 * Gamma (1 / 3)) := by
    rw [eq_div_iff (by positivity)]
    have := h1
    field_simp at this ⊢
    linear_combination this
  rw [hb1, hb2, hG2']
  field_simp
  linear_combination (-1 : ℝ) * hd3

/-! ### The two beta integrals -/

theorem rpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast]
  norm_num

/-- `∫₀^∞ dt/√(1 + t³) = Β(1/3, 1/6)/3`, by `u = t³` in Euler's second beta integral. -/
theorem integral_Ioi_inv_sqrt_one_add_cube :
    ∫ t in Ioi (0 : ℝ), (√(1 + t ^ 3))⁻¹ = beta (1 / 3) (1 / 6) / 3 := by
  have h := integral_comp_rpow_Ioi
    (fun y : ℝ ↦ y ^ ((1 / 3 : ℝ) - 1) * (1 + y) ^ (-((1 / 3 : ℝ) + 1 / 6))) (p := 3) (by norm_num)
  rw [TauCeti.integral_rpow_mul_one_add_rpow (by norm_num) (by norm_num)] at h
  have hc : ∫ x in Ioi (0 : ℝ), (|(3 : ℝ)| * x ^ ((3 : ℝ) - 1)) •
      ((x ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) * (1 + x ^ (3 : ℝ)) ^ (-((1 / 3 : ℝ) + 1 / 6))) =
      ∫ x in Ioi (0 : ℝ), 3 * (√(1 + x ^ 3))⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := hx
    have h1 : (x ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) = x ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hx0.le]
      norm_num
    have h2 : x ^ ((3 : ℝ) - 1) * x ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx0]
      norm_num
    have h3 : (1 + x ^ (3 : ℝ)) ^ (-((1 / 3 : ℝ) + 1 / 6)) = (√(1 + x ^ 3))⁻¹ := by
      rw [rpow_three, show -((1 / 3 : ℝ) + 1 / 6) = -(1 / 2) by norm_num,
        Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    rw [h1, h3, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linear_combination (3 * (√(1 + x ^ 3))⁻¹) * h2
  rw [hc, integral_const_mul] at h
  linarith

/-- `∫₀¹ ds/√(1 − s³) = Β(1/3, 1/2)/3`. -/
theorem integral_inv_sqrt_one_sub_cube :
    ∫ s in (0 : ℝ)..1, (√(1 - s ^ 3))⁻¹ = beta (1 / 3) (1 / 2) / 3 := by
  have h := TauCeti.integral_one_sub_rpow_rpow (p := 3) (b := 1 / 2) (by norm_num) (by norm_num)
  rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have h1 : 0 ≤ 1 - s ^ 3 := by
    have : s ^ 3 ≤ 1 := pow_le_one₀ hs.1 hs.2
    linarith
  rw [rpow_three, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg h1,
    Real.sqrt_eq_rpow]

/-! ### The cubic `4x³ + 1` -/

/-- `c = 2^{−2/3}`, the real root of `4x³ + 1` being `−c`. -/
noncomputable def cOm : ℝ := (cbrtTwo ^ 2)⁻¹

theorem cOm_pos : 0 < cOm := by
  have := cbrtTwo_pos
  unfold cOm
  positivity

theorem four_mul_cOm_cube : 4 * cOm ^ 3 = 1 := by
  unfold cOm
  rw [inv_pow, show (cbrtTwo ^ 2) ^ 3 = (cbrtTwo ^ 3) ^ 2 by ring, cbrtTwo_cube]
  norm_num

/-- `∫₀^∞ dx/√(4x³ + 1) = c·Β(1/3, 1/6)/3`. -/
theorem integral_Ioi_inv_sqrt_cubic :
    ∫ x in Ioi (0 : ℝ), (√(4 * x ^ 3 + 1))⁻¹ = cOm * (beta (1 / 3) (1 / 6) / 3) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ (√(4 * x ^ 3 + 1))⁻¹) 0 cOm_pos
  rw [mul_zero, smul_eq_mul] at h
  have hc : ∫ t in Ioi (0 : ℝ), (√(4 * (cOm * t) ^ 3 + 1))⁻¹ =
      ∫ t in Ioi (0 : ℝ), (√(1 + t ^ 3))⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have : 4 * (cOm * t) ^ 3 + 1 = 1 + t ^ 3 := by
      linear_combination t ^ 3 * four_mul_cOm_cube
    simp only [this]
  rw [hc, integral_Ioi_inv_sqrt_one_add_cube] at h
  rw [h, mul_inv_cancel_left₀ cOm_pos.ne']

/-- `∫_{−c}^0 dx/√(4x³ + 1) = c·Β(1/3, 1/2)/3`. -/
theorem integral_inv_sqrt_cubic_neg :
    ∫ x in (-cOm)..0, (√(4 * x ^ 3 + 1))⁻¹ = cOm * (beta (1 / 3) (1 / 2) / 3) := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun x : ℝ ↦ (√(4 * x ^ 3 + 1))⁻¹) (c := -cOm) (neg_ne_zero.2 cOm_pos.ne')
  have hc : ∫ s in (0 : ℝ)..1, (√(4 * (-cOm * s) ^ 3 + 1))⁻¹ =
      ∫ s in (0 : ℝ)..1, (√(1 - s ^ 3))⁻¹ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have : 4 * (-cOm * s) ^ 3 + 1 = 1 - s ^ 3 := by
      linear_combination (-s ^ 3) * four_mul_cOm_cube
    simp only [this]
  rw [hc, integral_inv_sqrt_one_sub_cube, mul_zero, mul_one, intervalIntegral.integral_symm,
    smul_eq_mul] at h
  have hI : (-cOm)⁻¹ * -(∫ x in (-cOm)..0, (√(4 * x ^ 3 + 1))⁻¹) =
      cOm⁻¹ * ∫ x in (-cOm)..0, (√(4 * x ^ 3 + 1))⁻¹ := by
    rw [inv_neg]
    ring
  rw [hI] at h
  rw [h, mul_inv_cancel_left₀ cOm_pos.ne']

/-- **`∫_{−c}^∞ dx/√(4x³ + 1) = (c/3)·(Β(1/3, 1/2) + Β(1/3, 1/6))`.** -/
theorem integral_Ioi_neg_cOm :
    ∫ x in Ioi (-cOm), (√(4 * x ^ 3 + 1))⁻¹ =
      cOm * (beta (1 / 3) (1 / 2) / 3) + cOm * (beta (1 / 3) (1 / 6) / 3) := by
  have hc := cOm_pos
  have hb1 : 0 < beta (1 / 3 : ℝ) (1 / 2) := beta_pos (by norm_num) (by norm_num)
  have hb2 : 0 < beta (1 / 3 : ℝ) (1 / 6) := beta_pos (by norm_num) (by norm_num)
  have h1 := integral_inv_sqrt_cubic_neg
  have h2 := integral_Ioi_inv_sqrt_cubic
  have hi1 : IntegrableOn (fun x : ℝ ↦ (√(4 * x ^ 3 + 1))⁻¹) (Ioc (-cOm) 0) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    by_contra hni
    rw [intervalIntegral.integral_undef hni] at h1
    have : 0 < cOm * (beta (1 / 3) (1 / 2) / 3) := by positivity
    linarith
  have hi2 : IntegrableOn (fun x : ℝ ↦ (√(4 * x ^ 3 + 1))⁻¹) (Ioi 0) := by
    by_contra hni
    rw [integral_undef hni] at h2
    have : 0 < cOm * (beta (1 / 3) (1 / 6) / 3) := by positivity
    linarith
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : -cOm ≤ 0),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2,
    ← intervalIntegral.integral_of_le (by linarith), h1, h2]

/-- **The integral**: `2∫_{−c}^∞ dx/√(4x³ + 1) = √3·Γ(1/3)³/(2π)`. -/
theorem two_mul_integral_cubic :
    2 * ∫ x in Ioi (-cOm), (√(4 * x ^ 3 + 1))⁻¹ = √3 * Gamma (1 / 3) ^ 3 / (2 * π) := by
  rw [integral_Ioi_neg_cOm, ← beta_sum_eq, cOm]
  have := cbrtTwo_pos
  field_simp

/-! ### The curve -/

open WeierstrassCurve IsDedekindDomain

/-- `y² + y = x³` is a global minimal equation: its discriminant is `−27 = −3³`. -/
theorem isGlobalMinimal_E27Q : IsGlobalMinimal ℤ E27Q := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases h3 : (3 : ℤ) ∈ v.asIdeal
  · have hv : v.asIdeal = Ideal.span {3} :=
      (((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three).isMaximal (by simp)).eq_of_le
        v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h3) |>.symm
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [hv, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      Δ_curve27a3]
    norm_num
  · refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ (Or.inl ?_)
    rw [Δ_curve27a3]
    intro h
    have h27 : (3 : ℤ) ^ 3 ∈ v.asIdeal := by
      have := neg_mem h
      norm_num at this ⊢
      exact this
    exact h3 (v.isPrime.mem_of_pow_mem 3 h27)

theorem eval_Ψ₂Sq_E27Q (x : ℝ) : (E27Q.baseChange ℝ).Ψ₂Sq.eval x = 4 * x ^ 3 + 1 := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- **The real period of 27a3**: `Ω = √3·Γ(1/3)³/(2π)`. -/
theorem realPeriod27 : E27Q.minimalRealPeriod = √3 * Gamma (1 / 3) ^ 3 / (2 * π) := by
  rw [isGlobalMinimal_E27Q.minimalRealPeriod_eq]
  have hc := cOm_pos
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hb : √3 * cOm / 2 ≠ 0 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : ∀ x : ℝ, 4 * x ^ 3 + 1 =
      4 * (x - -cOm) * ((x - cOm / 2) ^ 2 + (√3 * cOm / 2) ^ 2) := by
    intro x
    linear_combination (-1 : ℝ) * four_mul_cOm_cube - (x + cOm) * cOm ^ 2 * h3
  have hW : ∀ x, (E27Q.baseChange ℝ).Ψ₂Sq.eval x =
      4 * (x - -cOm) * ((x - cOm / 2) ^ 2 + (√3 * cOm / 2) ^ 2) := fun x ↦ by
    rw [eval_Ψ₂Sq_E27Q, hq]
  rw [WeierstrassCurve.realPeriod_eq_integral_of_one_real_root _ hb hW, ← two_mul_integral_cubic]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [← hq x]

end TauTrack.BirchSwinnertonDyerCM
