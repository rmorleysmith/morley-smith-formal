module

public import TauTrack.RankinSelberg.StripLIntegral

/-!
# Strip Parseval: the strip integral of a product of two `q`-series

For `Φ(z) = (Σ_m A_m q^m) \overline{(Σ_n B_n q^n)} y^κ`, `q = e^{2πiz}`, with `Σ ‖A_m‖ < ∞`, `B₀ = 0`,
`Σ ‖B_n‖ n^{1−κ} < ∞` and `Σ ‖B_n‖ e^{−2πny} < ∞` (`y > 0`) (`strip_parseval`):

**`∫_{strip} |Φ| dμ < ∞`  and  `∫_{strip} Φ dμ = Σ_m A_m \overline{B_m} Γ(κ − 1)/(4πm)^{κ−1}`**,

`dμ = dx dy/y²`. In coordinates the integrand is the double series
`Σ_{m,n} A_m \overline{B_n} e((m − n)x) y^{κ−2} e^{−2π(m+n)y}` (`pgTerm`, `hasSum_pgTerm`). Each term
integrates to `δ_{mn}` times a Gamma integral (`integral_pgTerm`: `∫₀¹ e(kx) dx = δ_{k0}`,
`∫₀^∞ y^{a−1}e^{−ry} dy = r^{−a}Γ(a)`), the double series of norms is integrable because
`(2π(m + n))^{1−κ} ≤ n^{1−κ}` (`tsum_lintegral_pgTerm_ne_top`), and sum and integral exchange.

For a level-one cusp form `f`, the conditions on `B_n = a_n(f)` hold for `κ > 4` by Hecke's bound
`a_n = O(n^{κ/2})` (Mathlib's `CuspFormClass.qExpansion_isBigO`): `cusp_coeff_zero`,
`cusp_summable_rpow`, `cusp_summable_exp`, `cusp_qExpansion`.

This generalises the corpus's `lintegral_strip_eq_tsum` (`A = B`, nonnegative) to two different
series; it is the strip half of Zagier's computation of the Hecke kernel's Petersson product (S5).

## Status (29 Nov 2026)

Done.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Asymptotics
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-- `∫₀¹ e(kx) dx = δ_{k0}`. -/
theorem integral_Ico_exp_int (k : ℤ) :
    ∫ x in Ico (0 : ℝ) 1, Complex.exp (2 * π * I * k * x) = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hπ, this, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (2 * π * I * k) = 1 := by
      rw [show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [this]

/-- `∫₀^∞ y^{a−1} e^{−ry} dy = r^{−a} Γ(a)`, complex-valued. -/
theorem integral_Ioi_rpow_exp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (a - 1) * Real.exp (-(r * y)) : ℝ) : ℂ) =
      (((1 / r) ^ a * Real.Gamma a : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]

/-- The `(m, n)` term of a product of two `q`-series on the strip, in coordinates. -/
noncomputable def pgTerm (κ : ℕ) (A B : ℕ → ℂ) (mn : ℕ × ℕ) (p : ℝ × ℝ) : ℂ :=
  A mn.1 * (starRingEnd ℂ) (B mn.2) *
    (Complex.exp (2 * π * I * (((mn.1 : ℤ) - mn.2 : ℤ) : ℂ) * p.1) *
      ((p.2 ^ ((κ : ℝ) - 2) * Real.exp (-(2 * π * (mn.1 + mn.2) * p.2)) : ℝ) : ℂ))

theorem exp_pow_mul_conj (m n : ℕ) (x y : ℝ) :
    Complex.exp (2 * π * I * (x + y * I)) ^ m *
        (starRingEnd ℂ) (Complex.exp (2 * π * I * (x + y * I)) ^ n) =
      Complex.exp (2 * π * I * (((m : ℤ) - n : ℤ) : ℂ) * x) *
        ((Real.exp (-(2 * π * (m + n) * y)) : ℝ) : ℂ) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_conj, ← Complex.exp_add,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

theorem norm_pgTerm (κ : ℕ) (A B : ℕ → ℂ) (mn : ℕ × ℕ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    ‖pgTerm κ A B mn p‖ = ‖A mn.1‖ * ‖B mn.2‖ *
      (p.2 ^ ((κ : ℝ) - 2) * Real.exp (-(2 * π * (mn.1 + mn.2) * p.2))) := by
  have h1 : ‖Complex.exp (2 * π * I * (((mn.1 : ℤ) - mn.2 : ℤ) : ℂ) * p.1)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [pgTerm, norm_mul, norm_mul, norm_mul, h1, one_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem measurable_pgTerm (κ : ℕ) (A B : ℕ → ℂ) (mn : ℕ × ℕ) : Measurable (pgTerm κ A B mn) := by
  unfold pgTerm; fun_prop

/-- **One term, integrated over the strip**: `δ_{mn} A_m \overline{B_n} Γ(κ − 1)/(2π(m + n))^{κ−1}`. -/
theorem integral_pgTerm {κ : ℕ} (hκ : 1 < κ) (A B : ℕ → ℂ) (hB0 : B 0 = 0) (mn : ℕ × ℕ) :
    ∫ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), pgTerm κ A B mn p =
      if mn.1 = mn.2 then A mn.1 * (starRingEnd ℂ) (B mn.2) *
        (((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ)
      else 0 := by
  rcases Nat.eq_zero_or_pos mn.2 with hn | hn
  · have : ∀ p, pgTerm κ A B mn p = 0 := fun p ↦ by simp [pgTerm, hn, hB0]
    simp only [this, integral_zero]
    split_ifs <;> simp [hn, hB0]
  have hr : 0 < 2 * π * ((mn.1 : ℝ) + mn.2) := by
    have : (0 : ℝ) < mn.2 := by exact_mod_cast hn
    positivity
  have ha : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (1 : ℝ) < κ := by exact_mod_cast hκ
    linarith
  simp only [pgTerm]
  rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ ↦ Complex.exp (2 * π * I * (((mn.1 : ℤ) - mn.2 : ℤ) : ℂ) * x))
    (fun y : ℝ ↦ ((y ^ ((κ : ℝ) - 2) * Real.exp (-(2 * π * (mn.1 + mn.2) * y)) : ℝ) : ℂ)),
    integral_Ico_exp_int]
  have hy := integral_Ioi_rpow_exp ha hr
  rw [show (κ : ℝ) - 1 - 1 = (κ : ℝ) - 2 by ring] at hy
  rw [hy]
  by_cases h : mn.1 = mn.2
  · simp [h]
  · have : ((mn.1 : ℤ) - mn.2 : ℤ) ≠ 0 := by omega
    simp [this, h]

open scoped ENNReal in
theorem lintegral_norm_pgTerm {κ : ℕ} (hκ : 1 < κ) (A B : ℕ → ℂ) (mn : ℕ × ℕ) (hn : 0 < mn.2) :
    ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ‖pgTerm κ A B mn p‖ₑ =
      ENNReal.ofReal (‖A mn.1‖ * ‖B mn.2‖ *
        ((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1))) := by
  have hr : 0 < 2 * π * ((mn.1 : ℝ) + mn.2) := by
    have : (0 : ℝ) < mn.2 := by exact_mod_cast hn
    positivity
  have ha : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (1 : ℝ) < κ := by exact_mod_cast hκ
    linarith
  set c := ‖A mn.1‖ * ‖B mn.2‖
  set φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (c * (p.2 ^ ((κ : ℝ) - 1 - 1) * Real.exp (-(2 * π * (mn.1 + mn.2) * p.2)))) with hφ
  have hset : MeasurableSet (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := measurableSet_Ico.prod measurableSet_Ioi
  rw [setLIntegral_congr_fun hset (g := φ) fun p hp ↦ by
    rw [← ofReal_norm, norm_pgTerm κ A B mn p hp.2, hφ,
      show (κ : ℝ) - 1 - 1 = (κ : ℝ) - 2 by ring]]
  have hφm : Measurable φ := by rw [hφ]; fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod φ hφm.aemeasurable]
  simp only [hφ]
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ ENNReal.ofReal
    (c * ((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1)))) fun x _ ↦
      TauTrack.RankinSelberg.lintegral_rpow_mul_exp ha hr (by positivity)]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, mul_assoc]

open scoped ENNReal in
/-- **The double series of norms is integrable**: `Σ_{m,n} ∫ |g_{mn}| < ∞` when `Σ ‖A_m‖ < ∞`,
`B₀ = 0` and `Σ ‖B_n‖ n^{1−κ} < ∞`. -/
theorem tsum_lintegral_pgTerm_ne_top {κ : ℕ} (hκ : 1 < κ) (A B : ℕ → ℂ) (hB0 : B 0 = 0)
    (hA : Summable fun m ↦ ‖A m‖)
    (hB : Summable fun n : ℕ ↦ ‖B n‖ * (1 / (n : ℝ)) ^ ((κ : ℝ) - 1)) :
    ∑' mn : ℕ × ℕ, ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ‖pgTerm κ A B mn p‖ₑ ≠ ∞ := by
  have ha : (0 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (1 : ℝ) < κ := by exact_mod_cast hκ
    linarith
  set Γ := Real.Gamma ((κ : ℝ) - 1)
  have hΓ : 0 ≤ Γ := Real.Gamma_nonneg_of_nonneg ha
  have hle : ∀ mn : ℕ × ℕ, ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ‖pgTerm κ A B mn p‖ₑ ≤
      ENNReal.ofReal ‖A mn.1‖ * ENNReal.ofReal (‖B mn.2‖ * (1 / (mn.2 : ℝ)) ^ ((κ : ℝ) - 1) * Γ) := by
    intro mn
    rcases Nat.eq_zero_or_pos mn.2 with hn | hn
    · have : ∀ p, pgTerm κ A B mn p = 0 := fun p ↦ by simp [pgTerm, hn, hB0]
      simp [this]
    rw [lintegral_norm_pgTerm hκ A B mn hn, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn' : (0 : ℝ) < mn.2 := by exact_mod_cast hn
    have h1 : (1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) ≤ (1 / (mn.2 : ℝ)) ^ ((κ : ℝ) - 1) := by
      refine Real.rpow_le_rpow (by positivity) ?_ ha
      refine one_div_le_one_div_of_le hn' ?_
      have : (mn.2 : ℝ) ≤ mn.1 + mn.2 := by linarith [(Nat.cast_nonneg mn.1 : (0 : ℝ) ≤ mn.1)]
      nlinarith [Real.two_le_pi]
    have := mul_le_mul_of_nonneg_right h1 hΓ
    calc ‖A mn.1‖ * ‖B mn.2‖ * ((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Γ)
        = ‖A mn.1‖ * ‖B mn.2‖ * ((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Γ) := rfl
      _ ≤ ‖A mn.1‖ * ‖B mn.2‖ * ((1 / (mn.2 : ℝ)) ^ ((κ : ℝ) - 1) * Γ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [tsum_prod (f := fun m n ↦ ENNReal.ofReal ‖A m‖ *
    ENNReal.ofReal (‖B n‖ * (1 / (n : ℝ)) ^ ((κ : ℝ) - 1) * Γ))]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hA]; exact ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hB.mul_right Γ)]
    exact ENNReal.ofReal_ne_top

/-- **Strip Parseval in coordinates**:
`∫_{[0,1) × (0,∞)} Σ_{m,n} g_{mn} = Σ_m A_m \overline{B_m} Γ(κ − 1)/(4πm)^{κ−1}`. -/
theorem integral_tsum_pgTerm {κ : ℕ} (hκ : 1 < κ) (A B : ℕ → ℂ) (hB0 : B 0 = 0)
    (hA : Summable fun m ↦ ‖A m‖)
    (hB : Summable fun n : ℕ ↦ ‖B n‖ * (1 / (n : ℝ)) ^ ((κ : ℝ) - 1)) :
    ∫ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ∑' mn : ℕ × ℕ, pgTerm κ A B mn p =
      ∑' m : ℕ, A m * (starRingEnd ℂ) (B m) *
        (((1 / (4 * π * m)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) := by
  rw [integral_tsum (fun mn ↦ (measurable_pgTerm κ A B mn).aestronglyMeasurable)
    (tsum_lintegral_pgTerm_ne_top hκ A B hB0 hA hB)]
  simp_rw [integral_pgTerm hκ A B hB0]
  set h : ℕ × ℕ → ℂ := fun mn ↦ if mn.1 = mn.2 then A mn.1 * (starRingEnd ℂ) (B mn.2) *
        (((1 / (2 * π * (mn.1 + mn.2))) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ)
      else 0 with hh
  have hinj : Function.Injective fun m : ℕ ↦ (m, m) := fun a b hab ↦ (Prod.ext_iff.1 hab).1
  have hsupp : Function.support h ⊆ Set.range fun m : ℕ ↦ (m, m) := by
    intro mn hmn
    by_contra hc
    apply hmn
    have : mn.1 ≠ mn.2 := fun he ↦ hc ⟨mn.1, Prod.ext rfl he⟩
    simp [hh, this]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  simp only [hh, ite_true]
  congr 4
  ring

theorem norm_exp_strip (x : ℝ) {y : ℝ} : ‖Complex.exp (2 * π * I * (x + y * I))‖ = Real.exp (-(2 * π * y)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem rpow_cast_aux {y : ℝ} (hy : 0 < y) (κ : ℕ) :
    ((y : ℂ)) ^ κ * (((y ^ 2)⁻¹ : ℝ) : ℂ) = ((y ^ ((κ : ℝ) - 2) : ℝ) : ℂ) := by
  rw [Real.rpow_sub hy, Real.rpow_natCast, Real.rpow_two]
  push_cast; ring

/-- **The product of two `q`-series, termwise**: at `x + iy`,
`y^{−2} (Σ A_m q^m) \overline{(Σ B_n q^n)} y^κ = Σ_{m,n} g_{mn}(x, y)`. -/
theorem hasSum_pgTerm (κ : ℕ) (A B : ℕ → ℂ) (hA : Summable fun m ↦ ‖A m‖)
    (hBq : ∀ y > 0, Summable fun n : ℕ ↦ ‖B n‖ * Real.exp (-(2 * π * n * y))) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    HasSum (fun mn : ℕ × ℕ ↦ pgTerm κ A B mn (x, y))
      ((((y ^ 2)⁻¹ : ℝ) : ℂ) * ((∑' m : ℕ, A m * Complex.exp (2 * π * I * (x + y * I)) ^ m) *
        (starRingEnd ℂ) (∑' n : ℕ, B n * Complex.exp (2 * π * I * (x + y * I)) ^ n) *
          ((y : ℂ)) ^ κ)) := by
  set q := Complex.exp (2 * π * I * (x + y * I))
  have hq : ‖q‖ = Real.exp (-(2 * π * y)) := norm_exp_strip x
  have hpow : ∀ m : ℕ, ‖q‖ ^ m = Real.exp (-(2 * π * m * y)) := fun m ↦ by
    rw [hq, ← Real.exp_natCast_mul]; ring_nf
  have h1 : Summable fun m : ℕ ↦ ‖A m * q ^ m‖ := by
    refine hA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow, hpow]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := Real.pi_pos
      have : 0 ≤ 2 * π * m * y := by positivity
      linarith))
  have h2 : Summable fun n : ℕ ↦ ‖(starRingEnd ℂ) (B n * q ^ n)‖ := by
    refine (hBq y hy).congr fun n ↦ ?_
    rw [Complex.norm_conj, norm_mul, norm_pow, hpow]
  have hs : Summable fun mn : ℕ × ℕ ↦ A mn.1 * q ^ mn.1 * (starRingEnd ℂ) (B mn.2 * q ^ mn.2) :=
    summable_mul_of_summable_norm (f := fun m : ℕ ↦ A m * q ^ m)
      (g := fun n : ℕ ↦ (starRingEnd ℂ) (B n * q ^ n)) h1 h2
  have hsum : HasSum (fun mn : ℕ × ℕ ↦ A mn.1 * q ^ mn.1 * (starRingEnd ℂ) (B mn.2 * q ^ mn.2))
      ((∑' m : ℕ, A m * q ^ m) * (starRingEnd ℂ) (∑' n : ℕ, B n * q ^ n)) := by
    rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm (f := fun m : ℕ ↦ A m * q ^ m)
      (g := fun n : ℕ ↦ (starRingEnd ℂ) (B n * q ^ n)) h1 h2]
    exact hs.hasSum
  have e : ∀ mn : ℕ × ℕ, pgTerm κ A B mn (x, y) = (((y ^ 2)⁻¹ : ℝ) : ℂ) *
      (A mn.1 * q ^ mn.1 * (starRingEnd ℂ) (B mn.2 * q ^ mn.2) * ((y : ℂ)) ^ κ) := by
    intro mn
    have h3 : q ^ mn.1 * (starRingEnd ℂ) (q ^ mn.2) =
        Complex.exp (2 * π * I * (((mn.1 : ℤ) - mn.2 : ℤ) : ℂ) * x) *
          ((Real.exp (-(2 * π * (mn.1 + mn.2) * y)) : ℝ) : ℂ) := exp_pow_mul_conj mn.1 mn.2 x y
    have h4 := rpow_cast_aux hy κ
    simp only [pgTerm, map_mul]
    rw [show (((y ^ 2)⁻¹ : ℝ) : ℂ) * (A mn.1 * q ^ mn.1 * ((starRingEnd ℂ) (B mn.2) *
        (starRingEnd ℂ) (q ^ mn.2)) * (y : ℂ) ^ κ) = A mn.1 * (starRingEnd ℂ) (B mn.2) *
        (q ^ mn.1 * (starRingEnd ℂ) (q ^ mn.2)) * ((y : ℂ) ^ κ * (((y ^ 2)⁻¹ : ℝ) : ℂ)) by ring,
      h3, h4]
    push_cast
    ring
  exact ((hsum.mul_right (((y : ℂ)) ^ κ)).mul_left (((y ^ 2)⁻¹ : ℝ) : ℂ)).congr_fun e

theorem summable_norm_pgTerm (κ : ℕ) (A B : ℕ → ℂ) (hA : Summable fun m ↦ ‖A m‖)
    (hBq : ∀ y > 0, Summable fun n : ℕ ↦ ‖B n‖ * Real.exp (-(2 * π * n * y))) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : Summable fun mn : ℕ × ℕ ↦ ‖pgTerm κ A B mn (x, y)‖ := by
  have hA' : Summable fun m : ℕ ↦ ‖A m‖ * Real.exp (-(2 * π * m * y)) := by
    refine hA.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ 2 * π * m * y := by have := Real.pi_pos; positivity
    linarith
  refine ((hA'.mul_of_nonneg (hBq y hy) (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_right
    (y ^ ((κ : ℝ) - 2))).congr fun mn ↦ ?_
  rw [norm_pgTerm κ A B mn (x, y) hy]
  simp only
  rw [show -(2 * π * (mn.1 + mn.2) * y) = -(2 * π * mn.1 * y) + -(2 * π * mn.2 * y) by ring,
    Real.exp_add]
  ring

open TauTrack.RankinSelberg TauTrack.Haberland UpperHalfPlane in
/-- **Strip Parseval**: for `Φ(z) = (Σ A_m q^m) \overline{(Σ B_n q^n)} y^κ` with `Σ ‖A_m‖ < ∞`,
`B₀ = 0`, `Σ ‖B_n‖ n^{1−κ} < ∞` and `Σ ‖B_n‖ e^{−2πny} < ∞` for `y > 0`:
`∫_{strip} |Φ| dμ < ∞` and `∫_{strip} Φ dμ = Σ_m A_m \overline{B_m} Γ(κ − 1)/(4πm)^{κ−1}`. -/
theorem strip_parseval {κ : ℕ} (hκ : 1 < κ) (A B : ℕ → ℂ) (hB0 : B 0 = 0)
    (hA : Summable fun m ↦ ‖A m‖)
    (hB : Summable fun n : ℕ ↦ ‖B n‖ * (1 / (n : ℝ)) ^ ((κ : ℝ) - 1))
    (hBq : ∀ y > 0, Summable fun n : ℕ ↦ ‖B n‖ * Real.exp (-(2 * π * n * y)))
    (Φ : ℍ → ℂ) (hΦm : Measurable Φ)
    (hΦ : ∀ z : ℍ, Φ z = (∑' m : ℕ, A m * Complex.exp (2 * π * Complex.I * z) ^ m) *
      (starRingEnd ℂ) (∑' n : ℕ, B n * Complex.exp (2 * π * Complex.I * z) ^ n) * ((z.im : ℂ)) ^ κ) :
    ∫⁻ z in strip, ‖Φ z‖ₑ ≠ ⊤ ∧
      ∫ z in strip, Φ z = ∑' m : ℕ, A m * (starRingEnd ℂ) (B m) *
        (((1 / (4 * π * m)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) := by
  have hset : MeasurableSet (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := measurableSet_Ico.prod measurableSet_Ioi
  have hpt : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), HasSum (fun mn ↦ pgTerm κ A B mn p)
      (((p.2 ^ 2)⁻¹ : ℂ) * Φ (ofComplex (toC p))) := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    have hy' : (0 : ℝ) < y := hy
    have h := hasSum_pgTerm κ A B hA hBq x hy'
    rw [ofComplex_toC hy', hΦ, coe_pt, im_pt]
    convert h using 2
    push_cast; ring
  constructor
  · rw [lintegral_upperHalfPlane _ hΦm.eNorm measurableSet_strip, toC_preimage_strip]
    refine ne_top_of_le_ne_top (tsum_lintegral_pgTerm_ne_top hκ A B hB0 hA hB) ?_
    rw [← lintegral_tsum fun mn ↦ (measurable_pgTerm κ A B mn).eNorm.aemeasurable]
    refine setLIntegral_mono' hset fun p hp ↦ ?_
    have hy : (0 : ℝ) < p.2 := hp.2
    have hs := summable_norm_pgTerm κ A B hA hBq p.1 hy
    have e : ENNReal.ofReal ((p.2 ^ 2)⁻¹) * ‖Φ (ofComplex (toC p))‖ₑ =
        ‖((p.2 ^ 2)⁻¹ : ℂ) * Φ (ofComplex (toC p))‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm (((p.2 ^ 2)⁻¹ : ℂ))]
      congr 2
      rw [show ((p.2 ^ 2)⁻¹ : ℂ) = (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e, ← (hpt p hp).tsum_eq, ← ofReal_norm]
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
  · rw [setIntegral_upperHalfPlane Φ measurableSet_strip, toC_preimage_strip,
      ← integral_tsum_pgTerm hκ A B hB0 hA hB]
    exact setIntegral_congr_fun hset fun p hp ↦ (hpt p hp).tsum_eq.symm


section CuspForms

open UpperHalfPlane hiding I

variable {κ : ℕ}

theorem cusp_coeff_zero (f : CuspForm 𝒮ℒ (κ : ℤ)) : (qExpansion 1 f).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos (by simp : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods)

theorem cusp_isBigO (f : CuspForm 𝒮ℒ (κ : ℤ)) :
    (fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((κ : ℝ) / 2) := by
  have hH := CuspFormClass.qExpansion_isBigO f
  rw [Subgroup.strictWidthInfty_SL2Z] at hH
  have := hH.norm_left
  simpa only [Int.cast_natCast] using this

/-- `Σ ‖a_n‖ n^{1−κ} < ∞` for `κ > 4` (Hecke's bound). -/
theorem cusp_summable_rpow (hκ : 4 < κ) (f : CuspForm 𝒮ℒ (κ : ℤ)) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖ * (1 / (n : ℝ)) ^ ((κ : ℝ) - 1) := by
  have hκ' : (4 : ℝ) < κ := by exact_mod_cast hκ
  refine summable_of_isBigO_nat' (Real.summable_nat_rpow.mpr
    (show (κ : ℝ) / 2 + (1 - κ) < -1 by linarith))
    (((cusp_isBigO f).mul (isBigO_refl (fun n : ℕ ↦ (1 / (n : ℝ)) ^ ((κ : ℝ) - 1)) atTop)).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, Real.inv_rpow hn'.le, ← Real.rpow_neg hn'.le, ← Real.rpow_add hn']
  ring_nf

/-- `Σ ‖a_n‖ e^{−2πny} < ∞` for `y > 0`. -/
theorem cusp_summable_exp (f : CuspForm 𝒮ℒ (κ : ℤ)) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖ * Real.exp (-(2 * π * n * y)) := by
  set r := Real.exp (-(2 * π * y))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have := Real.pi_pos; nlinarith
  have hexp : ∀ n : ℕ, Real.exp (-(2 * π * n * y)) = r ^ n := fun n ↦ by
    rw [← Real.exp_natCast_mul]; ring_nf
  refine summable_of_isBigO_nat' (summable_pow_mul_geometric_of_norm_lt_one κ hr) ?_
  refine ((cusp_isBigO f).mul (isBigO_refl (fun n : ℕ ↦ Real.exp (-(2 * π * n * y))) atTop)).trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hexp, one_mul]
  simp only [norm_mul, norm_pow, Real.norm_of_nonneg (show (0 : ℝ) ≤ r by positivity),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ ((κ : ℝ) / 2) by positivity), Real.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by have : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ; linarith)

/-- The `q`-expansion of a level-one cusp form, with `q = e^{2πiz}`. -/
theorem cusp_qExpansion (f : CuspForm 𝒮ℒ (κ : ℤ)) (z : ℍ) :
    f z = ∑' n : ℕ, (qExpansion 1 f).coeff n * Complex.exp (2 * π * Complex.I * z) ^ n := by
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos
    (by simp : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods) z
  rw [← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one]

end CuspForms

end TauTrack.Siegel
