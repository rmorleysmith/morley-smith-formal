module

public import TauTrack.SiegelEisenstein.LagrangianStrip
public import TauTrack.SiegelEisenstein.StripParseval

/-!
# S5: the Petersson product of the Hecke kernel against a cusp form

For a level-one cusp form `f = Σ a_n qⁿ` of weight `κ > 6`, `x ≠ 0` and `w ∈ ℍ`
(`petersson_heckeKernel`):

**`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = 2 Σ_{m ≥ 1} c_m(w) \overline{a_m} Γ(κ − 1)/(4πm)^{κ−1}`**,

with `c_m(w) = (−2πi)^κ/(κ − 1)! · m^{κ−1} Σ_{(a, b₀)} a^{−κ} e(m(dw + b₀)/a)` the seed's Fourier
coefficients (`seedCoeff`; the sum over `a ∣ x²`, `0 ≤ b₀ < a`, `gcd(a, b₀, x²/a) = 1`, `d = x²/a`).

* `seedPhase`, `norm_seedPhase_lt_one`: `|e((dw + b₀)/a)| < 1`.
* `seedKernel_eq_tsum`: **`H(z, w) = Σ_m c_m(w) e(mz)`**, from `seedKernel_expansion`.
* `summable_norm_seedCoeff`: `Σ ‖c_m(w)‖ < ∞`.
* `strip_stripFun`: the strip integrand `H f̄ y^κ` is absolutely integrable (S4′), and its integral is
  the series above (strip Parseval). With `integral_fdo_heckeKernel` (S4) this is the theorem.

Since `|c_m(w)| ≤ C m^{κ−1} e^{−2πm Im(w)/x²}`, the right side converges absolutely.

* `seedIndex_one`, `petersson_heckeKernel_one`: **the reproducing property**. At `x² = 1` the only
  seed is the identity, `c_m(w) = (−2πi)^κ/(κ − 1)! m^{κ−1} e(mw)`, and
  `∫_{𝒟ᵒ} K_{κ,1}(z, w) \overline{f(z)} y^κ dμ = C_κ Σ_m \overline{a_m} e(mw)` with
  `C_κ = 2(−2πi)^κ Γ(κ − 1)/((κ − 1)!(4π)^{κ−1}) = (−1)^{κ/2}π/(2^{κ−3}(κ − 1))`, the constant the
  script `scripts/numerics/hecke_kernel_spectral.py` checks (`π/(2⁹·11)` at `κ = 12`). For `f` with
  real coefficients the right side is `C_κ f(w)`.

## Status (29 Nov 2026)

Done: S3–S5 analytically, for every level-one cusp form, and the reproducing property at `n = 1`.
The arithmetic of `c_m(w)` (S5b) is `SiegelEisenstein/PeterssonHecke.lean`, the spectral expansion `SiegelEisenstein/HeckeSpectral.lean`.
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups Nat

namespace TauTrack.Siegel

/-- The phase `e((dw + b₀)/a)` of a seed index `(a, b₀)`, `d = n/a`. -/
noncomputable def seedPhase (n : ℤ) (w : ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((((n / p.1 : ℤ) : ℂ) * w + p.2) / p.1))

/-- **The seed's `m`-th Fourier coefficient in `z`**:
`c_m(w) = (−2πi)^κ/(κ − 1)! m^{κ−1} Σ_{(a, b₀)} a^{−κ} e(m(dw + b₀)/a)`. -/
noncomputable def seedCoeff (κ : ℕ) (n : ℤ) (w : ℂ) (m : ℕ) : ℂ :=
  ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
    ∑ p ∈ seedIndex n, (p.1 : ℂ) ^ (-(κ : ℤ)) * ((m : ℂ) ^ (κ - 1) * seedPhase n w p ^ m)

theorem norm_seedPhase_lt_one {x : ℤ} (hx : x ≠ 0) (w : ℍ) {p : ℤ × ℤ} (hp : p ∈ seedIndex (x ^ 2)) :
    ‖seedPhase (x ^ 2) w p‖ < 1 := by
  have hn : 0 < x ^ 2 := by positivity
  obtain ⟨h1, h2, -, -, -⟩ := (mem_seedIndex hn).1 hp
  have hd : 0 < x ^ 2 / p.1 := Int.ediv_pos_of_pos_of_dvd hn h1.le h2
  rw [seedPhase, Complex.norm_exp, Real.exp_lt_one_iff]
  have him : ((((x ^ 2 / p.1 : ℤ) : ℂ) * (w : ℂ) + p.2) / p.1).im = (x ^ 2 / p.1 : ℤ) / p.1 * w.im := by
    rw [show (((x ^ 2 / p.1 : ℤ) : ℂ) * (w : ℂ) + p.2) / p.1 =
        ((((x ^ 2 / p.1 : ℤ) : ℝ) / p.1 : ℝ) : ℂ) * w + (((p.2 : ℝ) / p.1 : ℝ) : ℂ) by
      have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
      push_cast; field_simp, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    rfl
  have hpos : 0 < ((x ^ 2 / p.1 : ℤ) : ℝ) / p.1 * w.im :=
    mul_pos (div_pos (by exact_mod_cast hd) (by exact_mod_cast h1)) w.im_pos
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, him]
  have := Real.pi_pos
  nlinarith

theorem summable_seedTerm {κ : ℕ} {x : ℤ} (hx : x ≠ 0) (w : ℍ) {p : ℤ × ℤ}
    (hp : p ∈ seedIndex (x ^ 2)) :
    Summable fun m : ℕ ↦ ‖(m : ℂ) ^ (κ - 1) * seedPhase (x ^ 2) w p ^ m‖ :=
  summable_norm_pow_mul_geometric_of_norm_lt_one _ (norm_seedPhase_lt_one hx w hp)

/-- `Σ_m ‖c_m(w)‖ < ∞`. -/
theorem summable_norm_seedCoeff {κ : ℕ} {x : ℤ} (hx : x ≠ 0) (w : ℍ) :
    Summable fun m ↦ ‖seedCoeff κ (x ^ 2) w m‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_sum fun p hp ↦ (summable_seedTerm (κ := κ) hx w hp).mul_left
      (‖((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)! : ℂ)‖ * ‖(p.1 : ℂ) ^ (-(κ : ℤ))‖)))
  rw [seedCoeff, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ by rw [norm_mul, ← mul_assoc]

/-- **The seed as one `q`-series**: `H(z, w) = Σ_m c_m(w) e(mz)`. -/
theorem seedKernel_eq_tsum {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    seedKernel κ (x ^ 2) z w =
      ∑' m : ℕ, seedCoeff κ (x ^ 2) w m * Complex.exp (2 * Real.pi * Complex.I * z) ^ m := by
  rw [seedKernel_expansion hκ hx]
  set Q := Complex.exp (2 * Real.pi * Complex.I * z)
  have hsplit : ∀ p : ℤ × ℤ, ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I *
      ((z : ℂ) + (((x ^ 2 / p.1 : ℤ) : ℂ) * w + p.2) / p.1)) ^ m =
        Q ^ m * seedPhase (x ^ 2) w p ^ m := fun p m ↦ by
    rw [← mul_pow, seedPhase, ← Complex.exp_add]; congr 2; ring
  simp_rw [hsplit]
  have hs : ∀ p ∈ seedIndex (x ^ 2), Summable fun m : ℕ ↦ (p.1 : ℂ) ^ (-(κ : ℤ)) *
      ((m : ℂ) ^ (κ - 1) * (Q ^ m * seedPhase (x ^ 2) w p ^ m)) := by
    intro p hp
    have hQ : ‖Q‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have := Real.pi_pos; have := z.im_pos
      simp only [UpperHalfPlane.coe_im] at *
      nlinarith
    have hPQ : ‖Q * seedPhase (x ^ 2) w p‖ < 1 := by
      rw [norm_mul]
      calc ‖Q‖ * ‖seedPhase (x ^ 2) w p‖ ≤ ‖Q‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_seedPhase_lt_one hx w hp).le (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hQ
    refine ((summable_pow_mul_geometric_of_norm_lt_one (κ - 1) hPQ).mul_left
      ((p.1 : ℂ) ^ (-(κ : ℤ)))).congr fun m ↦ ?_
    rw [mul_pow]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [seedCoeff, mul_assoc _ _ (Q ^ m), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

open MeasureTheory TauTrack.RankinSelberg in
/-- **S4′ and the strip integral**: `∫_{strip} |H f̄ y^κ| < ∞` and
`∫_{strip} H f̄ y^κ dμ = Σ_m c_m(w) \overline{a_m} Γ(κ − 1)/(4πm)^{κ−1}`. -/
theorem strip_stripFun {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (f : CuspForm 𝒮ℒ (κ : ℤ))
    (w : ℍ) :
    ∫⁻ z in strip, ‖stripFun κ (x ^ 2) f w z‖ₑ ≠ ⊤ ∧
      ∫ z in strip, stripFun κ (x ^ 2) f w z = ∑' m : ℕ, seedCoeff κ (x ^ 2) w m *
        (starRingEnd ℂ) ((qExpansion 1 f).coeff m) *
          (((1 / (4 * Real.pi * m)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) :=
  strip_parseval (by omega) (seedCoeff κ (x ^ 2) w) (fun n ↦ (qExpansion 1 f).coeff n)
    (cusp_coeff_zero f) (summable_norm_seedCoeff hx w) (cusp_summable_rpow (by omega) f)
    (fun _ hy ↦ cusp_summable_exp f hy) _ (continuous_stripFun hκ hx f w).measurable
    fun z ↦ by rw [stripFun, seedKernel_eq_tsum hκ hx z w, cusp_qExpansion f z]

open MeasureTheory in
/-- **The Petersson product of the Hecke kernel** (S3–S5):
`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = 2 Σ_m c_m(w) \overline{a_m} Γ(κ − 1)/(4πm)^{κ−1}`. -/
theorem petersson_heckeKernel {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ∑' m : ℕ, seedCoeff κ (x ^ 2) w m * (starRingEnd ℂ) ((qExpansion 1 f).coeff m) *
        (((1 / (4 * Real.pi * m)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := strip_stripFun hκ hx f w
  rw [integral_fdo_heckeKernel hκ hx f w h1, h2]

theorem seedIndex_one : seedIndex 1 = {(1, 0)} := by
  ext ⟨a, b⟩
  rw [mem_seedIndex one_pos, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    have : a = 1 := by
      have := Int.le_of_dvd one_pos h2
      omega
    subst this
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨one_pos, one_dvd _, le_rfl, one_pos, fun p hp hdiv ↦ ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hdiv
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdiv.1)

/-- **The reproducing property** (`n = 1`): `∫_{𝒟ᵒ} K_{κ,1}(z, w) \overline{f(z)} y^κ dμ =
C_κ Σ_m \overline{a_m} e(mw)`, `C_κ = 2(−2πi)^κ Γ(κ − 1)/((κ − 1)!(4π)^{κ−1})
= (−1)^{κ/2} π/(2^{κ−3}(κ − 1))` for even `κ`; the right side is `C_κ \overline{f(−\bar w)}`. -/
theorem petersson_heckeKernel_one {κ : ℕ} (hκ : 6 < κ) (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ 1 z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        ∑' m : ℕ, (starRingEnd ℂ) ((qExpansion 1 f).coeff m) *
          Complex.exp (2 * Real.pi * Complex.I * w) ^ m := by
  have h := petersson_heckeKernel hκ one_ne_zero f w
  rw [one_pow] at h
  rw [h, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cusp_coeff_zero f]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hph : seedPhase 1 w (1, 0) = Complex.exp (2 * Real.pi * Complex.I * w) := by
    simp [seedPhase]
  rw [seedCoeff, seedIndex_one, Finset.sum_singleton, hph]
  have hr : (1 / (4 * Real.pi * m)) ^ ((κ : ℝ) - 1) =
      (1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * ((m : ℝ) ^ (κ - 1))⁻¹ := by
    have hmk : (m : ℝ) ^ ((κ : ℝ) - 1) = (m : ℝ) ^ (κ - 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast [show 1 ≤ κ by omega]; ring
    rw [show 1 / (4 * Real.pi * m) = (1 / (4 * Real.pi)) * (m : ℝ)⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hm'.le, hmk]
  rw [hr]
  have hmc : ((m : ℂ)) ^ (κ - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  push_cast
  simp only [_root_.one_zpow, one_mul]
  field_simp

end TauTrack.Siegel

