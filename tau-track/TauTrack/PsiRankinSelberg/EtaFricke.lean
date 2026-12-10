module

public import TauTrack.PsiRankinSelberg.F1Form
public import TauTrack.PsiRankinSelberg.EisensteinDual
import TauCeti.Analysis.Complex.Sqrt

/-!
# The Fricke involution on the eta quotients of `f₁` and `f₂`

S69 stage 5(c) (`docs/S69-RANKIN-SELBERG-P.md`). The dual side of the Shimura integral lives at
the other cusps of `Γ₀(144)`; the first symmetry needed to reach them is the Fricke involution
`W₁₄₄ : z ↦ −1/(144z)`.

* **Eta quotients** (`etaQuotient_fricke`): if `Σ_{δ ∣ N} r_δ = 2k`, then
  `∏ η(δ·(−1/(Nτ)))^{r_δ} = C · (−iτ)^k · ∏ η(δτ)^{r_{N/δ}}`, with
  `C = ∏_{δ ∣ N} √(N/δ)^{r_δ}` and `C² = ∏ (N/δ)^{r_δ}` (`frickeC`, `frickeC_sq`). This is
  `η(−1/τ) = √(−iτ) η(τ)` (TauCeti's `eta_neg_one_div`) at `τ ↦ (N/δ)τ`, with the principal
  square root split as `√((N/δ)w) = √(N/δ) √w`.
* **The four quotients of `f₁`** (`formF1_fricke` … `formF4_fricke`): `W₁₄₄` swaps
  `F₁ ↔ F₄` and `F₂ ↔ F₃`:
  `F₁(Wz) = −96√3 z² F₄(z)`, `F₄(Wz) = −72√3 z² F₁(z)`,
  `F₂(Wz) = −24√3 z² F₃(z)`, `F₃(Wz) = −288√3 z² F₂(z)`.
* **`f₂`** (`eta26Form_fricke`): `f₂(Wz) = 1728·24√3 · i z³ f₂(12z)`.
* **`f₁`** (`f1Form_fricke`): with `f̄₁ = F₁ + 2F₂ − (√−2/2)(F₃ − F₁ + 2F₄ − 2F₂)` (`f1Conj`, the
  form with conjugate coefficients), `f₁(Wz) = −48√3 (1 + i√2) z² f̄₁(z)`; in slash notation
  `f₁ | W₁₄₄ = −((1 + i√2)/√3) f̄₁`, a pseudo-eigenvalue of absolute value 1.

Standard axioms only.
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup
open ModularForm Complex
open scoped Real

namespace TauTrack.PsiRankinSelberg.EtaFricke

open TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.F1Form TauTrack.PsiRankinSelberg.Eta26Form TauTrack.PsiRankinSelberg.EisensteinDual

/-! ### One eta factor -/

/-- `√(a w) = √a √w` for real `a ≥ 0`. -/
theorem csqrt_ofReal_mul {a : ℝ} (ha : 0 ≤ a) (w : ℂ) :
    Complex.sqrt ((a : ℂ) * w) = (Real.sqrt a : ℂ) * Complex.sqrt w :=
  (Complex.ofReal_mul_cpow ha w 2⁻¹).trans
    (congrArg (· * Complex.sqrt w) (Complex.sqrt_of_nonneg (zero_le_real.2 ha)))

/-- **`η(−1/(aτ)) = √a √(−iτ) η(aτ)`** for real `a > 0`. -/
theorem eta_neg_one_div_ofReal_mul {a : ℝ} (ha : 0 < a) {τ : ℂ} (hτ : 0 < τ.im) :
    η (-1 / ((a : ℂ) * τ)) = (Real.sqrt a : ℂ) * Complex.sqrt (-I * τ) * η ((a : ℂ) * τ) := by
  have haτ : 0 < ((a : ℂ) * τ).im := by simpa [im_ofReal_mul] using mul_pos ha hτ
  rw [eta_neg_one_div haτ, show -I * ((a : ℂ) * τ) = (a : ℂ) * (-I * τ) by ring,
    csqrt_ofReal_mul ha.le]

/-- `∏ x^{f i} = x^{Σ f i}` for `x ≠ 0`. -/
theorem prod_zpow_eq_zpow_sum {ι : Type*} {x : ℂ} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

/-! ### Eta quotients -/

/-- The Fricke constant `C = ∏_{δ ∣ N} √(N/δ)^{r_δ}`. -/
noncomputable def frickeC (N : ℕ) (r : ℕ → ℤ) : ℝ :=
  ∏ δ ∈ N.divisors, Real.sqrt ((N / δ : ℕ) : ℝ) ^ r δ

theorem frickeC_sq (N : ℕ) (r : ℕ → ℤ) :
    frickeC N r ^ 2 = ∏ δ ∈ N.divisors, ((N / δ : ℕ) : ℝ) ^ r δ := by
  rw [frickeC, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun δ _ ↦ ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem frickeC_pos (N : ℕ) (r : ℕ → ℤ) : 0 < frickeC N r := by
  refine Finset.prod_pos fun δ hδ ↦ zpow_pos (Real.sqrt_pos.2 ?_) _
  have hδN := Nat.dvd_of_mem_divisors hδ
  have hN := (Nat.mem_divisors.1 hδ).2
  exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hδN)
    (Nat.pos_of_mem_divisors hδ)

/-- **The Fricke involution on an eta quotient**: if `Σ r_δ = 2k`,
`∏ η(δ·(−1/(Nτ)))^{r_δ} = C (−iτ)^k ∏ η(δτ)^{r_{N/δ}}`. -/
theorem etaQuotient_fricke {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (k : ℕ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) {τ : ℂ} (hτ : 0 < τ.im) :
    etaQuotient N r (-1 / ((N : ℂ) * τ)) =
      (frickeC N r : ℂ) * (-I * τ) ^ k * etaQuotient N (fun δ ↦ r (N / δ)) τ := by
  have hsq : Complex.sqrt (-I * τ) ≠ 0 := by
    intro h0
    have : -I * τ = 0 := by rw [← Complex.sq_sqrt (-I * τ), h0]; ring
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    exact (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0) this
  have step : ∀ δ ∈ N.divisors, η ((δ : ℂ) * (-1 / ((N : ℂ) * τ))) ^ r δ =
      ((Real.sqrt ((N / δ : ℕ) : ℝ) ^ r δ : ℝ) : ℂ) * Complex.sqrt (-I * τ) ^ r δ *
        η (((N / δ : ℕ) : ℂ) * τ) ^ r δ := by
    intro δ hδ
    have hδN := Nat.dvd_of_mem_divisors hδ
    have hpos : (0 : ℝ) < ((N / δ : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hδN)
        (Nat.pos_of_mem_divisors hδ)
    have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne'
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    have hpt : (δ : ℂ) * (-1 / ((N : ℂ) * τ)) = -1 / ((((N / δ : ℕ) : ℝ) : ℂ) * τ) := by
      obtain ⟨m, rfl⟩ := hδN
      rw [Nat.mul_div_cancel_left m (Nat.pos_of_mem_divisors hδ)]
      push_cast
      field_simp
    rw [hpt, eta_neg_one_div_ofReal_mul hpos hτ, mul_zpow, mul_zpow, Complex.ofReal_zpow,
      Complex.ofReal_natCast]
  rw [etaQuotient_apply, etaQuotient_apply, Finset.prod_congr rfl step, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum hsq, hk, frickeC, Complex.ofReal_prod]
  congr 1
  · rw [zpow_mul, zpow_ofNat, Complex.sq_sqrt, zpow_natCast]
  · rw [← Nat.prod_div_divisors N (fun d ↦ η ((d : ℂ) * τ) ^ r (N / d))]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hδ) hN]

/-- A Fricke constant from its square. -/
theorem frickeC_eq {N : ℕ} {r : ℕ → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∏ δ ∈ N.divisors, ((N / δ : ℕ) : ℝ) ^ r δ = c ^ 2) : frickeC N r = c := by
  have h2 := frickeC_sq N r
  rw [h] at h2
  exact (pow_left_inj₀ (frickeC_pos N r).le hc two_ne_zero).1 h2

theorem sq_mul_sqrt_three (m : ℝ) : (m * Real.sqrt 3) ^ 2 = 3 * m ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem frickeC_rF1 : frickeC 144 rF1 = 96 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_144]; norm_num [rF1, Finset.prod_insert])

theorem frickeC_rF2 : frickeC 144 rF2 = 24 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_144]; norm_num [rF2, Finset.prod_insert])

theorem frickeC_rF3 : frickeC 144 rF3 = 288 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_144]; norm_num [rF3, Finset.prod_insert])

theorem frickeC_rF4 : frickeC 144 rF4 = 72 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_144]; norm_num [rF4, Finset.prod_insert])

theorem frickeC_r12 : frickeC 12 r12 = 24 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_12]; norm_num [r12, Finset.prod_insert])

/-! ### The point `W₁₄₄ z = −1/(144z)` -/

theorem coe_frickePt (z : ℍ) :
    ((negInvPt (ShimuraLink.scalePt 144 z) : ℍ) : ℂ) = -1 / (((144 : ℕ) : ℂ) * z) := by
  rw [coe_negInvPt, show ((ShimuraLink.scalePt 144 z : ℍ) : ℂ) = ((144 : ℕ) : ℂ) * z from rfl]
  ring

/-- **`W₁₄₄` on the quotients of `F1Form`**: `F(Wz) = −C z² F'(z)` with `r'_δ = r_{144/δ}`. -/
theorem etaF_fricke (r r' : ℕ → ℤ) (hr hr') (hrr : ∀ δ ∈ Nat.divisors 144, r (144 / δ) = r' δ)
    (z : ℍ) :
    etaF r hr (negInvPt (ShimuraLink.scalePt 144 z)) =
      -(frickeC 144 r : ℂ) * (z : ℂ) ^ 2 * etaF r' hr' z := by
  simp only [etaF, coe_etaQuotientCuspForm]
  rw [coe_frickePt, etaQuotient_fricke (by norm_num) r 2 (by rw [rF_sum r hr]; norm_num) z.im_pos,
    etaQuotient_apply, etaQuotient_apply, Finset.prod_congr rfl fun δ hδ ↦ by rw [hrr δ hδ]]
  linear_combination (frickeC 144 r : ℂ) * (z : ℂ) ^ 2 *
    (∏ δ ∈ Nat.divisors 144, η ((δ : ℂ) * z) ^ r' δ) * I_sq

theorem formF1_fricke (z : ℍ) :
    formF1 (negInvPt (ShimuraLink.scalePt 144 z)) = -(96 * Real.sqrt 3 : ℝ) * (z : ℂ) ^ 2 * formF4 z := by
  rw [← frickeC_rF1]
  exact etaF_fricke rF1 rF4 _ _ (by rw [divisors_144]; decide) z

theorem formF2_fricke (z : ℍ) :
    formF2 (negInvPt (ShimuraLink.scalePt 144 z)) = -(24 * Real.sqrt 3 : ℝ) * (z : ℂ) ^ 2 * formF3 z := by
  rw [← frickeC_rF2]
  exact etaF_fricke rF2 rF3 _ _ (by rw [divisors_144]; decide) z

theorem formF3_fricke (z : ℍ) :
    formF3 (negInvPt (ShimuraLink.scalePt 144 z)) = -(288 * Real.sqrt 3 : ℝ) * (z : ℂ) ^ 2 * formF2 z := by
  rw [← frickeC_rF3]
  exact etaF_fricke rF3 rF2 _ _ (by rw [divisors_144]; decide) z

theorem formF4_fricke (z : ℍ) :
    formF4 (negInvPt (ShimuraLink.scalePt 144 z)) = -(72 * Real.sqrt 3 : ℝ) * (z : ℂ) ^ 2 * formF1 z := by
  rw [← frickeC_rF4]
  exact etaF_fricke rF4 rF1 _ _ (by rw [divisors_144]; decide) z

/-- **`W₁₄₄` on `f₂`**: `f₂(−1/(144z)) = 24√3 · 1728 i z³ f₂(12z)`. -/
theorem eta26Form_fricke (z : ℍ) :
    eta26Form (negInvPt (ShimuraLink.scalePt 144 z)) =
      ((24 * Real.sqrt 3 : ℝ) : ℂ) * (1728 * I * (z : ℂ) ^ 3) * eta26Form (ShimuraLink.scalePt 12 z) := by
  simp only [eta26Form, coe_etaQuotientCuspForm]
  change etaQuotient 12 r12 ((negInvPt (ShimuraLink.scalePt 144 z) : ℍ) : ℂ) =
    _ * etaQuotient 12 r12 (((12 : ℕ) : ℂ) * z)
  have h12 : (0 : ℝ) < (((12 : ℕ) : ℂ) * z).im := by
    simpa [im_ofReal_mul] using mul_pos (by norm_num : (0 : ℝ) < 12) z.im_pos
  rw [coe_frickePt, show (((144 : ℕ) : ℂ) * z) = ((12 : ℕ) : ℂ) * (((12 : ℕ) : ℂ) * z) by push_cast; ring,
    etaQuotient_fricke (by norm_num) r12 3 (by rw [r12_sum]; norm_num) h12, ← frickeC_r12,
    etaQuotient_apply, etaQuotient_apply,
    Finset.prod_congr rfl fun δ hδ ↦ by
      rw [show r12 (12 / δ) = r12 δ by rw [divisors_12] at hδ; revert δ; decide]]
  push_cast
  ring_nf
  rw [I_pow_three]
  ring

/-! ### `f₁` -/

/-- `w³ + w⁹ = i√2` for `w = e^{2πi/24}`. -/
theorem w24_three_add_nine : w24 ^ 3 + w24 ^ 9 = I * (Real.sqrt 2 : ℂ) := by
  have h3 : w24 ^ 3 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) := by
    rw [w24, ← Complex.exp_natCast_mul,
      show ((3 : ℕ) : ℂ) * (2 * π * I / 24) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring
  have h6 : w24 ^ 6 = I := by
    rw [w24, ← Complex.exp_natCast_mul,
      show ((6 : ℕ) : ℂ) * (2 * π * I / 24) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [show w24 ^ 9 = w24 ^ 3 * w24 ^ 6 by ring, h6, h3]
  push_cast
  linear_combination ((Real.sqrt 2 : ℂ) / 2) * I_sq

/-- **`f̄₁`**, the form with the conjugate coefficients: `√−2 ↦ −√−2`. -/
noncomputable def f1Conj : CuspForm ((Gamma1 144).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (2 : ℤ) :=
  formF1 + (2 : ℂ) • formF2 - ((w24 ^ 3 + w24 ^ 9) / 2) • (formF3 - formF1 + (2 : ℂ) • formF4 - (2 : ℂ) • formF2)

theorem f1Form_apply (z : ℍ) :
    f1Form z = formF1 z + 2 * formF2 z +
      (w24 ^ 3 + w24 ^ 9) / 2 * (formF3 z - formF1 z + 2 * formF4 z - 2 * formF2 z) := by
  simp [f1Form]

theorem f1Conj_apply (z : ℍ) :
    f1Conj z = formF1 z + 2 * formF2 z -
      (w24 ^ 3 + w24 ^ 9) / 2 * (formF3 z - formF1 z + 2 * formF4 z - 2 * formF2 z) := by
  simp [f1Conj]

/-- **`W₁₄₄` on `f₁`**: `f₁(−1/(144z)) = −48√3 (1 + i√2) z² f̄₁(z)`, so
`f₁ | W₁₄₄ = −((1 + i√2)/√3) f̄₁`. -/
theorem f1Form_fricke (z : ℍ) :
    f1Form (negInvPt (ShimuraLink.scalePt 144 z)) =
      -(48 * (Real.sqrt 3 : ℂ)) * (1 + I * (Real.sqrt 2 : ℂ)) * (z : ℂ) ^ 2 * f1Conj z := by
  have ha : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [f1Form_apply, f1Conj_apply, formF1_fricke, formF2_fricke, formF3_fricke, formF4_fricke,
    w24_three_add_nine]
  push_cast
  linear_combination (24 * (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) * (z : ℂ) ^ 2 *
      (formF1 z + 2 * formF2 z - formF3 z - 2 * formF4 z)) * I_sq -
    (24 * (Real.sqrt 3 : ℂ) * (z : ℂ) ^ 2 * (formF1 z + 2 * formF2 z - formF3 z - 2 * formF4 z)) * ha

/-- **The coefficients of `f̄₁` are the conjugates of those of `f₁`.** -/
theorem coeff_f1Conj (n : ℕ) :
    (qExpansion 1 f1Conj).coeff n = (starRingEnd ℂ) ((qExpansion 1 f1Form).coeff n) := by
  simp only [f1Conj, f1Form, cf_add, cf_sub, cf_smul, coeff_formF1, coeff_formF2, coeff_formF3,
    coeff_formF4, w24_three_add_nine]
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_intCast,
    map_ofNat]
  ring

end TauTrack.PsiRankinSelberg.EtaFricke
