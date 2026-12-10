module

public import TauTrack.RankinSelberg.StripLIntegral
public import TauTrack.RankinSelberg.TwoForms

/-!
# Parseval for two `q`-series, and the strip integral of `f ḡ y^{s+1}`

S69 stage 4(e) (`docs/S69-RANKIN-SELBERG-P.md`). Let `f = Σ aₙ qⁿ`, `g = Σ bₙ qⁿ` be holomorphic
on `ℍ`, of period `1` and bounded at `i∞` (`IsQSeries`); their weights play no role here. Then
along every horizontal line

  `∫₀¹ f(x + iy) \overline{g(x + iy)} dx = Σ aₙ \bar bₙ e^{−4πny}`   (`hasSum_mul_conj_horizontal`),

by polarization (`f ḡ = ¼ Σⱼ iʲ |f + iʲ g|²`, `RankinSelberg.mul_conj_eq_polarization`) from
Mathlib's Parseval identity `hasSum_norm_sq_qExpansion_coeff_mul_exp`. The forms `f + iʲ g` are
again `q`-series (`IsQSeries.add_smul`), with coefficients `aₙ + iʲ bₙ` (`coeff_add_smul'`).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Manifold ComplexConjugate Real

namespace TauTrack.PsiRankinSelberg.StripPair

open TauTrack.RankinSelberg TauTrack.Haberland

/-- Holomorphic on `ℍ`, of period `1`, bounded at `i∞`. -/
structure IsQSeries (f : ℍ → ℂ) : Prop where
  per : Function.Periodic (f ∘ ofComplex) 1
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  bdd : IsBoundedAtImInfty f

theorem IsQSeries.add_smul {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g) (c : ℂ) :
    IsQSeries (f + c • g) where
  per := by
    intro w
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply]
    rw [show f (ofComplex (w + 1)) = (f ∘ ofComplex) (w + 1) from rfl, hf.per,
      show g (ofComplex (w + 1)) = (g ∘ ofComplex) (w + 1) from rfl, hg.per]
    rfl
  holo := hf.holo.add (hg.holo.const_smul c)
  bdd := hf.bdd.add (hg.bdd.const_smul_left c)

theorem IsQSeries.analyticAt {f : ℍ → ℂ} (hf : IsQSeries f) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos hf.per hf.holo hf.bdd

theorem IsQSeries.smul {g : ℍ → ℂ} (hg : IsQSeries g) (c : ℂ) : IsQSeries (c • g) := by
  have h0 : IsQSeries (0 : ℍ → ℂ) :=
    ⟨fun _ ↦ rfl, mdifferentiable_const, Filter.const_boundedAtFilter _ _⟩
  simpa using h0.add_smul hg c

/-- The coefficients of `f + c g` are `aₙ + c bₙ`. -/
theorem coeff_add_smul' {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (f + c • g)).coeff n = (qExpansion 1 f).coeff n + c * (qExpansion 1 g).coeff n := by
  rw [qExpansion_add hf.analyticAt (hg.smul c).analyticAt, qExpansion_smul hg.analyticAt]
  simp

/-- The point `x + iy`. -/
noncomputable abbrev hpt (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩

theorem continuous_hpt {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ hpt x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ ((x : ℂ) + y * (UpperHalfPlane.I : ℂ))
  fun_prop

/-- **Parseval for two `q`-series along a horizontal line**:
`∫₀¹ f ḡ dx = Σ aₙ \bar bₙ e^{−4πny}`. -/
theorem hasSum_mul_conj_horizontal {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
        Real.exp (-(4 * π * n * y)))
      (∫ x in (0 : ℝ)..1, f (hpt x hy) * conj (g (hpt x hy))) := by
  set F : Fin 4 → ℍ → ℂ := fun j ↦ f + (I ^ (j : ℕ)) • g with hF
  have hFq : ∀ j, IsQSeries (F j) := fun j ↦ hf.add_smul hg _
  -- Parseval for each `F j`, as complex numbers
  have hP : ∀ j : Fin 4, HasSum (fun n : ℕ ↦ (((‖(qExpansion 1 f).coeff n +
      I ^ (j : ℕ) * (qExpansion 1 g).coeff n‖ ^ 2 * Real.exp (-(4 * π * n * y))) : ℝ) : ℂ))
      (((∫ x in (0 : ℝ)..1, ‖F j (hpt x hy)‖ ^ 2 : ℝ) : ℂ)) := by
    intro j
    have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos (hFq j).per
      (hFq j).holo (hFq j).bdd hy
    simp only [div_one, inv_one, one_mul] at h
    refine Complex.hasSum_ofReal.mpr ?_
    convert h using 2 with n
    rw [hF, coeff_add_smul' hf hg]
  have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ (hP j).mul_left (I ^ (j : ℕ))).mul_left
    (1 / 4 : ℂ)
  convert hsum using 1
  · funext n
    rw [mul_conj_eq_polarization]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  · have hc : ∀ j : Fin 4, Continuous fun x : ℝ ↦ I ^ (j : ℕ) * ((‖F j (hpt x hy)‖ ^ 2 : ℝ) : ℂ) :=
      fun j ↦ continuous_const.mul (Complex.continuous_ofReal.comp
        (((MDifferentiable.continuous (hFq j).holo).comp (continuous_hpt hy)).norm.pow 2))
    simp only [← intervalIntegral.integral_ofReal]
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun j _ ↦ (hc j).intervalIntegrable 0 1,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_conj_eq_polarization]

theorem hpt_eq_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : hpt x hy = pt x hy := by
  apply UpperHalfPlane.ext
  simp [coe_pt]

/-- `∫_{strip} f ḡ y^{s+1} dμ` in coordinates: `∫_{y > 0} y^{s−1} ∫₀¹ f ḡ dx dy`. -/
theorem integral_strip_eq_iterated (F : ℍ → ℂ) {s : ℂ}
    (hint : IntegrableOn (fun z : ℍ ↦ F z * ((z.im : ℂ) ^ (s + 1))) strip) :
    ∫ z in strip, F z * ((z.im : ℂ) ^ (s + 1)) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        planeIntegrand (fun z : ℍ ↦ F z * ((z.im : ℂ) ^ (s + 1))) (x, y) := by
  rw [TauTrack.Haberland.setIntegral_upperHalfPlane _ measurableSet_strip, toC_preimage_strip]
  rw [TauTrack.Haberland.integrableOn_upperHalfPlane_iff _ measurableSet_strip,
    toC_preimage_strip] at hint
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact hint

/-- On the strip, the plane integrand of `F y^{s+1}` is `F(x + iy) y^{s−1}`. -/
theorem planeIntegrand_eq (F : ℍ → ℂ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    planeIntegrand (fun z : ℍ ↦ F z * ((z.im : ℂ) ^ (s + 1))) (x, y) =
      F (hpt x hy) * ((y : ℂ) ^ (s - 1)) := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have him : (hpt x hy).im = y := by rw [hpt_eq_pt, im_pt]
  rw [planeIntegrand, ofComplex_toC (p := (x, y)) hy, ← hpt_eq_pt]
  dsimp only
  rw [him, show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ hy',
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  field_simp

/-- The `y`-integrand of the `n`-th term. -/
noncomputable def yTerm (c : ℂ) (s : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  c * ((y : ℂ) ^ (s - 1) * Complex.exp (-(((4 * π * n : ℝ) : ℂ) * y)))

theorem integral_yTerm (c : ℂ) {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    ∫ y in Ioi (0 : ℝ), yTerm c s n y = c * ((1 / (4 * π * n : ℝ) : ℂ) ^ s * Gamma s) := by
  have hr : (0 : ℝ) < 4 * π * n := by positivity
  simp only [yTerm]
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hs hr]

theorem enorm_yTerm (c : ℂ) (s : ℂ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖yTerm c s n y‖ₑ = ENNReal.ofReal (‖c‖ * (y ^ (s.re - 1) * Real.exp (-((4 * π * n) * y)))) := by
  rw [← ofReal_norm, yTerm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show -(((4 * π * n : ℝ) : ℂ) * y) = ((-((4 * π * n) * y) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, Complex.sub_re, Complex.one_re]

theorem lintegral_yTerm (c : ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) (hc : n = 0 → c = 0) :
    ∫⁻ y in Ioi (0 : ℝ), ‖yTerm c s n y‖ₑ =
      ENNReal.ofReal (‖c‖ * ((1 / (4 * π * n)) ^ s.re * Real.Gamma s.re)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [yTerm, hc rfl]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ enorm_yTerm c s n hy]
  exact lintegral_rpow_mul_exp hs (by positivity) (norm_nonneg _)

theorem measurable_yTerm (c s : ℂ) (n : ℕ) : Measurable (yTerm c s n) := by
  unfold yTerm
  fun_prop

/-- **The strip integral of `f ḡ y^{s+1}`**: for `q`-series `f = Σ aₙ qⁿ` (with `a₀ = 0`) and
`g = Σ bₙ qⁿ`, `Re s > 0`, and `f ḡ y^{s+1}` integrable on the strip,

`∫_{strip} f ḡ y^{s+1} dμ = Σ aₙ \bar bₙ (4πn)^{−s} Γ(s)`. -/
theorem integral_strip_mul_conj {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g)
    (ha0 : (qExpansion 1 f).coeff 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (hint : IntegrableOn (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ (s + 1))) strip)
    (hsum : Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n)‖ *
      ((1 / (4 * π * n)) ^ s.re * Real.Gamma s.re)) :
    ∫ z in strip, f z * conj (g z) * ((z.im : ℂ) ^ (s + 1)) =
      ∑' n : ℕ, (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
        ((1 / (4 * π * n : ℝ) : ℂ) ^ s * Gamma s) := by
  set c : ℕ → ℂ := fun n ↦ (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) with hc
  have hc0 : ∀ n, n = 0 → c n = 0 := by
    rintro n rfl
    simp [hc, ha0]
  rw [integral_strip_eq_iterated (fun z ↦ f z * conj (g z)) hint]
  -- the inner integral
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
      planeIntegrand (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ (s + 1))) (x, y) =
      ∑' n, yTerm (c n) s n y := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico fun x _ ↦
      planeIntegrand_eq (fun z ↦ f z * conj (g z)) s x hy', integral_mul_const,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← (hasSum_mul_conj_horizontal hf hg hy').tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [yTerm, hc]
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  -- exchange the sum and the `y`-integral
  have hfin : ∑' n, ∫⁻ y in Ioi (0 : ℝ), ‖yTerm (c n) s n y‖ₑ ≠ ⊤ := by
    simp only [fun n ↦ lintegral_yTerm (c n) hs n (hc0 n)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
      have : 0 ≤ (1 / (4 * π * n)) ^ s.re := Real.rpow_nonneg (by positivity) _
      have := Real.Gamma_pos_of_pos hs
      positivity) hsum]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun n ↦ (measurable_yTerm _ _ _).aestronglyMeasurable) hfin]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := hc0 0 rfl
    have h0' := h0
    simp only [hc] at h0'
    simp only [yTerm, h0, zero_mul, integral_zero]
    rw [h0', zero_mul]
  rw [integral_yTerm _ hs hn]

end TauTrack.PsiRankinSelberg.StripPair
