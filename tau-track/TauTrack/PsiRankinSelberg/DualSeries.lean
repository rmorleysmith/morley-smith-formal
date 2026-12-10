module

public import TauTrack.PsiRankinSelberg.ShimuraContinuation
public import TauTrack.PsiRankinSelberg.NormalizerSubst

/-!
# The dual integrand: weighted series, integrability, transformation

S69 stage 5(c), infrastructure for Lean pieces (b)–(e) (`docs/S69-RANKIN-SELBERG-P.md`). For a
weight `Φ : ℤ² → ℂ` put

  `E_Φ(Z, s) = Σ_{(c, d)} Φ(c, d) (c Z̄ + d) / Q_Z(c, d)^s`   (`wSeries`),

with `Q_Z(c, d) = |cZ + d|²/Im Z` (`TwistTheta.qf`, `pf`). Stage 3's `twistSeries` is the case of
a weight read modulo `N`; the cusp pieces of the dual side (the orbits of the cusps `0` and
`1/36`) need weights that are not, so the series is taken over a weight on `ℤ²`. The dual
integrand is `H(z) y^{−1} E_Φ(144z, s)` with `H = F Ḡ y³` (`dualIntegrand`).

* **Integrability** (`integrableOn_dualIntegrand`): for cusp forms `F` of weight 2 and `G` of
  weight 3 on arithmetic groups, `|Φ| ≤ B` and `Re s > 3/2`, the dual integrand is integrable on
  `D₁₄₄`. On a translate `z = γw` of `𝒟ᵒ`, `|c Z̄ + d| = √(Im Z) Q^{1/2}` and
  `Q_{144γw}(c, d) = Q_w((144c, d)γ)/144` (`qf_scalePt_smul`, injective in `(c, d)`), so
  `|E_Φ(144γw, s)| ≤ B √(144 y) 144^{σ'} E(w, σ')`, `σ' = Re s − 1/2 > 1`
  (`norm_wSeries_scalePt_smul_le`), with `E(w, σ')` the real-analytic Eisenstein series of level
  one. With `2ab ≤ a² + b²` the integrand is at most `6B 144^{σ'} K_γ(w) E(w, σ')`, `K_γ` the
  kernel `|F(γw)|² Im(γw)² + |G(γw)|² Im(γw)³` (`norm_dualIntegrand_smul_le`), and
  `∫_𝒟 K E(·, σ') < ∞` for every kernel (`IsKernel.lintegral_coprimeEisenstein_ne_top`).
-/

@[expose] public section

open Complex MeasureTheory UpperHalfPlane Set Filter
open CongruenceSubgroup ModularGroup
open scoped Real ComplexConjugate ENNReal MatrixGroups ModularForm Pointwise

namespace TauTrack.PsiRankinSelberg.DualSeries

open TauCeti TauCeti.ModularForm
open TauTrack TauTrack.RankinSelberg TwistTheta TwistFE ShimuraLink ShimuraKernel ShimuraUnfold
  UnfoldGamma0 PairingWeight ShimuraContinuation

/-- **The weighted series** `E_Φ(Z, s) = Σ Φ(c, d) (c Z̄ + d) Q_Z(c, d)^{−s}`. -/
noncomputable def wSeries (Φ : ℤ × ℤ → ℂ) (Z : ℍ) (s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, Φ p * pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s

/-- **The dual integrand** `F Ḡ y³ · y^{−1} · E_Φ(144z, s)`. -/
noncomputable def dualIntegrand (F G : ℍ → ℂ) (Φ : ℤ × ℤ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  pairing 2 F G z * ((z.im : ℂ))⁻¹ * wSeries Φ (scalePt 144 z) s

/-! ### The term bound -/

/-- One term at `Z = 144γw`: `|Φ(c, d)(cZ̄ + d) Q^{−s}| ≤ B √(Im Z) 144^{σ'} E-term`. -/
theorem norm_wTerm_le {Φ : ℤ × ℤ → ℂ} {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) (s : ℂ)
    (γ : SL(2, ℤ)) (w : ℍ) (p : ℤ × ℤ) :
    ‖Φ p * pf (scalePt 144 (γ • w)) p.1 p.2 / ((qf (scalePt 144 (γ • w)) p.1 p.2 : ℝ) : ℂ) ^ s‖ ≤
      B * Real.sqrt (scalePt 144 (γ • w)).im * (144 : ℝ) ^ (s.re - 1 / 2) *
        epsteinTerm (s.re - 1 / 2) w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1) := by
  set Z := scalePt 144 (γ • w)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hE := epsteinTerm_nonneg (s.re - 1 / 2) w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1)
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
    rw [show pf Z 0 0 = 0 from pf_zero Z]
    simp only [mul_zero, zero_div, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (by positivity)) hE
  have hq := qf_pos Z hp
  have hQ := qf_scalePt_smul (N := 144) γ w p.1 p.2
  have hpos : 0 < epsteinForm w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1) := by
    have : (0 : ℝ) < (144 : ℕ) := by norm_num
    rw [hQ] at hq
    exact (div_pos_iff_of_pos_right this).mp hq
  rw [norm_div, norm_mul, norm_pf_eq, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    epsteinTerm_eq_rpow, hQ]
  set e := epsteinForm w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1)
  have h144 : ((144 : ℕ) : ℝ) = 144 := by norm_num
  rw [h144]
  have hsqrt : 0 ≤ Real.sqrt Z.im := Real.sqrt_nonneg _
  have key : (e / 144) ^ (1 / 2 : ℝ) / (e / 144) ^ s.re =
      (144 : ℝ) ^ (s.re - 1 / 2) * e ^ (-(s.re - 1 / 2)) := by
    rw [← Real.rpow_sub (by positivity), Real.div_rpow hpos.le (by norm_num),
      Real.rpow_neg hpos.le]
    rw [show 1 / 2 - s.re = -(s.re - 1 / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 144),
      Real.rpow_neg hpos.le]
    field_simp
  calc ‖Φ p‖ * (Real.sqrt Z.im * (e / 144) ^ (1 / 2 : ℝ)) / (e / 144) ^ s.re
      = ‖Φ p‖ * Real.sqrt Z.im * ((e / 144) ^ (1 / 2 : ℝ) / (e / 144) ^ s.re) := by ring
    _ = ‖Φ p‖ * Real.sqrt Z.im * ((144 : ℝ) ^ (s.re - 1 / 2) * e ^ (-(s.re - 1 / 2))) := by
        rw [key]
    _ ≤ B * Real.sqrt Z.im * ((144 : ℝ) ^ (s.re - 1 / 2) * e ^ (-(s.re - 1 / 2))) := by
        gcongr
        exact hΦ p
    _ = _ := by ring

/-- **The series bound**: `|E_Φ(144γw, s)| ≤ B √(Im 144γw) 144^{σ'} E(w, σ')`. -/
theorem norm_wSeries_scalePt_smul_le {Φ : ℤ × ℤ → ℂ} {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ}
    (hs : 3 / 2 < s.re) (γ : SL(2, ℤ)) (w : ℍ) :
    ‖wSeries Φ (scalePt 144 (γ • w)) s‖ ≤
      B * Real.sqrt (scalePt 144 (γ • w)).im * (144 : ℝ) ^ (s.re - 1 / 2) *
        realEisenstein (s.re - 1 / 2) w := by
  have hσ : 1 < s.re - 1 / 2 := by linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hsumE := (summable_epsteinTerm hσ w).comp_injective (injective_vecMul_scale (N := 144) γ)
  have hbound := norm_wTerm_le hΦ s γ w
  have hsum : Summable fun p : ℤ × ℤ ↦ B * Real.sqrt (scalePt 144 (γ • w)).im *
      (144 : ℝ) ^ (s.re - 1 / 2) *
        epsteinTerm (s.re - 1 / 2) w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1) :=
    hsumE.mul_left _
  have hnorm : Summable fun p : ℤ × ℤ ↦ ‖Φ p * pf (scalePt 144 (γ • w)) p.1 p.2 /
      ((qf (scalePt 144 (γ • w)) p.1 p.2 : ℝ) : ℂ) ^ s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum
  calc ‖wSeries Φ (scalePt 144 (γ • w)) s‖
      ≤ ∑' p : ℤ × ℤ, ‖Φ p * pf (scalePt 144 (γ • w)) p.1 p.2 /
          ((qf (scalePt 144 (γ • w)) p.1 p.2 : ℝ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' p : ℤ × ℤ, B * Real.sqrt (scalePt 144 (γ • w)).im * (144 : ℝ) ^ (s.re - 1 / 2) *
          epsteinTerm (s.re - 1 / 2) w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1) :=
        hnorm.tsum_le_tsum hbound hsum
    _ = B * Real.sqrt (scalePt 144 (γ • w)).im * (144 : ℝ) ^ (s.re - 1 / 2) *
          ∑' p : ℤ × ℤ,
            epsteinTerm (s.re - 1 / 2) w (Matrix.vecMul ![((144 : ℕ) : ℤ) * p.1, p.2] γ.1) :=
        tsum_mul_left
    _ ≤ _ := by
        gcongr
        exact hsumE.tsum_le_tsum_of_inj _ (injective_vecMul_scale (N := 144) γ)
          (fun x _ ↦ epsteinTerm_nonneg _ w x) (fun _ ↦ le_rfl) (summable_epsteinTerm hσ w)

/-- **Pointwise bound** of the dual integrand on a translate `z = γw`. -/
theorem norm_dualIntegrand_smul_le (F G : ℍ → ℂ) {Φ : ℤ × ℤ → ℂ} {B : ℝ}
    (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ} (hs : 3 / 2 < s.re) (γ : SL(2, ℤ)) (w : ℍ) :
    ‖dualIntegrand F G Φ s (γ • w)‖ ≤ 6 * B * (144 : ℝ) ^ (s.re - 1 / 2) *
      (petAt 2 F γ w + petAt 3 G γ w) * realEisenstein (s.re - 1 / 2) w := by
  set z := γ • w
  have hy := z.im_pos
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hθ := norm_wSeries_scalePt_smul_le hΦ hs γ w
  rw [scalePt_im] at hθ
  set E := realEisenstein (s.re - 1 / 2) w
  have hE : 0 ≤ E := tsum_nonneg fun x ↦ epsteinTerm_nonneg _ w x
  have hsq1 : Real.sqrt ((144 : ℕ) * z.im) = 12 * Real.sqrt z.im := by
    rw [Real.sqrt_mul (by positivity), show Real.sqrt ((144 : ℕ) : ℝ) = 12 by
      rw [show ((144 : ℕ) : ℝ) = 12 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rw [hsq1] at hθ
  have hnorm : ‖dualIntegrand F G Φ s z‖ =
      ‖F z‖ * ‖G z‖ * z.im ^ 3 * z.im⁻¹ * ‖wSeries Φ (scalePt 144 z) s‖ := by
    simp only [dualIntegrand, pairing, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (pow_nonneg hy.le _)]
  rw [hnorm, petAt_two, petAt_three]
  set a := ‖F z‖ * z.im
  set b := ‖G z‖ * z.im * Real.sqrt z.im
  have hsy : Real.sqrt z.im ^ 2 = z.im := Real.sq_sqrt hy.le
  have hab : 2 * (a * b) ≤ a ^ 2 + ‖G z‖ ^ 2 * z.im ^ 3 := by
    have h := two_mul_le_add_sq a b
    have hb2 : b ^ 2 = ‖G z‖ ^ 2 * z.im ^ 3 := by
      simp only [b]
      rw [mul_pow, mul_pow, hsy]
      ring
    linarith
  have hab0 : 0 ≤ a * b := by positivity
  have hP : 0 ≤ (144 : ℝ) ^ (s.re - 1 / 2) := by positivity
  calc ‖F z‖ * ‖G z‖ * z.im ^ 3 * z.im⁻¹ * ‖wSeries Φ (scalePt 144 z) s‖
      ≤ ‖F z‖ * ‖G z‖ * z.im ^ 3 * z.im⁻¹ *
          (B * (12 * Real.sqrt z.im) * (144 : ℝ) ^ (s.re - 1 / 2) * E) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
    _ = 12 * B * (144 : ℝ) ^ (s.re - 1 / 2) * (a * b) * E := by
        simp only [a, b]
        field_simp
    _ ≤ 6 * B * (144 : ℝ) ^ (s.re - 1 / 2) * (a ^ 2 + ‖G z‖ ^ 2 * z.im ^ 3) * E := by
        have : 12 * B * (144 : ℝ) ^ (s.re - 1 / 2) * (a * b) * E =
            6 * B * (144 : ℝ) ^ (s.re - 1 / 2) * (2 * (a * b)) * E := by ring
        rw [this]
        gcongr

/-! ### Measurability -/

theorem measurable_wSeries_scalePt (Φ : ℤ × ℤ → ℂ) (s : ℂ) :
    Measurable fun z : ℍ ↦ wSeries Φ (scalePt 144 z) s := by
  unfold wSeries
  refine Measurable.tsum fun p ↦ ?_
  have hre : Measurable fun z : ℍ ↦ (scalePt 144 z).re := by
    simp only [scalePt_re]
    exact measurable_const.mul UpperHalfPlane.continuous_re.measurable
  have him : Measurable fun z : ℍ ↦ (scalePt 144 z).im := by
    simp only [scalePt_im]
    exact measurable_const.mul UpperHalfPlane.continuous_im.measurable
  have hqf : Measurable fun z : ℍ ↦ qf (scalePt 144 z) p.1 p.2 := by
    unfold qf
    exact ((measurable_const.mul hre).add measurable_const).pow_const 2 |>.div him
      |>.add (measurable_const.mul him)
  have hpf : Measurable fun z : ℍ ↦ pf (scalePt 144 z) p.1 p.2 := by
    unfold pf
    exact (Complex.measurable_ofReal.comp ((measurable_const.mul hre).add measurable_const)).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul him)))
  exact (measurable_const.mul hpf).div ((Complex.measurable_ofReal.comp hqf).pow_const s)

theorem measurable_dualIntegrand {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (Φ : ℤ × ℤ → ℂ) (s : ℂ) : Measurable (dualIntegrand F G Φ s) := by
  have him : Measurable fun z : ℍ ↦ z.im := UpperHalfPlane.continuous_im.measurable
  unfold dualIntegrand pairing
  exact (((hF.measurable.mul (Complex.continuous_conj.measurable.comp hG.measurable)).mul
    (Complex.measurable_ofReal.comp (him.pow_const _))).mul
    (Complex.measurable_ofReal.comp him).inv).mul (measurable_wSeries_scalePt Φ s)

/-! ### Integrability on `D₁₄₄` -/

section Integrable

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic]

/-- `∫_𝒟 K E(·, σ) < ∞` for a kernel `K` and `σ > 1`, with the real-analytic Eisenstein series. -/
theorem lintegral_kernel_realEisenstein_ne_top {K : ℍ → ℝ} (hK : IsKernel K) {σ : ℝ}
    (hσ : 1 < σ) (c : ℝ) :
    ∫⁻ w in fdo, ENNReal.ofReal (c * K w * realEisenstein σ w) ≠ ∞ := by
  have h := hK.lintegral_coprimeEisenstein_ne_top hσ
  set ζ := ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))
  have hle : ∀ w, ENNReal.ofReal (c * K w * realEisenstein σ w) ≤
      ENNReal.ofReal (|c| * ζ) * (ENNReal.ofReal (K w) * ENNReal.ofReal (coprimeEisenstein σ w)) := by
    intro w
    have hK0 := hK.nonneg w
    have hζ0 : 0 ≤ ζ := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hc0 : 0 ≤ coprimeEisenstein σ w := tsum_nonneg fun x ↦ epsteinTerm_nonneg _ w _
    rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity),
      realEisenstein_eq_tsum_mul_coprimeEisenstein hσ w]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c * K w * (ζ * coprimeEisenstein σ w) ≤ |c| * K w * (ζ * coprimeEisenstein σ w) := by
          gcongr; exact le_abs_self c
      _ = _ := by ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

/-- **The dual integrand is integrable on `D₁₄₄`** for `Re s > 3/2` and a bounded weight. -/
theorem integrableOn_dualIntegrand (F : CuspForm Γ 2) (G : CuspForm Γ' 3) {Φ : ℤ × ℤ → ℂ}
    {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ} (hs : 3 / 2 < s.re) :
    IntegrableOn (dualIntegrand F G Φ s) (domainN 144) := by
  have hσ : 1 < s.re - 1 / 2 := by linarith
  set c := 6 * B * (144 : ℝ) ^ (s.re - 1 / 2)
  refine ⟨(measurable_dualIntegrand (ModularFormClass.continuous F)
    (ModularFormClass.continuous G) Φ s).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun q _ ↦ ?_
  rw [setLIntegral_cosetLift]
  have hK : IsKernel fun w ↦ petAt 2 F (cosetLift q) w + petAt 3 G (cosetLift q) w :=
    isKernel_add (isKernel_petAt F _) (isKernel_petAt G _)
  refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_)
    (lintegral_kernel_realEisenstein_ne_top hK hσ c).lt_top
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_dualIntegrand_smul_le F G hΦ hs _ w)

end Integrable

/-! ### Transformation under `SL(2, ℤ)` -/

/-- The row vector `(c, d) g`. -/
def rowMul (u : ℤ × ℤ) (g : SL(2, ℤ)) : ℤ × ℤ :=
  (u.1 * g 0 0 + u.2 * g 1 0, u.1 * g 0 1 + u.2 * g 1 1)

theorem rowMul_rowMul (u : ℤ × ℤ) (g h : SL(2, ℤ)) : rowMul (rowMul u g) h = rowMul u (g * h) := by
  simp only [rowMul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp only <;> ring

theorem rowMul_one (u : ℤ × ℤ) : rowMul u 1 = u := by
  simp [rowMul]

/-- Right multiplication by `g` on row vectors, as an equivalence. -/
def rowEquiv (g : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun u := rowMul u g
  invFun u := rowMul u g⁻¹
  left_inv u := by simp only [rowMul_rowMul, mul_inv_cancel, rowMul_one]
  right_inv u := by simp only [rowMul_rowMul, inv_mul_cancel, rowMul_one]

/-- `(gZ)(c_g Z + d_g) = a_g Z + b_g`. -/
theorem coe_smul_mul_denom (g : SL(2, ℤ)) (Z : ℍ) :
    ((g • Z : ℍ) : ℂ) * denom g Z = ((g 0 0 : ℤ) : ℂ) * Z + ((g 0 1 : ℤ) : ℂ) := by
  have hD : denom g Z ≠ 0 := denom_ne_zero _ Z
  rw [ModularGroup.denom_apply] at hD
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.denom_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  exact div_mul_cancel₀ _ hD

/-- `c(gZ) + d = ((c, d)g · (Z, 1)) / (c_g Z + d_g)`. -/
theorem lin_smul (g : SL(2, ℤ)) (Z : ℍ) (c d : ℤ) :
    (c : ℂ) * ((g • Z : ℍ) : ℂ) + d =
      (((rowMul (c, d) g).1 : ℂ) * Z + (rowMul (c, d) g).2) / denom g Z := by
  have hD : denom g Z ≠ 0 := denom_ne_zero _ Z
  rw [eq_div_iff hD, add_mul, mul_assoc, coe_smul_mul_denom, ModularGroup.denom_apply]
  simp only [rowMul]
  push_cast
  ring

theorem pf_smul (g : SL(2, ℤ)) (Z : ℍ) (c d : ℤ) :
    pf (g • Z) c d =
      pf Z (rowMul (c, d) g).1 (rowMul (c, d) g).2 / conj (denom g Z) := by
  rw [pf_eq_conj, pf_eq_conj, lin_smul, map_div₀]

theorem vecMul_eq_rowMul (g : SL(2, ℤ)) (c d : ℤ) :
    Matrix.vecMul ![c, d] g.1 = ![(rowMul (c, d) g).1, (rowMul (c, d) g).2] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, rowMul]

theorem qf_smul (g : SL(2, ℤ)) (Z : ℍ) (c d : ℤ) :
    qf (g • Z) c d = qf Z (rowMul (c, d) g).1 (rowMul (c, d) g).2 := by
  rw [qf_eq_epsteinForm, qf_eq_epsteinForm, epsteinForm_smul, vecMul_eq_rowMul]

/-- **`E_Φ(gZ, s) = conj(c_g Z + d_g)^{−1} E_{Φ(· g^{−1})}(Z, s)`**: a reindexing, so no
convergence is needed. -/
theorem wSeries_smul (Φ : ℤ × ℤ → ℂ) (g : SL(2, ℤ)) (Z : ℍ) (s : ℂ) :
    wSeries Φ (g • Z) s =
      (conj (denom g Z))⁻¹ * wSeries (fun u ↦ Φ (rowMul u g⁻¹)) Z s := by
  unfold wSeries
  rw [← tsum_mul_left]
  conv_rhs => rw [← (rowEquiv g).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hpq : rowMul (rowMul p g) g⁻¹ = p := by rw [rowMul_rowMul, mul_inv_cancel, rowMul_one]
  simp only [rowEquiv, Equiv.coe_fn_mk, hpq]
  rw [pf_smul, qf_smul, Prod.mk.eta]
  ring

/-! ### Translations by integers -/

theorem pf_vadd (t : ℤ) (Z : ℍ) (c d : ℤ) :
    pf ((t : ℝ) +ᵥ Z) c d = pf Z c ((d + t * c : ℤ) : ℝ) := by
  unfold pf
  simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  push_cast
  ring_nf

theorem qf_vadd (t : ℤ) (Z : ℍ) (c d : ℤ) :
    qf ((t : ℝ) +ᵥ Z) c d = qf Z c ((d + t * c : ℤ) : ℝ) := by
  unfold qf
  simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  push_cast
  ring_nf

/-- The shear `(c, d) ↦ (c, d + tc)`. -/
def shearEquiv (t : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun u := (u.1, u.2 + t * u.1)
  invFun u := (u.1, u.2 - t * u.1)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

/-- **`E_Φ(Z + t, s) = E_{Φ(c, d − tc)}(Z, s)`** for `t ∈ ℤ`. -/
theorem wSeries_vadd (Φ : ℤ × ℤ → ℂ) (t : ℤ) (Z : ℍ) (s : ℂ) :
    wSeries Φ ((t : ℝ) +ᵥ Z) s = wSeries (fun u ↦ Φ (u.1, u.2 - t * u.1)) Z s := by
  unfold wSeries
  conv_rhs => rw [← (shearEquiv t).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [shearEquiv, Equiv.coe_fn_mk, add_sub_cancel_right]
  rw [pf_vadd, qf_vadd]

theorem scalePt_vadd (k : ℤ) (z : ℍ) :
    scalePt 144 (((k : ℝ) / 12) +ᵥ z) = (((12 * k : ℤ) : ℝ)) +ᵥ scalePt 144 z := by
  apply UpperHalfPlane.ext
  simp only [UpperHalfPlane.coe_vadd]
  change ((144 : ℕ) : ℂ) * (((k : ℝ) / 12 : ℝ) + (z : ℂ)) = _ + ((144 : ℕ) : ℂ) * z
  push_cast
  ring_nf

/-- **The dual integrand under `z ↦ z + k/12`**: the weight is sheared by `12k`. -/
theorem dualIntegrand_vadd (F G : ℍ → ℂ) (Φ : ℤ × ℤ → ℂ) (s : ℂ) (k : ℤ) (z : ℍ) :
    dualIntegrand F G Φ s (((k : ℝ) / 12) +ᵥ z) =
      pairing 2 F G (((k : ℝ) / 12) +ᵥ z) * ((z.im : ℂ))⁻¹ *
        wSeries (fun u ↦ Φ (u.1, u.2 - 12 * k * u.1)) (scalePt 144 z) s := by
  rw [dualIntegrand, scalePt_vadd, wSeries_vadd, UpperHalfPlane.vadd_im]

/-! ### `Γ₀(144)` at level one -/

open NormalizerSubst in
/-- For `γ = (a, b; 144c', d) ∈ Γ₀(144)`, the matrix `(a, 144b; c', d)`: `144(γz) = γ'(144z)`. -/
noncomputable def levelConj (γ : Gamma0 144) : SL(2, ℤ) :=
  ⟨!![(γ : SL(2, ℤ)) 0 0, 144 * (γ : SL(2, ℤ)) 0 1;
      (lowerLeft_eq γ.2).choose, (γ : SL(2, ℤ)) 1 1], by
    have hdet := (γ : SL(2, ℤ)).det_coe
    rw [Matrix.det_fin_two] at hdet
    have hc := (lowerLeft_eq γ.2).choose_spec
    rw [Matrix.det_fin_two_of]
    push_cast at hc
    linear_combination hdet + (γ : SL(2, ℤ)) 0 1 * hc⟩

theorem levelConj_00 (γ : Gamma0 144) : (levelConj γ) 0 0 = (γ : SL(2, ℤ)) 0 0 := rfl
theorem levelConj_01 (γ : Gamma0 144) : (levelConj γ) 0 1 = 144 * (γ : SL(2, ℤ)) 0 1 := rfl
theorem levelConj_11 (γ : Gamma0 144) : (levelConj γ) 1 1 = (γ : SL(2, ℤ)) 1 1 := rfl

open NormalizerSubst in
theorem lowerLeft_levelConj (γ : Gamma0 144) :
    (γ : SL(2, ℤ)) 1 0 = 144 * (levelConj γ) 1 0 := by
  have hc := (lowerLeft_eq γ.2).choose_spec
  push_cast at hc
  exact hc

theorem scalePt_smul_Gamma0 (γ : Gamma0 144) (z : ℍ) :
    scalePt 144 ((γ : SL(2, ℤ)) • z) = levelConj γ • scalePt 144 z := by
  have hc := lowerLeft_levelConj γ
  have hD := denom_ne_zero (γ : SL(2, ℤ)) z
  rw [ModularGroup.denom_apply, hc] at hD
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((144 : ℕ) : ℂ) * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, levelConj_00, levelConj_01,
    levelConj_11]
  rw [hc]
  change _ = (_ * (((144 : ℕ) : ℂ) * z) + _) / (_ * (((144 : ℕ) : ℂ) * z) + _)
  push_cast at hD ⊢
  have hD' : (levelConj γ 1 0 : ℂ) * (144 * z) + (γ : SL(2, ℤ)) 1 1 ≠ 0 := by
    convert hD using 1; ring
  field_simp

theorem denom_levelConj (γ : Gamma0 144) (z : ℍ) :
    denom (levelConj γ) (scalePt 144 z) = denom (γ : SL(2, ℤ)) z := by
  have hc := lowerLeft_levelConj γ
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, hc, levelConj_11]
  change _ * (((144 : ℕ) : ℂ) * z) + _ = _
  push_cast
  ring

/-- **Invariance of the dual integrand under `Γ₀(144)`.** If `F`, `G` have characters `χ`, `ψ`
and the weight satisfies `χ(γ) ψ̄(γ) Φ((c, d)γ'^{−1}) = Φ(c, d)`, then the dual integrand is
`Γ₀(144)`-invariant: weight `−1` from `H`, `|j|²` from `y^{−1}`, `conj(j)^{−1}` from the series. -/
theorem dualIntegrand_smul {χ ψ : (ZMod 144)ˣ →* ℂˣ} {F G : ℍ → ℂ}
    (hF : F ∈ functionCharSpace ((2 : ℕ) : ℤ) χ) (hG : G ∈ functionCharSpace ((2 + 1 : ℕ) : ℤ) ψ)
    {Φ : ℤ × ℤ → ℂ}
    (hΦ : ∀ γ : Gamma0 144, ∀ u, chiAt χ γ * conj (chiAt ψ γ) * Φ (rowMul u (levelConj γ)⁻¹) = Φ u)
    (s : ℂ) (γ : Gamma0 144) (z : ℍ) :
    dualIntegrand F G Φ s ((γ : SL(2, ℤ)) • z) = dualIntegrand F G Φ s z := by
  have hser : wSeries (fun u ↦ Φ (rowMul u (levelConj γ)⁻¹)) (scalePt 144 z) s *
      (chiAt χ γ * conj (chiAt ψ γ)) = wSeries Φ (scalePt 144 z) s := by
    unfold wSeries
    rw [← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    rw [← hΦ γ p]
    ring
  set D := denom (γ : SL(2, ℤ)) z
  have hD : D ≠ 0 := denom_ne_zero _ z
  have hDc : conj D ≠ 0 := (map_ne_zero _).mpr hD
  have hy := z.im_pos
  rw [dualIntegrand, dualIntegrand, pairing_smul hF hG, scalePt_smul_Gamma0, wSeries_smul,
    denom_levelConj, ModularGroup.im_smul_eq_div_normSq, ← hser]
  rw [Complex.ofReal_div, normSq_denom_eq]
  field_simp

end TauTrack.PsiRankinSelberg.DualSeries
