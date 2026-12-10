module

public import TauTrack.PsiRankinSelberg.TwistTheta
public import TauTrack.Zeros.EisensteinFE

/-!
# The weight-one Eisenstein series with a periodic weight: continuation and functional equation

S69 stage 3 (`docs/S69-RANKIN-SELBERG-P.md`). For `z = x + iy` in the upper half-plane, a weight
`φ` on `(ℤ/N)²`, `P(c, d) = c z̄ + d` and `Q(c, d) = |cz + d|²/y` (`TwistTheta.pf`, `qf`), put

  `E_φ(z, s) = Σ_{v ∈ ℤ²} φ(v) P(v) Q(v)^{−s}`   (`twistSeries`, convergent for `Re s > 3/2`).

Since `P(v)(cz + d) = y Q(v)` (`pf_mul_eq`), `E_φ(z, s) = y Σ φ(v) (cz + d)^{−1} Q(v)^{1−s}`: the
non-holomorphic Eisenstein series of weight one, at `s − 1`.

* `thetaFE`: `G_φ(t) = Θ_φ(t/N)`, with `Θ_φ` from `TwistTheta.wTheta`. It is continuous on `t > 0`
  and decays exponentially (`isBigO_thetaFE`): the term `v = 0` vanishes because `P(0) = 0`, and
  `Q ≥ r(z)²/y` elsewhere.
* `thetaFE_inv`: `G_φ(1/x) = N^{−1} x² G_{φ'}(x)`, from `wTheta_inv`.
* `twistFEPair`: Mathlib's `WeakFEPair` with weight `2`, root number `N^{−1}`, no constant terms;
  it is strong (`isStrong_twistFEPair`).
* `completedTwist z φ s`, **entire** (`differentiable_completedTwist`), with **the functional
  equation `Λ_φ(2 − s) = N^{−1} Λ_{φ'}(s)`** (`completedTwist_two_sub`) and
  **`Λ_φ(s) = N^s π^{−s} Γ(s) E_φ(z, s)` for `Re s > 3/2`** (`completedTwist_eq`).
* For `φ = χ₋₄(d)` on `(ℤ/4)²`: `Λ_χ(2 − s) = 4^{−1} Λ_{φ'}(s)` with `φ'(w) = 8i [w₂ = 0] χ₋₄(w₁)`
  (`completedTwist_chi_two_sub`): the Gauss sum `2i` is in the root number, and the dual series
  runs over `4 | d` with `χ₋₄(c)`.

The method is Riemann's second proof, as in `Zeros/EisensteinFE`; there are no poles, since
neither theta function has a constant term.
-/

@[expose] public section

open Complex Filter Asymptotics Set EisensteinSeries
open scoped Real Topology UpperHalfPlane

namespace TauTrack.PsiRankinSelberg.TwistFE

open TwistTheta

variable (z : ℍ) {N : ℕ} [NeZero N]

theorem pf_zero : pf z 0 0 = 0 := by simp [pf]

theorem qf_eq_epsteinForm (c d : ℤ) : qf z c d = epsteinForm z ![c, d] := by
  rw [epsteinForm_eq]
  simp [qf]

/-- `P(v)(cz + d) = y Q(v)`. -/
theorem pf_mul_eq (C D : ℝ) : pf z C D * (C * (z : ℂ) + D) = z.im * qf z C D := by
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have hz : (z : ℂ) = z.re + z.im * I := (Complex.re_add_im _).symm
  rw [hz]
  unfold pf qf
  push_cast
  field_simp
  linear_combination (-(C : ℂ) ^ 2 * (z.im : ℂ) ^ 2) * I_sq

theorem le_qf {p : ℤ × ℤ} (hp : p ≠ 0) : r z ^ 2 / z.im ≤ qf z p.1 p.2 := by
  rw [qf_eq_epsteinForm]
  refine le_epsteinForm z fun h ↦ hp ?_
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

theorem qf_pos {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < qf z p.1 p.2 :=
  (div_pos (pow_pos (r_pos z) 2) z.im_pos).trans_le (le_qf z hp)

/-! ### Bounds -/

/-- `‖P(v)‖ e^{−πt Q(v)}`. -/
noncomputable def gaussB (t : ℝ) (p : ℤ × ℤ) : ℝ :=
  ‖pf z p.1 p.2‖ * Real.exp (-π * t * qf z p.1 p.2)

theorem summable_gaussB {t : ℝ} (ht : 0 < t) : Summable (gaussB z t) := by
  exact (summable_norm_pf_gauss z ht 0 0).congr fun p ↦ by simp only [gaussB, add_zero]

theorem gaussB_nonneg (t : ℝ) (p : ℤ × ℤ) : 0 ≤ gaussB z t p := by
  unfold gaussB
  positivity

theorem norm_wTerm_le (φ : ZMod N × ZMod N → ℂ) (t : ℝ) (p : ℤ × ℤ) :
    ‖wTerm z φ t p‖ ≤ (∑ i, ‖φ i‖) * gaussB z t p := by
  simp only [wTerm, gaussB, norm_mul, Complex.norm_exp_ofReal]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i ↦ ‖φ i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (by positivity)

theorem gaussB_le {t : ℝ} (ht : 1 ≤ t) (p : ℤ × ℤ) :
    gaussB z t p ≤ Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * gaussB z 1 p := by
  by_cases hp : p = 0
  · subst hp
    have h0 : pf z ((0 : ℤ × ℤ).1 : ℝ) ((0 : ℤ × ℤ).2 : ℝ) = 0 := by simp [pf]
    simp only [gaussB, h0, norm_zero, zero_mul, mul_zero, le_refl]
  · have hm := le_qf z hp
    have hle : Real.exp (-π * t * qf z p.1 p.2) ≤
        Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * Real.exp (-π * 1 * qf z p.1 p.2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hm (by nlinarith [Real.pi_pos] : 0 ≤ π * (t - 1))
      nlinarith
    calc gaussB z t p
        ≤ ‖pf z p.1 p.2‖ * (Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) *
            Real.exp (-π * 1 * qf z p.1 p.2)) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = _ := by unfold gaussB; ring

theorem norm_wTheta_le (φ : ZMod N × ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖wTheta z φ t‖ ≤ (∑ i, ‖φ i‖) * ∑' p, gaussB z t p := by
  rw [wTheta, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_wTerm z φ ht).norm).trans ?_
  exact (summable_wTerm z φ ht).norm.tsum_le_tsum (norm_wTerm_le z φ t)
    ((summable_gaussB z ht).mul_left _)

/-- `Θ_φ` decays faster than every power at infinity. -/
theorem isBigO_wTheta (φ : ZMod N × ZMod N → ℂ) (e : ℝ) :
    (fun t ↦ wTheta z φ t) =O[atTop] (· ^ e) := by
  have hm : 0 < π * (r z ^ 2 / z.im) :=
    mul_pos Real.pi_pos (div_pos (pow_pos (r_pos z) 2) z.im_pos)
  have h1 : (fun t ↦ wTheta z φ t) =O[atTop] fun t ↦ Real.exp (-(π * (r z ^ 2 / z.im)) * t) := by
    refine IsBigO.of_bound ((∑ i, ‖φ i‖) * Real.exp (π * (r z ^ 2 / z.im)) *
      ∑' p, gaussB z 1 p) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (norm_wTheta_le z φ (by linarith)).trans ?_
    have h2 : ∑' p, gaussB z t p ≤
        Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * ∑' p, gaussB z 1 p := by
      rw [← tsum_mul_left]
      exact (summable_gaussB z (by linarith)).tsum_le_tsum (gaussB_le z ht)
        ((summable_gaussB z one_pos).mul_left _)
    calc (∑ i, ‖φ i‖) * ∑' p, gaussB z t p
        ≤ (∑ i, ‖φ i‖) * (Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) *
            ∑' p, gaussB z 1 p) := by gcongr
      _ = _ := by
        rw [show -(π * (r z ^ 2 / z.im)) * (t - 1) =
          π * (r z ^ 2 / z.im) + -(π * (r z ^ 2 / z.im)) * t by ring, Real.exp_add]
        ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hm e).isBigO

theorem continuousOn_wTheta (φ : ZMod N × ZMod N → ℂ) : ContinuousOn (wTheta z φ) (Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have ht2 : 0 < t / 2 := by positivity
  have hcont : ContinuousOn (fun x ↦ ∑' p, wTerm z φ x p) (Ioi (t / 2)) := by
    refine continuousOn_tsum (fun p ↦ ?_) ((summable_gaussB z ht2).mul_left (∑ i, ‖φ i‖))
      fun p x hx ↦ ?_
    · exact (by unfold wTerm; fun_prop : Continuous fun x ↦ wTerm z φ x p).continuousOn
    · refine (norm_wTerm_le z φ x p).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hx' : t / 2 < x := hx
      unfold gaussB
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      nlinarith [Real.pi_pos, qf_nonneg z p.1 p.2,
        mul_nonneg (mul_nonneg Real.pi_pos.le (qf_nonneg z p.1 p.2)) (sub_nonneg.mpr hx'.le)]
  exact (hcont.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

/-! ### The functional-equation pair -/

/-- `G_φ(t) = Θ_φ(t/N)`. -/
noncomputable def thetaFE (φ : ZMod N × ZMod N → ℂ) (t : ℝ) : ℂ := wTheta z φ (t / N)

theorem thetaFE_inv (φ : ZMod N × ZMod N → ℂ) {x : ℝ} (hx : 0 < x) :
    thetaFE z φ (1 / x) = ((N : ℂ)⁻¹ * ((x ^ (2 : ℝ) : ℝ) : ℂ)) • thetaFE z (symplFT φ) x := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := wTheta_inv z φ (t := 1 / x / N) (by positivity)
  have e : 1 / (1 / x / N * (N : ℝ) ^ 2) = x / N := by field_simp
  rw [e] at h
  rw [thetaFE, thetaFE, h, smul_eq_mul, Real.rpow_two]
  push_cast
  field_simp

theorem isBigO_thetaFE (φ : ZMod N × ZMod N → ℂ) (e : ℝ) : thetaFE z φ =O[atTop] (· ^ e) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := (isBigO_wTheta z φ e).comp_tendsto (tendsto_id.atTop_div_const hN)
  refine h1.trans (IsBigO.of_bound ((N : ℝ) ^ e)⁻¹ ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, id]
  rw [Real.div_rpow ht.le hN.le, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

theorem continuousOn_thetaFE (φ : ZMod N × ZMod N → ℂ) : ContinuousOn (thetaFE z φ) (Ioi 0) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact (continuousOn_wTheta z φ).comp (continuousOn_id.div_const _) fun t ht ↦ by
    simp only [mem_Ioi] at ht ⊢
    positivity

/-- **The pair `(G_φ, G_{φ'})`**: weight `2`, root number `N^{−1}`, no constant terms. -/
noncomputable def twistFEPair (φ : ZMod N × ZMod N → ℂ) : WeakFEPair ℂ where
  f := thetaFE z φ
  g := thetaFE z (symplFT φ)
  k := 2
  ε := (N : ℂ)⁻¹
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_thetaFE z φ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_thetaFE z (symplFT φ)).locallyIntegrableOn measurableSet_Ioi
  hk := two_pos
  hε := inv_ne_zero (by exact_mod_cast NeZero.ne N)
  h_feq := fun _ hx ↦ thetaFE_inv z φ hx
  hf_top := fun e ↦ by simpa only [sub_zero] using isBigO_thetaFE z φ e
  hg_top := fun e ↦ by simpa only [sub_zero] using isBigO_thetaFE z (symplFT φ) e

theorem isStrong_twistFEPair (φ : ZMod N × ZMod N → ℂ) : IsStrongFEPair (twistFEPair z φ) :=
  ⟨rfl, rfl⟩

/-- **The completed series `Λ_φ(z, s)`**, the Mellin transform of `G_φ`. -/
noncomputable def completedTwist (φ : ZMod N × ZMod N → ℂ) (s : ℂ) : ℂ := (twistFEPair z φ).Λ s

theorem completedTwist_eq_mellin (φ : ZMod N × ZMod N → ℂ) :
    completedTwist z φ = mellin (thetaFE z φ) :=
  (isStrong_twistFEPair z φ).Λ_eq

/-- **`Λ_φ` is entire.** -/
theorem differentiable_completedTwist (φ : ZMod N × ZMod N → ℂ) :
    Differentiable ℂ (completedTwist z φ) :=
  (isStrong_twistFEPair z φ).differentiable_Λ

/-- **The functional equation `Λ_φ(2 − s) = N^{−1} Λ_{φ'}(s)`.** -/
theorem completedTwist_two_sub (φ : ZMod N × ZMod N → ℂ) (s : ℂ) :
    completedTwist z φ (2 - s) = (N : ℂ)⁻¹ * completedTwist z (symplFT φ) s := by
  have h := (twistFEPair z φ).functional_equation s
  rw [(isStrong_twistFEPair z φ).symm_Λ_eq, smul_eq_mul] at h
  rw [completedTwist_eq_mellin z (symplFT φ)]
  change (twistFEPair z φ).Λ (((2 : ℝ) : ℂ) - s) = _ at h
  rw [show (((2 : ℝ) : ℂ)) = 2 by norm_num] at h
  exact h

/-! ### The Mellin transform is the Dirichlet series -/

/-- **`E_φ(z, s) = Σ φ(v) P(v) Q(v)^{−s}`.** -/
noncomputable def twistSeries (φ : ZMod N × ZMod N → ℂ) (s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, φ ((p.1 : ZMod N), (p.2 : ZMod N)) * pf z p.1 p.2 / ((qf z p.1 p.2 : ℝ) : ℂ) ^ s

theorem norm_pf_eq (C D : ℝ) : ‖pf z C D‖ = Real.sqrt z.im * qf z C D ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul z.im_pos.le, ← norm_pf_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem hasSum_mellin_thetaFE (φ : ZMod N × ZMod N → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun p : ℤ × ℤ ↦ (π : ℂ) ^ (-s) * Gamma s *
      (φ ((p.1 : ZMod N), (p.2 : ZMod N)) * pf z p.1 p.2) / ((qf z p.1 p.2 / N : ℝ) : ℂ) ^ s)
      (mellin (thetaFE z φ) s) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine hasSum_mellin_pi_mul (a := fun p : ℤ × ℤ ↦ φ ((p.1 : ZMod N), (p.2 : ZMod N)) *
    pf z p.1 p.2) (q := fun p ↦ qf z p.1 p.2 / N) (fun p ↦ ?_) (by linarith) (fun t ht ↦ ?_) ?_
  · by_cases hp : p = 0
    · left
      subst hp
      simp [pf_zero]
    · exact Or.inr (div_pos (qf_pos z hp) hN)
  · have ht' : 0 < t / N := div_pos ht hN
    convert (summable_wTerm z φ ht').hasSum using 1
    · funext p
      rw [wTerm, Complex.ofReal_exp, mul_assoc]
      congr 3
      push_cast
      ring
    · rfl
  · set σ := s.re
    have hσ : 1 < σ - 1 / 2 := by linarith
    have hE := ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_epsteinTerm hσ z)).mul_left
      ((∑ i, ‖φ i‖) * Real.sqrt z.im * (N : ℝ) ^ σ)
    refine Summable.of_nonneg_of_le (fun p ↦ div_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (div_nonneg (qf_nonneg z _ _) hN.le) _)) (fun p ↦ ?_) hE
    simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply]
    by_cases hp : p = 0
    · subst hp
      simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, pf_zero, mul_zero, norm_zero,
        zero_div]
      exact mul_nonneg (by positivity) (epsteinTerm_nonneg _ _ _)
    · have hQ := qf_pos z hp
      rw [epsteinTerm_eq_rpow, ← qf_eq_epsteinForm, norm_mul, norm_pf_eq,
        Real.div_rpow hQ.le hN.le]
      have hφ : ‖φ ((p.1 : ZMod N), (p.2 : ZMod N))‖ ≤ ∑ i, ‖φ i‖ :=
        Finset.single_le_sum (f := fun i ↦ ‖φ i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
      have hpow : qf z p.1 p.2 ^ (1 / 2 : ℝ) / qf z p.1 p.2 ^ σ =
          qf z p.1 p.2 ^ (-(σ - 1 / 2)) := by
        rw [← Real.rpow_sub hQ]
        congr 1
        ring
      have hNσ : 0 < (N : ℝ) ^ σ := by positivity
      have hQσ : 0 < qf z p.1 p.2 ^ σ := by positivity
      calc ‖φ ((p.1 : ZMod N), (p.2 : ZMod N))‖ * (Real.sqrt z.im * qf z p.1 p.2 ^ (1 / 2 : ℝ)) /
            (qf z p.1 p.2 ^ σ / (N : ℝ) ^ σ)
          = ‖φ ((p.1 : ZMod N), (p.2 : ZMod N))‖ * Real.sqrt z.im * (N : ℝ) ^ σ *
              (qf z p.1 p.2 ^ (1 / 2 : ℝ) / qf z p.1 p.2 ^ σ) := by
            field_simp
        _ ≤ (∑ i, ‖φ i‖) * Real.sqrt z.im * (N : ℝ) ^ σ *
              (qf z p.1 p.2 ^ (1 / 2 : ℝ) / qf z p.1 p.2 ^ σ) := by gcongr
        _ = _ := by rw [hpow]

/-- **`Λ_φ(s) = N^s π^{−s} Γ(s) E_φ(z, s)` for `Re s > 3/2`.** -/
theorem completedTwist_eq (φ : ZMod N × ZMod N → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    completedTwist z φ s = (N : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s * twistSeries z φ s := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNs : (N : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast NeZero.ne N))
  rw [completedTwist_eq_mellin, ← (hasSum_mellin_thetaFE z φ hs).tsum_eq, twistSeries,
    ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [ofReal_div, div_cpow_ofReal_nonneg (qf_nonneg z _ _) hN]
  rcases eq_or_ne (((qf z p.1 p.2 : ℝ) : ℂ) ^ s) 0 with h0 | h0
  · rw [h0]
    simp
  · simp only [Complex.ofReal_natCast]
    field_simp

/-! ### The character `χ₋₄` -/

/-- **The functional equation for `χ₋₄`**: `Λ_χ(2 − s) = 4^{−1} Λ_{φ'}(s)`,
`φ'(w) = 8i [w₂ = 0] χ₋₄(w₁)`. -/
theorem completedTwist_chi_two_sub (s : ℂ) :
    completedTwist z chiWeight (2 - s) = (4 : ℂ)⁻¹ *
      completedTwist z (fun w : ZMod 4 × ZMod 4 ↦ 8 * I * (if w.2 = 0 then chiFour w.1 else 0))
        s := by
  rw [completedTwist_two_sub, funext symplFT_chiWeight]
  norm_num

end TauTrack.PsiRankinSelberg.TwistFE
