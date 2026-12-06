module

public import TauTrack.Zeros.RealEisenstein
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Tactic

/-!
# The real-analytic Eisenstein series is an eigenfunction of the hyperbolic Laplacian

`E*(z, s) = ∑_{(c, d)} y^s / |c z + d|^{2s}` satisfies, for `s > 1`,

  `y² Δ E*(·, s) = s (s − 1) E*(·, s)`

(`im_sq_mul_laplacian_realEisenstein`). With the invariance `E*(γ z, s) = E*(z, s)`
(`realEisenstein_smul`) this says that `E*(·, s)` is a Maass form of weight `0` for `SL(2, ℤ)`
(without the growth condition, which is not treated).

## Proof

Each term is an eigenfunction (`EisensteinTerm.lean`), so what is needed is that the Laplacian of
the series is the series of the Laplacians.

* `laplacian_tsum`: for functions `f i : ℂ → ℝ` on an open connected set `U`, if the first and
  second derivatives of `f i` are bounded on `U` by summable sequences, then
  `Δ (∑ f i) = ∑ Δ (f i)` on `U`. This is Mathlib's theorem on the derivative of a series
  (`hasFDerivAt_tsum_of_isPreconnected`) applied to the series itself and then to its two
  partial derivatives `∂ₓ` and `∂ᵧ`. (The second derivative is handled through these two
  components, each with values in the linear forms on `ℂ`, and not as one bilinear map.)
* `hasFDerivAt_rpowIm`, `hasFDerivAt_rpowImD1`: the first derivative of `(Im g)^s` for `g`
  holomorphic and the derivative of each of its components, as explicit linear maps, with the
  bounds
  `‖D‖ ≤ s (Im g)^{s−1} |g'|` and `‖D²‖ ≤ s (Im g)^{s−1} |g''| + s |s − 1| (Im g)^{s−2} |g'|²`.
* For `g(w) = (a w + b)/(c w + d)` with `a d − b c = 1`: `Im g = y/|c w + d|²`,
  `|g'| = Im g / y` and `|g''| ≤ 2 Im g / y²`, so that for the term `T = y^s/|c w + d|^{2s}`
  (`exists_epsteinFun_deriv`)

    `‖D T‖ ≤ (s / y) T`,  `‖D² T‖ ≤ (s (s + 1) / y²) T`.

  The derivatives of a term are bounded by the term itself. On a disc around `z` the terms are
  bounded by a constant times `‖(c, d)‖^{−2s}` (Mathlib's bound on vertical strips), which is
  summable for `s > 1`.

Batch S22(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open InnerProductSpace Laplacian Complex Filter Topology UpperHalfPlane EisensteinSeries

namespace TauTrack

/-! ## The Laplacian of a series -/

/-- A real-linear form on `ℂ` is determined by its values at `1` and `i`. -/
theorem clm_eq_re_im (L : ℂ →L[ℝ] ℝ) :
    L = L 1 • Complex.reCLM + L Complex.I • Complex.imCLM := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp [mul_comm]

/-- The Laplacian on `ℂ` from an explicit first derivative `D1` near `z` and the derivatives at
`z` of its two components `∂ₓ f = D1 · 1` and `∂ᵧ f = D1 · i`. -/
theorem laplacian_eq_of_hasFDerivAt {f : ℂ → ℝ} {D1 : ℂ → (ℂ →L[ℝ] ℝ)} {P R : ℂ →L[ℝ] ℝ}
    {z : ℂ} (h1 : ∀ᶠ w in 𝓝 z, HasFDerivAt f (D1 w) w)
    (hP : HasFDerivAt (fun w => D1 w 1) P z)
    (hR : HasFDerivAt (fun w => D1 w Complex.I) R z) : Δ f z = P 1 + R Complex.I := by
  have e : fderiv ℝ f =ᶠ[𝓝 z] D1 := h1.mono fun w hw => hw.fderiv
  have h2 : HasFDerivAt D1 (P.smulRight Complex.reCLM + R.smulRight Complex.imCLM) z :=
    ((hP.smul_const Complex.reCLM).add (hR.smul_const Complex.imCLM)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => clm_eq_re_im (D1 w))
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [e.fderiv_eq, h2.fderiv]
  change (P 1 * (1 : ℂ).re + R 1 * (1 : ℂ).im) +
    (P Complex.I * Complex.I.re + R Complex.I * Complex.I.im) = _
  simp

/-- **The Laplacian of a series is the series of the Laplacians**, if the first derivatives
`D1` of the terms and the derivatives of `∂ₓ = D1 · 1` and `∂ᵧ = D1 · i` are bounded on an open
connected set by summable sequences. -/
theorem laplacian_tsum {ι : Type*} {f : ι → ℂ → ℝ} {D1 P R : ι → ℂ → (ℂ →L[ℝ] ℝ)}
    {u u' : ι → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (hu : Summable u) (hu' : Summable u')
    (h1 : ∀ i, ∀ w ∈ U, HasFDerivAt (f i) (D1 i w) w)
    (hP : ∀ i, ∀ w ∈ U, HasFDerivAt (fun v => D1 i v 1) (P i w) w)
    (hR : ∀ i, ∀ w ∈ U, HasFDerivAt (fun v => D1 i v Complex.I) (R i w) w)
    (hb1 : ∀ i, ∀ w ∈ U, ‖D1 i w‖ ≤ u i) (hbP : ∀ i, ∀ w ∈ U, ‖P i w‖ ≤ u' i)
    (hbR : ∀ i, ∀ w ∈ U, ‖R i w‖ ≤ u' i)
    {z : ℂ} (hz : z ∈ U) (hf : Summable fun i => f i z) :
    Δ (fun w => ∑' i, f i w) z = ∑' i, Δ (f i) z := by
  have hD1 : ∀ w ∈ U, Summable fun i => D1 i w := fun w hw =>
    Summable.of_norm_bounded hu fun i => hb1 i w hw
  have hPs : Summable fun i => P i z := Summable.of_norm_bounded hu' fun i => hbP i z hz
  have hRs : Summable fun i => R i z := Summable.of_norm_bounded hu' fun i => hbR i z hz
  have hnhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have hS1 : ∀ w ∈ U, HasFDerivAt (fun y => ∑' i, f i y) (∑' i, D1 i w) w := fun w hw =>
    hasFDerivAt_tsum_of_isPreconnected hu hU hU' h1 hb1 hz hf hw
  have hcomp : ∀ v : ℂ, (fun w => (∑' i, D1 i w) v) =ᶠ[𝓝 z] fun w => ∑' i, D1 i w v :=
    fun v => Filter.eventually_of_mem hnhds fun w hw => tsum_apply (hD1 w hw) v
  have hSP : HasFDerivAt (fun w => (∑' i, D1 i w) 1) (∑' i, P i z) z :=
    (hasFDerivAt_tsum_of_isPreconnected hu' hU hU' hP hbP hz
      (summable_apply (hD1 z hz) 1) hz).congr_of_eventuallyEq (hcomp 1)
  have hSR : HasFDerivAt (fun w => (∑' i, D1 i w) Complex.I) (∑' i, R i z) z :=
    (hasFDerivAt_tsum_of_isPreconnected hu' hU hU' hR hbR hz
      (summable_apply (hD1 z hz) Complex.I) hz).congr_of_eventuallyEq (hcomp Complex.I)
  rw [laplacian_eq_of_hasFDerivAt (Filter.eventually_of_mem hnhds hS1) hSP hSR]
  have hi : ∀ i, Δ (f i) z = P i z 1 + R i z Complex.I := fun i =>
    laplacian_eq_of_hasFDerivAt (Filter.eventually_of_mem hnhds (h1 i)) (hP i z hz) (hR i z hz)
  simp_rw [hi]
  rw [tsum_apply hPs, tsum_apply hRs,
    ← Summable.tsum_add (summable_apply hPs 1) (summable_apply hRs Complex.I)]

/-! ## Derivatives of `(Im g)^s` -/

/-- The bilinear map `(a, v) ↦ Im (a v)`. -/
noncomputable def imMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

theorem imMul_apply (a v : ℂ) : imMul a v = (a * v).im := rfl

theorem norm_imMul_apply_le (a : ℂ) : ‖imMul a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [imMul_apply, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (norm_mul _ _).le

/-- Multiplication by `c` as a real-linear map of `ℂ`. -/
noncomputable def mulR (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ

theorem mulR_apply (c v : ℂ) : mulR c v = v * c := rfl

theorem hasFDerivAt_im_comp {g : ℂ → ℂ} {g' w : ℂ} (hg : HasDerivAt g g' w) :
    HasFDerivAt (fun v : ℂ => (g v).im) (imMul g') w := by
  have h1 : HasFDerivAt g (mulR g') w := hg.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun v : ℂ => (g v).im) (Complex.imCLM.comp (mulR g')) w :=
    Complex.imCLM.hasFDerivAt.comp w h1
  have e : Complex.imCLM.comp (mulR g') = imMul g' :=
    ContinuousLinearMap.ext fun v => by
      rw [imMul_apply, mul_comm]
      rfl
  exact e ▸ h2

/-- The first derivative of `(Im g)^s`. -/
noncomputable def rpowImD1 (s : ℝ) (g g' : ℂ → ℂ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (s * (g w).im ^ (s - 1)) • imMul (g' w)

/-- The derivative of `w ↦ D(Im g)^s(w) v`, for a fixed vector `v`. -/
noncomputable def rpowImD2 (s : ℝ) (g g' g'' : ℂ → ℂ) (v w : ℂ) : ℂ →L[ℝ] ℝ :=
  (s * (g w).im ^ (s - 1)) • imMul (g'' w * v) +
    (g' w * v).im • ((s * ((s - 1) * (g w).im ^ (s - 2))) • imMul (g' w))

theorem hasFDerivAt_rpowIm (s : ℝ) {g g' : ℂ → ℂ} {w : ℂ} (hg : HasDerivAt g (g' w) w)
    (hq : 0 < (g w).im) :
    HasFDerivAt (fun v : ℂ => (g v).im ^ s) (rpowImD1 s g g' w) w := by
  have h := (Real.hasDerivAt_rpow_const (x := (g w).im) (p := s)
    (Or.inl hq.ne')).comp_hasFDerivAt w (hasFDerivAt_im_comp hg)
  exact h

theorem hasFDerivAt_rpowImD1 (s : ℝ) {g g' g'' : ℂ → ℂ} (v : ℂ) {w : ℂ}
    (hg : HasDerivAt g (g' w) w) (hg' : HasDerivAt g' (g'' w) w) (hq : 0 < (g w).im) :
    HasFDerivAt (fun u : ℂ => rpowImD1 s g g' u v) (rpowImD2 s g g' g'' v w) w := by
  have ha : HasFDerivAt (fun u : ℂ => s * (g u).im ^ (s - 1))
      ((s * ((s - 1) * (g w).im ^ (s - 2))) • imMul (g' w)) w := by
    have h := ((Real.hasDerivAt_rpow_const (x := (g w).im) (p := s - 1)
      (Or.inl hq.ne')).comp_hasFDerivAt w (hasFDerivAt_im_comp hg)).const_mul s
    have e : s • ((s - 1) * (g w).im ^ (s - 1 - 1)) • imMul (g' w) =
        (s * ((s - 1) * (g w).im ^ (s - 2))) • imMul (g' w) := by
      have e0 : s - 1 - 1 = s - 2 := by ring
      rw [smul_smul, e0]
    rw [e] at h
    exact h
  have hb : HasFDerivAt (fun u : ℂ => (g' u * v).im) (imMul (g'' w * v)) w :=
    hasFDerivAt_im_comp (hg'.mul_const v)
  exact ha.mul hb

theorem norm_rpowImD1_le (s : ℝ) (g g' : ℂ → ℂ) {w : ℂ} (hq : 0 < (g w).im) :
    ‖rpowImD1 s g g' w‖ ≤ |s| * (g w).im ^ (s - 1) * ‖g' w‖ := by
  rw [rpowImD1, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  exact mul_le_mul_of_nonneg_left (norm_imMul_apply_le _)
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _))

theorem norm_rpowImD2_le (s : ℝ) (g g' g'' : ℂ → ℂ) {v w : ℂ} (hv : ‖v‖ ≤ 1)
    (hq : 0 < (g w).im) :
    ‖rpowImD2 s g g' g'' v w‖ ≤ |s| * (g w).im ^ (s - 1) * ‖g'' w‖ +
      |s| * |s - 1| * (g w).im ^ (s - 2) * ‖g' w‖ ^ 2 := by
  have h1 : ‖imMul (g'' w * v)‖ ≤ ‖g'' w‖ :=
    (norm_imMul_apply_le _).trans <| (norm_mul _ _).le.trans <|
      mul_le_of_le_one_right (norm_nonneg _) hv
  have h2 := norm_imMul_apply_le (g' w)
  have h3 : |(g' w * v).im| ≤ ‖g' w‖ :=
    (Complex.abs_im_le_norm _).trans <| (norm_mul _ _).le.trans <|
      mul_le_of_le_one_right (norm_nonneg _) hv
  have hp1 := Real.rpow_nonneg hq.le (s - 1)
  have hp2 := Real.rpow_nonneg hq.le (s - 2)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp1]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) hp1)
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hp2, sq]
    have h0 : 0 ≤ |s| * (|s - 1| * (g w).im ^ (s - 2)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hp2)
    calc |(g' w * v).im| * (|s| * (|s - 1| * (g w).im ^ (s - 2)) * ‖imMul (g' w)‖)
        ≤ ‖g' w‖ * (|s| * (|s - 1| * (g w).im ^ (s - 2)) * ‖g' w‖) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 h0)
            (mul_nonneg h0 (norm_nonneg _)) (norm_nonneg _)
      _ = |s| * |s - 1| * (g w).im ^ (s - 2) * (‖g' w‖ * ‖g' w‖) := by ring

/-! ## The terms of the Eisenstein series -/

/-- The term `y^s / |c w + d|^{2s}` as a function of `w ∈ ℂ`. -/
noncomputable def epsteinFun (s : ℝ) (x : Fin 2 → ℤ) (w : ℂ) : ℝ :=
  w.im ^ s * ‖(x 0 : ℂ) * w + (x 1 : ℂ)‖ ^ (-(2 * s))

theorem epsteinTerm_eq_epsteinFun (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s z x = epsteinFun s x z := rfl

theorem epsteinFun_nonneg (s : ℝ) (x : Fin 2 → ℤ) {w : ℂ} (hw : 0 < w.im) :
    0 ≤ epsteinFun s x w :=
  mul_nonneg (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem epsteinFun_zero {s : ℝ} (hs : 0 < s) : epsteinFun s 0 = 0 := by
  funext w
  have : -(2 * s) ≠ 0 := by linarith
  simp [epsteinFun, Real.zero_rpow this]

/-- For real `(c, d) ≠ 0` and `a d − b c = 1`: the term is `Im((a w + b)/(c w + d))^s`. -/
theorem rpow_im_mobius (s : ℝ) {a b c d : ℝ} (h : a * d - b * c = 1) {w : ℂ} (hw : 0 < w.im) :
    (((a : ℂ) * w + b) / ((c : ℂ) * w + d)).im ^ s =
      w.im ^ s * ‖(c : ℂ) * w + d‖ ^ (-(2 * s)) := by
  rw [im_mobius h, Real.div_rpow hw.le (Complex.normSq_nonneg _), norm_rpow_neg_two_mul,
    Real.rpow_neg (Complex.normSq_nonneg _), div_eq_mul_inv]

theorem hasDerivAt_inv_sq_mobius (c d : ℝ) {w : ℂ} (hne : (c : ℂ) * w + d ≠ 0) :
    HasDerivAt (fun v : ℂ => 1 / ((c : ℂ) * v + d) ^ 2) (-2 * c / ((c : ℂ) * w + d) ^ 3) w := by
  have h2 : HasDerivAt (fun v : ℂ => (c : ℂ) * v + d) c w := by
    simpa using ((hasDerivAt_id w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h3 := (hasDerivAt_const w (1 : ℂ)).div (h2.pow 2) (pow_ne_zero 2 hne)
  refine h3.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **The derivatives of a term are bounded by the term**: `‖D T‖ ≤ (s/y) T` and
`‖D² T‖ ≤ (s (s + 1)/y²) T` on the upper half-plane. -/
theorem exists_epsteinFun_deriv {s : ℝ} (hs : 1 < s) (x : Fin 2 → ℤ) :
    ∃ D1 P R : ℂ → (ℂ →L[ℝ] ℝ), ∀ w : ℂ, 0 < w.im →
      HasFDerivAt (epsteinFun s x) (D1 w) w ∧
      HasFDerivAt (fun v => D1 v 1) (P w) w ∧
      HasFDerivAt (fun v => D1 v Complex.I) (R w) w ∧
      ‖D1 w‖ ≤ s / w.im * epsteinFun s x w ∧
      ‖P w‖ ≤ s * (s + 1) / w.im ^ 2 * epsteinFun s x w ∧
      ‖R w‖ ≤ s * (s + 1) / w.im ^ 2 * epsteinFun s x w := by
  by_cases hx : x = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun w hw => ?_⟩
    rw [hx, epsteinFun_zero (by linarith)]
    have h0 : ∀ t : ℝ, ‖(0 : ℂ →L[ℝ] ℝ)‖ ≤ t * (0 : ℝ) := fun t => by
      rw [norm_zero, mul_zero]
    exact ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _, hasFDerivAt_const _ _, h0 _, h0 _,
      h0 _⟩
  -- the Möbius map with bottom row `(c, d)`
  set c : ℝ := (x 0 : ℝ) with hc
  set d : ℝ := (x 1 : ℝ) with hd
  have hn : 0 < c ^ 2 + d ^ 2 := by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hx (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
    rcases hne with h0 | h1
    · have : 0 < c ^ 2 := by
        have : c ≠ 0 := by simpa [hc] using h0
        positivity
      positivity
    · have : 0 < d ^ 2 := by
        have : d ≠ 0 := by simpa [hd] using h1
        positivity
      positivity
  set a : ℝ := d / (c ^ 2 + d ^ 2) with ha
  set b : ℝ := -c / (c ^ 2 + d ^ 2) with hb
  have h : a * d - b * c = 1 := by
    rw [ha, hb]
    field_simp
    ring
  set g : ℂ → ℂ := fun v => ((a : ℂ) * v + b) / ((c : ℂ) * v + d) with hg
  set g' : ℂ → ℂ := fun v => 1 / ((c : ℂ) * v + d) ^ 2 with hg'
  set g'' : ℂ → ℂ := fun v => -2 * c / ((c : ℂ) * v + d) ^ 3 with hg''
  have hfun : ∀ w : ℂ, 0 < w.im → epsteinFun s x w = (g w).im ^ s := fun w hw => by
    rw [hg, rpow_im_mobius s h hw, epsteinFun, hc, hd]
    push_cast
    rfl
  refine ⟨rpowImD1 s g g', rpowImD2 s g g' g'' 1, rpowImD2 s g g' g'' Complex.I, fun w hw => ?_⟩
  have hne := mobius_denom_ne_zero h hw
  have hρ : 0 < ‖(c : ℂ) * w + d‖ := norm_pos_iff.mpr hne
  have hq : (g w).im = w.im / ‖(c : ℂ) * w + d‖ ^ 2 := by
    rw [hg, im_mobius h, Complex.normSq_eq_norm_sq]
  have hqpos : 0 < (g w).im := by
    rw [hq]
    positivity
  have hD : HasDerivAt g (g' w) w := hasDerivAt_mobius h hw
  have hD' : HasDerivAt g' (g'' w) w := hasDerivAt_inv_sq_mobius c d hne
  have hev : epsteinFun s x =ᶠ[𝓝 w] fun v => (g v).im ^ s :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
      fun v hv => hfun v hv
  have hng' : ‖g' w‖ = 1 / ‖(c : ℂ) * w + d‖ ^ 2 := by
    rw [hg', norm_div, norm_one, norm_pow]
  have hng'' : ‖g'' w‖ = 2 * |c| / ‖(c : ℂ) * w + d‖ ^ 3 := by
    rw [hg'', norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simp
  -- `|c| y ≤ |c w + d|`
  have hcy : |c| * w.im ≤ ‖(c : ℂ) * w + d‖ := by
    have := Complex.abs_im_le_norm ((c : ℂ) * w + d)
    simpa [abs_mul, abs_of_pos hw] using this
  set ρ : ℝ := ‖(c : ℂ) * w + d‖ with hρdef
  obtain ⟨T, hT⟩ : ∃ T : ℝ, (g w).im ^ s = T := ⟨_, rfl⟩
  have hTnn : 0 ≤ T := hT ▸ Real.rpow_nonneg hqpos.le _
  have hp1 : (g w).im ^ (s - 1) = T / (g w).im := by
    rw [← hT]
    exact Real.rpow_sub_one hqpos.ne' s
  have hp2 : (g w).im ^ (s - 2) = T / (g w).im ^ 2 := by
    rw [← hT, Real.rpow_sub hqpos, Real.rpow_two]
  have hs0 : |s| = s := abs_of_pos (by linarith)
  have hs1 : |s - 1| = s - 1 := abs_of_pos (by linarith)
  have hcρ : |c| / ρ ≤ 1 / w.im := by
    rw [div_le_div_iff₀ hρ hw]
    linarith
  have hbound : ∀ v : ℂ, ‖v‖ ≤ 1 →
      ‖rpowImD2 s g g' g'' v w‖ ≤ s * (s + 1) / w.im ^ 2 * T := fun v hv => by
    refine (norm_rpowImD2_le s g g' g'' hv hqpos).trans ?_
    rw [hp1, hp2, hng', hng'', hs0, hs1, hq]
    have e1 : s * (T / (w.im / ρ ^ 2)) * (2 * |c| / ρ ^ 3) =
        2 * s * T / w.im * (|c| / ρ) := by
      field_simp
    have e2 : s * (s - 1) * (T / (w.im / ρ ^ 2) ^ 2) * (1 / ρ ^ 2) ^ 2 =
        s * (s - 1) * T / w.im ^ 2 := by
      field_simp
    rw [e1, e2]
    have h3 : 2 * s * T / w.im * (|c| / ρ) ≤ 2 * s * T / w.im * (1 / w.im) :=
      mul_le_mul_of_nonneg_left hcρ (by positivity)
    have e3 : 2 * s * T / w.im * (1 / w.im) + s * (s - 1) * T / w.im ^ 2 =
        s * (s + 1) / w.im ^ 2 * T := by
      field_simp
      ring
    linarith
  rw [hfun w hw, hT]
  refine ⟨(hasFDerivAt_rpowIm s hD hqpos).congr_of_eventuallyEq hev,
    hasFDerivAt_rpowImD1 s 1 hD hD' hqpos, hasFDerivAt_rpowImD1 s Complex.I hD hD' hqpos, ?_,
    hbound 1 (by simp), hbound Complex.I (by simp)⟩
  refine (norm_rpowImD1_le s g g' hqpos).trans (le_of_eq ?_)
  rw [hp1, hng', hs0, hq]
  field_simp

/-- **Each term is an eigenfunction**: `y² Δ T = s (s − 1) T`. -/
theorem im_sq_mul_laplacian_epsteinFun {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℤ) {z : ℂ}
    (hz : 0 < z.im) :
    z.im ^ 2 * Δ (epsteinFun s x) z = s * (s - 1) * epsteinFun s x z := by
  by_cases hx : x = 0
  · rw [hx, epsteinFun_zero hs]
    have : Δ (0 : ℂ → ℝ) z = 0 := by
      rw [show (0 : ℂ → ℝ) = fun _ => (0 : ℝ) from rfl, laplacian_const]
      rfl
    simp [this]
  set c : ℝ := (x 0 : ℝ) with hc
  set d : ℝ := (x 1 : ℝ) with hd
  have hn : c ^ 2 + d ^ 2 ≠ 0 := by
    intro h0
    have h1 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have h2 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    refine hx (funext fun i => ?_)
    fin_cases i
    · simpa [hc] using h1
    · simpa [hd] using h2
  have h : d / (c ^ 2 + d ^ 2) * d - -c / (c ^ 2 + d ^ 2) * c = 1 := by
    field_simp
    ring
  have hfun : ∀ w : ℂ, 0 < w.im → epsteinFun s x w =
      ((((d / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * w + ((-c / (c ^ 2 + d ^ 2) : ℝ) : ℂ)) /
        ((c : ℂ) * w + d)).im ^ s := fun w hw => by
    rw [rpow_im_mobius s h hw, epsteinFun, hc, hd]
    push_cast
    rfl
  have hev : epsteinFun s x =ᶠ[𝓝 z] fun w =>
      ((((d / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * w + ((-c / (c ^ 2 + d ^ 2) : ℝ) : ℂ)) /
        ((c : ℂ) * w + d)).im ^ s :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun v hv => hfun v hv
  rw [(laplacian_congr_nhds hev).self_of_nhds, hfun z hz]
  exact im_sq_mul_laplacian_mobius_rpow s h hz

/-! ## The series -/

/-- **`y² Δ (∑ T) = s (s − 1) ∑ T`** for `s > 1`, for the sum over any family of distinct pairs
`(c, d)` (all pairs, or the coprime pairs). -/
theorem im_sq_mul_laplacian_tsum_epsteinFun_comp {s : ℝ} (hs : 1 < s) {ι : Type*}
    {e : ι → Fin 2 → ℤ} (he : Function.Injective e) {z : ℂ} (hz : 0 < z.im) :
    z.im ^ 2 * Δ (fun w : ℂ => ∑' i : ι, epsteinFun s (e i) w) z =
      s * (s - 1) * ∑' i : ι, epsteinFun s (e i) z := by
  choose D1 P R hD using fun x : Fin 2 → ℤ => exists_epsteinFun_deriv hs x
  -- the disc of radius `y/2` around `z`
  set δ : ℝ := z.im / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set U : Set ℂ := Metric.ball z δ with hU
  have him : ∀ w ∈ U, δ ≤ w.im ∧ w.im ≤ 2 * z.im ∧ |w.re| ≤ |z.re| + δ := fun w hw => by
    have h1 : ‖w - z‖ < δ := by simpa [hU, dist_eq_norm] using hw
    have h2 := Complex.abs_im_le_norm (w - z)
    have h3 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_im] at h2
    rw [Complex.sub_re] at h3
    have h4 := abs_le.mp (h2.trans h1.le)
    have h5 := abs_le.mp (h3.trans h1.le)
    refine ⟨by linarith, by linarith, ?_⟩
    have : |w.re| ≤ |w.re - z.re| + |z.re| := by
      have := abs_add_le (w.re - z.re) z.re
      simpa using this
    linarith [h3.trans h1.le]
  have hpos : ∀ w ∈ U, 0 < w.im := fun w hw => lt_of_lt_of_le hδpos (him w hw).1
  -- the bound on the terms over the disc
  set K : ℝ := (2 * z.im) ^ s * r ⟨⟨|z.re| + δ, δ⟩, hδpos⟩ ^ (-(2 * s)) with hK
  have hT : ∀ x : Fin 2 → ℤ, ∀ w ∈ U, epsteinFun s x w ≤ K * ‖x‖ ^ (-(2 * s)) := fun x w hw => by
    obtain ⟨h1, h2, h3⟩ := him w hw
    have hmem : (⟨w, hpos w hw⟩ : ℍ) ∈ verticalStrip (|z.re| + δ) δ := ⟨h3, h1⟩
    have hb := summand_bound_of_mem_verticalStrip (k := 2 * s) (by linarith) x hδpos hmem
    have hy : w.im ^ s ≤ (2 * z.im) ^ s :=
      Real.rpow_le_rpow (hpos w hw).le h2 (by linarith)
    calc epsteinFun s x w
        ≤ (2 * z.im) ^ s * (r ⟨⟨|z.re| + δ, δ⟩, hδpos⟩ ^ (-(2 * s)) * ‖x‖ ^ (-(2 * s))) :=
          mul_le_mul hy hb (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = K * ‖x‖ ^ (-(2 * s)) := by rw [hK, mul_assoc]
  have hK0 : 0 ≤ K := by
    have := r_pos (⟨⟨|z.re| + δ, δ⟩, hδpos⟩ : ℍ)
    positivity
  have hsum : Summable fun x : Fin 2 → ℤ => ‖x‖ ^ (-(2 * s)) :=
    summable_one_div_norm_rpow (by linarith : 2 < 2 * s)
  have hb1 : ∀ x : Fin 2 → ℤ, ∀ w ∈ U, ‖D1 x w‖ ≤ s / δ * (K * ‖x‖ ^ (-(2 * s))) :=
    fun x w hw => by
      have hw0 := hpos w hw
      refine (hD x w hw0).2.2.2.1.trans ?_
      have h1 : s / w.im ≤ s / δ := div_le_div_of_nonneg_left (by linarith) hδpos (him w hw).1
      exact mul_le_mul h1 (hT x w hw) (epsteinFun_nonneg s x hw0) (by positivity)
  have hb2 : ∀ (Q : ℂ → ℝ) (w : ℂ), w ∈ U → ∀ x : Fin 2 → ℤ,
      Q w ≤ s * (s + 1) / w.im ^ 2 * epsteinFun s x w →
      Q w ≤ s * (s + 1) / δ ^ 2 * (K * ‖x‖ ^ (-(2 * s))) := fun Q w hw x hQ => by
    have hw0 := hpos w hw
    refine hQ.trans ?_
    have h0 : 0 ≤ s * (s + 1) := by nlinarith
    have h1 : s * (s + 1) / w.im ^ 2 ≤ s * (s + 1) / δ ^ 2 :=
      div_le_div_of_nonneg_left h0 (by positivity)
        (pow_le_pow_left₀ hδpos.le (him w hw).1 2)
    exact mul_le_mul h1 (hT x w hw) (epsteinFun_nonneg s x hw0) (by positivity)
  have hzU : z ∈ U := Metric.mem_ball_self hδpos
  have hfz : Summable fun x : Fin 2 → ℤ => epsteinFun s x z :=
    summable_epsteinTerm hs ⟨z, hz⟩
  rw [laplacian_tsum (f := fun i w => epsteinFun s (e i) w) (D1 := fun i => D1 (e i))
    (P := fun i => P (e i)) (R := fun i => R (e i))
    Metric.isOpen_ball (convex_ball z δ).isPreconnected
    (((hsum.mul_left K).mul_left (s / δ)).comp_injective he)
    (((hsum.mul_left K).mul_left (s * (s + 1) / δ ^ 2)).comp_injective he)
    (fun i w hw => (hD (e i) w (hpos w hw)).1) (fun i w hw => (hD (e i) w (hpos w hw)).2.1)
    (fun i w hw => (hD (e i) w (hpos w hw)).2.2.1) (fun i => hb1 (e i))
    (fun i w hw => hb2 (fun v => ‖P (e i) v‖) w hw (e i) (hD (e i) w (hpos w hw)).2.2.2.2.1)
    (fun i w hw => hb2 (fun v => ‖R (e i) v‖) w hw (e i) (hD (e i) w (hpos w hw)).2.2.2.2.2)
    hzU (hfz.comp_injective he), ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun i => im_sq_mul_laplacian_epsteinFun (by linarith) (e i) hz

/-- **`y² Δ (∑ T) = s (s − 1) ∑ T`** for `s > 1`: the series of the terms is an eigenfunction of
the hyperbolic Laplacian. -/
theorem im_sq_mul_laplacian_tsum_epsteinFun {s : ℝ} (hs : 1 < s) {z : ℂ} (hz : 0 < z.im) :
    z.im ^ 2 * Δ (fun w : ℂ => ∑' x : Fin 2 → ℤ, epsteinFun s x w) z =
      s * (s - 1) * ∑' x : Fin 2 → ℤ, epsteinFun s x z :=
  im_sq_mul_laplacian_tsum_epsteinFun_comp hs (e := id) Function.injective_id hz

/-- **The real-analytic Eisenstein series is an eigenfunction of the hyperbolic Laplacian:
`y² Δ E*(·, s) = s (s − 1) E*(·, s)`** for `s > 1`. -/
theorem im_sq_mul_laplacian_realEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    z.im ^ 2 * Δ (fun w : ℂ => realEisenstein s (ofComplex w)) (z : ℂ) =
      s * (s - 1) * realEisenstein s z := by
  have hev : (fun w : ℂ => realEisenstein s (ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ => ∑' x : Fin 2 → ℤ, epsteinFun s x w :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos) fun w hw => by
        change realEisenstein s (ofComplex w) = _
        rw [ofComplex_apply_of_im_pos hw]
        rfl
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  exact im_sq_mul_laplacian_tsum_epsteinFun hs z.im_pos

end TauTrack
