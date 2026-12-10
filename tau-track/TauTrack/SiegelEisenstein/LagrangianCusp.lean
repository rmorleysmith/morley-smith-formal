module

public import TauTrack.SiegelEisenstein.LagrangianSpectral

/-!
# The Hecke kernels are cusp forms (S1–S2 of the spectral route)

`LagrangianSpectral` showed `K_{κ,n}(z, w) = Σ_{M prim, det M = n} L_M(z, w)^{−κ}` modular of
weight `κ` in each variable and absolutely convergent for `κ > 6`, `n = x² ≠ 0`. Here:

* **S1.** `differentiableOn_heckeKernel_left`, `differentiableOn_heckeKernel_right`: holomorphic in
  each variable on `ℍ`, from the polydisc majorant of the Plücker series carried to the fibre over
  `x` (`exists_local_bound`) and Mathlib's `Complex.differentiableOn_tsum_of_summable_norm`.
* **S2.** `tendsto_heckeKernel_atImInfty`: `K(z, w) → 0` as `Im z → ∞`. With `c = M₀₁w + M₀₀` and
  `s = |c|²`, `|L_M|² s = (s Re z + A)² + (s Im z + det M · Im w)²` (`normSq_pairM_mul`), whence
  `|L_M(z, w)| ≥ |c| Im z` (`norm_pairM_ge`) and, on `|Re z| ≤ ½`, `Im z ≥ 1`,
  `|L_M(i, w)| ≤ 2|L_M(z, w)|` (`norm_pairM_I_le`). Translating `z` into the strip (`K` is
  `1`-periodic) and applying Tannery's theorem (`tendsto_tsum_of_dominated_convergence`) gives the
  limit.
* `heckeCuspForm`: **`K_{κ,x²}(·, w) ∈ S_κ(SL(2, ℤ))`** for `κ > 6`, `x ≠ 0`, as a Mathlib
  `CuspForm 𝒮ℒ κ`.
* `heckeKernel_symm`: `K(z, w) = K(w, z)`, by `M ↦ !![M₁₁, M₀₁; M₁₀, M₀₀]`.
* `heckeKernel_twelve`: **`K_{12,x²}(z, w) = C_x Δ(z) Δ(w)`**, from `S₁₂ = ℂΔ`
  (Mathlib's `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`) and the symmetry.
* `heat_weight_ten`: **the corrected `τ²` coefficient of the weight-`10` Plücker series,
  `½∂_τ²E₁₀ − (1/10)∂_z∂_wE₁₀` at `τ = 0`, is `A Δ(z) Δ(w)`** for one constant `A`. The constant is
  `2·11·19·C₁₂/(ζ(10)ζ(18)) · L(Sym² Δ, 20)/(Δ, Δ)` by the spectral expansion
  (`scripts/numerics/hecke_kernel_spectral.py`), not yet in Lean.

The weight-`10` statement has the shape of the classical fact that the degree-2 cusp form `χ₁₀`
vanishes to order 2 along the diagonal with leading coefficient a multiple of `Δ(z)Δ(w)`; here it
is the Plücker series, not `χ₁₀`, and the vanishing of lower terms is not claimed.

## Status (29 Nov 2026)

Done: S1, S2, the bundled cusp form, symmetry, the weight-12 factorisation and the weight-10
corollary.

Open (route in the unpublished plan of S62, item (g⁗)): S3 the reproducing integral, S4 the unfolding into
`T_n` (CauchyDirichlet/Hecke.lean has `T_n` on `q`-series), S5 the eigenbasis expansion, S6 the
Möbius step and `Σ a(y²) y^{−s}` as a Bell-series identity (CauchyDirichlet/EigenSeries.lean,
Bell.lean). The constant `A` of `heat_weight_ten` needs S3–S6.
-/

@[expose] public section

open Matrix UpperHalfPlane Filter Topology Metric ModularForm
open scoped MatrixGroups

namespace TauTrack.Siegel

/-! ## S1: holomorphy -/

theorem heckeKernel_eq_fiber {κ : ℕ} {x : ℤ} (hx : x ≠ 0) (z w : ℂ) :
    heckeKernel κ (x ^ 2) z w =
      ∑' p : {p : pluckerSet 2 // qx p.1 = x}, Lfun p.1.1 z 0 w ^ (-(κ : ℤ)) := by
  rw [heckeKernel_eq, ← (fiberEquiv hx).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [fiberEquiv]
  rw [Lfun_heckeMp]
  rfl

/-- A summable majorant on a polydisc around `(z₀, w₀)`, with the terms nonvanishing there. -/
theorem exists_local_bound (z₀ w₀ : ℍ) {κ : ℕ} (hκ : 6 < κ) (x : ℤ) :
    ∃ r > 0, ∃ u : {p : pluckerSet 2 // qx p.1 = x} → ℝ, Summable u ∧
      ∀ p (z' w' : ℂ), ‖z' - (z₀ : ℂ)‖ < r → ‖w' - (w₀ : ℂ)‖ < r →
        Lfun p.1.1 z' 0 w' ≠ 0 ∧ ‖Lfun p.1.1 z' 0 w' ^ (-(κ : ℤ))‖ ≤ u p := by
  obtain ⟨r, hr, -, C, hC, hlow⟩ := exists_polydisc_bound z₀ w₀
  refine ⟨r, hr, fun p ↦ (C ^ κ)⁻¹ * ‖castv p.1.1‖ ^ (-(κ : ℝ)),
    (summable_bound hκ C).subtype _, fun p z' w' hz hw ↦ ?_⟩
  have hl := hlow p.1.1 p.1.2 z' 0 w' hz (by simpa using hr) hw
  have hN := castv_ne_zero p.1.2 (diagZ z₀ w₀)
  have hpos : 0 < C * ‖castv p.1.1‖ := mul_pos hC hN
  refine ⟨fun h ↦ by rw [h, norm_zero] at hl; linarith, ?_⟩
  show _ ≤ (C ^ κ)⁻¹ * ‖castv p.1.1‖ ^ (-(κ : ℝ))
  rw [norm_zpow, _root_.zpow_neg, zpow_natCast, Real.rpow_neg hN.le, Real.rpow_natCast, ← mul_inv,
    ← mul_pow]
  exact inv_anti₀ (pow_pos hpos κ) (pow_le_pow_left₀ hpos.le hl κ)

/-- **S1, first variable: `z ↦ K_{κ,x²}(z, w)` is holomorphic on `ℍ`.** -/
theorem differentiableOn_heckeKernel_left {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (w : ℍ) :
    DifferentiableOn ℂ (fun z ↦ heckeKernel κ (x ^ 2) z w) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  obtain ⟨r, hr, u, hu, hb⟩ := exists_local_bound (UpperHalfPlane.mk z₀ hz₀) w hκ x
  have hw0 : ‖(w : ℂ) - w‖ < r := by simpa using hr
  have hD : DifferentiableOn ℂ
      (fun z ↦ ∑' p : {p : pluckerSet 2 // qx p.1 = x}, Lfun p.1.1 z 0 w ^ (-(κ : ℤ)))
      (ball z₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun p z hz ↦ ((differentiable_Lfun_z p.1.1 0 w z).zpow
        (Or.inl (hb p z w (mem_ball_iff_norm.mp hz) hw0).1)).differentiableWithinAt)
      isOpen_ball (fun p z hz ↦ (hb p z w (mem_ball_iff_norm.mp hz) hw0).2)
  simp_rw [heckeKernel_eq_fiber hx]
  exact (hD.differentiableAt (ball_mem_nhds z₀ hr)).differentiableWithinAt

/-- **S1, second variable: `w ↦ K_{κ,x²}(z, w)` is holomorphic on `ℍ`.** -/
theorem differentiableOn_heckeKernel_right {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z : ℍ) :
    DifferentiableOn ℂ (fun w ↦ heckeKernel κ (x ^ 2) z w) {w : ℂ | 0 < w.im} := by
  intro w₀ hw₀
  obtain ⟨r, hr, u, hu, hb⟩ := exists_local_bound z (UpperHalfPlane.mk w₀ hw₀) hκ x
  have hz0 : ‖(z : ℂ) - z‖ < r := by simpa using hr
  have hD : DifferentiableOn ℂ
      (fun w ↦ ∑' p : {p : pluckerSet 2 // qx p.1 = x}, Lfun p.1.1 z 0 w ^ (-(κ : ℤ)))
      (ball w₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun p w hw ↦ ((differentiable_Lfun_w p.1.1 z 0 w).zpow
        (Or.inl (hb p z w hz0 (mem_ball_iff_norm.mp hw)).1)).differentiableWithinAt)
      isOpen_ball (fun p w hw ↦ (hb p z w hz0 (mem_ball_iff_norm.mp hw)).2)
  simp_rw [heckeKernel_eq_fiber hx]
  exact (hD.differentiableAt (ball_mem_nhds w₀ hr)).differentiableWithinAt

/-! ## S2: bounds at the cusp -/

/-- `L_M(z, w) conj(c) = s z + e conj(c)` with `c = M₀₁w + M₀₀`, `e = M₁₁w + M₁₀`, `s = |c|²`, and
`Im(e conj c) = det M · Im w`; in norms: -/
theorem normSq_pairM_mul (M : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) :
    Complex.normSq (pairM M z w) * Complex.normSq ((M 0 1 : ℂ) * w + M 0 0) =
      (Complex.normSq ((M 0 1 : ℂ) * w + M 0 0) * z.re +
          (((M 1 1 : ℂ) * w + M 1 0) * (starRingEnd ℂ) ((M 0 1 : ℂ) * w + M 0 0)).re) ^ 2 +
        (Complex.normSq ((M 0 1 : ℂ) * w + M 0 0) * z.im + (M.det : ℝ) * w.im) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [pairM, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.conj_re, Complex.conj_im]
  push_cast
  ring

theorem normSq_c_pos (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) (w : ℍ) :
    0 < Complex.normSq ((M 0 1 : ℂ) * w + M 0 0) := by
  refine Complex.normSq_pos.mpr fun h ↦ hdet ?_
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  rcases him with h0 | h0
  · rw [h0] at hre; simp at hre
    rw [Matrix.det_fin_two, h0, hre]; ring
  · exact absurd h0 (ne_of_gt w.im_pos)

/-- **Lower bound**: `|L_M(z, w)| ≥ |M₀₁w + M₀₀| Im z` when `det M > 0`. -/
theorem norm_pairM_ge (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det) (z w : ℍ) :
    ‖(M 0 1 : ℂ) * w + M 0 0‖ * z.im ≤ ‖pairM M z w‖ := by
  have hs := normSq_c_pos M hdet.ne' w
  have hid := normSq_pairM_mul M z w
  set s := Complex.normSq ((M 0 1 : ℂ) * w + M 0 0)
  have hB : 0 ≤ (M.det : ℝ) * (w : ℂ).im := mul_nonneg (by exact_mod_cast hdet.le) w.im_pos.le
  have hy := z.im_pos
  have hsy : (s * (z : ℂ).im) ^ 2 ≤ (s * (z : ℂ).im + (M.det : ℝ) * (w : ℂ).im) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hs.le (le_of_lt z.im_pos)) (le_add_of_nonneg_right hB) 2
  have h1 : s * (s * (z : ℂ).im ^ 2) ≤ Complex.normSq (pairM M z w) * s := by
    rw [hid]
    nlinarith [sq_nonneg (s * (z:ℂ).re + (((M 1 1 : ℂ) * w + M 1 0) *
      (starRingEnd ℂ) ((M 0 1 : ℂ) * w + M 0 0)).re)]
  have h2 : s * (z : ℂ).im ^ 2 ≤ Complex.normSq (pairM M z w) := by
    rw [mul_comm _ s] at h1; exact le_of_mul_le_mul_left h1 hs
  have : (‖(M 0 1 : ℂ) * w + M 0 0‖ * z.im) ^ 2 ≤ ‖pairM M z w‖ ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; simpa using h2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp this

/-- **Comparison with `i`**: on `|Re z| ≤ ½`, `Im z ≥ 1`, `|L_M(i, w)| ≤ 2 |L_M(z, w)|`. -/
theorem norm_pairM_I_le (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det) (w : ℍ) (z : ℂ)
    (hx : |z.re| ≤ 1 / 2) (hy : 1 ≤ z.im) :
    ‖pairM M Complex.I w‖ ≤ 2 * ‖pairM M z w‖ := by
  have hs := normSq_c_pos M hdet.ne' w
  have hz := normSq_pairM_mul M z w
  have hI := normSq_pairM_mul M Complex.I w
  set s := Complex.normSq ((M 0 1 : ℂ) * w + M 0 0)
  set A := (((M 1 1 : ℂ) * w + M 1 0) * (starRingEnd ℂ) ((M 0 1 : ℂ) * w + M 0 0)).re
  set B := (M.det : ℝ) * (w : ℂ).im
  have hB : 0 ≤ B := mul_nonneg (by exact_mod_cast hdet.le) w.im_pos.le
  simp only [Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one] at hI
  have h1 : (s + B) ^ 2 ≤ (s * z.im + B) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  have h2 : A ^ 2 ≤ 2 * (s * z.re + A) ^ 2 + 2 * (s * z.re) ^ 2 := by
    nlinarith [sq_nonneg (s * z.re + A + s * z.re)]
  have hx2 : z.re ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have h3 : (s * z.re) ^ 2 ≤ s ^ 2 / 4 := by
    rw [mul_pow]; nlinarith [sq_nonneg s]
  have h4 : s ^ 2 ≤ (s + B) ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
  have key : Complex.normSq (pairM M Complex.I w) * s ≤ 4 * Complex.normSq (pairM M z w) * s := by
    rw [mul_assoc, hz, hI]; nlinarith
  have key' : Complex.normSq (pairM M Complex.I w) ≤ 4 * Complex.normSq (pairM M z w) :=
    le_of_mul_le_mul_right key hs
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key'
  have : ‖pairM M Complex.I w‖ ^ 2 ≤ (2 * ‖pairM M z w‖) ^ 2 := by rw [mul_pow]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this

/-- `K` is `1`-periodic in `z`. -/
theorem heckeKernel_T_zpow (κ : ℕ) (n m : ℤ) (z : ℍ) (w : ℂ) :
    heckeKernel κ n ((ModularGroup.T ^ m • z : ℍ) : ℂ) w = heckeKernel κ n z w := by
  rw [heckeKernel_smul_left]; simp [ModularGroup.coe_T_zpow]

/-- **S2: `K_{κ,x²}(z, w) → 0` as `Im z → ∞`.** Translate `z` into the strip `|Re z| ≤ ½`; there
every term is at most `2^κ |L_M(i, w)|^{−κ}` (summable) and at most `(|M₀₁w + M₀₀| Im z)^{−κ}`
(tending to `0`), and dominated convergence for series (Tannery) applies. -/
theorem tendsto_heckeKernel_atImInfty {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (w : ℍ) :
    Tendsto (fun z : ℍ ↦ heckeKernel κ (x ^ 2) z w) atImInfty (𝓝 0) := by
  have hdet : ∀ M : primMats (x ^ 2), 0 < M.1.det := fun M ↦ by
    rw [M.2.1]; exact lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
  set red : ℍ → ℍ := fun z ↦ ModularGroup.T ^ (-round z.re) • z
  have hred : ∀ z : ℍ, heckeKernel κ (x ^ 2) z w =
      ∑' M : primMats (x ^ 2), pairM M.1 (red z) w ^ (-(κ : ℤ)) := fun z ↦ by
    rw [← heckeKernel_eq, heckeKernel_T_zpow]
  have hre : ∀ z : ℍ, |((red z : ℍ) : ℂ).re| ≤ 1 / 2 := fun z ↦ by
    simp only [red, ModularGroup.coe_T_zpow_smul_eq, Complex.add_re, Complex.intCast_re]
    push_cast
    rw [← sub_eq_add_neg]; exact abs_sub_round z.re
  have him : ∀ z : ℍ, (red z).im = z.im := fun z ↦ by
    show ((red z : ℍ) : ℂ).im = (z : ℂ).im
    simp only [red, ModularGroup.coe_T_zpow_smul_eq, Complex.add_im, Complex.intCast_im, add_zero]
  have hev : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun z hz ↦ hz⟩
  have hc : ∀ M : primMats (x ^ 2), 0 < ‖(M.1 0 1 : ℂ) * w + M.1 0 0‖ := fun M ↦
    norm_pos_iff.mpr (Complex.normSq_pos.mp (normSq_c_pos M.1 (hdet M).ne' w))
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atImInfty)
    (f := fun (z : ℍ) (M : primMats (x ^ 2)) ↦ pairM M.1 (red z) w ^ (-(κ : ℤ)))
    (g := fun _ ↦ (0 : ℂ))
    (bound := fun M ↦ 2 ^ κ * ‖pairM M.1 Complex.I w ^ (-(κ : ℤ))‖)
    ((summable_heckeKernel hκ hx UpperHalfPlane.I w).mul_left _) (fun M ↦ ?_) ?_
  · have e : (fun z : ℍ ↦ heckeKernel κ (x ^ 2) z w) =
        fun z ↦ ∑' M : primMats (x ^ 2), pairM M.1 (red z) w ^ (-(κ : ℤ)) := funext hred
    rw [e]; simpa only [tsum_zero] using key
  · have hlim : Tendsto (fun z : ℍ ↦ (‖(M.1 0 1 : ℂ) * w + M.1 0 0‖ * z.im) ^ (-(κ : ℤ)))
        atImInfty (𝓝 0) :=
      (tendsto_zpow_atTop_zero (by omega)).comp (Tendsto.const_mul_atTop (hc M) tendsto_comap)
    refine squeeze_zero_norm' (Eventually.of_forall fun z ↦ ?_) hlim
    have hl := norm_pairM_ge M.1 (hdet M) (red z) w
    rw [him] at hl
    rw [norm_zpow, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos (mul_pos (hc M) z.im_pos) κ) (pow_le_pow_left₀ (by positivity) hl κ)
  · filter_upwards [hev] with z hz M
    have h := norm_pairM_I_le M.1 (hdet M) w (red z) (hre z) (by rw [← him] at hz; exact hz)
    have hb := norm_pairM_ge M.1 (hdet M) UpperHalfPlane.I w
    simp only [UpperHalfPlane.coe_I, UpperHalfPlane.I_im, mul_one] at hb
    have hb0 : 0 < ‖pairM M.1 Complex.I w‖ := lt_of_lt_of_le (hc M) hb
    rw [norm_zpow, norm_zpow, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    calc (‖pairM M.1 (red z) w‖ ^ κ)⁻¹ ≤ ((‖pairM M.1 Complex.I w‖ / 2) ^ κ)⁻¹ :=
          inv_anti₀ (pow_pos (by positivity) κ) (pow_le_pow_left₀ (by positivity) (by linarith) κ)
      _ = 2 ^ κ * (‖pairM M.1 Complex.I w‖ ^ κ)⁻¹ := by
          rw [div_pow]; field_simp

/-! ## The kernel as a cusp form of level one -/

/-- The kernel in `z`, as a function on `ℍ`. -/
noncomputable def heckeKernelFun (κ : ℕ) (n : ℤ) (w : ℍ) : ℍ → ℂ := fun z ↦ heckeKernel κ n z w

theorem heckeKernelFun_slash (κ : ℕ) (n : ℤ) (w : ℍ) (A : SL(2, ℤ)) :
    heckeKernelFun κ n w ∣[(κ : ℤ)] A = heckeKernelFun κ n w := by
  funext z
  rw [slash_action_eq'_iff]
  simp only [heckeKernelFun]
  rw [heckeKernel_smul_left, zpow_natCast]

/-- **`K_{κ,x²}(·, w)` is a cusp form of weight `κ` and level one**, for `κ > 6`, `x ≠ 0`. -/
noncomputable def heckeCuspForm {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (w : ℍ) :
    CuspForm 𝒮ℒ (κ : ℤ) where
  toFun := heckeKernelFun κ (x ^ 2) w
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact heckeKernelFun_slash κ _ w A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (differentiableOn_heckeKernel_left hκ hx w).congr fun z hz ↦ ?_
    simp [heckeKernelFun, ofComplex_apply_of_im_pos hz]
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [heckeKernelFun_slash]
    exact tendsto_heckeKernel_atImInfty hκ hx w

theorem heckeCuspForm_apply {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    heckeCuspForm hκ hx w z = heckeKernel κ (x ^ 2) z w := rfl

/-! ## Symmetry, and weight twelve -/

/-- The swap `M ↦ !![M₁₁, M₀₁; M₁₀, M₀₀]` exchanges the two variables of `L_M`. -/
def swapMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![M 1 1, M 0 1; M 1 0, M 0 0]

theorem swapMat_swapMat (M : Matrix (Fin 2) (Fin 2) ℤ) : swapMat (swapMat M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem swapMat_mem {n : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M.det = n ∧ IsPrimMat M) :
    (swapMat M).det = n ∧ IsPrimMat (swapMat M) := by
  refine ⟨by rw [← h.1, swapMat, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring, fun p hp hd ↦ ?_⟩
  simp only [swapMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at hd
  exact h.2 p hp ⟨hd.2.2.2, hd.2.1, hd.2.2.1, hd.1⟩

/-- The swap as a permutation of the primitive matrices of determinant `n`. -/
def swapEquiv (n : ℤ) : primMats n ≃ primMats n where
  toFun M := ⟨swapMat M.1, swapMat_mem M.2⟩
  invFun M := ⟨swapMat M.1, swapMat_mem M.2⟩
  left_inv M := Subtype.ext (swapMat_swapMat M.1)
  right_inv M := Subtype.ext (swapMat_swapMat M.1)

theorem pairM_swapMat (M : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) :
    pairM (swapMat M) z w = pairM M w z := by
  simp [pairM, swapMat]; ring

/-- **`K_{κ,n}` is symmetric**: `K(z, w) = K(w, z)`. -/
theorem heckeKernel_symm (κ : ℕ) (n : ℤ) (z w : ℂ) : heckeKernel κ n z w = heckeKernel κ n w z := by
  rw [heckeKernel_eq, heckeKernel_eq, ← (swapEquiv n).tsum_eq]
  exact tsum_congr fun M ↦ by rw [show ((swapEquiv n) M).1 = swapMat M.1 from rfl, pairM_swapMat]

/-- **At weight twelve the kernel is a multiple of `Δ ⊗ Δ`**: `K_{12,x²}(z, w) = C Δ(z) Δ(w)`. A
cusp form in each variable, symmetric, and `S₁₂ = ℂΔ` (Mathlib). -/
theorem heckeKernel_twelve {x : ℤ} (hx : x ≠ 0) :
    ∃ C : ℂ, ∀ z w : ℍ, heckeKernel 12 (x ^ 2) z w =
      C * ModularForm.discriminant z * ModularForm.discriminant w := by
  have h := fun w : ℍ ↦
    CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeCuspForm (by norm_num) hx w)
  choose c hc using h
  have hK : ∀ z w : ℍ, heckeKernel 12 (x ^ 2) z w = c w * ModularForm.discriminant z := by
    intro z w
    have := congrArg (fun F : CuspForm 𝒮ℒ 12 ↦ F z) (hc w)
    have e : heckeKernel 12 (x ^ 2) z w = heckeCuspForm (κ := 12) (by norm_num) hx w z := rfl
    rw [e]; simpa [CuspForm.coe_discriminant] using this.symm
  have hI := ModularForm.discriminant_ne_zero UpperHalfPlane.I
  refine ⟨c UpperHalfPlane.I / ModularForm.discriminant UpperHalfPlane.I, fun z w ↦ ?_⟩
  have h1 := hK UpperHalfPlane.I w
  rw [heckeKernel_symm, hK] at h1
  rw [hK]
  field_simp
  linear_combination (-(ModularForm.discriminant z)) * h1

/-- **The corrected `τ²` coefficient of the weight-`10` Plücker series is a constant multiple of
`Δ(z) Δ(w)`.** The constant is `heat_weight_ten_symSq` (`SiegelEisenstein/HeckeKernelTwelve.lean`):
`ζ(10)ζ(18)·A = 19π/(2⁸⟨Δ, Δ⟩)·L(Sym² Δ, 20)`. -/
theorem heat_weight_ten :
    ∃ A : ℂ, ∀ z w : ℍ,
      deriv (deriv (fun τ ↦ holPl 10 z τ w)) 0 / 2 -
          (1 / 10) * deriv (fun z' ↦ deriv (fun w' ↦ holPl 10 z' 0 w') w) z =
        A * (ModularForm.discriminant z * ModularForm.discriminant w) := by
  have hC := fun x : {x : ℤ // x ≠ 0} ↦ heckeKernel_twelve x.2
  choose C hC using hC
  let a : ℤ → ℂ := fun x ↦ if hx : x = 0 then 0 else
    ((10 : ℕ) + 1 : ℂ) * (2 * (10 : ℕ) - 1) * (x : ℂ) ^ 2 * C ⟨x, hx⟩
  have hterm : ∀ (z w : ℍ) (x : ℤ),
      ((10 : ℕ) + 1 : ℂ) * (2 * (10 : ℕ) - 1) * (x : ℂ) ^ 2 * heckeKernel (10 + 2) (x ^ 2) z w =
        a x * (ModularForm.discriminant z * ModularForm.discriminant w) := by
    intro z w x
    by_cases hx : x = 0
    · simp [a, hx]
    · simp only [a, hx, dite_false]
      rw [show (10 + 2 : ℕ) = 12 from rfl, hC ⟨x, hx⟩ z w]; ring
  have hs : ∀ z w : ℍ, HasSum (fun x ↦ a x * (ModularForm.discriminant z *
      ModularForm.discriminant w)) _ := fun z w ↦ by
    have := hasSum_heat_kernel (k := 10) (by norm_num) z w
    simp only [hterm] at this
    exact this
  have hD : ModularForm.discriminant UpperHalfPlane.I * ModularForm.discriminant UpperHalfPlane.I
      ≠ 0 := mul_ne_zero (ModularForm.discriminant_ne_zero _) (ModularForm.discriminant_ne_zero _)
  have ha : Summable a := (summable_mul_right_iff hD).mp (hs UpperHalfPlane.I UpperHalfPlane.I).summable
  refine ⟨∑' x, a x, fun z w ↦ ?_⟩
  push_cast at hs ⊢
  exact (hs z w).unique (ha.hasSum.mul_right _)

end TauTrack.Siegel
