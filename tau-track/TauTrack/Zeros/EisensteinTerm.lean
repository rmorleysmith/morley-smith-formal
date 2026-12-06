module

public import TauTrack.Zeros.Potential
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Tactic

/-!
# `Im(γ z)^s` is an eigenfunction of the hyperbolic Laplacian

The real-analytic Eisenstein series is `E(z, s) = ∑ Im(γ z)^s`, the sum over
`γ ∈ Γ_∞ \ SL(2, ℤ)`, that is `∑_{(c, d) coprime} y^s / |c z + d|^{2s}`.

* `norm_gradient_im_sq`: for `g` holomorphic, `|∇ Im g|² = |g'|²`.
* `laplacian_im_rpow_comp`: for `g` holomorphic with `Im g > 0`,
  **`Δ (Im g)^s = s (s − 1) (Im g)^{s−2} |g'|²`**. Proof: `Im g` is harmonic, so the chain rule
  `Δ (F ∘ q) = F''(q) |∇q|² + F'(q) Δq` (TauCeti's `ContDiffAt.laplacian_comp`) leaves only the
  first term.
* `im_mobius`, `hasDerivAt_mobius`: for real `a, b, c, d` with `a d − b c = 1`,
  `Im((a z + b)/(c z + d)) = y / |c z + d|²` and the derivative is `1/(c z + d)²`.
* `im_sq_mul_laplacian_mobius_rpow`: **`y² Δ (Im(γ z)^s) = s (s − 1) Im(γ z)^s`** for
  `γ ∈ SL(2, ℝ)`. So every term of the Eisenstein series is an eigenfunction of the hyperbolic
  Laplacian `y² Δ` with the same eigenvalue `s (s − 1)`.

The convergence of the series for `s > 1` is in `RealEisenstein.lean`; that it may be
differentiated term by term, hence that `E(z, s)` itself is an eigenfunction, is in
`EisensteinLaplace.lean`.

Batch S22(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open InnerProductSpace Laplacian Complex Gradient

namespace TauTrack

/-- For `g` holomorphic at `z`: `|∇ (Im g)|² = |g'|²`. -/
theorem norm_gradient_im_sq {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    ‖∇ (fun w : ℂ => (g w).im) z‖ ^ 2 = ‖deriv g z‖ ^ 2 := by
  set q : ℂ → ℝ := fun w => (g w).im with hq
  have h1 : HasFDerivAt g ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv g z)).restrictScalars ℝ) z := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt q (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv g z)).restrictScalars ℝ)) z := Complex.imCLM.hasFDerivAt.comp z h1
  have hd : DifferentiableAt ℝ q z := h2.differentiableAt
  have e1 : fderiv ℝ q z 1 = (deriv g z).im := by
    rw [h2.fderiv]
    simp
  have eI : fderiv ℝ q z Complex.I = (deriv g z).re := by
    rw [h2.fderiv]
    simp
  have hgrad : ⟪∇ q z, ∇ q z⟫_ℝ =
      fderiv ℝ q z 1 * fderiv ℝ q z 1 + fderiv ℝ q z Complex.I * fderiv ℝ q z Complex.I := by
    rw [← orthonormalBasisOneI.sum_inner_mul_inner (∇ q z) (∇ q z)]
    simp only [Fin.sum_univ_two]
    simp_rw [real_inner_comm (∇ q z), inner_gradient_left]
    simp [orthonormalBasisOneI]
  rw [← real_inner_self_eq_norm_sq, hgrad, e1, eI, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

theorem deriv_deriv_rpow (s y : ℝ) :
    deriv (deriv fun x : ℝ => x ^ s) y = s * (s - 1) * y ^ (s - 2) := by
  have := iteratedDeriv_two_rpow s y
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at this

/-- **`Δ (Im g)^s = s (s − 1) (Im g)^{s−2} |g'|²`** for `g` holomorphic with `Im g > 0`. -/
theorem laplacian_im_rpow_comp (s : ℝ) {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hz : 0 < (g z).im) :
    Δ (fun w : ℂ => (g w).im ^ s) z = s * (s - 1) * (g z).im ^ (s - 2) * ‖deriv g z‖ ^ 2 := by
  have hh := hg.harmonicAt_im
  have hq : ContDiffAt ℝ 2 (fun w : ℂ => (g w).im) z := hh.1
  have hF : ContDiffAt ℝ 2 (fun x : ℝ => x ^ s) ((fun w : ℂ => (g w).im) z) :=
    Real.contDiffAt_rpow_const_of_ne (ne_of_gt hz)
  have key := ContDiffAt.laplacian_comp (F := fun x : ℝ => x ^ s)
    (q := fun w : ℂ => (g w).im) (x := z) hF hq
  have e : (fun x : ℝ => x ^ s) ∘ (fun w : ℂ => (g w).im) = fun w : ℂ => (g w).im ^ s := rfl
  rw [e] at key
  rw [key, hh.2.self_of_nhds, norm_gradient_im_sq hg.differentiableAt, deriv_deriv_rpow]
  simp

/-! ## Möbius maps -/

theorem mobius_denom_ne_zero {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  rcases him with hc | hy
  · rw [hc] at hre h
    simp at hre
    rw [hre] at h
    simp at h
  · exact absurd hy (ne_of_gt hz)

/-- `Im((a z + b)/(c z + d)) = y / |c z + d|²` when `a d − b c = 1`. -/
theorem im_mobius {a b c d : ℝ} (h : a * d - b * c = 1) (z : ℂ) :
    (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im = z.im / Complex.normSq ((c : ℂ) * z + d) := by
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, zero_mul, add_zero, sub_zero]
  linear_combination z.im * h

theorem hasDerivAt_mobius {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d))
      (1 / ((c : ℂ) * z + d) ^ 2) z := by
  have hne := mobius_denom_ne_zero h hz
  have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h3 := h1.div h2 hne
  convert h3 using 1
  have hc : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast h
  field_simp
  linear_combination -hc

theorem analyticAt_mobius {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) z :=
  ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) (mobius_denom_ne_zero h hz)

/-- **`y² Δ (Im(γ z)^s) = s (s − 1) Im(γ z)^s`** for `γ = (a b; c d) ∈ SL(2, ℝ)`: each term of
the real-analytic Eisenstein series is an eigenfunction of the hyperbolic Laplacian. -/
theorem im_sq_mul_laplacian_mobius_rpow (s : ℝ) {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ}
    (hz : 0 < z.im) :
    z.im ^ 2 * Δ (fun w : ℂ => (((a : ℂ) * w + b) / ((c : ℂ) * w + d)).im ^ s) z =
      s * (s - 1) * (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im ^ s := by
  have hne := mobius_denom_ne_zero h hz
  have hN : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hne
  have hq' := im_mobius h z
  have hqpos : 0 < (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im := by
    rw [hq']
    exact div_pos hz hN
  have hd : ‖deriv (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) z‖ ^ 2 =
      ((((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im / z.im) ^ 2 := by
    rw [(hasDerivAt_mobius h hz).deriv, norm_div, norm_one, norm_pow, hq',
      ← Complex.normSq_eq_norm_sq]
    field_simp
  have key := laplacian_im_rpow_comp s (analyticAt_mobius h hz) hqpos
  beta_reduce at key
  rw [key, hd]
  generalize (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im = q at hqpos ⊢
  have hpow : q ^ (s - 2) * q ^ 2 = q ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hqpos]
    congr 1
    push_cast
    ring
  have hy : z.im ≠ 0 := ne_of_gt hz
  have e : z.im ^ 2 * (s * (s - 1) * q ^ (s - 2) * (q / z.im) ^ 2) =
      s * (s - 1) * (q ^ (s - 2) * q ^ 2) := by
    field_simp
  rw [e, hpow]

end TauTrack
