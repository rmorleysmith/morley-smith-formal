module

public import TauTrack.Zeros.Eisenstein
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.NumberTheory.ModularForms.Petersson
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Tactic

/-!
# The hyperbolic Laplacian and the potential `log(y^{k/2} |f|)`

`Δ` is Mathlib's Laplacian `∂²/∂x² + ∂²/∂y²` on `ℂ`. The hyperbolic Laplacian of the upper
half-plane is `y² Δ`.

## Functions of `y = Im z`

* `laplacian_comp_im`: `Δ (g ∘ Im) = g'' ∘ Im`.
* `laplacian_log_im`: `Δ (log y) = −1/y²`, so `y² Δ (log y) = −1`.
* `im_sq_mul_laplacian_im_rpow`: **`y² Δ (y^s) = s (s − 1) y^s`**: `y^s` is an eigenfunction of
  the hyperbolic Laplacian. (The real-analytic Eisenstein series is the sum of `Im(γ z)^s` over
  cosets; that it is an eigenfunction with the same eigenvalue is proved in `Zeros/EisensteinLaplace.lean`.)

## The potential

For `f` holomorphic and a real number `k`, put `u = (k/2) log y + log |f| = log(y^{k/2} |f|)`
(`potential`).

* `laplacian_potential`: **`Δ u = −(k/2)/y²` wherever `f ≠ 0`**. Proof: `log |f|` is harmonic
  off the zeros of `f` (Mathlib, `AnalyticAt.harmonicAt_log_norm`), and `Δ log y = −1/y²`.
* `im_sq_mul_laplacian_potential`: for `f` holomorphic on `ℍ`: `y² Δ u = −k/2` off the zeros.
* `sq_norm_mul_im_zpow_smul`, `potential_smul`: for `f` of weight `k` for a group `Γ`,
  **`|f|² y^k` and `u` are `Γ`-invariant**.
* `im_sq_mul_laplacian_potential_E₄`, `…_E₆`: for `E₄` the value is `−2` off the orbit of `ρ`,
  for `E₆` it is `−3` off the orbit of `i`.

So `u` is a function on the orbifold `Γ \ ℍ` whose hyperbolic Laplacian is the constant `−k/2`
away from the zeros of `f`: a uniform background fixed by the weight. At a zero of order `m`,
`u` behaves like `m log |z − a|`, a point source; this local statement and the resulting count
(Gauss's law, which is the valence formula) are not proved here.

Batch S20(c), S21(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane InnerProductSpace Laplacian ModularForm EisensteinSeries
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauTrack

/-! ## Functions of the imaginary part -/

/-- **The Laplacian of a function of `Im z`** is the second derivative: `Δ (g ∘ Im) = g'' ∘ Im`. -/
theorem laplacian_comp_im {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0)) {z : ℂ}
    (hz : 0 < z.im) : Δ (fun w : ℂ => g w.im) z = iteratedDeriv 2 g z.im := by
  have hU : IsOpen (Complex.imCLM ⁻¹' Set.Ioi (0 : ℝ)) :=
    isOpen_Ioi.preimage Complex.imCLM.continuous
  have hzU : z ∈ Complex.imCLM ⁻¹' Set.Ioi (0 : ℝ) := hz
  have key : iteratedFDeriv ℝ 2 (g ∘ Complex.imCLM) z =
      (iteratedFDeriv ℝ 2 g z.im).compContinuousLinearMap fun _ => Complex.imCLM := by
    have h1 := Complex.imCLM.iteratedFDerivWithin_comp_right hg isOpen_Ioi.uniqueDiffOn
      hU.uniqueDiffOn (x := z) hz (i := 2) le_rfl
    rw [iteratedFDerivWithin_of_isOpen 2 hU hzU,
      iteratedFDerivWithin_of_isOpen 2 isOpen_Ioi (show Complex.imCLM z ∈ Set.Ioi (0 : ℝ) from hz)]
      at h1
    exact h1
  have e : (fun w : ℂ => g w.im) = g ∘ Complex.imCLM := rfl
  rw [e, laplacian_eq_iteratedFDeriv_complexPlane]
  beta_reduce
  rw [key]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two]

theorem iteratedDeriv_two_log (y : ℝ) : iteratedDeriv 2 Real.log y = -(y ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
  change deriv (fun x : ℝ => x⁻¹) y = _
  rw [deriv_inv']

theorem iteratedDeriv_two_rpow (s y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => x ^ s) y = s * (s - 1) * y ^ (s - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_rpow_const', deriv_const_mul_field,
    Real.deriv_rpow_const]
  ring_nf

/-- `Δ (log y) = −1/y²`. -/
theorem laplacian_log_im {z : ℂ} (hz : 0 < z.im) :
    Δ (fun w : ℂ => Real.log w.im) z = -(z.im ^ 2)⁻¹ := by
  rw [laplacian_comp_im (Real.contDiffOn_log.mono fun x hx => ne_of_gt hx) hz,
    iteratedDeriv_two_log]

/-- `Δ (y^s) = s (s − 1) y^{s−2}`. -/
theorem laplacian_im_rpow (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Δ (fun w : ℂ => w.im ^ s) z = s * (s - 1) * z.im ^ (s - 2) := by
  have hg : ContDiffOn ℝ 2 (fun x : ℝ => x ^ s) (Set.Ioi 0) := fun x hx =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  rw [laplacian_comp_im hg hz, iteratedDeriv_two_rpow]

/-- **`y^s` is an eigenfunction of the hyperbolic Laplacian `y² Δ`, with eigenvalue
`s (s − 1)`.** -/
theorem im_sq_mul_laplacian_im_rpow (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im ^ 2 * Δ (fun w : ℂ => w.im ^ s) z = s * (s - 1) * z.im ^ s := by
  rw [laplacian_im_rpow s hz]
  have h : z.im ^ 2 * z.im ^ (s - 2) = z.im ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hz]
    congr 1
    push_cast
    ring
  linear_combination s * (s - 1) * h

/-! ## The potential -/

/-- The potential `u = (k/2) log y + log |f| = log(y^{k/2} |f|)`. -/
noncomputable def potential (k : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℝ :=
  k / 2 * Real.log w.im + Real.log ‖f w‖

/-- **`Δ u = −(k/2)/y²` wherever `f ≠ 0`.** -/
theorem laplacian_potential (k : ℝ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hz : 0 < z.im) :
    Δ (potential k f) z = -(k / 2) * (z.im ^ 2)⁻¹ := by
  have h1 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log w.im) z :=
    (Real.contDiffAt_log.mpr (ne_of_gt hz)).comp z Complex.imCLM.contDiff.contDiffAt
  have h1' : ContDiffAt ℝ 2 ((k / 2) • fun w : ℂ => Real.log w.im) z :=
    show ContDiffAt ℝ 2 (fun w : ℂ => (k / 2) • Real.log w.im) z from h1.const_smul _
  have h2 := hf.harmonicAt_log_norm hfz
  have e : potential k f = ((k / 2) • fun w : ℂ => Real.log w.im) + (Real.log ‖f ·‖) := by
    funext w
    simp [potential]
  rw [e, h1'.laplacian_add h2.1, laplacian_smul _ h1, laplacian_log_im hz, h2.2.self_of_nhds]
  simp

/-- For `f` holomorphic on the upper half-plane: **`y² Δ u = −k/2` off the zeros of `f`.** -/
theorem im_sq_mul_laplacian_potential (k : ℝ) {f : ℍ → ℂ} (hf : MDiff f) {τ : ℍ}
    (hτ : f τ ≠ 0) :
    τ.im ^ 2 * Δ (potential k (f ∘ ofComplex)) (τ : ℂ) = -(k / 2) := by
  have ha : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ) := analyticAt_comp_ofComplex hf τ.im_pos
  have hne : (f ∘ ofComplex) (τ : ℂ) ≠ 0 := by
    simpa [Function.comp_apply, ofComplex_apply] using hτ
  have hy : (0 : ℝ) < τ.im := τ.im_pos
  rw [laplacian_potential k ha hne τ.im_pos]
  change τ.im ^ 2 * (-(k / 2) * (τ.im ^ 2)⁻¹) = -(k / 2)
  field_simp

/-! ## Invariance -/

theorem norm_petersson_self (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    ‖petersson k f f τ‖ = ‖f τ‖ ^ 2 * τ.im ^ k := by
  have hy : (0 : ℝ) < τ.im := τ.im_pos
  rw [petersson, norm_mul, norm_mul, RCLike.norm_conj, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg hy.le]
  ring

variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)}

/-- **`|f|² y^k` is `Γ`-invariant** for `f` of weight `k`. -/
theorem sq_norm_mul_im_zpow_smul [Γ.HasDetPlusMinusOne] [SlashInvariantFormClass F Γ k] (f : F)
    {g : GL (Fin 2) ℝ} (hg : g ∈ Γ) (τ : ℍ) :
    ‖f (g • τ)‖ ^ 2 * (g • τ).im ^ k = ‖f τ‖ ^ 2 * τ.im ^ k := by
  rw [← norm_petersson_self, ← norm_petersson_self]
  exact SlashInvariantFormClass.norm_petersson_smul hg

/-- **The potential is `Γ`-invariant** (at points where `f ≠ 0`). -/
theorem potential_smul [Γ.HasDetPlusMinusOne] [SlashInvariantFormClass F Γ k] (f : F)
    {g : GL (Fin 2) ℝ} (hg : g ∈ Γ) {τ : ℍ} (hτ : f τ ≠ 0) :
    potential k (⇑f ∘ ofComplex) ((g • τ : ℍ) : ℂ) = potential k (⇑f ∘ ofComplex) (τ : ℂ) := by
  have H := sq_norm_mul_im_zpow_smul f hg τ
  have hy : (0 : ℝ) < τ.im := τ.im_pos
  have hy' : (0 : ℝ) < (g • τ).im := (g • τ).im_pos
  have hn : 0 < ‖f τ‖ := norm_pos_iff.mpr hτ
  have hpos : 0 < ‖f τ‖ ^ 2 * τ.im ^ k := mul_pos (pow_pos hn 2) (zpow_pos hy k)
  have hn' : 0 < ‖f (g • τ)‖ := by
    rcases (norm_nonneg (f (g • τ))).lt_or_eq with h | h
    · exact h
    · rw [← h] at H
      simp at H
      rcases H with H | H
      · exact absurd H hτ
      · exact absurd H (zpow_pos hy k).ne'
  have L := congrArg Real.log H
  rw [Real.log_mul (pow_pos hn' 2).ne' (zpow_pos hy' k).ne',
    Real.log_mul (pow_pos hn 2).ne' (zpow_pos hy k).ne', Real.log_pow, Real.log_pow,
    Real.log_zpow, Real.log_zpow] at L
  simp only [potential, Function.comp_apply, ofComplex_apply, UpperHalfPlane.coe_im]
  push_cast at L
  linarith

/-! ## `E₄` and `E₆` -/

/-- For `E₄`: `y² Δ u = −2` off the orbit of `ρ`. -/
theorem im_sq_mul_laplacian_potential_E₄ {τ : ℍ} (h : ¬ ∃ γ : SL(2, ℤ), γ • ρ = τ) :
    τ.im ^ 2 * Δ (potential 4 (⇑E₄ ∘ ofComplex)) (τ : ℂ) = -2 := by
  have h1 : τ.im ^ 2 * Δ (potential 4 (⇑E₄ ∘ ofComplex)) (τ : ℂ) = -((4 : ℝ) / 2) :=
    im_sq_mul_laplacian_potential 4 E₄.holo' (fun h0 => h ((E₄_eq_zero_iff τ).mp h0))
  rw [h1]
  norm_num

/-- For `E₆`: `y² Δ u = −3` off the orbit of `i`. -/
theorem im_sq_mul_laplacian_potential_E₆ {τ : ℍ} (h : ¬ ∃ γ : SL(2, ℤ), γ • (I : ℍ) = τ) :
    τ.im ^ 2 * Δ (potential 6 (⇑E₆ ∘ ofComplex)) (τ : ℂ) = -3 := by
  have h1 : τ.im ^ 2 * Δ (potential 6 (⇑E₆ ∘ ofComplex)) (τ : ℂ) = -((6 : ℝ) / 2) :=
    im_sq_mul_laplacian_potential 6 E₆.holo' (fun h0 => h ((E₆_eq_zero_iff τ).mp h0))
  rw [h1]
  norm_num

end TauTrack
