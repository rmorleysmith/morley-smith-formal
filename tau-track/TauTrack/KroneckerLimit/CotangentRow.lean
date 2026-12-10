module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp

/-!
# Kronecker's limit formula, first piece: one row of the lattice at `s = 1`

For a point `z = u + ia` of the upper half-plane, one row `{cz + d : d ∈ ℤ}` of the lattice `ℤ + ℤz`
(with `c = 1`) contributes to the Epstein zeta function at `s = 1`

`Σ_d 1/|z − d|² = Σ_d 1/((d − u)² + a²) = (π/a)·(1 + 2·Re Σ_{n ≥ 1} qⁿ)`,   `q = e^{2πiz}`.

This is the imaginary part of Euler's partial fractions `π cot(πx) = Σ_d 1/(x + d)` at `x = −z`, and
Mathlib's `q`-expansion of `π cot(πz)`. The `1` is the integral `∫ dt/((t − u)² + a²) = π/a`. The rest,
`(2π/a)·Re Σ qⁿ`, decays like `e^{−2πa}`. Summed over the rows `c ≥ 1` it becomes `log |∏(1 − qⁿ)|`,
the eta side of the limit formula.

* `summable_inv_sq_add_sq`: the terms are summable over `ℤ`.
* `im_inv_neg_add_intCast`: `Im(1/(−z + d)) = a/((d − u)² + a²)`.
* `hasSum_inv_sq_add_sq`: **`Σ_{d ∈ ℤ} 1/((d − u)² + a²) = (π/a)(1 + 2·Re Σ_{n ≥ 1} qⁿ)`**.

S54 strand K, K1(a) (the unpublished plan of S54; construction sheet CS-K in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open UpperHalfPlane
open Complex hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

/-- The row term `1/((d − u)² + a²)` with `u = Re z`, `a = Im z`. -/
noncomputable def rowTerm (z : ℍ) (d : ℤ) : ℝ := 1 / (((d : ℝ) - z.re) ^ 2 + z.im ^ 2)

theorem rowTerm_pos (z : ℍ) (d : ℤ) : 0 < rowTerm z d := by
  unfold rowTerm
  have := z.im_pos
  positivity

theorem summable_inv_sq_add_sq (z : ℍ) : Summable (rowTerm z) := by
  have hg : Summable (fun n : ℤ ↦ 1 / |(n : ℝ) + -z.re| ^ (2 : ℝ)) :=
    (Real.summable_one_div_int_add_rpow (-z.re) 2).mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {d : ℤ | (d : ℝ) = z.re}.Finite := by
    refine Set.Subsingleton.finite ?_
    intro d₁ h₁ d₂ h₂
    exact_mod_cast h₁.trans h₂.symm
  filter_upwards [hfin.compl_mem_cofinite] with d hd
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hd
  have hne : (d : ℝ) - z.re ≠ 0 := sub_ne_zero.mpr hd
  rw [Real.norm_eq_abs, abs_of_pos (rowTerm_pos z d), rowTerm, ← sub_eq_add_neg,
    Real.rpow_two, sq_abs]
  apply one_div_le_one_div_of_le (by positivity)
  have := z.im_pos
  nlinarith [sq_nonneg z.im]

theorem im_inv_neg_add_intCast (z : ℍ) (d : ℤ) :
    (1 / (-(z : ℂ) + d)).im = z.im * rowTerm z d := by
  have hn : Complex.normSq (-(z : ℂ) + d) = ((d : ℝ) - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Complex.add_im, Complex.neg_im,
      Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  have hi : (-(z : ℂ) + d).im = -z.im := by simp
  rw [one_div, Complex.inv_im, hn, hi, rowTerm]
  ring

/-- `cot` is odd. -/
theorem cot_neg' (w : ℂ) : Complex.cot (-w) = -Complex.cot w := by
  simp [Complex.cot, Complex.cos_neg, Complex.sin_neg, div_neg]

/-- **One row at `s = 1`**: `Σ_{d ∈ ℤ} 1/((d − u)² + a²) = (π/a)(1 + 2·Re Σ_{n ≥ 1} qⁿ)`. -/
theorem hasSum_inv_sq_add_sq (z : ℍ) :
    HasSum (rowTerm z)
      (π / z.im * (1 + 2 * (∑' n : ℕ, cexp (2 * π * Complex.I * z) ^ (n + 1)).re)) := by
  have hz : -(z : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    exact z.im_pos.ne' (by linarith)
  -- Euler's partial fractions at `x = −z`, imaginary parts.
  have hcot := cot_series_rep hz
  have hS := summable_inv_sq_add_sq z
  have hpn : Summable (fun n : ℕ+ ↦ (1 / (-(z : ℂ) - n) + 1 / (-(z : ℂ) + n))) := by
    have h := (summable_cotTerm hz)
    exact (summable_pnat_iff_summable_succ (f := fun n : ℕ ↦
      (1 / (-(z : ℂ) - n) + 1 / (-(z : ℂ) + n)))).mpr (by simpa [cotTerm] using h)
  have him := congrArg Complex.im hcot
  rw [Complex.add_im, Complex.im_tsum hpn] at him
  have hterm : ∀ n : ℕ+, (1 / (-(z : ℂ) - n) + 1 / (-(z : ℂ) + n)).im =
      z.im * (rowTerm z n + rowTerm z (-n)) := by
    intro n
    rw [Complex.add_im, mul_add, ← im_inv_neg_add_intCast z n, ← im_inv_neg_add_intCast z (-n)]
    push_cast
    ring_nf
  simp_rw [hterm] at him
  have h0 : (1 / -(z : ℂ)).im = z.im * rowTerm z 0 := by
    simpa using im_inv_neg_add_intCast z 0
  rw [h0, tsum_mul_left, ← mul_add] at him
  have hinj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : ℤ)) := fun a b h ↦ by
    simpa using h
  have hinj' : Function.Injective (fun n : ℕ+ ↦ -((n : ℕ) : ℤ)) := fun a b h ↦ by
    simpa using h
  have hsplit : ∑' d : ℤ, rowTerm z d = rowTerm z 0 + ∑' n : ℕ+, (rowTerm z n + rowTerm z (-n)) := by
    have h1 : Summable fun n : ℕ+ ↦ rowTerm z n := hS.comp_injective hinj
    have h2 : Summable fun n : ℕ+ ↦ rowTerm z (-n) := hS.comp_injective hinj'
    rw [tsum_int_eq_zero_add_tsum_pnat hS, add_assoc, ← h1.tsum_add h2]
  -- the cotangent side
  have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hgeo : Summable (fun n : ℕ ↦ cexp (2 * π * Complex.I * z) ^ n) :=
    summable_geometric_of_norm_lt_one hq
  have hcotz := pi_mul_cot_pi_q_exp z
  have hneg : (π : ℂ) * Complex.cot (π * -(z : ℂ)) = -((π : ℂ) * Complex.cot (π * z)) := by
    rw [mul_neg, cot_neg', mul_neg]
  rw [hneg, hcotz, hgeo.tsum_eq_zero_add] at him
  simp only [pow_zero] at him
  have hre : ∀ w : ℂ, (-((π : ℂ) * Complex.I - 2 * π * Complex.I * (1 + w))).im = π + 2 * π * w.re := by
    intro w
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [hre] at him
  have hpos := z.im_pos
  refine (hS.hasSum_iff.mpr ?_)
  rw [hsplit]
  field_simp
  linarith [him]

end TauTrack.KroneckerLimit
