module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Kronecker's limit formula, second piece: `log |η|` as a sum over the rows

For `z` in the upper half-plane and `q = e^{2πiz}`,

`log |η(z)| = −πy/12 − Σ_{c ≥ 1} (1/c)·Re Σ_{n ≥ 1} q^{cn}`.

The product `∏(1 − qⁿ)` becomes a sum of logarithms, and `−log(1 − w) = Σ_c w^c/c`. Swapping the two sums
turns "one factor `1 − qⁿ` for each `n`" into "one row `c` of the lattice for each `c`". The row `c`
contributes `Re Σ_n q^{cn}`, which is exactly what `hasSum_inv_sq_add_sq` (`KroneckerLimit/CotangentRow.lean`) produces
from the row `{cz + d}` at `s = 1`.

* `norm_qParam_24`: `|q^{1/24}| = e^{−πy/12}`.
* `log_norm_one_sub`: `log |1 − w| = −Σ_{c ≥ 1} Re(w^c)/c` for `|w| < 1`.
* `log_norm_tprod`: `log |∏(1 − q^{n+1})| = Σ log |1 − q^{n+1}|`.
* `log_norm_eta`: **`log |η(z)| = −πy/12 − Σ_{c ≥ 1} (1/c)·Re Σ_{n ≥ 1} (q^c)ⁿ`**.

S54 strand K, K1(b) (the unpublished plan of S54; construction sheet CS-K in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

theorem norm_qParam_24 (z : ℍ) :
    ‖Function.Periodic.qParam 24 (z : ℂ)‖ = Real.exp (-(π * z.im / 12)) := by
  rw [Function.Periodic.qParam, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

theorem log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    Real.log ‖1 - w‖ = -∑' c : ℕ, (w ^ (c + 1)).re / (c + 1) := by
  have h := Complex.hasSum_re (hasSum_taylorSeries_neg_log' hw)
  have hre : ∀ c : ℕ, (w ^ (c + 1) / (c + 1)).re = (w ^ (c + 1)).re / (c + 1) := by
    intro c
    have : ((c : ℂ) + 1) = (((c + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]
    push_cast
    ring
  simp_rw [hre] at h
  rw [h.tsum_eq, Complex.neg_re, Complex.log_re, neg_neg]

theorem log_norm_tprod (z : ℍ) :
    Real.log ‖∏' n : ℕ, (1 - eta_q n z)‖ = ∑' n : ℕ, Real.log ‖1 - eta_q n z‖ := by
  have hfn : ∀ n : ℕ, 1 - eta_q n z ≠ 0 := fun n ↦ one_sub_eta_q_ne_zero n z.im_pos
  have hs : Summable fun n : ℕ ↦ Complex.log (1 - eta_q n z) := by
    have h := Complex.summable_log_one_add_of_summable (f := fun n ↦ -eta_q n z)
      ((summable_eta_q z).of_norm)
    simpa [sub_eq_add_neg] using h
  rw [← cexp_tsum_eq_tprod hfn hs, Complex.norm_exp, Real.log_exp, Complex.re_tsum hs]
  simp [Complex.log_re]

theorem norm_eta_q_lt_one (z : ℍ) (n : ℕ) : ‖eta_q n z‖ < 1 := by
  have h : ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  rw [eta_q, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h (Nat.succ_ne_zero n)

/-- **`log |η|` as a sum over the rows**: `log |η(z)| = −πy/12 − Σ_{c ≥ 1} (1/c)·Re Σ_{n ≥ 1} (q^c)ⁿ`. -/
theorem log_norm_eta (z : ℍ) :
    Real.log ‖η z‖ = -(π * z.im / 12) -
      ∑' c : ℕ, (1 / (c + 1 : ℝ)) *
        (∑' n : ℕ, (Function.Periodic.qParam 1 (z : ℂ) ^ (c + 1)) ^ (n + 1)).re := by
  set q := Function.Periodic.qParam 1 (z : ℂ) with hq_def
  have hq : ‖q‖ < 1 := by
    simpa [hq_def, Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hηne : η (z : ℂ) ≠ 0 := eta_ne_zero z.im_pos
  have hprod_ne : ∏' n : ℕ, (1 - eta_q n z) ≠ 0 := eta_tprod_ne_zero z.im_pos
  rw [ModularForm.eta, norm_mul, Real.log_mul (by rw [norm_qParam_24]; exact (Real.exp_pos _).ne')
    (norm_ne_zero_iff.mpr hprod_ne), norm_qParam_24, Real.log_exp, log_norm_tprod]
  congr 1
  -- `Σ_n log |1 − q^{n+1}| = −Σ_n Σ_c Re(q^{(n+1)(c+1)})/(c+1)`, then swap.
  have hrow : ∀ n : ℕ, Real.log ‖1 - eta_q n z‖ =
      -∑' c : ℕ, (q ^ ((n + 1) * (c + 1))).re / (c + 1) := by
    intro n
    rw [log_norm_one_sub (norm_eta_q_lt_one z n)]
    simp [eta_q, hq_def, ← pow_mul]
  simp_rw [hrow, tsum_neg]
  -- summability of the double series
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hbound : ∀ p : ℕ × ℕ, ‖(q ^ ((p.1 + 1) * (p.2 + 1))).re / (p.2 + 1)‖ ≤ r ^ p.1 * r ^ p.2 := by
    rintro ⟨n, c⟩
    dsimp only
    have hc : (1 : ℝ) ≤ c + 1 := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < c + 1)]
    calc |(q ^ ((n + 1) * (c + 1))).re| / (c + 1) ≤ |(q ^ ((n + 1) * (c + 1))).re| :=
          div_le_self (abs_nonneg _) hc
      _ ≤ ‖q ^ ((n + 1) * (c + 1))‖ := Complex.abs_re_le_norm _
      _ = r ^ ((n + 1) * (c + 1)) := norm_pow _ _
      _ ≤ r ^ (n + c) := pow_le_pow_of_le_one hr0 hq.le (by nlinarith)
      _ = r ^ n * r ^ c := pow_add _ _ _
  have hgeo : Summable fun n : ℕ ↦ ‖r ^ n‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using
      summable_geometric_of_lt_one hr0 hq
  have hsum : Summable fun p : ℕ × ℕ ↦ (q ^ ((p.1 + 1) * (p.2 + 1))).re / (p.2 + 1) :=
    Summable.of_norm_bounded (summable_mul_of_summable_norm hgeo hgeo) hbound
  have hsum' : Summable (Function.uncurry fun (n c : ℕ) ↦
      (q ^ ((n + 1) * (c + 1))).re / ((c : ℝ) + 1)) := hsum
  rw [← Summable.tsum_comm hsum']
  congr 1
  apply tsum_congr; intro c
  have hqc : ‖q ^ (c + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hr0 hq (Nat.succ_ne_zero c)
  have hs : Summable fun n : ℕ ↦ (q ^ (c + 1)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hqc)
  rw [Complex.re_tsum hs, ← tsum_mul_left]
  apply tsum_congr; intro n
  rw [← pow_mul, mul_comm (c + 1) (n + 1)]
  ring

end TauTrack.KroneckerLimit
