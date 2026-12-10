module

public import TauTrack.KroneckerLimit.CotangentRow
public import TauTrack.KroneckerLimit.EtaRows

/-!
# Kronecker's limit formula, third piece: the rows of the torus at `s = 1` add up to `log |η|`

For `z = x + iy` in the upper half-plane the lattice `ℤ + ℤz` of the torus `ℂ/(ℤ + ℤz)` splits into
rows `{cz + d : d ∈ ℤ}`. At `s = 1` the row `c ≥ 1` of the Epstein zeta function is
`y·Σ_d 1/|cz + d|²`. Its smooth average, the integral over `d`, is `π/c`. This file proves that the
excesses over the averages add up to Dedekind's eta:

`Σ_{c ≥ 1} (y·Σ_d 1/|cz + d|² − π/c) = −2π·log|η(z)| − π²y/6`,

equivalently `= −2π log|q^{−1/24} η(z)|`. Before the limit is taken, the sum over `c` diverges like `π·Σ 1/c`
only because each row has been compared with its average: the excesses are exponentially small.

* `rowPoint z c`: the point `(c + 1)z`.
* `hasSum_row`: **`y·Σ_d 1/|(c + 1)z + d|² = (π/(c + 1))(1 + 2·Re Σ_{n ≥ 1} q^{(c+1)n})`**.
* `tsum_row_excess`: **`Σ_{c ≥ 1}(y·Σ_d 1/|cz + d|² − π/c) = −2π log|η(z)| − π²y/6`**.

S54 strand K, steps 5–6 of CS-K (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

/-- The point `(c + 1)z` of the upper half-plane. -/
noncomputable def rowPoint (z : ℍ) (c : ℕ) : ℍ :=
  ⟨((c : ℂ) + 1) * z, by
    have : (((c : ℂ) + 1) * z).im = ((c : ℝ) + 1) * z.im := by simp
    rw [this]; exact mul_pos (by positivity) z.im_pos⟩

theorem rowPoint_re (z : ℍ) (c : ℕ) : (rowPoint z c).re = ((c : ℝ) + 1) * z.re := by
  show (((c : ℂ) + 1) * (z : ℂ)).re = _
  simp

theorem rowPoint_im (z : ℍ) (c : ℕ) : (rowPoint z c).im = ((c : ℝ) + 1) * z.im := by
  show (((c : ℂ) + 1) * (z : ℂ)).im = _
  simp

theorem norm_sq_row (z : ℍ) (c : ℕ) (d : ℤ) :
    ‖((c : ℂ) + 1) * z + d‖ ^ 2 = (((-d : ℤ) : ℝ) - (rowPoint z c).re) ^ 2 + (rowPoint z c).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, rowPoint_re, rowPoint_im]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  push_cast
  simp
  ring

theorem cexp_rowPoint (z : ℍ) (c : ℕ) :
    cexp (2 * π * Complex.I * (rowPoint z c : ℂ)) =
      Function.Periodic.qParam 1 (z : ℂ) ^ (c + 1) := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  simp [rowPoint]
  ring

/-- **The row `c + 1` at `s = 1`.** -/
theorem hasSum_row (z : ℍ) (c : ℕ) :
    HasSum (fun d : ℤ ↦ z.im / ‖((c : ℂ) + 1) * z + d‖ ^ 2)
      (π / (c + 1) * (1 + 2 * (∑' n : ℕ,
        (Function.Periodic.qParam 1 (z : ℂ) ^ (c + 1)) ^ (n + 1)).re)) := by
  have h := (hasSum_inv_sq_add_sq (rowPoint z c)).mul_left z.im
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  have hc : (0 : ℝ) < c + 1 := by positivity
  have hy := z.im_pos
  convert h using 1
  · funext d
    simp only [Function.comp_apply, Equiv.neg_apply, rowTerm, norm_sq_row z c d]
    ring
  · rw [rowPoint_im, cexp_rowPoint]
    field_simp

/-- **The rows add up to eta**: `Σ_{c ≥ 1}(y·Σ_d 1/|cz + d|² − π/c) = −2π log|η(z)| − π²y/6`. -/
theorem tsum_row_excess (z : ℍ) :
    ∑' c : ℕ, ((∑' d : ℤ, z.im / ‖((c : ℂ) + 1) * z + d‖ ^ 2) - π / (c + 1)) =
      -2 * π * Real.log ‖η (z : ℂ)‖ - π ^ 2 * z.im / 6 := by
  have hrow : ∀ c : ℕ, (∑' d : ℤ, z.im / ‖((c : ℂ) + 1) * z + d‖ ^ 2) - π / (c + 1) =
      2 * π * ((1 / (c + 1 : ℝ)) *
        (∑' n : ℕ, (Function.Periodic.qParam 1 (z : ℂ) ^ (c + 1)) ^ (n + 1)).re) := by
    intro c
    rw [(hasSum_row z c).tsum_eq]
    have hc : (0 : ℝ) < c + 1 := by positivity
    field_simp
    ring
  rw [tsum_congr hrow, tsum_mul_left, log_norm_eta]
  ring

end TauTrack.KroneckerLimit
