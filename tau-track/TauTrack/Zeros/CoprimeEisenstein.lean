module

public import TauTrack.Zeros.EisensteinLaplace
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# The Eisenstein series over coprime pairs

`E*(z, s)` is the sum of `y^s/|c z + d|^{2s}` over all pairs `(c, d)`. The sum over the coprime
pairs,

  `E(z, s) = ∑_{gcd(c, d) = 1} y^s / |c z + d|^{2s}` (`coprimeEisenstein`),

is the Eisenstein series in the usual sense: its terms are `Im(γ z)^s`, one for each bottom row
`(c, d)` of a matrix `γ ∈ SL(2, ℤ)` (`epsteinTerm_bottomRow`), so it is `2 ∑_{γ ∈ Γ_∞ \ Γ}
Im(γ z)^s`.

* `realEisenstein_eq_tsum_mul_coprimeEisenstein`, `realEisenstein_eq_riemannZeta_mul`:
  **`E*(z, s) = ζ(2s) E(z, s)`** for `s > 1`. Proof: sort the pairs by their greatest common
  divisor `n`; the pairs with gcd `n` are `n` times the coprime pairs, and the term is homogeneous
  of degree `−2s`.
* `coprimeEisenstein_smul`: `E(γ z, s) = E(z, s)` for `γ ∈ SL(2, ℤ)`.
* `im_sq_mul_laplacian_coprimeEisenstein`: **`y² Δ E(·, s) = s (s − 1) E(·, s)`**.

The sorting of the pairs by their greatest common divisor is Mathlib's `gammaSetDivGcdSigmaEquiv`.

Batch S22(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open InnerProductSpace Laplacian UpperHalfPlane EisensteinSeries Matrix
open scoped MatrixGroups

namespace TauTrack

/-- **The Eisenstein series over coprime pairs**, `E(z, s) = ∑_{gcd(c, d) = 1} y^s/|c z + d|^{2s}`. -/
noncomputable def coprimeEisenstein (s : ℝ) (z : ℍ) : ℝ :=
  ∑' x : gammaSet 1 1 0, epsteinTerm s z x

/-- The term is homogeneous of degree `−2s` in `(c, d)`. -/
theorem epsteinTerm_nsmul (s : ℝ) (z : ℍ) (n : ℕ) (x : Fin 2 → ℤ) :
    epsteinTerm s z (n • x) = (n : ℝ) ^ (-(2 * s)) * epsteinTerm s z x := by
  unfold epsteinTerm
  have e : (((n • x) 0 : ℤ) : ℂ) * (z : ℂ) + (((n • x) 1 : ℤ) : ℂ) =
      (n : ℂ) * ((x 0 : ℂ) * z + x 1) := by
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_natCast, Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _)]
  ring

/-- The term of the bottom row of `γ ∈ SL(2, ℤ)` is `Im(γ z)^s`. -/
theorem epsteinTerm_bottomRow (s : ℝ) (γ : SL(2, ℤ)) (z : ℍ) :
    epsteinTerm s z (γ.1 1) = (γ • z).im ^ s := by
  rw [ModularGroup.im_smul_eq_div_normSq, Real.div_rpow z.im_pos.le (Complex.normSq_nonneg _),
    epsteinTerm, norm_rpow_neg_two_mul, Real.rpow_neg (Complex.normSq_nonneg _), div_eq_mul_inv]
  rfl

/-- **`E*(z, s) = (∑ n^{−2s}) E(z, s)`**: sort the pairs by their greatest common divisor. -/
theorem realEisenstein_eq_tsum_mul_coprimeEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    realEisenstein s z = (∑' n : ℕ, (n : ℝ) ^ (-(2 * s))) * coprimeEisenstein s z := by
  have hsum := summable_epsteinTerm hs z
  have hne : -(2 * s) ≠ 0 := by linarith
  have hsumm : Summable fun v : Σ r : ℕ, gammaSet 1 r 0 => epsteinTerm s z v.2 :=
    (gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hsum).congr fun v => by simp
  unfold realEisenstein
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
  simp_rw [gammaSetDivGcdSigmaEquiv_symm_eq]
  rw [hsumm.tsum_sigma, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : ∀ v : gammaSet 1 0 0, epsteinTerm s z v = 0 := fun v => by
      have hv : (v : Fin 2 → ℤ) = 0 := by
        have h := v.2.2
        rw [Int.gcd_eq_zero_iff] at h
        funext i
        fin_cases i
        · exact h.1
        · exact h.2
      rw [hv]
      simp [epsteinTerm, Real.zero_rpow hne]
    simp [h0, Real.zero_rpow hne]
  · have : NeZero n := ⟨hn⟩
    rw [coprimeEisenstein,
      ← (gammaSetDivGcdEquiv n).tsum_eq (fun v : gammaSet 1 1 0 => epsteinTerm s z v),
      ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [gammaSetDivGcdEquiv_eq, ← epsteinTerm_nsmul, ← gammaSet_eq_gcd_mul_divIntMap v.2]

theorem tsum_natCast_rpow_pos {t : ℝ} (ht : 1 < t) : 0 < ∑' n : ℕ, (n : ℝ) ^ (-t) :=
  (Real.summable_nat_rpow.mpr (by linarith)).tsum_pos (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    1 (by simp)

theorem tsum_natCast_rpow_eq_riemannZeta {t : ℝ} (ht : 1 < t) :
    ((∑' n : ℕ, (n : ℝ) ^ (-t) : ℝ) : ℂ) = riemannZeta t := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht), Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg, one_div,
    Complex.ofReal_natCast]

/-- **`E*(z, s) = ζ(2s) E(z, s)`** for `s > 1`. -/
theorem realEisenstein_eq_riemannZeta_mul {s : ℝ} (hs : 1 < s) (z : ℍ) :
    (realEisenstein s z : ℂ) = riemannZeta (2 * s) * coprimeEisenstein s z := by
  rw [realEisenstein_eq_tsum_mul_coprimeEisenstein hs, Complex.ofReal_mul,
    tsum_natCast_rpow_eq_riemannZeta (by linarith : 1 < 2 * s)]
  push_cast
  rfl

/-- **`E(γ z, s) = E(z, s)` for `γ ∈ SL(2, ℤ)`.** -/
theorem coprimeEisenstein_smul {s : ℝ} (hs : 1 < s) (γ : SL(2, ℤ)) (z : ℍ) :
    coprimeEisenstein s (γ • z) = coprimeEisenstein s z := by
  have h := realEisenstein_smul s γ z
  rw [realEisenstein_eq_tsum_mul_coprimeEisenstein hs,
    realEisenstein_eq_tsum_mul_coprimeEisenstein hs] at h
  exact mul_left_cancel₀ (tsum_natCast_rpow_pos (by linarith : 1 < 2 * s)).ne' h

/-- **The Eisenstein series is an eigenfunction of the hyperbolic Laplacian:
`y² Δ E(·, s) = s (s − 1) E(·, s)`** for `s > 1`. -/
theorem im_sq_mul_laplacian_coprimeEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    z.im ^ 2 * Δ (fun w : ℂ => coprimeEisenstein s (ofComplex w)) (z : ℂ) =
      s * (s - 1) * coprimeEisenstein s z := by
  have hev : (fun w : ℂ => coprimeEisenstein s (ofComplex w)) =ᶠ[nhds (z : ℂ)]
      fun w : ℂ => ∑' x : gammaSet 1 1 0, epsteinFun s x w :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos) fun w hw => by
        change coprimeEisenstein s (ofComplex w) = _
        rw [ofComplex_apply_of_im_pos hw]
        rfl
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  exact im_sq_mul_laplacian_tsum_epsteinFun_comp hs (e := fun x : gammaSet 1 1 0 => (x : Fin 2 → ℤ))
    Subtype.val_injective z.im_pos

end TauTrack
