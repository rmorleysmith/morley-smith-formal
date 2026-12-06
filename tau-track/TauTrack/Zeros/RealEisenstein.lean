module

public import TauTrack.Zeros.EisensteinTerm
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.Tactic

/-!
# The real-analytic Eisenstein series

For real `s` and `z` in the upper half-plane,

  `E*(z, s) = ∑_{(c, d) ∈ ℤ²} y^s / |c z + d|^{2s}`

(`realEisenstein`; the term with `(c, d) = (0, 0)` is `0` by the convention `0^{−2s} = 0`). This
is the sum over all pairs; the sum over coprime pairs differs from it by the factor `ζ(2s)`.

* `summable_epsteinTerm`: **the series converges for `s > 1`**, by Mathlib's bound
  `|c z + d|^{−k} ≤ r(z)^{−k} ‖(c, d)‖^{−k}` (`EisensteinSeries.summand_bound`) and the convergence
  of `∑ ‖(c, d)‖^{−k}` for `k > 2` (`EisensteinSeries.summable_one_div_norm_rpow`).
* `epsteinTerm_smul`: the term of `(c, d)` at `γ z` is the term of `(c, d) γ` at `z`.
* `realEisenstein_smul`: **`E*(γ z, s) = E*(z, s)` for `γ ∈ SL(2, ℤ)`**.
* `realEisenstein_I`: **`E*(i, s) = ∑ (c² + d²)^{−s}`**, the Epstein zeta function of the square
  lattice (the Gaussian integers).
* `realEisenstein_ρ`: **`E*(ρ, s) = (√3/2)^s ∑ (c² − c d + d²)^{−s}`**, the Epstein zeta function
  of the hexagonal lattice (the Eisenstein integers).

Each term is an eigenfunction of the hyperbolic Laplacian with eigenvalue `s (s − 1)`
(`EisensteinTerm.lean`). `E*(i, s) = 4 ζ(s) L(s, χ₋₄)` is in `TwoSquares.lean` and
`E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)` in `EisensteinLattice.lean`. That the series can be
differentiated term by term, so that `E*(·, s)` itself is an eigenfunction, is in
`EisensteinLaplace.lean`; the sum over coprime pairs is in `CoprimeEisenstein.lean`. The
continuation to complex `s` and the functional equation `s ↔ 1 − s` are in `EisensteinFE.lean`.

Batch S22(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Matrix
open scoped MatrixGroups

namespace TauTrack

/-- The term `y^s / |c z + d|^{2s}` of the real-analytic Eisenstein series. -/
noncomputable def epsteinTerm (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) : ℝ :=
  z.im ^ s * ‖(x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)‖ ^ (-(2 * s))

/-- **The real-analytic Eisenstein series** `E*(z, s) = ∑_{(c, d)} y^s / |c z + d|^{2s}`. -/
noncomputable def realEisenstein (s : ℝ) (z : ℍ) : ℝ := ∑' x : Fin 2 → ℤ, epsteinTerm s z x

theorem epsteinTerm_nonneg (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) : 0 ≤ epsteinTerm s z x :=
  mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **The series converges for `s > 1`.** -/
theorem summable_epsteinTerm {s : ℝ} (hs : 1 < s) (z : ℍ) : Summable (epsteinTerm s z) := by
  have h1 : Summable fun x : Fin 2 → ℤ =>
      z.im ^ s * ((r z) ^ (-(2 * s)) * ‖x‖ ^ (-(2 * s))) :=
    ((summable_one_div_norm_rpow (by linarith : 2 < 2 * s)).mul_left _).mul_left _
  refine Summable.of_nonneg_of_le (epsteinTerm_nonneg s z) (fun x => ?_) h1
  exact mul_le_mul_of_nonneg_left (summand_bound z (by linarith) x)
    (Real.rpow_nonneg z.im_pos.le _)

theorem hasSum_realEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    HasSum (epsteinTerm s z) (realEisenstein s z) :=
  (summable_epsteinTerm hs z).hasSum

/-- Right multiplication by `γ ∈ SL(2, ℤ)` as a bijection of `ℤ²`. -/
def vecMulSLEquiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun x := x ᵥ* γ.1
  invFun x := x ᵥ* (γ⁻¹).1
  left_inv x := by
    have h : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    change (x ᵥ* γ.1) ᵥ* (γ⁻¹).1 = x
    rw [vecMul_vecMul, h, vecMul_one]
  right_inv x := by
    have h : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    change (x ᵥ* (γ⁻¹).1) ᵥ* γ.1 = x
    rw [vecMul_vecMul, h, vecMul_one]

/-- The term of `(c, d)` at `γ z` is the term of `(c, d) γ` at `z`. -/
theorem epsteinTerm_smul (s : ℝ) (γ : SL(2, ℤ)) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s (γ • z) x = epsteinTerm s z (x ᵥ* γ.1) := by
  have h := eisSummand_SL2_apply 1 x γ z
  simp only [eisSummand, _root_.zpow_neg_one, zpow_one] at h
  have hδ : 0 < ‖denom γ z‖ := norm_pos_iff.mpr (denom_ne_zero γ z)
  have hn := congrArg norm h
  rw [norm_inv, norm_mul, norm_inv] at hn
  -- `A = B / δ`
  have hAB : ‖(x 0 : ℂ) * ((γ • z : ℍ) : ℂ) + (x 1 : ℂ)‖ =
      ‖((x ᵥ* γ.1) 0 : ℂ) * (z : ℂ) + ((x ᵥ* γ.1) 1 : ℂ)‖ / ‖denom γ z‖ := by
    have := congrArg (fun t : ℝ => t⁻¹) hn
    simp only [inv_inv, mul_inv] at this
    rw [this]
    ring
  have him : (γ • z).im = z.im / ‖denom γ z‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  unfold epsteinTerm
  rw [hAB, him, Real.div_rpow z.im_pos.le (sq_nonneg _), Real.div_rpow (norm_nonneg _) hδ.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.rpow_neg hδ.le]
  have hpos : 0 < ‖denom γ z‖ ^ (2 * s) := Real.rpow_pos_of_pos hδ _
  have e : ((2 : ℕ) : ℝ) * s = 2 * s := by norm_num
  rw [e]
  field_simp

/-- **`E*(γ z, s) = E*(z, s)` for `γ ∈ SL(2, ℤ)`.** -/
theorem realEisenstein_smul (s : ℝ) (γ : SL(2, ℤ)) (z : ℍ) :
    realEisenstein s (γ • z) = realEisenstein s z := by
  unfold realEisenstein
  simp_rw [epsteinTerm_smul]
  exact (vecMulSLEquiv γ).tsum_eq (epsteinTerm s z)

/-! ## The values at `i` and at `ρ` -/

theorem norm_rpow_neg_two_mul (w : ℂ) (s : ℝ) :
    ‖w‖ ^ (-(2 * s)) = (Complex.normSq w) ^ (-s) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem epsteinTerm_I (s : ℝ) (x : Fin 2 → ℤ) :
    epsteinTerm s I x = ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-s) := by
  unfold epsteinTerm
  rw [norm_rpow_neg_two_mul, UpperHalfPlane.I_im, Real.one_rpow, one_mul]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

/-- **`E*(i, s)` is the Epstein zeta function of the square lattice**: `∑ (c² + d²)^{−s}`. -/
theorem realEisenstein_I (s : ℝ) :
    realEisenstein s I = ∑' x : Fin 2 → ℤ, ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-s) := by
  unfold realEisenstein
  simp_rw [epsteinTerm_I]

theorem epsteinTerm_ρ (s : ℝ) (x : Fin 2 → ℤ) :
    epsteinTerm s ρ x = (Real.sqrt 3 / 2) ^ s *
      ((x 0 : ℝ) ^ 2 - (x 0 : ℝ) * (x 1 : ℝ) + (x 1 : ℝ) ^ 2) ^ (-s) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (ρ : ℂ).re = -1 / 2 := rfl
  have him : (ρ : ℂ).im = Real.sqrt 3 / 2 := rfl
  have him' : ρ.im = Real.sqrt 3 / 2 := rfl
  unfold epsteinTerm
  rw [norm_rpow_neg_two_mul, him']
  congr 2
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, hre, him]
  ring_nf
  rw [h3]
  ring

/-- **`E*(ρ, s)` is `(√3/2)^s` times the Epstein zeta function of the hexagonal lattice**:
`∑ (c² − c d + d²)^{−s}`. -/
theorem realEisenstein_ρ (s : ℝ) :
    realEisenstein s ρ = (Real.sqrt 3 / 2) ^ s *
      ∑' x : Fin 2 → ℤ, ((x 0 : ℝ) ^ 2 - (x 0 : ℝ) * (x 1 : ℝ) + (x 1 : ℝ) ^ 2) ^ (-s) := by
  unfold realEisenstein
  simp_rw [epsteinTerm_ρ]
  rw [tsum_mul_left]

end TauTrack
