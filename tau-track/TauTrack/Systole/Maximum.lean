module

public import TauTrack.Systole.Basic
public import TauCeti.Algebra.Module.ZLattice.Hexagonal
import Mathlib.Tactic

/-!
# The maximum of the systole: the hexagonal torus and Hermite's constant `γ₂ = 2/√3`

On the fundamental domain `sys τ = 1/Im τ` (`sys_eq_inv_im_of_mem_fd`), and `Im τ ≥ √3/2` there
(Mathlib's `three_le_four_mul_im_sq_of_mem_fd`), with equality only at the corners `ρ` and `ρ + 1`. Hence:

* `sys_le_two_div_sqrt_three`: **`sys τ ≤ 2/√3` for every `τ ∈ ℍ`**;
* `sys_rho`: `sys ρ = 2/√3`, the hexagonal torus (`ρ = e^{2πi/3}`);
* `sys_eq_two_div_sqrt_three_iff`: **equality holds exactly on the `SL(2, ℤ)`-orbit of `ρ`**: the maximum is
  attained at one point of the modular curve, the hexagonal torus;
* `exists_lengthSq_eq_sys`: the infimum defining `sys` is attained, by `(d, c)` for any `(a b; c d)` moving `τ`
  into the fundamental domain.

**Hermite's constant in rank 2.** Every positive definite real binary form `Q = am² + 2bmn + cn²` is
`√(ac − b²)` times `lengthSq τ` for `τ = (b + i√(ac − b²))/a`. So:

* `hermite_two`: **some nonzero integer vector has `Q(m, n) ≤ (2/√3) √(ac − b²)`**;
* `hexagonal_form_sharp`: the bound is attained by `m² − mn + n²` (determinant `3/4`, minimum `1`).

This is `γ₂ = 2/√3` (Lagrange, Gauss, Hermite). TauCeti proves Hermite's inequality for integral forms of every
rank (`LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det`); the statement here is for
real forms, in rank 2.

* `sys_rho_eq_inv_covolume_hexagonal`: `sys ρ = 1 / covolume`, for TauCeti's hexagonal lattice (generators
  `(1, 0)`, `(1/2, √3/2)`, covolume `√3/2`), which is the lattice `ℤ + ℤρ` (as `ρ + 1 = e^{iπ/3}`).

S45 stage 2 (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex
open scoped MatrixGroups Modular

theorem rho_re : ρ.re = -1 / 2 := rfl

theorem rho_im : ρ.im = √3 / 2 := rfl

theorem eq_rho_of {w : ℍ} (h1 : w.re = -1 / 2) (h2 : w.im = √3 / 2) : w = ρ :=
  UpperHalfPlane.ext (Complex.ext (by rw [coe_re, coe_re, h1, rho_re])
    (by rw [coe_im, coe_im, h2, rho_im]))

/-- **The systole is at most `2/√3`.** -/
theorem sys_le_two_div_sqrt_three (τ : ℍ) : sys τ ≤ 2 / √3 := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  rw [sys_eq_inv_im_smul hg]
  have h3 := three_le_four_mul_im_sq_of_mem_fd hg
  have hy := (g • τ).im_pos
  have hs : √3 ≤ 2 * (g • τ).im := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [div_le_div_iff₀ hy (by positivity)]
  linarith

/-- The hexagonal torus: `sys ρ = 2/√3`. -/
theorem sys_rho : sys ρ = 2 / √3 := by
  rw [sys_eq_inv_im_of_mem_fd ρ_mem_fd, rho_im]
  field_simp

/-- **The maximum is attained exactly on the orbit of `ρ`.** -/
theorem sys_eq_two_div_sqrt_three_iff (τ : ℍ) : sys τ = 2 / √3 ↔ ∃ g : SL(2, ℤ), g • τ = ρ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
    rw [sys_eq_inv_im_smul hg] at h
    have hy := (g • τ).im_pos
    have him : (g • τ).im = √3 / 2 := by
      rw [div_eq_div_iff hy.ne' (by positivity)] at h
      linarith
    have h1 : 1 ≤ (g • τ).re * (g • τ).re + (g • τ).im * (g • τ).im := by
      have := hg.1
      simpa [normSq_apply] using this
    have h3 : (g • τ).im * (g • τ).im = 3 / 4 := by
      rw [him]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hx := abs_le.mp hg.2
    have hsq : ((g • τ).re - 1 / 2) * ((g • τ).re + 1 / 2) = 0 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - (g • τ).re)
        (by linarith : (0 : ℝ) ≤ (g • τ).re + 1 / 2)]
    rcases mul_eq_zero.mp hsq with hre | hre
    · -- `g • τ = ρ + 1`: move it back by `T⁻¹`
      refine ⟨T ^ (-1 : ℤ) * g, ?_⟩
      rw [mul_smul]
      apply eq_rho_of
      · rw [re_T_zpow_smul]
        push_cast
        linarith
      · rw [im_T_zpow_smul, him]
    · exact ⟨g, eq_rho_of (by linarith) him⟩
  · rintro ⟨g, hg⟩
    rw [← sys_smul g τ, hg, sys_rho]

/-- **The systole is attained**: for `g = (a b; c d)` moving `τ` into `𝒟`, the vector `(d, c)` is shortest. -/
theorem exists_lengthSq_eq_sys (τ : ℍ) : ∃ p : ℤ × ℤ, p ≠ 0 ∧ lengthSq τ p = sys τ := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  refine ⟨(g 1 1, g 1 0), ?_, ?_⟩
  · intro h
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at hdet
    simp at hdet
  · have h := lengthSq_smul g τ (g 1 1, g 1 0)
    simp only at h
    rw [hdet, show -g 1 0 * g 1 1 + g 1 1 * g 1 0 = 0 by ring] at h
    rw [← h, sys_eq_inv_im_smul hg]
    simp [lengthSq]

/-! ### Hermite's constant `γ₂ = 2/√3` -/

/-- **Hermite's theorem in rank 2, for real forms.** A positive definite real binary form
`am² + 2bmn + cn²` takes a value at most `(2/√3) √(ac − b²)` at some nonzero integer vector. -/
theorem hermite_two {a b c : ℝ} (ha : 0 < a) (hD : 0 < a * c - b ^ 2) :
    ∃ p : ℤ × ℤ, p ≠ 0 ∧
      a * (p.1 : ℝ) ^ 2 + 2 * b * p.1 * p.2 + c * (p.2 : ℝ) ^ 2 ≤ 2 / √3 * √(a * c - b ^ 2) := by
  set D := a * c - b ^ 2 with hDdef
  have hsD : 0 < √D := Real.sqrt_pos.2 hD
  have hs : √D ^ 2 = D := Real.sq_sqrt hD.le
  let τ : ℍ := ⟨⟨b / a, √D / a⟩, div_pos hsD ha⟩
  have hre : τ.re = b / a := rfl
  have him : τ.im = √D / a := rfl
  have key : ∀ m n : ℤ, a * (m : ℝ) ^ 2 + 2 * b * m * n + c * (n : ℝ) ^ 2 = √D * lengthSq τ (m, n) := by
    intro m n
    rw [lengthSq, normSq_add_mul, hre, him, mul_pow, div_pow, hs, hDdef]
    have h2 : √(a * c - b ^ 2) ≠ 0 := hsD.ne'
    field_simp
    ring
  obtain ⟨⟨m, n⟩, hp, hlen⟩ := exists_lengthSq_eq_sys τ
  refine ⟨(m, n), hp, ?_⟩
  rw [key, hlen, mul_comm (2 / √3)]
  exact mul_le_mul_of_nonneg_left (sys_le_two_div_sqrt_three τ) hsD.le

/-- **The bound is sharp**: `m² − mn + n²` has determinant `3/4`, so the bound is `(2/√3)√(3/4) = 1`, and every
nonzero integer vector gives at least `1` (the form of the hexagonal lattice). -/
theorem hexagonal_form_sharp :
    2 / √3 * √(1 * 1 - (-1 / 2 : ℝ) ^ 2) = 1 ∧
      ∀ p : ℤ × ℤ, p ≠ 0 → (1 : ℝ) ≤ 1 * (p.1 : ℝ) ^ 2 + 2 * (-1 / 2) * p.1 * p.2 + 1 * (p.2 : ℝ) ^ 2 := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have h34 : (1 * 1 - (-1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    rw [h34, Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have : (0 : ℝ) < √3 := by positivity
    field_simp
  · have hint : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 - |(p.1 : ℝ) * p.2| + (p.2 : ℝ) ^ 2 := by
      exact_mod_cast one_le_sq_sub_abs_mul_add_sq hp
    nlinarith [le_abs_self ((p.1 : ℝ) * p.2)]

/-- The link to TauCeti's hexagonal lattice (generators `(1, 0)`, `(1/2, √3/2)`, the lattice `ℤ + ℤρ`):
`sys ρ` is the reciprocal of its covolume `√3/2`, its shortest vectors having length `1`. -/
theorem sys_rho_eq_inv_covolume_hexagonal :
    sys ρ = 1 / ZLattice.covolume TauCeti.HexagonalLattice.lattice := by
  rw [sys_rho, TauCeti.HexagonalLattice.covolume_lattice]
  field_simp

end TauTrack.Systole
