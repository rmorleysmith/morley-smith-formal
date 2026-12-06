module

public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-!
# The systole of a flat torus, as a function on the modular curve

For `τ` in the upper half-plane `ℍ`, the flat torus `ℂ/(ℤ + ℤτ)` has area `Im τ`. Rescaled to area `1`, the
closed geodesic in the class `(m, n) ∈ ℤ²` has squared length `|m + nτ|² / Im τ` (`lengthSq τ (m, n)`), and the
**systole** `sys τ` is the least of these over `(m, n) ≠ (0, 0)`: the squared length of the shortest closed
geodesic. Equivalently, `sys τ` is the minimum of the binary quadratic form
`(m² + 2mn Re τ + n²|τ|²)/Im τ`, whose determinant is `1`.

* `sys_smul`: **`sys (g • τ) = sys τ` for `g ∈ SL(2, ℤ)`**, so the systole is a function on the modular curve
  `M₁ = SL(2, ℤ)\ℍ`. For `g = (a b; c d)` the change of basis `(m, n) ↦ (am − bn, −cm + dn)` carries
  `m + n (g • τ)` to `(m + nτ)/(cτ + d)` (`lengthSq_smul`), while `Im (g • τ) = Im τ / |cτ + d|²`.
* `one_le_normSq_of_mem_fd`: on the fundamental domain `𝒟`, `|m + nτ|² ≥ 1` for `(m, n) ≠ 0`, because
  `m² + 2mn Re τ + n²|τ|² ≥ m² − |mn| + n² ≥ 1` (`one_le_sq_sub_abs_mul_add_sq`).
* `sys_eq_inv_im_of_mem_fd`: **`sys τ = 1 / Im τ` on `𝒟`**, attained by `(1, 0)`.
* `sys_eq_inv_im_smul`: for every `τ`, `sys τ = 1 / Im (g • τ)` whenever `g • τ ∈ 𝒟`; such `g` exists by
  `ModularGroup.exists_smul_mem_fd`.
* `sys_mkI`: `sys (t i) = 1/t` for `t ≥ 1`; `sys_two_I`: `sys (2i) = 1/2`.

S45 stage 1 (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex
open scoped MatrixGroups Modular

/-- The squared length of the closed geodesic `m + nτ` on `ℂ/(ℤ + ℤτ)` rescaled to area `1`. -/
noncomputable def lengthSq (τ : ℍ) (p : ℤ × ℤ) : ℝ :=
  normSq ((p.1 : ℂ) + (p.2 : ℂ) * τ) / τ.im

/-- The systole of the flat torus `ℂ/(ℤ + ℤτ)` rescaled to area `1`: the least squared length of a nonzero
lattice vector. -/
noncomputable def sys (τ : ℍ) : ℝ :=
  ⨅ p : {p : ℤ × ℤ // p ≠ 0}, lengthSq τ p

instance : Nonempty {p : ℤ × ℤ // p ≠ 0} := ⟨⟨(1, 0), by simp⟩⟩

theorem lengthSq_nonneg (τ : ℍ) (p : ℤ × ℤ) : 0 ≤ lengthSq τ p :=
  div_nonneg (normSq_nonneg _) τ.im_pos.le

theorem bddBelow_lengthSq (τ : ℍ) :
    BddBelow (Set.range fun p : {p : ℤ × ℤ // p ≠ 0} ↦ lengthSq τ p) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact lengthSq_nonneg τ p⟩

theorem sys_le (τ : ℍ) {p : ℤ × ℤ} (hp : p ≠ 0) : sys τ ≤ lengthSq τ p :=
  ciInf_le (bddBelow_lengthSq τ) ⟨p, hp⟩

theorem le_sys {τ : ℍ} {c : ℝ} (h : ∀ p : ℤ × ℤ, p ≠ 0 → c ≤ lengthSq τ p) : c ≤ sys τ :=
  le_ciInf fun p ↦ h p.1 p.2

theorem sys_nonneg (τ : ℍ) : 0 ≤ sys τ :=
  le_sys fun p _ ↦ lengthSq_nonneg τ p

/-- `|m + nτ|² = (m + n Re τ)² + (n Im τ)²`. -/
theorem normSq_add_mul (τ : ℍ) (m n : ℤ) :
    normSq ((m : ℂ) + (n : ℂ) * τ) = ((m : ℝ) + n * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2 := by
  simp [normSq_apply]
  ring

/-! ### Invariance under `SL(2, ℤ)` -/

/-- The change of basis behind invariance: for `g = (a b; c d) ∈ SL(2, ℤ)`, the vector
`(am − bn, −cm + dn)` of the lattice of `g • τ` has the same rescaled length as `(m, n)` for `τ`. -/
theorem lengthSq_smul (g : SL(2, ℤ)) (τ : ℍ) (p : ℤ × ℤ) :
    lengthSq (g • τ) (g 0 0 * p.1 - g 0 1 * p.2, -(g 1 0) * p.1 + g 1 1 * p.2) = lengthSq τ p := by
  obtain ⟨m, n⟩ := p
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have him := ModularGroup.im_smul_eq_div_normSq g τ
  rw [ModularGroup.denom_apply] at him
  set D : ℂ := (g 1 0 : ℂ) * τ + g 1 1 with hD
  have hN : normSq D ≠ 0 := by
    intro h0
    have := (g • τ).im_pos
    rw [him, h0, div_zero] at this
    exact lt_irrefl 0 this
  have hD0 : D ≠ 0 := fun h ↦ hN (by rw [h, map_zero])
  have hcoe : ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / D := by
    rw [coe_specialLinearGroup_apply]
    simp [hD]
  have hvec : ((((g 0 0 * m - g 0 1 * n : ℤ)) : ℂ) + ((-(g 1 0) * m + g 1 1 * n : ℤ) : ℂ) * (g • τ : ℍ))
      = ((m : ℂ) + (n : ℂ) * τ) / D := by
    rw [hcoe, eq_div_iff hD0]
    push_cast
    field_simp
    linear_combination ((m : ℂ) + n * τ) * hdet
  unfold lengthSq
  simp only
  rw [hvec, map_div₀, him]
  field_simp

theorem sys_smul_le (g : SL(2, ℤ)) (τ : ℍ) : sys (g • τ) ≤ sys τ := by
  refine le_sys fun p hp ↦ ?_
  obtain ⟨m, n⟩ := p
  have hp' : (g 0 0 * m - g 0 1 * n, -(g 1 0) * m + g 1 1 * n) ≠ (0 : ℤ × ℤ) := by
    intro h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.det_coe
      rwa [Matrix.det_fin_two] at h
    apply hp
    simp only [Prod.mk_eq_zero]
    constructor
    · linear_combination (g 1 1) * h1 + (g 0 1) * h2 - m * hdet
    · linear_combination (g 1 0) * h1 + (g 0 0) * h2 - n * hdet
  calc sys (g • τ) ≤ _ := sys_le (g • τ) hp'
    _ = lengthSq τ (m, n) := lengthSq_smul g τ (m, n)

/-- **The systole is a function on the modular curve**: `sys (g • τ) = sys τ` for `g ∈ SL(2, ℤ)`. -/
theorem sys_smul (g : SL(2, ℤ)) (τ : ℍ) : sys (g • τ) = sys τ := by
  refine le_antisymm (sys_smul_le g τ) ?_
  have h := sys_smul_le g⁻¹ (g • τ)
  rwa [inv_smul_smul] at h

/-! ### The formula on the fundamental domain -/

/-- For integers not both zero, `m² − |mn| + n² ≥ 1`. -/
theorem one_le_sq_sub_abs_mul_add_sq {p : ℤ × ℤ} (hp : p ≠ 0) :
    1 ≤ p.1 ^ 2 - |p.1 * p.2| + p.2 ^ 2 := by
  obtain ⟨m, n⟩ := p
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or] at hp
  rw [abs_mul]
  by_cases hm : m = 0
  · subst hm
    have hn : n ≠ 0 := hp.resolve_left (by simp)
    have := Int.one_le_abs hn
    simp only [abs_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    nlinarith [sq_abs n]
  · by_cases hn : n = 0
    · subst hn
      have := Int.one_le_abs hm
      simp only [abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      nlinarith [sq_abs m]
    · have h1 := Int.one_le_abs hm
      have h2 := Int.one_le_abs hn
      nlinarith [sq_abs m, sq_abs n, sq_nonneg (|m| - |n|),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- **On the fundamental domain every nonzero lattice vector has length at least `1`**:
`|m + nτ|² ≥ m² − |mn| + n² ≥ 1`, using `|τ| ≥ 1` and `|Re τ| ≤ 1/2`. -/
theorem one_le_normSq_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) {p : ℤ × ℤ} (hp : p ≠ 0) :
    1 ≤ normSq ((p.1 : ℂ) + (p.2 : ℂ) * τ) := by
  have hint : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 - |(p.1 : ℝ) * p.2| + (p.2 : ℝ) ^ 2 := by
    exact_mod_cast one_le_sq_sub_abs_mul_add_sq hp
  obtain ⟨m, n⟩ := p
  rw [normSq_add_mul]
  have h1 : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have := hτ.1
    simp only [normSq_apply, coe_re, coe_im] at this
    nlinarith
  have hx := abs_le.mp hτ.2
  have h3 : -|(m : ℝ) * n| ≤ 2 * ((m : ℝ) * n) * τ.re := by
    rcases le_total 0 ((m : ℝ) * n) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (by linarith : (0 : ℝ) ≤ τ.re + 1 / 2)]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : τ.re - 1 / 2 ≤ 0)]
  have h4 : 0 ≤ (n : ℝ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  simp only at hint
  nlinarith [h3, h4, hint]

/-- **The systole on the fundamental domain**: `sys τ = 1 / Im τ` for `τ ∈ 𝒟`, attained by `(1, 0)`. -/
theorem sys_eq_inv_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) : sys τ = 1 / τ.im := by
  apply le_antisymm
  · calc sys τ ≤ lengthSq τ (1, 0) := sys_le τ (by simp)
      _ = 1 / τ.im := by simp [lengthSq]
  · refine le_sys fun p hp ↦ ?_
    exact div_le_div_of_nonneg_right (one_le_normSq_of_mem_fd hτ hp) τ.im_pos.le

/-- For every `τ`: `sys τ = 1 / Im (g • τ)` for any `g ∈ SL(2, ℤ)` moving `τ` into `𝒟`. -/
theorem sys_eq_inv_im_smul {τ : ℍ} {g : SL(2, ℤ)} (hg : g • τ ∈ 𝒟) : sys τ = 1 / (g • τ).im := by
  rw [← sys_smul g τ, sys_eq_inv_im_of_mem_fd hg]

theorem sys_pos (τ : ℍ) : 0 < sys τ := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  rw [sys_eq_inv_im_smul hg]
  exact one_div_pos.2 (g • τ).im_pos

/-! ### The imaginary axis -/

/-- The point `t i` of `ℍ`, for `t > 0`. -/
noncomputable def mkI (t : ℝ) (ht : 0 < t) : ℍ := ⟨(t : ℂ) * Complex.I, by simpa using ht⟩

@[simp] theorem mkI_re (t : ℝ) (ht : 0 < t) : (mkI t ht).re = 0 := by simp [mkI, UpperHalfPlane.re]

@[simp] theorem mkI_im (t : ℝ) (ht : 0 < t) : (mkI t ht).im = t := by simp [mkI, UpperHalfPlane.im]

theorem mkI_mem_fd {t : ℝ} (ht : 1 ≤ t) : mkI t (by linarith) ∈ 𝒟 := by
  refine ⟨?_, by simp⟩
  simp only [normSq_apply, coe_re, coe_im, mkI_re, mkI_im]
  nlinarith

/-- `sys (t i) = 1/t` for `t ≥ 1`: going up the imaginary axis from `i` the systole decreases. -/
theorem sys_mkI {t : ℝ} (ht : 1 ≤ t) : sys (mkI t (by linarith)) = 1 / t := by
  rw [sys_eq_inv_im_of_mem_fd (mkI_mem_fd ht), mkI_im]

/-- Worked example: the torus `ℂ/(ℤ + 2iℤ)` rescaled to area `1` has systole `1/2`, from the vector `1`. -/
theorem sys_two_I : sys (mkI 2 two_pos) = 1 / 2 := sys_mkI (by norm_num)

end TauTrack.Systole
