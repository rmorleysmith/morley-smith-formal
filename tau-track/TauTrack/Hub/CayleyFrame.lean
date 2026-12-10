module

public import TauTrack.Hub.FrameCount
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The Cayley transform of `SL₂(ℤ)` in Gaussian integers

The Cayley transform conjugates `SL₂(ℝ)` acting on the upper half-plane into `SU(1, 1)` acting on the
disc: `γ ↦ [[α, β], [β̄, ᾱ]]` with `|α|² − |β|² = 1`. For `γ = (a b; c d) ∈ SL₂(ℤ)` the doubled
entries are Gaussian integers,

  `A(γ) = 2α = (a + d) + (b − c)i`,   `B(γ) = 2β = (a − d) − (b + c)i`,

and they are the square-frame coordinates: `N(B) = (a − d)² + (b + c)²` is the frame energy and
`N(A) = N(B) + 4` (`FrameCount`). This file proves:

* `norm_A_sub_norm_B`: `N(A) − N(B) = 4` (the determinant);
* `norm_A_add_norm_B`: `N(A) + N(B) = 2(a² + b² + c² + d²) = 4 cosh d(i, γ i)`;
* `A_mul`, `B_mul`: the matrix law `2A(γγ') = A A' + B B̄'`, `2B(γγ') = A B' + B Ā'`
  (the product of the two `SU(1, 1)` matrices, doubled);
* `A_inv`, `B_inv`: `A(γ⁻¹) = Ā`, `B(γ⁻¹) = −B`;
* `A_sub_star_B`: `A − B̄ = 2(d − c i)`, the parity condition of the frame bijection;
* `cayley_injective`, `cayley_surjective`: `γ ↔ (A, B)` is a bijection onto the admissible pairs;
* `cosh_dist_I_smul`: `cosh d(i, γ i) = 1 + N(B)/2`, so the frame energy is
  `N(B) = 2 cosh d(i, γ i) − 2 = 4 sinh²(d/2)` and `N(A) = 2 cosh d(i, γ i) + 2 = 4 cosh²(d/2)`
  (`norm_B_eq_cosh`, `norm_A_eq_cosh`): the Cayley coordinates are `2 sinh(d/2)`, `2 cosh(d/2)` in modulus.

So `SL₂(ℤ)` is the group of matrices `½[[A, B], [B̄, Ā]]` with `A, B ∈ ℤ[i]`, `N(A) − N(B) = 4` and
`A ≡ B̄ (mod 2)`, and its frame energy is `N(B)`.
-/

@[expose] public section

namespace TauTrack.Hub.CayleyFrame

open Matrix

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- `A(γ) = (a + d) + (b − c)i`, twice the `α` of the Cayley transform. -/
def A (γ : SL2) : GaussianInt := ⟨γ 0 0 + γ 1 1, γ 0 1 - γ 1 0⟩

/-- `B(γ) = (a − d) − (b + c)i`, twice the `β` of the Cayley transform. -/
def B (γ : SL2) : GaussianInt := ⟨γ 0 0 - γ 1 1, -(γ 0 1 + γ 1 0)⟩

theorem det_eq (γ : SL2) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rwa [Matrix.det_fin_two] at this

theorem norm_B (γ : SL2) : (B γ).norm = (γ 0 0 - γ 1 1) ^ 2 + (γ 0 1 + γ 1 0) ^ 2 := by
  simp only [B, Zsqrtd.norm_def]
  ring

theorem norm_A_sub_norm_B (γ : SL2) : (A γ).norm - (B γ).norm = 4 := by
  simp only [A, B, Zsqrtd.norm_def]
  linear_combination 4 * det_eq γ

theorem norm_A_add_norm_B (γ : SL2) :
    (A γ).norm + (B γ).norm = 2 * (γ 0 0 ^ 2 + γ 0 1 ^ 2 + γ 1 0 ^ 2 + γ 1 1 ^ 2) := by
  simp only [A, B, Zsqrtd.norm_def]
  ring

theorem A_mul (γ δ : SL2) : 2 * A (γ * δ) = A γ * A δ + B γ * star (B δ) := by
  simp only [A, B, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp <;> ring

theorem B_mul (γ δ : SL2) : 2 * B (γ * δ) = A γ * B δ + B γ * star (A δ) := by
  simp only [A, B, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp <;> ring

theorem A_inv (γ : SL2) : A γ⁻¹ = star (A γ) := by
  simp only [A, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext <;> simp <;> ring

theorem B_inv (γ : SL2) : B γ⁻¹ = -B γ := by
  simp only [B, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext <;> simp; ring

theorem A_sub_star_B (γ : SL2) : A γ - star (B γ) = 2 * ⟨γ 1 1, -γ 1 0⟩ := by
  ext <;> simp [A, B] <;> ring

theorem cayley_injective {γ δ : SL2} (hA : A γ = A δ) (hB : B γ = B δ) : γ = δ := by
  simp only [A, B, Zsqrtd.ext_iff] at hA hB
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega


/-- **Every admissible Gaussian pair is a Cayley image.** If `N(A) − N(B) = 4` and `A ≡ B̄ (mod 2)`,
then `(A, B) = (A(γ), B(γ))` for some `γ ∈ SL₂(ℤ)`. -/
theorem cayley_surjective (A₀ B₀ z : GaussianInt) (hN : A₀.norm - B₀.norm = 4)
    (hz : A₀ - star B₀ = 2 * z) : ∃ γ : SL2, A γ = A₀ ∧ B γ = B₀ := by
  have hre : A₀.re = B₀.re + 2 * z.re := by
    have := congrArg Zsqrtd.re hz; simp at this; linarith
  have him : A₀.im = -B₀.im + 2 * z.im := by
    have := congrArg Zsqrtd.im hz; simp at this; linarith
  have hdet : (B₀.re + z.re) * z.re - (z.im - B₀.im) * (-z.im) = 1 := by
    simp only [Zsqrtd.norm_def, hre, him] at hN
    have h4 : 4 * ((B₀.re + z.re) * z.re - (z.im - B₀.im) * (-z.im)) = 4 * 1 := by
      linear_combination hN
    exact mul_left_cancel₀ (by norm_num) h4
  refine ⟨⟨!![B₀.re + z.re, z.im - B₀.im; -z.im, z.re], by
    rw [Matrix.det_fin_two_of]; exact hdet⟩, ?_, ?_⟩ <;> ext <;> simp [A, B, hre, him] <;> ring

/-- **Frame energy zero is the stabiliser of `i`.** `B(γ) = 0` exactly when `γ = (a b; −b a)`, i.e.
when `γ` fixes `i`; then `N(A(γ)) = 4`. -/
theorem B_eq_zero_iff (γ : SL2) : B γ = 0 ↔ γ 1 1 = γ 0 0 ∧ γ 1 0 = -γ 0 1 := by
  simp only [B, Zsqrtd.ext_iff, Zsqrtd.re_zero, Zsqrtd.im_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem norm_A_of_B_eq_zero {γ : SL2} (h : B γ = 0) : (A γ).norm = 4 := by
  have := norm_A_sub_norm_B γ
  rw [h, Zsqrtd.norm_zero] at this
  linarith

/-- On the stabiliser of `i` the Cayley coordinate is multiplicative: `γ ↦ A(γ)/2` is the
isomorphism `Stab(i) ≅ ℤ[i]ˣ` (four elements: `±1`, `±S`). -/
theorem A_mul_of_B_eq_zero {γ δ : SL2} (hγ : B γ = 0) : 2 * A (γ * δ) = A γ * A δ := by
  rw [A_mul, hγ, zero_mul, add_zero]

theorem B_mul_of_B_eq_zero {γ δ : SL2} (hγ : B γ = 0) (hδ : B δ = 0) : B (γ * δ) = 0 := by
  have h := B_mul γ δ
  rw [hγ, hδ, zero_mul, mul_zero, add_zero] at h
  have h2 : (2 : GaussianInt) ≠ 0 := by decide
  exact (mul_eq_zero.1 h).resolve_left h2

/-- The image of `i` under `γ = (a b; c d)`: `γ i = ((ac + bd) + i)/(c² + d²)`. -/
theorem coe_smul_I (γ : SL2) : ((γ • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
    ⟨((γ 0 0 : ℝ) * γ 1 0 + γ 0 1 * γ 1 1) / ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2),
      1 / ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2)⟩ := by
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_eq γ
  have hden : ((γ 1 0 : ℝ) : ℂ) * Complex.I + ((γ 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rw [h1, h2] at hdet
    simp at hdet
  have hcd : ((γ 1 0 : ℝ)) ^ 2 + (γ 1 1 : ℝ) ^ 2 ≠ 0 := by
    intro h
    apply hden
    have h1 : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 0 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
    have h2 : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 0 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
    simp [h1, h2]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, UpperHalfPlane.coe_I]
  push_cast at hden ⊢
  rw [div_eq_iff (by exact_mod_cast hden)]
  apply Complex.ext <;> simp <;> field_simp
  · linear_combination (-(γ 1 0 : ℝ)) * hdet
  · linear_combination (γ 1 1 : ℝ) * hdet

/-- **Frame energy is hyperbolic displacement.** `cosh d(i, γ i) = 1 + N(B(γ))/2`. -/
theorem cosh_dist_I_smul (γ : SL2) :
    Real.cosh (dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) = 1 + ((B γ).norm : ℝ) / 2 := by
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_eq γ
  have hcd : ((γ 1 0 : ℝ)) ^ 2 + (γ 1 1 : ℝ) ^ 2 ≠ 0 := by
    intro h
    have h1 : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 0 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
    have h2 : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 0 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
    rw [h1, h2] at hdet
    simp at hdet
  have him : (γ • UpperHalfPlane.I : UpperHalfPlane).im =
      1 / ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) := by
    rw [← UpperHalfPlane.coe_im, coe_smul_I]
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, him, coe_smul_I, B,
    Zsqrtd.norm_def]
  simp only [UpperHalfPlane.coe_I, UpperHalfPlane.I_im, Complex.normSq_apply]
  simp
  field_simp
  linear_combination (2 * ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) -
    ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0) - 1) * hdet

/-- The frame energy `N(B) = (a − d)² + (b + c)²` is `2 cosh d(i, γ i) − 2 = 4 sinh²(d/2)`. -/
theorem norm_B_eq_cosh (γ : SL2) :
    ((B γ).norm : ℝ) = 2 * Real.cosh (dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) - 2 := by
  rw [cosh_dist_I_smul]; ring

theorem norm_B_eq_sinh_sq (γ : SL2) :
    ((B γ).norm : ℝ) = 4 * Real.sinh (dist UpperHalfPlane.I (γ • UpperHalfPlane.I) / 2) ^ 2 := by
  rw [norm_B_eq_cosh]
  generalize dist UpperHalfPlane.I (γ • UpperHalfPlane.I) = d
  have h := Real.cosh_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring, Real.cosh_sq] at h
  rw [h]; ring

/-- `N(A) = N(B) + 4 = 2 cosh d(i, γ i) + 2 = 4 cosh²(d/2)`. -/
theorem norm_A_eq_cosh (γ : SL2) :
    ((A γ).norm : ℝ) = 2 * Real.cosh (dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) + 2 := by
  have h : ((A γ).norm : ℝ) = (B γ).norm + 4 := by exact_mod_cast by linarith [norm_A_sub_norm_B γ]
  rw [h, norm_B_eq_cosh]; ring

end TauTrack.Hub.CayleyFrame
