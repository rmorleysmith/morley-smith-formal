module

public import TauTrack.Hub.CayleyFrame

/-!
# The Cayley transform of `SL₂(ℤ)` at the hexagonal point `ρ`

At a CM point `z₀` the Cayley transform `w = (z − z₀)/(z − z̄₀)` conjugates `γ ∈ SL₂(ℤ)` to
`[[α, β], [β̄, ᾱ]] ∈ SU(1, 1)`, and `(z₀ − z̄₀)·α`, `(z₀ − z̄₀)·β` lie in `ℤ[z₀]`. At `z₀ = i` this is
`CayleyFrame` (`z₀ − z̄₀ = 2i`). At `ρ = (−1 + √−3)/2` the factor is `√−3`, the ramified prime of
`ℤ[ρ]`, and

  `√−3·α = (c − b) + dρ − aρ̄`,   `√−3·β = b + (a − d)ρ − cρ̄`.

We double these to land in Mathlib's `ℤ[√−3]` (`2(x + yρ) = (2x − y) + y√−3`):

  `Ã(γ) = (a − 2b + 2c − d) + (a + d)√−3`,   `B̃(γ) = (−a + 2b + c + d) + (a + c − d)√−3`.

This file proves:

* `normH_A_sub_normH_B`: `N(Ã) − N(B̃) = 12` (the determinant);
* `Ah_mul`, `Bh_mul`: `2√−3·Ã(γδ) = Ã Ã' − B̃ B̃̄'` and `2√−3·B̃(γδ) = Ã B̃' − B̃ Ã̄'`;
* `Ah_inv`, `Bh_inv`: `Ã(γ⁻¹) = −Ã̄`, `B̃(γ⁻¹) = −B̃`;
* `Ah_add_Bh`: `Ã + B̃ = 3c + (2a + c)√−3`, so `Ã ≡ −B̃` modulo `√−3`;
* `hex_injective`, `hex_surjective`: `γ ↦ (Ã, B̃)` is a bijection onto the pairs with
  `N(Ã) − N(B̃) = 12`, both in `2ℤ[ρ]` (real and `√−3` parts of equal parity) and `3 ∣ Re(Ã + B̃)`;
* `Bh_eq_zero_iff`: `B̃ = 0` exactly on the six matrices fixing `ρ`;
* `cosh_dist_smul_self`: `cosh d(z, γ z) = 1 + |cz² + (d − a)z − b|²/(2 (Im z)²)` for every `z`;
* `cosh_dist_rho_smul`: `cosh d(ρ, γ ρ) = 1 + N(B̃)/6`, so the hexagonal frame energy
  `n = N(B̃)/4 = N_{ℤ[ρ]}(√−3 β)` is `3(cosh d − 1)/2 = 3 sinh²(d/2)`.
-/

@[expose] public section

namespace TauTrack.Hub.HexCayley

open Matrix UpperHalfPlane TauTrack.Hub.CayleyFrame

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- `Ã(γ) = 2√−3·α` in `ℤ[√−3]`. -/
def Ah (γ : SL2) : ℤ√(-3) := ⟨γ 0 0 - 2 * γ 0 1 + 2 * γ 1 0 - γ 1 1, γ 0 0 + γ 1 1⟩

/-- `B̃(γ) = 2√−3·β` in `ℤ[√−3]`. -/
def Bh (γ : SL2) : ℤ√(-3) := ⟨-γ 0 0 + 2 * γ 0 1 + γ 1 0 + γ 1 1, γ 0 0 + γ 1 0 - γ 1 1⟩

theorem normH_A_sub_normH_B (γ : SL2) : (Ah γ).norm - (Bh γ).norm = 12 := by
  simp only [Ah, Bh, Zsqrtd.norm_def]
  linear_combination 12 * det_eq γ

theorem normH_B (γ : SL2) :
    (Bh γ).norm = (-γ 0 0 + 2 * γ 0 1 + γ 1 0 + γ 1 1) ^ 2 + 3 * (γ 0 0 + γ 1 0 - γ 1 1) ^ 2 := by
  simp only [Bh, Zsqrtd.norm_def]
  ring

theorem Ah_mul (γ δ : SL2) :
    2 * Zsqrtd.sqrtd * Ah (γ * δ) = Ah γ * Ah δ - Bh γ * star (Bh δ) := by
  have hγ := det_eq γ
  have hδ := det_eq δ
  simp only [Ah, Bh, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp [Zsqrtd.sqrtd] <;> ring

theorem Bh_mul (γ δ : SL2) :
    2 * Zsqrtd.sqrtd * Bh (γ * δ) = Ah γ * Bh δ - Bh γ * star (Ah δ) := by
  simp only [Ah, Bh, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp [Zsqrtd.sqrtd] <;> ring

theorem Ah_inv (γ : SL2) : Ah γ⁻¹ = -star (Ah γ) := by
  simp only [Ah, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext <;> simp <;> ring

theorem Bh_inv (γ : SL2) : Bh γ⁻¹ = -Bh γ := by
  simp only [Bh, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext <;> simp <;> ring

theorem Ah_add_Bh (γ : SL2) : Ah γ + Bh γ = ⟨3 * γ 1 0, 2 * γ 0 0 + γ 1 0⟩ := by
  ext <;> simp [Ah, Bh] <;> ring

theorem hex_injective {γ δ : SL2} (hA : Ah γ = Ah δ) (hB : Bh γ = Bh δ) : γ = δ := by
  simp only [Ah, Bh, Zsqrtd.ext_iff] at hA hB
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- **Every admissible pair is a hexagonal Cayley image.** -/
theorem hex_surjective (A₀ B₀ : ℤ√(-3)) (hN : A₀.norm - B₀.norm = 12)
    (hA : Even (A₀.re + A₀.im)) (hB : Even (B₀.re + B₀.im)) (h3 : 3 ∣ A₀.re + B₀.re) :
    ∃ γ : SL2, Ah γ = A₀ ∧ Bh γ = B₀ := by
  obtain ⟨c, hc⟩ := h3
  obtain ⟨a, ha⟩ : Even (A₀.im + B₀.im - c) := by
    rcases hA with ⟨p, hp⟩; rcases hB with ⟨q, hq⟩
    exact ⟨A₀.im + B₀.im - c - (A₀.im + B₀.im - c) / 2, by omega⟩
  obtain ⟨b, hb⟩ : Even (B₀.re + a - c - (A₀.im - a)) := by
    rcases hA with ⟨p, hp⟩; rcases hB with ⟨q, hq⟩
    exact ⟨(B₀.re + a - c - (A₀.im - a)) / 2, by omega⟩
  set d := A₀.im - a with hd
  have eX : B₀.re = -a + 2 * b + c + d := by omega
  have eY : B₀.im = a + c - d := by omega
  have eU : A₀.re = a - 2 * b + 2 * c - d := by omega
  have eV : A₀.im = a + d := by omega
  have hdet : a * d - b * c = 1 := by
    simp only [Zsqrtd.norm_def, eX, eY, eU, eV] at hN
    have h12 : 12 * (a * d - b * c) = 12 * 1 := by linear_combination hN
    exact mul_left_cancel₀ (by norm_num) h12
  refine ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩, ?_, ?_⟩
  · ext <;> simp [Ah, eU, eV]
  · ext <;> simp [Bh, eX, eY]

/-- **Hexagonal energy zero is the stabiliser of `ρ`.** -/
theorem Bh_eq_zero_iff (γ : SL2) :
    Bh γ = 0 ↔ γ 0 1 = -γ 1 0 ∧ γ 0 0 = γ 1 1 - γ 1 0 := by
  simp only [Bh, Zsqrtd.ext_iff, Zsqrtd.re_zero, Zsqrtd.im_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The displacement of any point: `cosh d(z, γ z) = 1 + |cz² + (d − a)z − b|²/(2 (Im z)²)`. -/
theorem cosh_dist_smul_self (γ : SL2) (z : ℍ) :
    Real.cosh (dist z (γ • z)) = 1 +
      Complex.normSq ((γ 1 0 : ℂ) * (z : ℂ) ^ 2 + ((γ 1 1 : ℂ) - γ 0 0) * z - γ 0 1) /
        (2 * z.im ^ 2) := by
  have hden : ((γ 1 0 : ℂ)) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  have him : (γ • z : ℍ).im = z.im / Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have hsub : (z : ℂ) - ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) =
      ((γ 1 0 : ℂ) * (z : ℂ) ^ 2 + ((γ 1 1 : ℂ) - γ 0 0) * z - γ 0 1) /
        ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  have hns : Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := Complex.normSq_pos.2 hden |>.ne'
  have hz := z.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, him, hw, hsub, Complex.normSq_div]
  field_simp

/-- The hexagonal CM point `ρ = (−1 + √−3)/2`. -/
noncomputable def rho : ℍ := ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by simp⟩

/-- **Hexagonal frame energy is displacement from `ρ`.** `cosh d(ρ, γ ρ) = 1 + N(B̃)/6`. -/
theorem cosh_dist_rho_smul (γ : SL2) :
    Real.cosh (dist rho (γ • rho)) = 1 + ((Bh γ).norm : ℝ) / 6 := by
  rw [cosh_dist_smul_self]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have him : rho.im = Real.sqrt 3 / 2 := rfl
  have hre : (rho : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl
  rw [him, hre, normH_B, Complex.normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  field_simp
  ring_nf
  rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h3]
  ring

end TauTrack.Hub.HexCayley
