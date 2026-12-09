module

public import TauTrack.SiegelDiagonal.Vanishing

/-!
# On the diagonal, a Siegel cusp form of degree 2 and weight 12 is `Δ(τ)` times a function of `τ′`

Step 7(e) proved that a Siegel cusp form of degree 2 and weight `k < 12` vanishes at every
`diag(τ, τ′)`, because each `τ ↦ φ_c(τ, 0)` is a cusp form of level one and weight `k`. At weight
12 that space is the line spanned by `Δ` (Mathlib's
`CuspForm.exists_smul_discriminant_of_weight_eq_twelve`).

* `fjCoeff_zero_right_mul_discriminant`: `φ_c(τ, 0)·Δ(τ₀) = φ_c(τ₀, 0)·Δ(τ)`.
* `apply_diag_mul_discriminant`: **`F(diag(τ, τ′))·Δ(τ₀) = F(diag(τ₀, τ′))·Δ(τ)`**: on the
  diagonal `F` is `Δ(τ)` times a function of `τ′`.

* `apply_diag_swap`: `F(diag(τ′, τ)) = F(diag(τ, τ′))` (the exchange of the coordinates is a
  unimodular matrix of determinant `−1`; the weight is even).
* `exists_apply_diag_eq`: **`F(diag(τ, τ′)) = c·Δ(τ)·Δ(τ′)`**, with `c = F(diag(i, i))/Δ(i)²`.

S52 queue row 10(b) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm
open scoped Real MatrixGroups

namespace TauTrack.SiegelDiagonal

open TauTrack.Siegel

/-- At weight 12, `φ_c(·, 0)` is a multiple of `Δ`: `φ_c(τ, 0)·Δ(τ₀) = φ_c(τ₀, 0)·Δ(τ)`. -/
theorem fjCoeff_zero_right_mul_discriminant (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp)
    (c : ℤ) {τ τ₀ : ℂ} (hτ : 0 < τ.im) (hτ₀ : 0 < τ₀.im) :
    fjCoeff F c τ 0 * CuspForm.discriminant ⟨τ₀, hτ₀⟩ =
      fjCoeff F c τ₀ 0 * CuspForm.discriminant ⟨τ, hτ⟩ := by
  obtain ⟨l, hl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (fjZeroCusp F hF c)
  have h1 : fjCoeff F c τ 0 = l * CuspForm.discriminant ⟨τ, hτ⟩ :=
    (congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f ⟨τ, hτ⟩) hl).symm
  have h2 : fjCoeff F c τ₀ 0 = l * CuspForm.discriminant ⟨τ₀, hτ₀⟩ :=
    (congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f ⟨τ₀, hτ₀⟩) hl).symm
  rw [h1, h2]
  ring

/-- **On the diagonal, a Siegel cusp form of degree 2 and weight 12 is `Δ(τ)` times a function of
`τ′`**: `F(diag(τ, τ′))·Δ(τ₀) = F(diag(τ₀, τ′))·Δ(τ)`. -/
theorem apply_diag_mul_discriminant (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp)
    {τ τ₀ τ' : ℂ} (hZ : IsSiegel (!![τ, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ))
    (hZ₀ : IsSiegel (!![τ₀, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    F ⟨_, hZ⟩ * CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩ =
      F ⟨_, hZ₀⟩ * CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩ := by
  have h := (F.hasSum_fourierJacobi hZ).mul_right
    (CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩)
  have h₀ := (F.hasSum_fourierJacobi hZ₀).mul_right
    (CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩)
  have he : (fun c : ℤ ↦ fjCoeff F c τ 0 * cexp (π * Complex.I * (c * τ')) *
        CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩) =
      fun c : ℤ ↦ fjCoeff F c τ₀ 0 * cexp (π * Complex.I * (c * τ')) *
        CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩ := by
    funext c
    have hc := fjCoeff_zero_right_mul_discriminant F hF c (im_pos_of_isSiegel_two hZ)
      (im_pos_of_isSiegel_two hZ₀)
    linear_combination cexp (π * Complex.I * (c * τ')) * hc
  rw [he] at h
  exact h.unique h₀

/-! ### The exchange of the two variables, and the symmetric statement -/

/-- A diagonal point `diag(τ, τ′)` of the Siegel upper half-space. -/
theorem isSiegel_diag {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    IsSiegel (!![τ, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ) :=
  isSiegel_two hτ (by
    rw [Complex.zero_im]
    nlinarith [mul_pos hτ hτ'])

/-- **A Siegel modular form of degree 2 and weight 12 is symmetric on the diagonal**:
`F(diag(τ′, τ)) = F(diag(τ, τ′))`. The exchange of the two coordinates is a unimodular matrix of
determinant `−1`, and the weight is even. -/
theorem apply_diag_swap (F : SiegelModularForm (Fin 2) 12) {τ τ' : ℂ}
    (hZ : IsSiegel (!![τ, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ))
    (hZ' : IsSiegel (!![τ', 0; 0, τ] : Matrix (Fin 2) (Fin 2) ℂ)) :
    F ⟨_, hZ'⟩ = F ⟨_, hZ⟩ := by
  have hUU : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0] = 1 := by decide
  let Z : SiegelUpperHalfSpace (Fin 2) := ⟨_, hZ⟩
  have h := F.map_gU Z !![0, 1; 1, 0] !![0, 1; 1, 0] hUU
  have hdet : (((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ℂ) ^ (12 : ℤ) = 1 := by
    rw [show (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 by decide]
    norm_num
  have hpt : ofInt (gU !![0, 1; 1, 0] !![0, 1; 1, 0] hUU) • Z =
      (⟨_, hZ'⟩ : SiegelUpperHalfSpace (Fin 2)) := by
    apply Subtype.ext
    rw [smul_gU_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, ci, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hpt, hdet, one_mul] at h
  exact h

/-- **On the diagonal, a Siegel cusp form of degree 2 and weight 12 is a constant times
`Δ(τ)Δ(τ′)`**, in cross-multiplied form:
`F(diag(τ, τ′))·Δ(τ₀)Δ(τ₁) = F(diag(τ₁, τ₀))·Δ(τ)Δ(τ′)`. -/
theorem apply_diag_mul_discriminant_mul (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp)
    {τ τ' τ₀ τ₁ : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) (hτ₀ : 0 < τ₀.im) (hτ₁ : 0 < τ₁.im) :
    F ⟨_, isSiegel_diag hτ hτ'⟩ *
        (CuspForm.discriminant ⟨τ₀, hτ₀⟩ * CuspForm.discriminant ⟨τ₁, hτ₁⟩) =
      F ⟨_, isSiegel_diag hτ₁ hτ₀⟩ *
        (CuspForm.discriminant ⟨τ, hτ⟩ * CuspForm.discriminant ⟨τ', hτ'⟩) := by
  have h1 := apply_diag_mul_discriminant F hF (isSiegel_diag hτ hτ') (isSiegel_diag hτ₀ hτ')
  have h2 := apply_diag_swap F (isSiegel_diag hτ' hτ₀) (isSiegel_diag hτ₀ hτ')
  have h3 := apply_diag_mul_discriminant F hF (isSiegel_diag hτ' hτ₀) (isSiegel_diag hτ₁ hτ₀)
  linear_combination CuspForm.discriminant ⟨τ₁, hτ₁⟩ * h1 +
    (CuspForm.discriminant ⟨τ, hτ⟩ * CuspForm.discriminant ⟨τ₁, hτ₁⟩) * h2 +
    CuspForm.discriminant ⟨τ, hτ⟩ * h3

/-- **`F(diag(τ, τ′)) = c·Δ(τ)·Δ(τ′)`** for a Siegel cusp form `F` of degree 2 and weight 12, with
`c = F(diag(i, i))/Δ(i)²`. -/
theorem exists_apply_diag_eq (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp) :
    ∃ c : ℂ, ∀ {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im),
      F ⟨_, isSiegel_diag hτ hτ'⟩ =
        c * CuspForm.discriminant ⟨τ, hτ⟩ * CuspForm.discriminant ⟨τ', hτ'⟩ := by
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have hΔ : CuspForm.discriminant ⟨Complex.I, hI⟩ ≠ 0 := discriminant_ne_zero _
  refine ⟨F ⟨_, isSiegel_diag hI hI⟩ / (CuspForm.discriminant ⟨Complex.I, hI⟩) ^ 2, ?_⟩
  intro τ τ' hτ hτ'
  have h := apply_diag_mul_discriminant_mul F hF hτ hτ' hI hI
  field_simp
  linear_combination h

end TauTrack.SiegelDiagonal
