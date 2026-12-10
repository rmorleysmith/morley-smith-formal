module

public import TauTrack.SiegelEisenstein.GarrettSumRule
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The singular coefficients of `E⁽²⁾_k` and Garrett's sum rule (S65, stage F4)

For the genus-two Siegel Eisenstein series `E⁽²⁾_k = siegelEisenstein2 k hk` (`k > 6`, even), with
`A(n, r, m)` its coefficient at `e(nz + rτ + mw)`:

* `coeff₂_siegelEisenstein2_left`: **`A(n, 0, 0) = e_k(n)`**, the coefficient of `E_k`. This is
  `Φ E⁽²⁾_k = E_k` (S62) read on `q`-expansions.
* `coeff₂_siegelEisenstein2_singular`: **every singular coefficient**: for `(u₀, u₁)` coprime,
  `A(e u₀², 2e u₀u₁, e u₁²) = e_k(e) = −(2k/B_k) σ_{k−1}(e)` (`e ≥ 1`), by the `GL₂(ℤ)` law with
  `V = (u₀ u₁; −y x)`, `u₀x + u₁y = 1`. Every positive semidefinite `T` of rank one has this form.
* `garrett_sum_rule`: **`ζ(k)ζ(2k − 2) (Σ_r A(n, r, m) − e_k(n)e_k(m)) = Σ_F c_F a_F(n) a_F(m)`**
  over the level-one newforms, `c_F = 2C_k L(Sym² F, 2k − 2)/⟨F, F⟩` as in `garrett_restriction`.
* `garrett_sum_rule_of_lt_twelve`: for `k = 8, 10` there are no cusp forms, and
  **`Σ_r A(n, r, m) = e_k(n) e_k(m)`**.

## Status

Done (30 Nov 2026): all of the above, `k > 6` even. Open: the positive definite coefficients
themselves (stages F5–F7 of the unpublished plan of S65).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm
open scoped Real MatrixGroups Nat

namespace TauTrack.Siegel

open TauCeti HeckeRing.GL2 ArithmeticFunction EisensteinSeries

/-- The `q`-expansion of a level-one modular form, with `e(mτ)` written out. -/
theorem hasSum_qexp_levelOne {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ k]
    (f : F) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * cexp (2 * π * Complex.I * (m * (τ : ℂ)))) (f τ) := by
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL τ
  refine h.congr_fun fun m ↦ ?_
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

/-- `(2n 0; 0 0)` in the two indexings. -/
private theorem fjMatrix_zero_eq_triMatrix (n : ℤ) : fjMatrix 0 n 0 = triMatrix (n, 0, 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fjMatrix, triMatrix]

/-- **`A(n, 0, 0) = e_k(n)`**: the coefficients along `Φ`. -/
theorem coeff₂_siegelEisenstein2_left {k : ℕ} (hk : 6 < k) (he : Even k)
    [Fintype (Newform 1 (k : ℤ))] (n : ℕ) :
    (siegelEisenstein2 k hk).coeff₂ (n, 0, 0) = (qExpansion 1 (E (by omega : 3 ≤ k))).coeff n := by
  have h1 : ∀ z : ℍ, HasSum (fun n : ℕ ↦ (siegelEisenstein2 k hk).coeff (fjMatrix 0 n 0) *
      cexp (2 * π * Complex.I * (n * (z : ℂ)))) (E (by omega : 3 ≤ k) z) := fun z ↦ by
    have := (siegelEisenstein2 k hk).hasSum_siegelPhi z
    rwa [siegelPhi_siegelEisenstein2 hk he] at this
  have h := eq_of_hasSum_qseries' h1 (hasSum_qexp_levelOne (E (by omega : 3 ≤ k)))
  have := congrFun h n
  rwa [fjMatrix_zero_eq_triMatrix] at this

/-- **The singular coefficients**: `A(e u₀², 2e u₀u₁, e u₁²) = e_k(e)` for `(u₀, u₁)` coprime. -/
theorem coeff₂_siegelEisenstein2_singular {k : ℕ} (hk : 6 < k) (he : Even k)
    [Fintype (Newform 1 (k : ℤ))] (e : ℕ) {u₀ u₁ : ℤ} (hu : IsCoprime u₀ u₁) :
    (siegelEisenstein2 k hk).coeff₂ (e * u₀ ^ 2, 2 * e * u₀ * u₁, e * u₁ ^ 2) =
      (qExpansion 1 (E (by omega : 3 ≤ k))).coeff e := by
  obtain ⟨x, y, hxy⟩ := hu
  set V : Matrix (Fin 2) (Fin 2) ℤ := !![u₀, u₁; -y, x]
  set U : Matrix (Fin 2) (Fin 2) ℤ := !![x, -u₁; y, u₀]
  have hVU : V * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hxy | ring
  have hdet : V.det = 1 := by rw [det_fin_two_of]; linear_combination hxy
  have hc := (siegelEisenstein2 k hk).coeff_conj U V hVU (triMatrix ((e : ℤ), 0, 0))
  rw [hdet] at hc
  simp only [Int.cast_one, _root_.one_zpow, one_mul] at hc
  have hM : Vᵀ * triMatrix ((e : ℤ), 0, 0) * V = triMatrix (e * u₀ ^ 2, 2 * e * u₀ * u₁, e * u₁ ^ 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [V, triMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
        Fin.isValue] <;> push_cast <;> ring
  rw [SiegelModularForm.coeff₂, ← hM, hc, ← SiegelModularForm.coeff₂]
  exact coeff₂_siegelEisenstein2_left hk he e

/-- The constant of Garrett's formula. -/
noncomputable def garrettConst (k : ℕ) (F : Newform 1 (k : ℤ)) : ℂ :=
  2 * ((-2 * Real.pi * Complex.I) ^ k / (k - 1)!) *
    (((1 / (4 * Real.pi)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) : ℝ) : ℂ) *
  LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) /
    CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F)

/-- **Garrett's sum rule**:
`ζ(k)ζ(2k − 2) (Σ_r A(n, r, m) − e_k(n)e_k(m)) = Σ_F c_F a_F(n) a_F(m)`.

The instance `[Fintype (Newform 1 k)]` is always available: TauCeti proves
`Finite (Newform N k)` (`Newforms/OrthogonalBasis.lean`), and `Fintype.ofFinite` gives it. -/
theorem garrett_sum_rule {k : ℕ} (hk : 6 < k) [Fintype (Newform 1 (k : ℤ))] (n m : ℕ) :
    riemannZeta k * riemannZeta (2 * k - 2) *
      (∑' r : ℤ, (siegelEisenstein2 k hk).coeff₂ (n, r, m) -
        (qExpansion 1 (E (by omega : 3 ≤ k))).coeff n * (qExpansion 1 (E (by omega : 3 ≤ k))).coeff m) =
      ∑ F : Newform 1 (k : ℤ), garrettConst k F *
        (qExpansion 1 (levelOneNewformBasis _ F)).coeff n *
        (qExpansion 1 (levelOneNewformBasis _ F)).coeff m := by
  set Zt := riemannZeta k * riemannZeta (2 * k - 2)
  have hZ : Zt ≠ 0 := riemannZeta_mul_ne_zero hk
  set Ek := E (by omega : 3 ≤ k)
  let bF : Newform 1 (k : ℤ) → CuspForm 𝒮ℒ k := fun F ↦ levelOneNewformBasis _ F
  let a : Option (Newform 1 (k : ℤ)) → ℕ → ℂ := fun i n ↦ match i with
    | none => (qExpansion 1 Ek).coeff n
    | some F => Zt⁻¹ * garrettConst k F * (qExpansion 1 (bF F)).coeff n
  let b : Option (Newform 1 (k : ℤ)) → ℕ → ℂ := fun i n ↦ match i with
    | none => (qExpansion 1 Ek).coeff n
    | some F => (qExpansion 1 (bF F)).coeff n
  let f : Option (Newform 1 (k : ℤ)) → ℍ → ℂ := fun i z ↦ match i with
    | none => Ek z
    | some F => Zt⁻¹ * garrettConst k F * bF F z
  let g : Option (Newform 1 (k : ℤ)) → ℍ → ℂ := fun i z ↦ match i with
    | none => Ek z
    | some F => bF F z
  have ha : ∀ i (z : ℍ), HasSum (fun n : ℕ ↦ a i n * cexp (2 * π * Complex.I * (n * (z : ℂ)))) (f i z) := by
    rintro (_ | F) z
    · exact hasSum_qexp_levelOne Ek z
    · refine ((hasSum_qexp_levelOne (bF F) z).mul_left (Zt⁻¹ * garrettConst k F)).congr_fun
        fun n ↦ ?_
      simp only [a]; ring
  have hb : ∀ i (w : ℍ), HasSum (fun m : ℕ ↦ b i m * cexp (2 * π * Complex.I * (m * (w : ℂ)))) (g i w) := by
    rintro (_ | F) w
    · exact hasSum_qexp_levelOne Ek w
    · exact hasSum_qexp_levelOne (bF F) w
  have h : ∀ z w : ℍ, siegelEisenstein2 k hk (diagZ z w) =
      ∑ i ∈ Finset.univ, f i z * g i w := by
    intro z w
    have hg := garrett_restriction hk z w
    rw [Fintype.sum_option]
    simp only [f, g]
    rw [← sub_eq_iff_eq_add', ← mul_right_inj' hZ, hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [garrettConst, bF]
    field_simp
  have key := (siegelEisenstein2 k hk).sum_coeff₂_eq_of_restrict Finset.univ a b f g ha hb h n m
  rw [key, Fintype.sum_option, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [a, b, bF]
  field_simp

/-- No newforms of level one and weight `k < 12`. -/
theorem isEmpty_newform_of_lt_twelve {k : ℤ} (hk : k < 12) : IsEmpty (Newform 1 k) := by
  have h := (levelOneNewformBasis k).mk_eq_rank''
  rw [CuspForm.rank_eq_zero_of_weight_lt_twelve hk] at h
  exact Cardinal.mk_eq_zero_iff.mp h

/-- **For `k = 8, 10`: `Σ_r A(n, r, m) = e_k(n) e_k(m)`.** -/
theorem garrett_sum_rule_of_lt_twelve {k : ℕ} (hk : 6 < k) (hk12 : k < 12)
    [Fintype (Newform 1 (k : ℤ))] (n m : ℕ) :
    ∑' r : ℤ, (siegelEisenstein2 k hk).coeff₂ (n, r, m) =
      (qExpansion 1 (E (by omega : 3 ≤ k))).coeff n * (qExpansion 1 (E (by omega : 3 ≤ k))).coeff m := by
  have hE : IsEmpty (Newform 1 (k : ℤ)) := isEmpty_newform_of_lt_twelve (by exact_mod_cast hk12)
  have h := garrett_sum_rule hk n m
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (riemannZeta_mul_ne_zero hk))

end TauTrack.Siegel
