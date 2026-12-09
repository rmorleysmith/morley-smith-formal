module

public import TauTrack.Siegel.JacobiDimBound

/-!
# `φ_{14,1} = φ_{10,1} E₄` and the Hecke eigenform `χ₁₄`

Weight 14 is the third and last weight where `dim S_k + dim S_{k+2} = 1`
(`levelOneDimS_add_eq_one_iff`). There `J^cusp_{14,1}` is spanned by `φ_{10,1} E₄`, and its Maass
lift `χ₁₄` is a Hecke eigenform at every prime, by the line argument of `JacobiDimBound.lean`.

* `e4C`: `E₄` on `ℂ` (through `ofComplex`), holomorphic on `ℍ`, of weight 4 for `SL₂(ℤ)`.
* `phiC14 N = Σ_m c₀(N − 4m) e₄(m)`, with `c₀` the coefficients of `φ_{10,1}` and `e₄(m)` those of
  `E₄`: the coefficients of the product, by a Cauchy product and a shear of the index set
  (`hasSum_jc_phiC14`). `phiC14 3 = 1`.
* `phiFourteenForm : JacobiForm 14 1`.
* `chiFourteen`: its Maass lift, a Siegel cusp form of weight 14 and degree 2 with
  `A(1, 1, 1) = 1` (`coeff₂_chiFourteen_one`).
* **`hecke_chiFourteen_eigen`**: `T(p)χ₁₄ = (c₁₄(3p²) + (−3/p) p¹² + p¹² + p¹³) χ₁₄` for every
  prime `p`.

`c₁₄(3p²) + (−3/p) p¹²` is the Hecke eigenvalue at `p` of the weight-26 cusp form attached to
`φ_{14,1}` by the Shimura–Kohnen correspondence (`S₂₆` is one-dimensional): at `p = 2`,
`c₁₄(12) = 4048` and `4048 − 2¹² = −48`, the `q²`-coefficient of `Δ E₄² E₆`, so `λ₂ = 12240`
(asserted in `scripts/numerics/chi14_eigen_check.py`, not in Lean). Credits: Maass (1979), Andrianov (1979), Eichler–Zagier (1985) §6 and
Theorem 9.3, Kohnen (1980).
-/

@[expose] public section

open Complex ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-! ## `E₄` on `ℂ` -/

/-- `E₄` on `ℂ`, through `ofComplex`. -/
noncomputable def e4C (τ : ℂ) : ℂ := E₄ (ofComplex τ)

theorem e4C_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : e4C τ = E₄ ⟨τ, hτ⟩ := by
  rw [e4C, ofComplex_apply_of_im_pos hτ]

theorem differentiableAt_e4C {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ e4C τ := by
  have h := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (h τ hτ).differentiableAt (hU.mem_nhds hτ)

theorem E₄_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    E₄ (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 * E₄ z := by
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' E₄ hγ z
  have hA : γ • z = (Matrix.SpecialLinearGroup.mapGL ℝ γ) • z := rfl
  rw [hA, h]
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

theorem e4C_modular (p q r s : ℤ) (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    e4C ((p * τ + q) / (r * τ + s)) = ((r : ℂ) * τ + s) ^ (4 : ℕ) * e4C τ := by
  let g : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩
  set τh : ℍ := ⟨τ, hτ⟩
  have hc : (↑(g • τh) : ℂ) = (p * τ + q) / (r * τ + s) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [g, τh]
  rw [← hc, e4C, ofComplex_apply, e4C_of_im_pos hτ, E₄_smul_SL]
  simp [g, τh]

/-! ## The coefficients of `φ_{10,1} E₄` -/

/-- The `q`-expansion coefficients of `E₄`. -/
noncomputable def e4Coef (m : ℕ) : ℂ := (qExpansion 1 E₄).coeff m

theorem e4Coef_zero : e4Coef 0 = 1 := E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩

theorem e4Coef_one : e4Coef 1 = 240 := E₄_qExpansion_coeff_one

theorem hasSum_e4C {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ e4Coef m * cexp (2 * π * I * (m * τ))) (e4C τ) := by
  rw [e4C_of_im_pos hτ]
  convert ModularForm.hasSum_qExpansion E₄ (h := 1) one_pos one_mem_strictPeriods_SL ⟨τ, hτ⟩
    using 2 with m
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  simp only [e4Coef]
  congr 2
  push_cast
  ring

/-- `c₁₄(N) = Σ_m c₀(N − 4m) e₄(m)`: the coefficients of `φ_{14,1} = φ_{10,1} E₄`. -/
noncomputable def phiC14 (N : ℤ) : ℂ := ∑' m : ℕ, phiC0 (N - 4 * m) * e4Coef m

theorem phiC14_nonpos : ∀ N ≤ 0, phiC14 N = 0 := by
  intro N hN
  unfold phiC14
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  rw [phiC0_nonpos _ (by omega), zero_mul]

theorem phiC14_three : phiC14 3 = 1 := by
  unfold phiC14
  rw [tsum_eq_single 0 fun m hm ↦ by
    rw [phiC0_nonpos _ (by have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm; omega), zero_mul]]
  simp [phiC0_three, e4Coef_zero]

theorem summable_phiC14_terms (D : ℤ) :
    Summable fun m : ℕ ↦ phiC0 (D - 4 * m) * e4Coef m := by
  refine summable_of_ne_finset_zero (s := Finset.range (D.toNat + 1)) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [phiC0_nonpos _ (by omega), zero_mul]

/-- The shear `((N, R), m) ↦ ((N − m, R), m)`. -/
def shearNat : (ℤ × ℤ) × ℕ ≃ (ℤ × ℤ) × ℕ where
  toFun y := ((y.1.1 - y.2, y.1.2), y.2)
  invFun x := ((x.1.1 + x.2, x.1.2), x.2)
  left_inv y := by simp
  right_inv x := by simp

theorem hasSum_jc_phiC14 : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc phiC14 nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (phiTenForm.toFun τ z * e4C τ) := by
  intro τ hτ z
  let F : ℤ × ℤ → ℂ := fun nr ↦ jc phiC0 nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))
  let G : ℕ → ℂ := fun m ↦ e4Coef m * cexp (2 * π * I * (m * τ))
  have hF : HasSum F (phiTenForm.toFun τ z) := hasSum_jc_phiC0 τ hτ z
  have hG : HasSum G (e4C τ) := hasSum_e4C hτ
  have hF' : Summable fun nr ↦ ‖F nr‖ := summable_norm_iff.mpr hF.summable
  have hG' : Summable fun m ↦ ‖G m‖ := summable_norm_iff.mpr hG.summable
  have hFG : HasSum (fun x : (ℤ × ℤ) × ℕ ↦ F x.1 * G x.2) (phiTenForm.toFun τ z * e4C τ) :=
    HasSum.mul (f := F) (g := G) hF hG (summable_mul_of_summable_norm (f := F) (g := G) hF' hG')
  have hsh : HasSum ((fun x : (ℤ × ℤ) × ℕ ↦ F x.1 * G x.2) ∘ shearNat)
      (phiTenForm.toFun τ z * e4C τ) := (Equiv.hasSum_iff shearNat).mpr hFG
  have hterm : ((fun x : (ℤ × ℤ) × ℕ ↦ F x.1 * G x.2) ∘ shearNat) =
      fun y : (ℤ × ℤ) × ℕ ↦ (phiC0 (4 * y.1.1 - y.1.2 ^ 2 - 4 * y.2) * e4Coef y.2) *
        cexp (2 * π * I * (y.1.1 * τ + y.1.2 * z)) := by
    funext y
    obtain ⟨⟨N, R⟩, m⟩ := y
    simp only [Function.comp_apply, shearNat, Equiv.coe_fn_mk, F, G, jc]
    rw [show 4 * (N - (m : ℤ)) - R ^ 2 = 4 * N - R ^ 2 - 4 * m by ring]
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) by intros; ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hterm] at hsh
  refine hsh.prod_fiberwise fun NR ↦ ?_
  have h := (summable_phiC14_terms (4 * NR.1 - NR.2 ^ 2)).hasSum.mul_right
    (cexp (2 * π * I * (NR.1 * τ + NR.2 * z)))
  exact h

/-! ## `φ_{14,1}` and `χ₁₄` -/

/-- **`φ_{14,1} = φ_{10,1} E₄` as a Jacobi form of weight 14 and index 1.** -/
noncomputable def phiFourteenForm : JacobiForm 14 1 where
  toFun τ z := phiTenForm.toFun τ z * e4C τ
  holo p hp := (phiTenForm.holo p hp).mul ((differentiableAt_e4C hp).comp p differentiableAt_fst)
  modular p q r s h τ hτ z := by
    rw [phiTenForm.modular p q r s h τ hτ z, e4C_modular p q r s h hτ]
    simp only [zpow_ofNat]
    ring
  elliptic l n τ z := by
    rw [phiTenForm.elliptic]
    ring
  expansion := ⟨fun n r ↦ jc phiC14 n r, fun n r h ↦ by
    by_contra hlt
    push Not at hlt
    exact h (phiC14_nonpos _ (by linarith)), hasSum_jc_phiC14⟩

/-- **`χ₁₄`**: the Maass lift of `φ_{14,1}`, a Siegel cusp form of weight 14 and degree 2. -/
noncomputable def chiFourteen : SiegelModularForm (Fin 2) 14 :=
  maassLiftOfCusp (k := 14) (c₀ := phiC14) (by norm_num) ⟨7, by norm_num⟩ phiC14_nonpos
    phiFourteenForm hasSum_jc_phiC14

theorem coeff₂_chiFourteen (t : ℤ × ℤ × ℤ) : chiFourteen.coeff₂ t = maassG 14 (discPart phiC14) t :=
  coeff₂_maassLiftOfCusp _ _ _ _ _ t

/-- `A(1, 1, 1) = 1`: `χ₁₄ ≠ 0`. -/
theorem coeff₂_chiFourteen_one : chiFourteen.coeff₂ (1, 1, 1) = 1 := by
  rw [coeff₂_chiFourteen]
  simp [maassG, maassA, cont3, disc3, discPart, phiC14_three]

/-- **`χ₁₄` is a Hecke eigenform at every prime**, with eigenvalue `kohnenShift(3)`. -/
theorem hecke_chiFourteen_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 14 p chiFourteen = kohnenShift 14 (discPart phiC14) p 3 • chiFourteen :=
  hecke_maassLiftOfCusp_line (by norm_num) ⟨7, by norm_num⟩ phiC14_nonpos phiFourteenForm
    hasSum_jc_phiC14 (k' := 14) (by norm_num) (by decide) (by decide) phiC14_three hp

/-- **The Saito–Kurokawa eigenvalue of `χ₁₄`**:
`T(p)χ₁₄ = (c₁₄(3p²) + (−3/p) p¹² + p¹² + p¹³) χ₁₄` for every prime `p`. -/
theorem hecke_chiFourteen_eigen {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 14 p chiFourteen = (phiC14 ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ 12 +
      (p : ℂ) ^ 12 + (p : ℂ) ^ 13) • chiFourteen := by
  rw [hecke_chiFourteen_eq hp, kohnenShift_discPart_three hp phiC14_three]
  norm_num

end TauTrack.Siegel
