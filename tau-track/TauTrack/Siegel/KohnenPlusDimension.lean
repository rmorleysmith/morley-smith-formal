module

public import TauTrack.Siegel.JacobiDimEq
public import TauTrack.Siegel.PlusSpaceComponents
public import TauTrack.Siegel.PlusSpaceConverse

/-!
# Kohnen's count: `dim S⁺_{k−½}(Γ₀(4)) = dim S_{2k−2}(SL₂(ℤ))`

`JacobiDimEq.lean` gives `dim J^cusp_{k,1} = dim S_{2k−2}` on the space `jacobiCuspCoeffs k` of
coefficient functions `d` (`c(n, r) = d(4n − r²)` with the `S`-law). Here that space is identified with
the coefficient functions of the plus cusp space of stages 2–3:

* `discFamily d`: the theta components of `Σ d(4n − r²)qⁿζʳ` at index one, as a `CompData 1`
  (`discComp`); its `S`-law (`discComp_sLaw`) comes from the `S`-law of the function,
  by the independence of `θ_{1,0}`, `θ_{1,1}` (as in `CompData.sLaw_ofJacobi`, with no `JacobiForm`
  needed). So every `d ∈ jacobiCuspCoeffs k` is the coefficient function of a `JacobiForm k 1`
  (`exists_jacobiForm_of_mem`).
* **`mem_jacobiCuspCoeffs_iff_plus`**: for `k = 2m ≥ 4`, `d ∈ jacobiCuspCoeffs k` iff `d` is the
  coefficient function `h = Σ d(D)q^D` of some `h ∈ S⁺_{k−½}(Γ₀(4))` (`PlusCuspForm k`).
* **`finrank_plusCuspCoeffs`**: so the coefficient space of `S⁺_{k−½}(Γ₀(4))` has dimension
  `dim S_{2k−2}(SL₂(ℤ))`.

Classical: Kohnen (1980), the plus space `M⁺_{k+½}(Γ₀(4)) ≅ M_{2k}(SL₂(ℤ))` as Hecke modules
`[memory]`; here only the dimension, through Eichler–Zagier's `J_{k,1} ≅ M⁺_{k−½}`. The Hecke
equivariance (Shimura's lift) is not here.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel

variable {k : ℤ} {d : ℤ → ℂ} {f : ℂ → ℂ → ℂ}

/-- The theta components of `Σ d(4n − r²) qⁿζʳ`: `b_μ(D) = d(D)` on `D ≡ −μ² (4)`. -/
noncomputable def discFamily (d : ℤ → ℂ) : ZMod (2 * 1) → ℤ → ℂ :=
  jacobiCoeffFamily 1 (fun n r ↦ jc d n r)

theorem discFamily_neg (μ : ZMod (2 * 1)) : discFamily d (-μ) = discFamily d μ := by
  have : -μ = μ := by revert μ; decide
  rw [this]

section disc

variable (hf : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))

include hf in
theorem qsummable_discFamily (μ : ZMod (2 * 1)) : QSummable (discFamily d μ) := by
  intro y hy
  set τ₀ : ℂ := ((4 * y : ℝ) : ℂ) * I with hτ₀
  have hτ₀im : τ₀.im = 4 * y := by simp [hτ₀]
  have hτ₀pos : 0 < τ₀.im := by rw [hτ₀im]; positivity
  have hs := (summable_norm_iff.mpr (hf τ₀ hτ₀pos 0).summable).comp_injective
    (i := fun n : ℤ ↦ (n, (μ.val : ℤ))) (fun a b h ↦ by simpa using h)
  have hg : Function.Injective (fun n : ℤ ↦ 4 * ((1 : ℕ) : ℤ) * n - (μ.val : ℤ) ^ 2) := by
    intro a b hab
    simp only [sub_left_inj] at hab
    exact mul_left_cancel₀ (by norm_num) hab
  refine (hg.summable_iff ?_).mp ?_
  · intro D hD
    unfold discFamily jacobiCoeffFamily
    split_ifs with h0
    · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h0
      exact absurd ⟨n, by simp only; linarith⟩ hD
    · simp
  · refine (hs.mul_right (Real.exp (2 * π * (μ.val : ℝ) ^ 2 * y))).congr fun n ↦ ?_
    simp only [Function.comp_apply, discFamily, jacobiCoeffFamily_apply, mul_zero, add_zero,
      norm_mul, norm_cexp_qn, hτ₀im]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **The theta components of a coefficient function with an expansion.** -/
noncomputable def discComp (hd0 : ∀ N ≤ 0, d N = 0) : CompData 1 where
  b := discFamily d
  qsummable := qsummable_discFamily hf
  nonpos := jacobiCoeffFamily_nonpos (c := fun n r ↦ jc d n r)
    (fun n r h ↦ by simp only [jc]; exact hd0 _ (by simpa using h))
  support := fun μ D h ↦ by simp only [discFamily, jacobiCoeffFamily, h, ↓reduceIte]
  neg := discFamily_neg

theorem discComp_jc (hd0 : ∀ N ≤ 0, d N = 0) (n r : ℤ) :
    (discComp hf hd0).jc n r = jc d n r := by
  obtain ⟨l, hl⟩ := two_mul_dvd_val_sub 1 (μ := (r : ZMod (2 * 1))) (x := r) rfl
  set v : ℤ := ((r : ZMod (2 * 1)).val : ℤ) with hv
  have e : v = r + 2 * l := by push_cast at hl; linarith
  unfold CompData.jc discComp discFamily jacobiCoeffFamily
  simp only
  rw [← hv, show 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 + v ^ 2 = 4 * ((1 : ℕ) : ℤ) * (n + r * l + l ^ 2) by
    rw [e]; push_cast; ring]
  simp only [Int.mul_emod_right, ↓reduceIte]
  rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  unfold jc
  congr 1
  rw [e]
  ring

theorem discComp_jacobiFun (hd0 : ∀ N ≤ 0, d N = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (discComp hf hd0).jacobiFun τ z = f τ z := by
  refine ((discComp hf hd0).hasSum_jacobiFun hτ z).unique ?_
  simp_rw [discComp_jc hf hd0]
  exact hf τ hτ z

/-- **The `S`-law of the components** from the `S`-law of the function. -/
theorem discComp_sLaw (hd0 : ∀ N ≤ 0, d N = 0)
    (hfS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z) :
    (discComp hf hd0).SLaw k := by
  intro τ hτ μ
  set F := discComp hf hd0 with hFdef
  have hY := eq_zero_of_sum_thetaIndex (N := 1) (im_neg_inv_pos_level hτ)
    (A := fun μ ↦ F.comp μ (-1 / τ) - sFactorLevel 1 k τ * zFourier 1 (fun ν ↦ F.comp ν τ) μ)
    ?_ μ
  · exact sub_eq_zero.mp hY
  intro w
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw : w = (τ * w) / τ := by field_simp
  rw [hw]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [F.sum_sLaw_thetaIndex hτ (τ * w)]
  have h1 : ∑ μ : ZMod (2 * 1), F.comp μ (-1 / τ) * thetaIndex 1 μ.val (-1 / τ) (τ * w / τ) =
      F.jacobiFun (-1 / τ) (τ * w / τ) := rfl
  rw [h1, discComp_jacobiFun hf hd0 (im_neg_inv_pos_level hτ),
    discComp_jacobiFun hf hd0 hτ, hfS τ hτ (τ * w)]
  push_cast
  ring_nf

end disc

/-- **Every coefficient function of `jacobiCuspCoeffs k` is that of a Jacobi cusp form.** -/
theorem exists_jacobiForm_of_mem (hd : d ∈ jacobiCuspCoeffs k) :
    ∃ φ : JacobiForm k 1, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z) := by
  obtain ⟨hd0, -, f, hf, hfS⟩ := hd
  refine ⟨(discComp hf hd0).toJacobiForm (discComp_sLaw hf hd0 hfS),
    fun τ hτ z ↦ ?_⟩
  rw [CompData.toJacobiForm_toFun, discComp_jacobiFun hf hd0 hτ]
  exact hf τ hτ z

/-- **The coefficient space of `J^cusp_{k,1}` is that of `S⁺_{k−½}(Γ₀(4))`**, for `k = 2m ≥ 4`. -/
theorem mem_jacobiCuspCoeffs_iff_plus {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (c : ℤ → ℂ) :
    c ∈ jacobiCuspCoeffs k ↔ ∃ H : PlusCuspForm k, H.coeff = c := by
  constructor
  · intro hc
    obtain ⟨φ, hφ⟩ := exists_jacobiForm_of_mem hc
    refine ⟨toPlusCuspForm hkm hm hc.1 φ hφ, ?_⟩
    rw [toPlusCuspForm_coeff]
    funext N
    unfold discPart
    split_ifs with h
    · rfl
    · exact (hc.2.1 N (by omega)).symm
  · rintro ⟨H, rfl⟩
    have hdisc : discPart H.coeff = H.coeff := by
      funext N
      unfold discPart
      split_ifs with h
      · rfl
      · exact (not_imp_comm.mp (H.coeff_plus N) h).symm
    rw [← hdisc]
    exact discPart_mem_jacobiCuspCoeffs (H.toJacobiForm ⟨m, by omega⟩)
      (fun _ hτ z ↦ H.hasSum_jacobiFun hτ z) H.coeff_nonpos

/-- **Kohnen's count**: the coefficient functions of `S⁺_{k−½}(Γ₀(4))`, `k = 2m ≥ 4`, form a space
(`jacobiCuspCoeffs k`, by `mem_jacobiCuspCoeffs_iff_plus`) of dimension `dim S_{2k−2}(SL₂(ℤ))`. -/
theorem finrank_plusCuspCoeffs (m : ℕ) :
    Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) =
      Module.finrank ℂ (CuspForm 𝒮ℒ (4 * m - 2)) := by
  rw [finrank_jacobiCuspCoeffs_eq_cuspForm ⟨m, by ring⟩,
    show 2 * ((2 * m : ℕ) : ℤ) - 2 = 4 * m - 2 by push_cast; ring]

end TauTrack.Siegel.PlusSpace
