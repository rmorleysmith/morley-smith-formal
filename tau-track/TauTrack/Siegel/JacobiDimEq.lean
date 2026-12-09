module

public import TauTrack.Siegel.JacobiDimBound

/-!
# `dim J^cusp_{k,1} = dim S_{2k−2}` in every even weight

`JacobiDimBound.lean` proved `dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}` by the Taylor development
at `z = 0`. Here the reverse inequality, so equality, and with Mathlib's level-one dimension formula
(`ModularForm.dimension_level_one`, `CuspForm.discriminantEquiv`) the count `dim S_{2k−2}`.

* `jmul a d`: the coefficient function `N ↦ Σ_m a(m) d(N − 4m)` of `g·φ`, for `g = Σ a(m)qᵐ` and
  `φ = Σ d(4n − r²)qⁿζʳ`. `hasSum_jmul` is the Cauchy product, `jmul_mem`: a level-one modular form
  of weight `j` times a Jacobi cusp form of weight `k` and index 1 is one of weight `j + k`.
* Taylor coefficients multiply: `jAfin_jmul`, `jBfin_jmul` (`χ₀(gφ) = gχ₀(φ)`, `χ₂(gφ) = gχ₂(φ)`).
* `φ_{12,1}` has `χ₀ = 12q + …` (`jAfin_phiTwelve_one`); `φ_{10,1}` has `χ₀ = 0` (`jAfin_phiTen`,
  from `ϑ(τ, 0) = 0`, `thetaOne_zero`) and `χ₂ = −8π²q + …` (`jBfin_phiTen_one`).
* **`jacobiPair_injective`**: `(g, g′) ↦ gφ_{12,1} + g′φ_{10,1}` from `M_{k−12} × M_{k−10}` to
  `J^cusp_{k,1}` is injective.
* **`finrank_jacobiCuspCoeffs`**: `dim J^cusp_{k,1} = dim S_k + dim S_{k+2}` for even `k`, and
  **`finrank_jacobiCuspCoeffs_eq_cuspForm`**: `= dim S_{2k−2}(SL₂(ℤ))` for even `k ≥ 2`.
* **`jacobiPair_bijective`**: every Jacobi cusp form of index 1 is `gφ_{12,1} + g′φ_{10,1}` for unique
  `g ∈ M_{k−12}`, `g′ ∈ M_{k−10}`.

Classical: Eichler–Zagier (1985), Theorem 3.5 and §9 (`J_{k,1} = M_{k−4}E_{4,1} ⊕ M_{k−6}E_{6,1}`, and
for cusp forms `φ_{10,1}`, `φ_{12,1}` as generators) `[memory]`. The equality
`dim J^cusp_{k,1} = dim S_{2k−2}` is the count behind Kohnen's `S⁺_{k−½}(Γ₀(4)) ≅ S_{2k−2}` and the
Saito–Kurokawa lift.
-/

@[expose] public section

open Complex ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-! ## Multiplying by a `q`-series -/

/-- `(a ⋆ d)(N) = Σ_{m ≥ 0} a(m) d(N − 4m)`: the coefficient function of `g·φ` for
`g = Σ a(m)qᵐ` and `φ = Σ d(4n − r²)qⁿζʳ`. -/
noncomputable def jmul (a : ℕ → ℂ) (d : ℤ → ℂ) (N : ℤ) : ℂ :=
  ∑ m ∈ Finset.range (N.toNat + 1), a m * d (N - 4 * m)

theorem jmul_eq_sum {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {N : ℤ} {M : ℕ}
    (hM : N.toNat + 1 ≤ M) : jmul a d N = ∑ m ∈ Finset.range M, a m * d (N - 4 * m) := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr hM) fun m _ hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [hneg _ (by omega), mul_zero]

theorem jc_jmul {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {n r : ℤ} {M : ℕ}
    (hM : (4 * n - r ^ 2).toNat + 1 ≤ M) :
    jc (jmul a d) n r = ∑ m ∈ Finset.range M, a m * jc d (n - m) r := by
  unfold jc
  rw [jmul_eq_sum hneg hM]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  ring

/-- **The Cauchy product**: `g(τ)·φ(τ, z)` has coefficients `jmul a d`. -/
theorem hasSum_jmul {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {τ z G F : ℂ}
    (hG : HasSum (fun m : ℕ ↦ a m * cexp (2 * π * I * (m * τ))) G)
    (hF : HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) F) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (jmul a d) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (G * F) := by
  have hGn : Summable fun m : ℕ ↦ ‖a m * cexp (2 * π * I * (m * τ))‖ :=
    (summable_norm_iff (E := ℂ)).mpr hG.summable
  have hFn : Summable fun nr : ℤ × ℤ ↦
      ‖jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))‖ :=
    (summable_norm_iff (E := ℂ)).mpr hF.summable
  set g : ℕ → ℂ := fun m ↦ a m * cexp (2 * π * I * (m * τ)) with hg
  set f : ℤ × ℤ → ℂ := fun nr ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) with hf
  have hS : Summable fun x : ℕ × (ℤ × ℤ) ↦ g x.1 * f x.2 :=
    summable_mul_of_summable_norm (f := g) (g := f) hGn hFn
  have hP : HasSum (fun x : ℕ × (ℤ × ℤ) ↦ g x.1 * f x.2) (G * F) := HasSum.mul hG hF hS
  let e : (ℤ × ℤ) × ℕ ≃ ℕ × (ℤ × ℤ) :=
    ⟨fun x ↦ (x.2, (x.1.1 - x.2, x.1.2)), fun y ↦ ((y.2.1 + y.1, y.2.2), y.1),
      fun x ↦ by ext <;> simp, fun y ↦ by ext <;> simp⟩
  have hP' : HasSum (fun x : (ℤ × ℤ) × ℕ ↦ g x.2 * f (x.1.1 - x.2, x.1.2)) (G * F) :=
    e.hasSum_iff.mpr hP
  refine hP'.prod_fiberwise fun nr ↦ ?_
  obtain ⟨n, r⟩ := nr
  rw [jc_jmul hneg (M := (4 * n - r ^ 2).toNat + 1) le_rfl, Finset.sum_mul]
  convert hasSum_sum_of_ne_finset_zero (s := Finset.range ((4 * n - r ^ 2).toNat + 1))
    (f := fun c : ℕ ↦ g c * f (n - c, r)) ?_ using 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hg, hf]
    have hx : cexp (2 * π * I * ((m : ℂ) * τ)) *
        cexp (2 * π * I * (((n - m : ℤ) : ℂ) * τ + (r : ℂ) * z)) =
        cexp (2 * π * I * ((n : ℂ) * τ + (r : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hx]
    ring
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have h0 : jc d (n - m) r = 0 := by
      unfold jc
      apply hneg
      generalize r ^ 2 = t at hm ⊢
      omega
    simp only [hf, h0, zero_mul, mul_zero]
  · infer_instance

/-! ## Level-one modular forms as `q`-series with an `S`-law -/

/-- A level-one modular form at `−1/τ`: `g(−1/τ) = τʲ g(τ)`. -/
theorem modularForm_ofComplex_S {j : ℤ} (g : ModularForm 𝒮ℒ j) {τ : ℂ} (hτ : 0 < τ.im) :
    g (ofComplex (-1 / τ)) = τ ^ j * g (ofComplex τ) := by
  set w : ℍ := ⟨τ, hτ⟩
  have him := im_neg_inv_pos hτ
  rw [ofComplex_apply_of_im_pos him, ofComplex_apply_of_im_pos hτ]
  have hS : (⟨-1 / τ, him⟩ : ℍ) = ModularGroup.S • w := by
    rw [modular_S_smul]
    apply UpperHalfPlane.ext
    show -1 / τ = (-τ)⁻¹
    rw [inv_neg, neg_div, one_div]
  have hinv : ⇑g ∣[j] ModularGroup.S = ⇑g := by
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      SlashInvariantFormClass.slash_action_eq g _ (MonoidHom.mem_range.mpr ⟨_, rfl⟩)]
  have hs := congrFun hinv w
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S] at hs
  have hτ0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  rw [hS]
  show g (ModularGroup.S • w) = (w : ℂ) ^ j * g w
  rw [← hs, mul_left_comm, ← zpow_add₀ hτ0, add_neg_cancel, zpow_zero, mul_one]

/-- The `q`-expansion of a level-one modular form, as a series in `e^{2πimτ}`. -/
theorem hasSum_modularForm {j : ℤ} (g : ModularForm 𝒮ℒ j) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 g).coeff m * cexp (2 * π * I * (m * τ)))
      (g (ofComplex τ)) := by
  have h := ModularForm.hasSum_qExpansion (f := g) one_pos one_mem_strictPeriods_SL (ofComplex τ)
  convert h using 2 with m
  rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos hτ, ← Complex.exp_natCast_mul]
  simp only [Complex.ofReal_one, div_one]
  rw [show (m : ℂ) * (2 * π * I * τ) = 2 * π * I * (m * τ) by ring]

/-- **A modular form times a Jacobi cusp form**: for `g ∈ M_j(SL₂(ℤ))` and `d ∈ J^cusp_{k,1}`,
`g·φ ∈ J^cusp_{j+k,1}`. -/
theorem jmul_mem {j k K : ℤ} (hK : K = j + k) (g : ModularForm 𝒮ℒ j) {d : ℤ → ℂ}
    (hd : d ∈ jacobiCuspCoeffs k) :
    jmul (fun m ↦ (qExpansion 1 g).coeff m) d ∈ jacobiCuspCoeffs K := by
  obtain ⟨hd0, hd4, f, hf, hfS⟩ := hd
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_, fun τ z ↦ g (ofComplex τ) * f τ z, fun τ hτ z ↦ ?_,
    fun τ hτ z ↦ ?_⟩
  · exact Finset.sum_eq_zero fun m _ ↦ by rw [hd0 _ (by omega), mul_zero]
  · exact Finset.sum_eq_zero fun m _ ↦ by rw [hd4 _ (by omega), mul_zero]
  · exact hasSum_jmul hd0 (hasSum_modularForm g hτ) (hf τ hτ z)
  · have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    simp only
    rw [modularForm_ofComplex_S g hτ, hfS τ hτ z, hK, zpow_add₀ hτ0]
    ring

/-- `g ↦ g·φ` as a linear map `M_j → J^cusp_{K,1}`, `K = j + k`. -/
noncomputable def jmulMap {j k K : ℤ} (hK : K = j + k) {d : ℤ → ℂ}
    (hd : d ∈ jacobiCuspCoeffs k) : ModularForm 𝒮ℒ j →ₗ[ℂ] jacobiCuspCoeffs K where
  toFun g := ⟨jmul (fun m ↦ (qExpansion 1 g).coeff m) d, jmul_mem hK g hd⟩
  map_add' g g' := by
    apply Subtype.ext
    funext N
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL g g']
    simp only [jmul, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    apply Subtype.ext
    funext N
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [jmul, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem jmulMap_apply {j k K : ℤ} (hK : K = j + k) {d : ℤ → ℂ} (hd : d ∈ jacobiCuspCoeffs k)
    (g : ModularForm 𝒮ℒ j) :
    (jmulMap hK hd g : ℤ → ℂ) = jmul (fun m ↦ (qExpansion 1 g).coeff m) d := rfl

/-! ## Taylor coefficients of a product -/

theorem sum_Icc_jc_mul_eq {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (w : ℤ → ℂ) {n R : ℤ}
    (hR : 2 * n ≤ R) :
    ∑ r ∈ Finset.Icc (-R) R, jc d n r * w r =
      ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), jc d n r * w r := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hR) fun r _ hr ↦ ?_
  rw [jc_eq_zero_of_not_mem_Icc hneg hr, zero_mul]

/-- The weighted `r`-sums of `g·φ` are the Cauchy products of `g` with those of `φ`. -/
theorem sum_jc_jmul {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (w : ℤ → ℂ) (n : ℤ) :
    ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), jc (jmul a d) n r * w r =
      ∑ m ∈ Finset.range ((4 * n).toNat + 1),
        a m * ∑ r ∈ Finset.Icc (-(2 * (n - m))) (2 * (n - m)), jc d (n - m) r * w r := by
  calc _ = ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), ∑ m ∈ Finset.range ((4 * n).toNat + 1),
        a m * (jc d (n - m) r * w r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [jc_jmul hneg (M := (4 * n).toNat + 1)
          (by have h := sq_nonneg r; generalize r ^ 2 = t at h ⊢; omega), Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.mul_sum, sum_Icc_jc_mul_eq hneg w (by omega)]

/-- `χ₀(g·φ) = g·χ₀(φ)`. -/
theorem jAfin_jmul {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (n : ℤ) :
    jAfin (jmul a d) n = ∑ m ∈ Finset.range ((4 * n).toNat + 1), a m * jAfin d (n - m) := by
  simpa [jAfin] using sum_jc_jmul (a := a) hneg (fun _ ↦ 1) n

theorem jBfin_eq (d : ℤ → ℂ) (n : ℤ) :
    jBfin d n = ∑ r ∈ Finset.Icc (-(2 * n)) (2 * n), jc d n r * (jW (0, r) * jW (0, r)) := by
  unfold jBfin
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [jW]; ring

/-- `χ₂(g·φ) = g·χ₂(φ)`. -/
theorem jBfin_jmul {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (n : ℤ) :
    jBfin (jmul a d) n = ∑ m ∈ Finset.range ((4 * n).toNat + 1), a m * jBfin d (n - m) := by
  simp only [jBfin_eq]
  exact sum_jc_jmul hneg _ n

theorem jAfin_nonpos {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {n : ℤ} (hn : n ≤ 0) :
    jAfin d n = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by unfold jc; exact hneg _ (by nlinarith [sq_nonneg r])

theorem jBfin_nonpos {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) {n : ℤ} (hn : n ≤ 0) :
    jBfin d n = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by unfold jc; rw [hneg _ (by nlinarith [sq_nonneg r])]; ring

/-- **Leading terms**: if `A` vanishes at `n ≤ 0`, `A(1) ≠ 0`, and every Cauchy product
`Σ_m a(m) A(n − m)` vanishes, then `a = 0`. -/
theorem eq_zero_of_conv_eq_zero {a : ℕ → ℂ} {A : ℤ → ℂ} (hA0 : ∀ n ≤ 0, A n = 0) (hA1 : A 1 ≠ 0)
    (h : ∀ n : ℤ, ∑ m ∈ Finset.range ((4 * n).toNat + 1), a m * A (n - m) = 0) (m : ℕ) :
    a m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h (m + 1)
    rw [Finset.sum_eq_single m] at hm
    · rw [show ((m : ℤ) + 1 - m) = 1 by ring] at hm
      exact (mul_eq_zero.mp hm).resolve_right hA1
    · intro b _ hbm
      rcases lt_or_gt_of_ne hbm with hb | hb
      · rw [ih b hb, zero_mul]
      · rw [hA0 _ (by omega), mul_zero]
    · intro hm'
      exfalso
      rw [Finset.mem_range] at hm'
      omega

/-! ## `φ_{10,1}` and `φ_{12,1}` -/

theorem thetaOneTerm_neg_one_sub (n : ℤ) (τ : ℂ) :
    thetaOneTerm (-1 - n) τ 0 = -thetaOneTerm n τ 0 := by
  have h : thetaOneTerm (-1 - n) τ 0 =
      thetaOneTerm n τ 0 * cexp (-((n : ℂ) * (2 * π * I)) - π * I) := by
    unfold thetaOneTerm
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- `ϑ(τ, 0) = 0`: the terms `n` and `−1 − n` cancel. -/
theorem thetaOne_eq_zero_at_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaOne τ 0 = 0 := by
  have h := hasSum_thetaOneTerm hτ 0
  let e : ℤ ≃ ℤ := ⟨fun n ↦ -1 - n, fun n ↦ -1 - n, fun n ↦ by ring, fun n ↦ by ring⟩
  have h' : HasSum (fun n ↦ thetaOneTerm (-1 - n) τ 0) (thetaOne τ 0) := e.hasSum_iff.mpr h
  simp only [thetaOneTerm_neg_one_sub] at h'
  have := h'.unique h.neg
  linear_combination this / 2

/-- The coefficient function of `φ_{10,1}`. -/
noncomputable def phiTenCoeff : ℤ → ℂ := discPart phiC0

/-- The coefficient function of `φ_{12,1}`. -/
noncomputable def phiTwelveCoeff : ℤ → ℂ := discPart phiTwelveC0

theorem phiTenCoeff_nonpos : ∀ N ≤ 0, phiTenCoeff N = 0 := discPart_neg phiC0_nonpos

theorem phiTwelveCoeff_nonpos : ∀ N ≤ 0, phiTwelveCoeff N = 0 := discPart_neg phiTwelveC0_nonpos

theorem phiTenCoeff_mem : phiTenCoeff ∈ jacobiCuspCoeffs 10 :=
  discPart_mem_jacobiCuspCoeffs phiTenForm hasSum_jc_phiC0 phiC0_nonpos

theorem phiTwelveCoeff_mem : phiTwelveCoeff ∈ jacobiCuspCoeffs 12 :=
  discPart_mem_jacobiCuspCoeffs phiTwelveForm hasSum_jc_phiTwelveC0 phiTwelveC0_nonpos

/-- `χ₀(φ_{10,1}) = φ_{10,1}(τ, 0) = 0`. -/
theorem jAfin_phiTen (n : ℤ) : jAfin phiTenCoeff n = 0 := by
  have hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc phiTenCoeff nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (phiTenForm.toFun τ z) := fun τ hτ z ↦ by
    simpa only [phiTenCoeff, jc_discPart] using hasSum_jc_phiC0 τ hτ z
  rw [← jAcoef_eq_jAfin phiTenCoeff_nonpos]
  refine qser_coeff_eq_zero_of_eq_zero (chi_fiber0 hexp).1 (jAcoef_nonpos phiTenCoeff_nonpos)
    (fun τ hτ ↦ ?_) n
  rw [← f_zero_eq_qser hexp hτ]
  show phiTen τ 0 = 0
  rw [phiTen, thetaOne_eq_zero_at_zero hτ]
  ring

/-- `χ₀(φ_{12,1}) = 12q + ⋯`. -/
theorem jAfin_phiTwelve_one : jAfin phiTwelveCoeff 1 = 12 := by
  unfold jAfin
  rw [show Finset.Icc (-(2 * (1 : ℤ))) (2 * 1) = {-2, -1, 0, 1, 2} by decide]
  simp [jc, phiTwelveCoeff, discPart, phiTwelveC0_three, phiTwelveC0_four,
    phiTwelveC0_nonpos 0 le_rfl]
  norm_num

/-- `χ₂(φ_{10,1}) = −8π²q + ⋯`. -/
theorem jBfin_phiTen_one : jBfin phiTenCoeff 1 = -(8 * π ^ 2) := by
  unfold jBfin
  rw [show Finset.Icc (-(2 * (1 : ℤ))) (2 * 1) = {-2, -1, 0, 1, 2} by decide]
  simp [jc, jW, phiTenCoeff, discPart, phiC0_three, phiC0_nonpos 0 le_rfl]
  ring_nf
  simp [Complex.I_sq]

/-! ## The pair map -/

/-- `(g, g′) ↦ g·φ_{12,1} + g′·φ_{10,1}`, from `M_{k−12} × M_{k−10}` to `J^cusp_{k,1}`. -/
noncomputable def jacobiPair (k : ℤ) :
    ModularForm 𝒮ℒ (k - 12) × ModularForm 𝒮ℒ (k - 10) →ₗ[ℂ] jacobiCuspCoeffs k :=
  (jmulMap (by ring) phiTwelveCoeff_mem).coprod (jmulMap (by ring) phiTenCoeff_mem)

theorem jmul_zero_left (d : ℤ → ℂ) : jmul (fun _ ↦ 0) d = 0 := by
  funext N
  simp [jmul]

theorem jAfin_add (d e : ℤ → ℂ) (n : ℤ) : jAfin (d + e) n = jAfin d n + jAfin e n := by
  simp [jAfin, jc, Finset.sum_add_distrib]

theorem qExpansion_eq_zero_of_coeff {j : ℤ} {g : ModularForm 𝒮ℒ j}
    (h : ∀ m, (qExpansion 1 g).coeff m = 0) : g = 0 :=
  (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL g).mp
    (PowerSeries.ext fun m ↦ by simpa using h m)

/-- **The pair map is injective**: `χ₀` sees `g` through `χ₀(φ_{12,1}) = 12q + ⋯` (and
`χ₀(φ_{10,1}) = 0`), then `χ₂` sees `g′` through `χ₂(φ_{10,1}) = −8π²q + ⋯`. -/
theorem jacobiPair_injective (k : ℤ) : Function.Injective (jacobiPair k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨g, g'⟩ h
  have h' := congrArg Subtype.val h
  simp only [jacobiPair, LinearMap.coprod_apply, Submodule.coe_add, jmulMap_apply,
    ZeroMemClass.coe_zero] at h'
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 g).coeff m with ha_def
  set b : ℕ → ℂ := fun m ↦ (qExpansion 1 g').coeff m with hb_def
  have ha : ∀ m, a m = 0 := by
    refine eq_zero_of_conv_eq_zero (A := jAfin phiTwelveCoeff)
      (fun n hn ↦ jAfin_nonpos phiTwelveCoeff_nonpos hn)
      (by rw [jAfin_phiTwelve_one]; norm_num) fun n ↦ ?_
    have hn := congrArg (fun d ↦ jAfin d n) h'
    simp only [jAfin_add, jAfin_jmul phiTwelveCoeff_nonpos, jAfin_jmul phiTenCoeff_nonpos,
      jAfin_phiTen, mul_zero, Finset.sum_const_zero, add_zero] at hn
    rw [hn]
    simp [jAfin, jc]
  have ha' : a = fun _ ↦ 0 := funext ha
  rw [ha', jmul_zero_left, zero_add] at h'
  have hb : ∀ m, b m = 0 := by
    have hB : jBfin phiTenCoeff 1 ≠ 0 := by
      rw [jBfin_phiTen_one]
      have := Real.pi_pos
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr this.ne')))
    refine eq_zero_of_conv_eq_zero (A := jBfin phiTenCoeff)
      (fun n hn ↦ jBfin_nonpos phiTenCoeff_nonpos hn) hB fun n ↦ ?_
    have hn := congrArg (fun d ↦ jBfin d n) h'
    simp only [jBfin_jmul phiTenCoeff_nonpos] at hn
    rw [hn]
    simp [jBfin, jc]
  exact Prod.ext (qExpansion_eq_zero_of_coeff ha) (qExpansion_eq_zero_of_coeff hb)

/-! ## Dimensions -/

/-- Mathlib's level-one dimension formula, as `levelOneDimM`, and `0` in negative weight. -/
theorem finrank_modularForm_levelOne {j : ℤ} (hj : Even j) :
    Module.finrank ℂ (ModularForm 𝒮ℒ j) = if j < 0 then 0 else levelOneDimM j.toNat := by
  split_ifs with h
  · exact Module.finrank_eq_zero_of_rank_eq_zero (ModularForm.levelOne_neg_weight_rank_zero h)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
    have hn : Even n := by exact_mod_cast hj
    rw [Int.toNat_natCast]
    apply Module.finrank_eq_of_rank_eq
    rw [ModularForm.dimension_level_one n hn]
    unfold levelOneDimM
    by_cases h2 : n % 12 = 2
    · have h2' : n ≡ 2 [MOD 12] := h2
      simp only [h2', h2, ↓reduceIte]
    · have h2' : ¬ n ≡ 2 [MOD 12] := h2
      simp only [h2', h2, ↓reduceIte]

theorem finrank_modularForm_sub_twelve {k : ℕ} (hk : Even k) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((k : ℤ) - 12)) = levelOneDimS k := by
  obtain ⟨j, rfl⟩ := hk
  rw [finrank_modularForm_levelOne ⟨(j : ℤ) - 6, by push_cast; ring⟩]
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

theorem finrank_modularForm_sub_ten {k : ℕ} (hk : Even k) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((k : ℤ) - 10)) = levelOneDimS (k + 2) := by
  obtain ⟨j, rfl⟩ := hk
  rw [finrank_modularForm_levelOne ⟨(j : ℤ) - 5, by push_cast; ring⟩]
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

/-- **`dim J^cusp_{k,1} = dim S_k + dim S_{k+2}`** for every even `k`. -/
theorem finrank_jacobiCuspCoeffs {k : ℕ} (hk : Even k) :
    Module.finrank ℂ (jacobiCuspCoeffs k) = levelOneDimS k + levelOneDimS (k + 2) := by
  refine le_antisymm (finrank_jacobiCuspCoeffs_le k) ?_
  have h := LinearMap.finrank_le_finrank_of_injective (jacobiPair_injective (k : ℤ))
  rwa [Module.finrank_prod, finrank_modularForm_sub_twelve hk, finrank_modularForm_sub_ten hk] at h

/-- **`dim J^cusp_{k,1} = dim S_{2k−2}(SL₂(ℤ))`** for every even `k`. -/
theorem finrank_jacobiCuspCoeffs_eq_cuspForm {k : ℕ} (hk : Even k) :
    Module.finrank ℂ (jacobiCuspCoeffs k) = Module.finrank ℂ (CuspForm 𝒮ℒ (2 * k - 2)) := by
  rw [finrank_jacobiCuspCoeffs hk, LinearEquiv.finrank_eq CuspForm.discriminantEquiv,
    finrank_modularForm_levelOne ⟨(k : ℤ) - 7, by ring⟩]
  obtain ⟨j, rfl⟩ := hk
  unfold levelOneDimS levelOneDimM
  split_ifs <;> omega

/-- **Every Jacobi cusp form of index 1 is `g·φ_{12,1} + g′·φ_{10,1}`**, with `g ∈ M_{k−12}` and
`g′ ∈ M_{k−10}` unique. -/
theorem jacobiPair_bijective {k : ℕ} (hk : Even k) : Function.Bijective (jacobiPair (k : ℤ)) := by
  refine ⟨jacobiPair_injective k, ?_⟩
  have h : Module.finrank ℂ (ModularForm 𝒮ℒ ((k : ℤ) - 12) × ModularForm 𝒮ℒ ((k : ℤ) - 10)) =
      Module.finrank ℂ (jacobiCuspCoeffs k) := by
    rw [Module.finrank_prod, finrank_modularForm_sub_twelve hk, finrank_modularForm_sub_ten hk,
      finrank_jacobiCuspCoeffs hk]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (jacobiPair_injective k)

end TauTrack.Siegel
