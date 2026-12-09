module

public import TauTrack.PsiRankinSelberg.ShimuraUnfold
public import TauTrack.PsiRankinSelberg.EtaFricke
public import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
public import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Substitution by an element normalising `Γ₀(N)`

S69 stage 5(c), Lean piece (a) (`docs/S69-RANKIN-SELBERG-P.md`). Let `D_N = domainN N` be the
fundamental domain of `Γ̄₀(N)` tiled by translates of `𝒟ᵒ`. If `α ∈ GL(2, ℝ)` normalises the image
of `Γ₀(N)` and `F` is `Γ₀(N)`-invariant, then

  `∫_{D_N} F(α z) dμ = ∫_{D_N} F(z) dμ`

(`setIntegral_domainN_comp_smul`). The proof: `α • D_N` is again a fundamental domain for
`Γ̄₀(N)` (TauCeti's `isFundamentalDomain_smul_of_inv_conjAct_eq`), the invariant measure on `ℍ` is
`GL(2, ℝ)`-invariant, and integrals of an invariant function over two fundamental domains agree
(Mathlib's `IsFundamentalDomain.setIntegral_eq`). No integrability is needed: both sides are `0`
together when `F` is not integrable.

The three normalising maps of the dual integral at level `144`:

* **Fricke** `W_N = !![0, -1; N, 0]` normalises `Γ₀(N)` at every level
  (`conjAct_frickeGL_Gamma0`; TauCeti has the `Γ₁(N)` statement and the matrix identities);
* **the translations** `z ↦ z + k/12` normalise `Γ₀(144)` (`conjAct_upperRightHom_Gamma0_144`):
  for `γ = (a, b; c, d) ∈ Γ₀(144)`, `ad ≡ 1 (12)` and `(ℤ/12)ˣ` has exponent `2`, so
  `a ≡ d (12)` (`twelve_dvd_sub`) and the conjugate `(a − kc/12, b + k(a − d)/12 − k²c/144;
  c, d + kc/12)` is integral;
* **`Γ₀(12)`** normalises `Γ₀(144)` (`conjAct_mapGL_Gamma0_12`): for `σ = (p, q; r, s)` with
  `12 ∣ r`, the lower-left entry of `σ⁻¹γσ` is `rp(d − a) − r²b + p²c`, divisible by `144`.

All three are the statement that `Γ₀(144)` is normal in `M⁻¹ SL(2, ℤ) M`, `M = diag(12, 1)`.
-/

@[expose] public section

open Complex MeasureTheory UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open TauTrack.PsiRankinSelberg.UnfoldGamma0 TauTrack.PsiRankinSelberg.ShimuraUnfold
open scoped MatrixGroups Pointwise

namespace TauTrack.PsiRankinSelberg.NormalizerSubst

/-! ### The general substitution -/

/-- `Γ₀(N)`-invariance, read on `Γ̄₀(N)`. -/
theorem invariant_Gamma0bar {N : ℕ} {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, F (γ • z) = F z) :
    ∀ (g : Gamma0bar N) (z : ℍ), F ((g : PSL(2, ℤ)) • z) = F z := by
  rintro ⟨_, γ, hγ, rfl⟩ z
  simpa only [QuotientGroup.mk'_apply, pslMk_smul] using hF γ hγ z

/-- **Substitution by a normaliser.** If `α ∈ GL(2, ℝ)` normalises the image of `Γ₀(N)` and `F`
is `Γ₀(N)`-invariant, then `∫_{D_N} F(α z) = ∫_{D_N} F(z)`. -/
theorem setIntegral_domainN_comp_smul {N : ℕ} {α : GL (Fin 2) ℝ}
    (hα : ConjAct.toConjAct α⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ))
    {F : ℍ → ℂ} (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, F (γ • z) = F z) :
    ∫ z in domainN N, F (α • z) = ∫ z in domainN N, F z := by
  have hD := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo (Gamma0bar N)
  have hD' := ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq hα hD
  rw [← (measurePreserving_smul α volume).setIntegral_image_emb
    (measurableEmbedding_const_smul α) F, Set.image_smul]
  exact hD'.setIntegral_eq hD (invariant_Gamma0bar hF)

/-- **Normalising from the two products.** If every `γ ∈ Γ` moves across `α` on either side
inside `Γ`, then `α` normalises the image of `Γ`. -/
theorem conjAct_eq_of_mul {Γ : Subgroup SL(2, ℤ)} {α : GL (Fin 2) ℝ}
    (h₁ : ∀ γ ∈ Γ, ∃ δ ∈ Γ, mapGL ℝ γ * α = α * mapGL ℝ δ)
    (h₂ : ∀ γ ∈ Γ, ∃ δ ∈ Γ, α * mapGL ℝ γ = mapGL ℝ δ * α) :
    ConjAct.toConjAct α⁻¹ • Γ.map (mapGL ℝ) = Γ.map (mapGL ℝ) := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, hτy⟩
    obtain ⟨δ, hδ, hmul⟩ := h₁ τ hτ
    refine ⟨δ, hδ, ?_⟩
    rw [hτy] at hmul
    refine (mul_left_cancel (a := α) ?_).symm
    rw [← hmul]
    group
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨δ, hδ, hmul⟩ := h₂ σ hσ
    refine ⟨δ, hδ, ?_⟩
    rw [hmul]
    group

/-! ### Fricke -/

/-- **`W_N` normalises `Γ₀(N)`.** -/
theorem conjAct_frickeGL_Gamma0 (N : ℕ) [NeZero N] :
    ConjAct.toConjAct (frickeGL ℝ N)⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ) :=
  conjAct_eq_of_mul
    (fun γ hγ ↦ ⟨frickeConjSL ⟨γ, hγ⟩, frickeConjSL_mem_Gamma0 _, mapGL_mul_frickeGL ℝ ⟨γ, hγ⟩⟩)
    (fun γ hγ ↦ ⟨frickeConjSL ⟨γ, hγ⟩, frickeConjSL_mem_Gamma0 _, frickeGL_mul_mapGL ℝ ⟨γ, hγ⟩⟩)

/-- **Fricke substitution** at level `N`. -/
theorem setIntegral_domainN_comp_fricke (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, F (γ • z) = F z) :
    ∫ z in domainN N, F (frickeGL ℝ N • z) = ∫ z in domainN N, F z :=
  setIntegral_domainN_comp_smul (conjAct_frickeGL_Gamma0 N) hF

/-! ### Entries of `Γ₀(144)` -/

theorem units_twelve_sq : ∀ x y : ZMod 12, x * y = 1 → x = y := by decide

/-- **`a ≡ d (12)` on `Γ₀(144)`**: `ad ≡ 1 (12)` and every unit mod `12` is its own inverse. -/
theorem twelve_dvd_sub {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) : (12 : ℤ) ∣ γ 1 1 - γ 0 0 := by
  rw [Gamma0_mem] at hγ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mp (by exact_mod_cast hγ)
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h12 : ((γ 0 0 : ℤ) : ZMod 12) * ((γ 1 1 : ℤ) : ZMod 12) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 12) hdet
    rw [hc] at h
    push_cast at h
    rw [show ((144 : ZMod 12)) = 0 by decide] at h
    simpa using h
  have := units_twelve_sq _ _ h12
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; rw [this, sub_self])

theorem lowerLeft_eq {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : ∃ c : ℤ, γ 1 0 = N * c := by
  rw [Gamma0_mem] at hγ
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by exact_mod_cast hγ)

/-! ### Translations by `k/12` -/

/-- The translation `x` in `GL(2, ℝ)` acts on `ℍ` as `z ↦ x + z`. -/
theorem upperRightHom_smul_GL (x : ℝ) (z : ℍ) : upperRightHom x • z = x +ᵥ z := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]),
    UpperHalfPlane.coe_vadd]
  simp [num, denom, add_comm]

/-- The conjugate of `γ ∈ Γ₀(144)` by the translation `k/12`. -/
noncomputable def shiftConj (k : ℤ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 144) : SL(2, ℤ) :=
  ⟨!![γ 0 0 - 12 * k * (lowerLeft_eq hγ).choose,
      γ 0 1 - k * (twelve_dvd_sub hγ).choose - k ^ 2 * (lowerLeft_eq hγ).choose;
      144 * (lowerLeft_eq hγ).choose, γ 1 1 + 12 * k * (lowerLeft_eq hγ).choose], by
    have hdet := γ.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hc := (lowerLeft_eq hγ).choose_spec
    have he := (twelve_dvd_sub hγ).choose_spec
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + γ 0 1 * hc - 12 * k * (lowerLeft_eq hγ).choose * he⟩

theorem shiftConj_mem (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) :
    shiftConj k γ hγ ∈ Gamma0 144 := by
  rw [Gamma0_mem]
  have h : (shiftConj k γ hγ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 144 * (lowerLeft_eq hγ).choose := by
    simp [shiftConj]
  rw [h]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mpr ⟨_, rfl⟩

/-- `γ · T_{k/12} = T_{k/12} · (γ conjugated)`. -/
theorem mapGL_mul_upperRightHom (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) :
    mapGL ℝ γ * upperRightHom ((k : ℝ) / 12) =
      upperRightHom ((k : ℝ) / 12) * mapGL ℝ (shiftConj k γ hγ) := by
  have hc := congrArg (Int.cast : ℤ → ℝ) (lowerLeft_eq hγ).choose_spec
  have he := congrArg (Int.cast : ℤ → ℝ) (twelve_dvd_sub hγ).choose_spec
  push_cast at hc he
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_mapGL_fin_two,
    coe_mapGL_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, shiftConj] <;>
    first
    | ring1
    | linear_combination -(k : ℝ) / 12 * he
    | linear_combination hc
    | linear_combination (k : ℝ) / 12 * hc

/-- `T_{k/12} · γ = (γ conjugated) · T_{k/12}`: the identity above at `−k`. -/
theorem upperRightHom_mul_mapGL (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) :
    upperRightHom ((k : ℝ) / 12) * mapGL ℝ γ =
      mapGL ℝ (shiftConj (-k) γ hγ) * upperRightHom ((k : ℝ) / 12) := by
  have h := mapGL_mul_upperRightHom (-k) hγ
  rw [show ((-k : ℤ) : ℝ) / 12 = -((k : ℝ) / 12) by push_cast; ring, AddChar.map_neg_eq_inv] at h
  calc upperRightHom ((k : ℝ) / 12) * mapGL ℝ γ
      = upperRightHom ((k : ℝ) / 12) * (mapGL ℝ γ * (upperRightHom ((k : ℝ) / 12))⁻¹) *
          upperRightHom ((k : ℝ) / 12) := by group
    _ = _ := by rw [h]; group

/-- **The translations `k/12` normalise `Γ₀(144)`.** -/
theorem conjAct_upperRightHom_Gamma0_144 (k : ℤ) :
    ConjAct.toConjAct (upperRightHom ((k : ℝ) / 12))⁻¹ • (Gamma0 144).map (mapGL ℝ) =
      (Gamma0 144).map (mapGL ℝ) :=
  conjAct_eq_of_mul
    (fun _ hγ ↦ ⟨_, shiftConj_mem k hγ, mapGL_mul_upperRightHom k hγ⟩)
    (fun _ hγ ↦ ⟨_, shiftConj_mem (-k) hγ, upperRightHom_mul_mapGL k hγ⟩)

/-- **Translation substitution** at level `144`: `∫_{D₁₄₄} F(z + k/12) = ∫_{D₁₄₄} F(z)`. -/
theorem setIntegral_domainN_comp_vadd (k : ℤ) {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) :
    ∫ z in domainN 144, F (((k : ℝ) / 12) +ᵥ z) = ∫ z in domainN 144, F z := by
  simp_rw [← upperRightHom_smul_GL]
  exact setIntegral_domainN_comp_smul (conjAct_upperRightHom_Gamma0_144 k) hF

/-! ### `Γ₀(12)` -/

/-- **`Γ₀(12)` normalises `Γ₀(144)`**: for `σ ∈ Γ₀(12)`, `γ ∈ Γ₀(144)`, `σ⁻¹γσ ∈ Γ₀(144)`. The
lower-left entry is `rp(d − a) − r²b + p²c` with `12 ∣ r`, `12 ∣ d − a`, `144 ∣ c`. -/
theorem inv_mul_mul_mem {σ γ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 12) (hγ : γ ∈ Gamma0 144) :
    σ⁻¹ * γ * σ ∈ Gamma0 144 := by
  obtain ⟨r, hr⟩ := lowerLeft_eq hσ
  obtain ⟨c, hc⟩ := lowerLeft_eq hγ
  obtain ⟨e, he⟩ := twelve_dvd_sub hγ
  rw [Gamma0_mem]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mpr
    ⟨r * σ 0 0 * e - γ 0 1 * r ^ 2 + c * σ 0 0 ^ 2, ?_⟩
  push_cast at hr hc
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  linear_combination σ 0 0 * (γ 1 1 - γ 0 0) * hr + 12 * r * σ 0 0 * he -
    γ 0 1 * (σ 1 0 + 12 * r) * hr + σ 0 0 ^ 2 * hc

theorem conjAct_mapGL_Gamma0_12 {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 12) :
    ConjAct.toConjAct (mapGL ℝ σ)⁻¹ • (Gamma0 144).map (mapGL ℝ) =
      (Gamma0 144).map (mapGL ℝ) := by
  refine conjAct_eq_of_mul (fun γ hγ ↦ ⟨σ⁻¹ * γ * σ, inv_mul_mul_mem hσ hγ, ?_⟩)
    (fun γ hγ ↦ ⟨σ⁻¹⁻¹ * γ * σ⁻¹, inv_mul_mul_mem (inv_mem hσ) hγ, ?_⟩)
  · simp only [map_mul, map_inv]; group
  · simp only [map_mul, map_inv, inv_inv]; group

/-- **`Γ₀(12)` substitution** at level `144`: `∫_{D₁₄₄} F(σz) = ∫_{D₁₄₄} F(z)` for `σ ∈ Γ₀(12)`. -/
theorem setIntegral_domainN_comp_Gamma0_12 {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 12) {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) :
    ∫ z in domainN 144, F (σ • z) = ∫ z in domainN 144, F z :=
  setIntegral_domainN_comp_smul (conjAct_mapGL_Gamma0_12 hσ) hF

/-! ### `W₁₄₄` as the point `−1/(144z)` of `EtaFricke` -/

theorem frickeGL_smul_eq_frickePt (z : ℍ) :
    frickeGL ℝ 144 • z = EisensteinDual.negInvPt (ShimuraLink.scalePt 144 z) := by
  apply UpperHalfPlane.ext
  rw [EtaFricke.coe_frickePt, coe_smul_of_det_pos val_det_frickeGL_pos]
  simp [num, denom]

/-- **Fricke substitution at level `144`**, in the coordinates of `EtaFricke`. -/
theorem setIntegral_domainN_comp_frickePt {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) :
    ∫ z in domainN 144, F (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 z)) =
      ∫ z in domainN 144, F z := by
  simp_rw [← frickeGL_smul_eq_frickePt]
  exact setIntegral_domainN_comp_fricke 144 hF

/-! ### Integrability moves with the substitution -/

/-- If `F` is `Γ₀(N)`-invariant and integrable on `D_N`, so is `F ∘ α` for a normaliser `α`. -/
theorem integrableOn_domainN_comp_smul {N : ℕ} {α : GL (Fin 2) ℝ}
    (hα : ConjAct.toConjAct α⁻¹ • (Gamma0 N).map (mapGL ℝ) = (Gamma0 N).map (mapGL ℝ))
    {F : ℍ → ℂ} (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, F (γ • z) = F z)
    (hint : IntegrableOn F (domainN N)) : IntegrableOn (fun z ↦ F (α • z)) (domainN N) := by
  have hD := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo (Gamma0bar N)
  have hD' := ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq hα hD
  have h1 := (hD.integrableOn_iff hD' (invariant_Gamma0bar hF)).mp hint
  rw [← Set.image_smul] at h1
  exact ((measurePreserving_smul α volume).integrableOn_image
    (measurableEmbedding_const_smul α)).mp h1

theorem integrableOn_domainN_comp_vadd (k : ℤ) {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z)
    (hint : IntegrableOn F (domainN 144)) :
    IntegrableOn (fun z ↦ F (((k : ℝ) / 12) +ᵥ z)) (domainN 144) := by
  simp_rw [← upperRightHom_smul_GL]
  exact integrableOn_domainN_comp_smul (conjAct_upperRightHom_Gamma0_144 k) hF hint

end TauTrack.PsiRankinSelberg.NormalizerSubst
