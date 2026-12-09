module

public import TauTrack.EisensteinCongruences.ElevenFourCongruence
public import TauTrack.LevelEleven.Hecke
public import TauTrack.EtaQuotients.PairEigenform

/-!
# `f = h + √3·g²` is a Hecke eigenform: it is 11.4.a.a

Continued (`EisensteinCongruences/ElevenFourCongruence.lean` has the congruence). Here:

* `ratio`, `cuspForm_span`: **`S₄(Γ₀(11)) = ℂg² ⊕ ℂgE₂*`.** A cusp form `F` of weight 4 divided by
  `g = η(z)²η(11z)²` is a modular form of weight 2: `g` has no zeros in `ℍ` and vanishes to
  exactly one step of the local parameter at each cusp (`etaPairOrder_of_dvd`,
  `etaPairOrder_of_not_dvd`, S52), while `F` vanishes to at least one step. And
  `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg` (`M2_span`: TauCeti's constant-term criterion and
  `cuspForm_eq_coeff_one_smul`). This is the S52 `EtaPairEigen` argument with weights `4 − 2`.
* `hk`, `coeff_hk`, `hk_comm`: the Hecke operators `Tₙ` on `S₄(Γ₀(11))`, the coefficient formula
  `a_m(Tₙ F) = ∑_{d ∣ (m, n), 11 ∤ d} d³ a_{mn/d²}(F)`, and commutativity (TauCeti's Atkin–Lehner
  anti-involution).
* `hk_two_fS`: `T₂ f_s = (1 + s) f_s` for `f_s = (6/10 + s)g² − (1/10)gE₂*` and `s² = 3`, by Sturm.
* `hk_fS`: **`Tₙ f_s = a_n(f_s) f_s` for every `n ≥ 1`.** `Tₙ f_s` lies in the `(1 + s)`-eigenspace
  of `T₂` (commutativity), which is the line `ℂf_s` because `f_s, f_{−s}` span `S₄(Γ₀(11))` and
  `1 + s ≠ 1 − s`.
-/

@[expose] public section

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ConjAct Filter Asymptotics HeckeRing.GL2
open scoped MatrixGroups Real Pointwise Topology

namespace TauTrack.EisensteinCongruences.ElevenFour

open TauTrack TauTrack.ElevenFive TauTrack.EtaQuotients

/-! ## `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg` -/

theorem M2_span (m : ModularForm Γ₁₁ 2) : ∃ a c : ℂ, m = a • eF + c • gF := by
  have hmem : m - (constantTermAt 1 m / (1 - ((11 : ℕ) : ℂ))) • correctedE2 11 ∈
      cuspFormSubmodule Γ₁₁ 2 :=
    (sub_smul_correctedE2_mem_cuspFormSubmodule_iff m _).mpr rfl
  obtain ⟨g, hg⟩ := hmem
  refine ⟨constantTermAt 1 m / (1 - ((11 : ℕ) : ℂ)), (qExpansion 1 g).coeff 1, ?_⟩
  rw [← map_smul, ← cuspForm_eq_coeff_one_smul g, hg]
  abel

/-! ## Dividing a weight-4 cusp form by `g` -/

theorem h112 : 2 * (11 + 1) = 24 := by norm_num

/-- `g` is S52's `η(z)²η(11z)²` on `Γ₁(11)`, pointwise. -/
theorem eta11Form_eq_etaPair (τ : ℍ) : eta11Form τ = etaPairCuspForm 11 2 h112 τ := by
  rw [etaPairCuspForm_apply, coe_eta11Form, eta11, etaSq, etaSq, coe_scaleGL_smul]

theorem eta11Form_ne_zero' (τ : ℍ) : eta11Form τ ≠ 0 := by
  rw [eta11Form_eq_etaPair]
  exact etaPairCuspForm_ne_zero 11 2 h112 τ

/-- The slash of a quotient in weight 2 is the quotient of the slashes in weights 4 and 2. -/
theorem div_slash_two (g f : ℍ → ℂ) (σ : SL(2, ℤ)) :
    (fun τ ↦ g τ / f τ) ∣[(2 : ℤ)] σ = fun τ ↦ (g ∣[(4 : ℤ)] σ) τ / (f ∣[(2 : ℤ)] σ) τ := by
  ext τ
  simp only [ModularForm.SL_slash_apply]
  have hd : denom σ τ ≠ 0 := UpperHalfPlane.denom_ne_zero σ τ
  rw [mul_div_mul_comm, show (-4 : ℤ) = -2 + -2 by norm_num, zpow_add₀ hd,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ hd)]

/-- **The quotient is bounded at a cusp** (the S52 argument with a weight-4 numerator). -/
theorem isBoundedAtImInfty_div_slash4 (F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4)
    (σ : SL(2, ℤ)) {w : ℝ} (hw : 0 < w)
    (hper : w ∈ (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 11).map (mapGL ℝ)).strictPeriods)
    (hL : ((etaQuotientOrder 11 (fun _ ↦ ((2 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) = 1 / w) :
    IsBoundedAtImInfty ((fun τ ↦ F τ / etaPairCuspForm 11 2 h112 τ) ∣[(2 : ℤ)] σ) := by
  have h1p : (1 : ℕ) ≠ 11 := by norm_num
  have hk : ∑ δ ∈ (11 : ℕ).divisors, (fun _ ↦ ((2 : ℕ) : ℤ)) δ = 2 * ((2 : ℕ) : ℤ) := by
    rw [(Fact.out : Nat.Prime 11).divisors, Finset.sum_pair h1p]; ring
  set G := CuspForm.translate F (mapGL ℝ σ) with hGdef
  set Φ := CuspForm.translate (etaPairCuspForm 11 2 h112) (mapGL ℝ σ) with hΦdef
  have hcusp : Fact (IsCusp OnePoint.infty
      (toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 11).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hw hper⟩
  have hGcoe : (G : ℍ → ℂ) = (F : ℍ → ℂ) ∣[(4 : ℤ)] σ := rfl
  have hΦcoe : (Φ : ℍ → ℂ) = (etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[((2 : ℕ) : ℤ)] σ := rfl
  have hG : (G : ℍ → ℂ) =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im / w) :=
    CuspFormClass.exp_decay_atImInfty G hw hper
  have hΦτ : ∀ τ : ℍ, Φ τ ≠ 0 := by
    intro τ
    have e : Φ τ = ((etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[((2 : ℕ) : ℤ)] σ) τ := rfl
    rw [e, ModularForm.SL_slash_apply]
    exact mul_ne_zero (etaPairCuspForm_ne_zero 11 2 h112 _)
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero σ τ))
  have hΦne : (Φ : ℍ → ℂ) ≠ 0 := fun h0 ↦ hΦτ UpperHalfPlane.I (congrFun h0 _)
  have hord : orderAtInfty (Φ : ℍ → ℂ) =
      (((etaQuotientOrder 11 (fun _ ↦ ((2 : ℕ) : ℤ)) (σ 1 0) : ℚ) : ℝ) : EReal) := by
    rw [hΦcoe, etaPairCuspForm, coe_etaQuotientCuspForm]
    exact orderAtInfty_etaQuotient_slash 11 (fun _ ↦ ((2 : ℕ) : ℤ)) hk σ
  have hΦ := UpperHalfPlane.isTheta_orderAtInfty hw
    (SlashInvariantFormClass.periodic_comp_ofComplex Φ hper) (ModularFormClass.holo Φ)
    (ModularFormClass.bdd_at_infty Φ) hΦne
  rw [hord, EReal.toReal_coe, hL] at hΦ
  have hexp : (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / w)) =
      fun τ : ℍ ↦ Real.exp (-(2 * π * τ.im * (1 / w))) := by
    funext τ
    congr 1
    ring
  rw [hexp] at hG
  have hGΦ : (G : ℍ → ℂ) =O[atImInfty] (Φ : ℍ → ℂ) := hG.trans hΦ.isBigO_symm
  rw [div_slash_two, ← hGcoe, show ((etaPairCuspForm 11 2 h112 : ℍ → ℂ) ∣[(2 : ℤ)] σ) =
    (Φ : ℍ → ℂ) from hΦcoe.symm]
  obtain ⟨C, hC⟩ := hGΦ.bound
  refine IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
  rw [norm_div, Pi.one_apply, norm_one, mul_one]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hΦτ τ))).mpr hτ

theorem isBoundedAtImInfty_div_slash4_all (F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4)
    (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun τ ↦ F τ / etaPairCuspForm 11 2 h112 τ) ∣[(2 : ℤ)] σ) := by
  have hp0 : (0 : ℝ) < (11 : ℕ) := by norm_num
  by_cases hc : ((11 : ℕ) : ℤ) ∣ σ 1 0
  · refine isBoundedAtImInfty_div_slash4 F σ one_pos (one_mem_strictPeriods_conj 11 σ hc) ?_
    rw [etaPairOrder_of_dvd 11 2 h112 hc]
    norm_num
  · refine isBoundedAtImInfty_div_slash4 F σ hp0
      (natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (Subgroup.map_mono (Gamma_le_Gamma1 11)) σ) ?_
    rw [etaPairOrder_of_not_dvd 11 2 h112 hc]
    push_cast
    rfl

theorem gamma1_le : ((Gamma1 11).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ₁₁ :=
  Subgroup.map_mono (Gamma1_le_Gamma0 11)

/-- `F/g` as a modular form of weight 2 on `Γ₀(11)`, for a cusp form `F` of weight 4. -/
noncomputable def ratio (F : CuspForm Γ₁₁ 4) : ModularForm Γ₁₁ 2 where
  toFun τ := F τ / eta11Form τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    have hg : (F : ℍ → ℂ) ∣[(4 : ℤ)] A = F :=
      SlashInvariantForm.slash_action_eqn F _ (Subgroup.mem_map_of_mem _ hA)
    have hf : (eta11Form : ℍ → ℂ) ∣[(2 : ℤ)] A = eta11Form :=
      SlashInvariantForm.slash_action_eqn eta11Form _ (Subgroup.mem_map_of_mem _ hA)
    change (fun τ ↦ F τ / eta11Form τ) ∣[(2 : ℤ)] A = _
    rw [div_slash_two, hg, hf]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hg := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo F)
    have hf := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo eta11Form)
    exact hg.div hf fun z _ ↦ eta11Form_ne_zero' _
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    have h := isBoundedAtImInfty_div_slash4_all (CuspForm.restrict gamma1_le F) γ
    have e : (fun τ ↦ F τ / eta11Form τ) =
        fun τ ↦ (CuspForm.restrict gamma1_le F) τ / etaPairCuspForm 11 2 h112 τ := by
      funext τ
      rw [eta11Form_eq_etaPair]
      rfl
    rw [e]
    exact h

theorem ratio_apply (F : CuspForm Γ₁₁ 4) (τ : ℍ) : ratio F τ = F τ / eta11Form τ := rfl

/-- `g²` as a cusp form. -/
noncomputable def ggC : CuspForm Γ₁₁ 4 := eta11Form.mulModularForm gF

/-- `g·E₂*` as a cusp form. -/
noncomputable def geC : CuspForm Γ₁₁ 4 := eta11Form.mulModularForm eF

theorem ggC_apply (τ : ℍ) : ggC τ = eta11Form τ * eta11Form τ := rfl

theorem geC_apply (τ : ℍ) : geC τ = eta11Form τ * correctedE2 11 τ := rfl

/-- **`S₄(Γ₀(11)) = ℂg² + ℂgE₂*`.** -/
theorem cuspForm_span (F : CuspForm Γ₁₁ 4) : ∃ c a : ℂ, F = c • ggC + a • geC := by
  obtain ⟨a, c, h⟩ := M2_span (ratio F)
  refine ⟨c, a, ?_⟩
  ext τ
  have h1 := congrArg (fun m : ModularForm Γ₁₁ 2 ↦ m τ) h
  simp only [ratio_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
  have hg := eta11Form_ne_zero' τ
  have hF : F τ = (F τ / eta11Form τ) * eta11Form τ := (div_mul_cancel₀ _ hg).symm
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, ggC_apply, geC_apply,
    smul_eq_mul, smul_eq_mul, hF, h1]
  have : (gF : ℍ → ℂ) τ = eta11Form τ := rfl
  rw [this]
  ring


/-! ## Hecke operators on `S₄(Γ₀(11))` -/

/-- The Hecke operator `Tₙ` on `S₄(Γ₀(11))`. -/
noncomputable def hk (n : ℕ) : Module.End ℂ (CuspForm Γ₁₁ 4) :=
  (cuspFormCharSpaceOneEquiv 11 4).conj
    (heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ) (heckeTCompositeGamma0 11 n))

/-- **The coefficient formula** `a_m(Tₙ F) = ∑_{d ∣ (m, n), 11 ∤ d} d³ a_{mn/d²}(F)`. -/
theorem coeff_hk {n : ℕ} (hn : n ≠ 0) (g : CuspForm Γ₁₁ 4) (m : ℕ) :
    (qExpansion 1 (hk n g)).coeff m = ∑ d ∈ (Nat.gcd m n).divisors,
      (if 11 ∣ d then 0 else (d : ℂ) ^ 3) * (qExpansion 1 g).coeff (m * n / d ^ 2) := by
  have h := qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 (N := 11) (k := 4)
    (χ := 1) hn ((cuspFormCharSpaceOneEquiv 11 4).symm g) m
  have e1 : ⇑(hk n g) = ⇑((heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)
      (heckeTCompositeGamma0 11 n) ((cuspFormCharSpaceOneEquiv 11 4).symm g) :
        cuspFormCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) :
        CuspForm ((Gamma1 11).map (mapGL ℝ)) 4) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have e2 : ⇑(((cuspFormCharSpaceOneEquiv 11 4).symm g :
      cuspFormCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4) =
        ⇑g := by
    rw [coe_cuspFormCharSpaceOneEquiv_symm_apply]
    rfl
  rw [e1, h]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [trivChar_apply, e2]
  split_ifs <;> simp

/-- **The Hecke operators on `S₄(Γ₀(11))` commute** (the Hecke ring of `Γ₀(11)` is commutative,
by TauCeti's Atkin–Lehner anti-involution). -/
theorem hk_comm (m n : ℕ) : hk m * hk n = hk n * hk m := by
  have h : heckeTCompositeGamma0 11 m * heckeTCompositeGamma0 11 n =
      heckeTCompositeGamma0 11 n * heckeTCompositeGamma0 11 m :=
    HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 11)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 11) _ _
  have hφ := congrArg (heckeRingHomCuspCharSpace 4 (1 : (ZMod 11)ˣ →* ℂˣ)) h
  rw [map_mul, map_mul] at hφ
  simp only [hk, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
  rw [← Module.End.mul_eq_comp, hφ, Module.End.mul_eq_comp]

/-! ## The eigenforms `f_{±√3}` -/

/-- `f_s = (6/10 + s)·g² − (1/10)·gE₂*`; `f_{√3}` is `fPlus` as a cusp form. -/
noncomputable def fS (s : ℂ) : CuspForm Γ₁₁ 4 := ((6 / 10 : ℂ) + s) • ggC - (1 / 10 : ℂ) • geC

/-- The coefficient functional on `S₄(Γ₀(11))`. -/
noncomputable def cc (m : ℕ) : CuspForm Γ₁₁ 4 →ₗ[ℂ] ℂ :=
  CuspForm.qExpansionCoeffₗ (Γ := Γ₁₁) zero_lt_one one_mem_strictPeriods_Γ₁₁ 4 m

theorem cc_apply (m : ℕ) (f : CuspForm Γ₁₁ 4) : cc m f = (qExpansion 1 f).coeff m :=
  CuspForm.qExpansionCoeffₗ_apply _ _ _ _

theorem coeff_ggC (n : ℕ) : (qExpansion 1 ggC).coeff n = (G2 n : ℂ) := by
  have e : (⇑ggC : ℍ → ℂ) = ⇑gg := rfl
  rw [e, coeff_gg]

theorem coeff_geC (n : ℕ) : (qExpansion 1 geC).coeff n = (GE n : ℂ) := by
  have e : (⇑geC : ℍ → ℂ) = ⇑ge := rfl
  rw [e, coeff_ge]

/-- `a_n(f_s) = h(n) + s·G₂(n)`. -/
theorem coeff_fS (s : ℂ) (n : ℕ) :
    (qExpansion 1 (fS s)).coeff n = (hI n : ℂ) + s * (G2 n : ℂ) := by
  rw [← cc_apply, fS]
  simp only [map_sub, map_smul, smul_eq_mul, cc_apply, coeff_ggC, coeff_geC]
  have hc : (10 : ℂ) * (hI n : ℂ) = 6 * (G2 n : ℂ) - (GE n : ℂ) := by exact_mod_cast hI_spec n
  linear_combination (-1 / 10 : ℂ) * hc

theorem coe_fS_sqrt : (⇑(fS (Real.sqrt 3 : ℂ)) : ℍ → ℂ) = ⇑fPlus := rfl

/-- `h(n)` and `G₂(n)` for `n ≤ 8`. -/
theorem hG_vals :
    (hI 0 = 0 ∧ G2 0 = 0) ∧ (hI 1 = 1 ∧ G2 1 = 0) ∧ (hI 2 = 1 ∧ G2 2 = 1) ∧
      (hI 3 = -1 ∧ G2 3 = -4) ∧ (hI 4 = -4 ∧ G2 4 = 2) ∧ (hI 6 = -13 ∧ G2 6 = -5) ∧
      (hI 8 = -6 ∧ G2 8 = -10) := by
  obtain ⟨n3, n4, n5, n6, n7, n8, n9, n10⟩ := newform11_vals
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sigmaStar_vals
  simp [hI, G2, GE, conv, eI, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, newform11_zero, newform11_one, newform11_two, n3, n4, n5, n6, n7, n8,
    s1, s2, s3, s4, s5, s6, s7, s8]

theorem toModularForm_injective {F G : CuspForm Γ₁₁ 4}
    (h : CuspForm.toModularFormₗ F = CuspForm.toModularFormₗ G) : F = G :=
  CuspForm.ext fun τ ↦ congrFun (congrArg DFunLike.coe h) τ

/-- **`T₂ f_s = (1 + s) f_s`** when `s² = 3`, by Sturm's bound (coefficients up to `q⁸`). -/
theorem hk_two_fS {s : ℂ} (hs : s ^ 2 = 3) : hk 2 (fS s) = (1 + s) • fS s := by
  refine toModularForm_injective ?_
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi4 : i ≤ 4 := by simpa using hi
  rw [hw]
  have e1 : ∀ X : CuspForm Γ₁₁ 4,
      (qExpansion 1 (CuspForm.toModularFormₗ X)).coeff i = cc i X := fun X ↦ by
    rw [cc_apply]
    rfl
  rw [e1, e1, map_smul, cc_apply, cc_apply, coeff_hk two_ne_zero, smul_eq_mul]
  obtain ⟨⟨h0, g0⟩, ⟨h1, g1⟩, ⟨h2, g2⟩, ⟨h3, g3⟩, ⟨h4, g4⟩, ⟨h6, g6⟩, ⟨h8, g8⟩⟩ := hG_vals
  have d1 : Nat.divisors 1 = {1} := by decide
  have d2 : Nat.divisors 2 = {1, 2} := by decide
  interval_cases i
  · simp [d2, coeff_fS, h0, g0]
  · simp [d1, coeff_fS, h1, g1, h2, g2]
  · simp [d2, coeff_fS, h1, g1, h2, g2, h4, g4]
    linear_combination (-1 : ℂ) * hs
  · simp [d1, coeff_fS, h3, g3, h6, g6]
    linear_combination (4 : ℂ) * hs
  · simp [d2, coeff_fS, h2, g2, h4, g4, h8, g8]
    linear_combination (-2 : ℂ) * hs


theorem fS_ne_zero (s : ℂ) : fS s ≠ 0 := by
  intro h
  have h1 := congrArg (cc 1) h
  rw [map_zero, cc_apply, coeff_fS] at h1
  obtain ⟨-, ⟨h1', g1'⟩, -⟩ := hG_vals
  simp [h1', g1'] at h1

/-- `f_s` and `f_{−s}` span `S₄(Γ₀(11))` when `s ≠ 0`. -/
theorem exists_eq_fS_add {s : ℂ} (hs0 : s ≠ 0) (F : CuspForm Γ₁₁ 4) :
    ∃ x y : ℂ, F = x • fS s + y • fS (-s) := by
  obtain ⟨c, a, h⟩ := cuspForm_span F
  refine ⟨(c + 6 * a) / (2 * s) - 5 * a, -((c + 6 * a) / (2 * s)) - 5 * a, ?_⟩
  rw [h, fS, fS]
  match_scalars <;> field_simp <;> ring

/-- **`f_s` is an eigenform of every Hecke operator**: `Tₙ f_s = a_n(f_s) f_s` for `n ≥ 1` and
`s² = 3`. So `f_{√3} = fPlus` is the newform 11.4.a.a. -/
theorem hk_fS {s : ℂ} (hs : s ^ 2 = 3) {n : ℕ} (hn : n ≠ 0) :
    hk n (fS s) = (qExpansion 1 (fS s)).coeff n • fS s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hs' : (-s) ^ 2 = 3 := by rw [neg_sq]; exact hs
  have hT2 : hk 2 (hk n (fS s)) = (1 + s) • hk n (fS s) := by
    have e := congrArg (fun T : Module.End ℂ (CuspForm Γ₁₁ 4) ↦ T (fS s)) (hk_comm 2 n)
    simp only [mul_apply_eq_comp] at e
    rw [e, hk_two_fS hs, map_smul]
  obtain ⟨x, y, hxy⟩ := exists_eq_fS_add hs0 (hk n (fS s))
  have hy : y = 0 := by
    have h1 := hT2
    rw [hxy, map_add, map_smul, map_smul, hk_two_fS hs, hk_two_fS hs'] at h1
    have h2 : (y * (-2 * s)) • fS (-s) = 0 := by
      rw [← sub_eq_zero] at h1
      rw [← h1]
      module
    rcases smul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (mul_ne_zero (by norm_num) hs0)
    · exact absurd h (fS_ne_zero _)
  rw [hy, zero_smul, add_zero] at hxy
  have hx : x = (qExpansion 1 (fS s)).coeff n := by
    have h1 := congrArg (cc 1) hxy
    rw [map_smul, cc_apply, cc_apply, smul_eq_mul, coeff_fS s 1, coeff_hk hn] at h1
    obtain ⟨-, ⟨h1', g1'⟩, -⟩ := hG_vals
    simpa [h1', g1'] using h1.symm
  rw [hxy, hx]

/-- **`fPlus` is a Hecke eigenform**: `Tₙ f = a_n(f) f` for every `n ≥ 1`, for
`f = h + √3·g²` (as the cusp form `fS √3`). -/
theorem hk_fPlus {n : ℕ} (hn : n ≠ 0) :
    hk n (fS (Real.sqrt 3 : ℂ)) =
      (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n • fS (Real.sqrt 3 : ℂ) := by
  refine hk_fS ?_ hn
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num


/-- **Headline.** The cusp form `f = fS √3 ∈ S₄(Γ₀(11))` is a Hecke eigenform with
`a_n(f) = h(n) + √3·G₂(n)`, `h, G₂` integer valued, and
`h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)`: under `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8`, the newform 11.4.a.a
reduces to the Eisenstein series `(E₄(z) − E₄(11z))/240`. -/
theorem eleven_four_eisenstein_61 {n : ℕ} (hn : n ≠ 0) :
    hk n (fS (Real.sqrt 3 : ℂ)) =
        (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n • fS (Real.sqrt 3 : ℂ) ∧
      (qExpansion 1 (fS (Real.sqrt 3 : ℂ))).coeff n = (hI n : ℂ) + (Real.sqrt 3 : ℂ) * (G2 n : ℂ) ∧
      hI n + 8 * G2 n ≡ (ArithmeticFunction.sigma 3 n : ℤ) - s3b n [ZMOD 61] :=
  ⟨hk_fPlus hn, coeff_fS _ n, congruence61 hn⟩

end TauTrack.EisensteinCongruences.ElevenFour
