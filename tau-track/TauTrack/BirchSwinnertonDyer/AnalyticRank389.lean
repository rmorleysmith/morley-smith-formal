module

public import TauTrack.ManinSymbols.Level389
public import TauTrack.BirchSwinnertonDyer.AnalyticRank37
public import TauTrack.Descent.Rank389
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.LFunction.Period

/-!
# The analytic half for 389a1: order of vanishing at least 2, with modularity as the input

* `L_one_eq_zero_of_coeff_two`: **a newform of level 389, weight 2 and trivial nebentypus with
  `a₂ = −2` has `L(f, 1) = 0`.** The newform is a `T₂`-eigenform with eigenvalue `a₂` (TauCeti); read
  on `Γ₀(389)` it satisfies the hypothesis of `cuspIntegral_eq_zero_level389`; and `∫₀^{i∞} f` is
  `L(f, 1)/(−2πi)` (TauCeti).
* `two_le_analyticRank`: if also `a₃₈₉ = 1`, the analytic rank is at least 2: it is even (S51 stage 11:
  `(−1)^r = a_p` at prime level and weight 2) and not zero.
* `Modularity389`: the named input, as S51's `Modularity37`: a newform with the Dirichlet
  coefficients of `L(E, s)` for `E = 389a1`, and the two local values `a₂(E) = −2`, `a₃₈₉(E) = 1`.
* `two_le_analyticOrder_389a1`, `finrank_le_analyticOrder_389a1`: under the input, **every
  continuation of `L(E, s)` to a connected open set containing 1 vanishes to order at least 2
  there, and that order is at least `rank E(ℚ) = 2`** (S51 stage 9(d)(ii)).

The reverse inequality (order at most 2) needs `L″(E, 1) ≠ 0` and is not proved.

S52 step 2(e) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN TauTrack.BirchSwinnertonDyer TauTrack.Descent
open scoped MatrixGroups ModularForm Real

namespace TauTrack.BirchSwinnertonDyer

open TauTrack.ManinSymbols

/-- **`L(f, 1) = 0` for a newform of level 389 with `a₂ = −2`.** -/
theorem L_one_eq_zero_of_coeff_two (f : Newform 389 2) (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm 1 = 0 := by
  have mem : f.toCuspForm ∈ cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ) := by
    have h := f.mem_charSpace
    rwa [hχ] at h
  let g : CuspForm ((Gamma0 389).map (mapGL ℝ)) 2 :=
    cuspFormCharSpaceOneEquiv 389 2 ⟨f.toCuspForm, mem⟩
  have hres : res g = f.toCuspForm := by
    rw [res, ← coe_cuspFormCharSpaceOneEquiv_symm_apply]
    exact congrArg Subtype.val ((cuspFormCharSpaceOneEquiv 389 2).symm_apply_apply ⟨f.toCuspForm, mem⟩)
  have hT : heckeTCuspNat (N := 389) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res g) =
      ((-2 : ℤ) : ℂ) • res g := by
    rw [hres, f.heckeTCuspNat_eq_qExpansion_coeff_smul Nat.prime_two, ha2]
    norm_num
  have h0 := cuspIntegral_eq_zero_level389 g hT
  have hcoe : (⇑g : ℍ → ℂ) = ⇑f.toCuspForm := coe_cuspFormCharSpaceOneEquiv_apply _
  have hper := cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2) f.toCuspForm 0
  have hfun : (fun τ : ℍ ↦ f.toCuspForm τ * (τ : ℂ) ^ 0) = ⇑f.toCuspForm := by
    funext τ
    simp
  rw [hfun, ← hcoe, h0] at hper
  have hc : ((Nat.factorial 0 : ℕ) : ℂ) / (-2 * π * I) ^ (0 + 1) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hL := (mul_eq_zero.mp hper.symm).resolve_left hc
  simpa using hL

/-- **Analytic rank at least 2**, for a newform of level 389, weight 2 and trivial nebentypus with
`a₂ = −2` and `a₃₈₉ = 1`. -/
theorem two_le_analyticRank (f : Newform 389 2) (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1) :
    2 ≤ f.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  have heven : Even (f.analyticRank (by norm_num : (0 : ℤ) < 2)) := by
    have h := coeff_prime_mul_neg_one_pow_analyticRank (p := 389) (by norm_num)
      (by norm_num : (0 : ℤ) < 2) f hχ
    rw [ha, one_mul, show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
      show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp, neg_neg] at h
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 h
  have hne : f.analyticRank (by norm_num : (0 : ℤ) < 2) ≠ 0 := by
    rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderNatAt]
    have hL := L_one_eq_zero_of_coeff_two f hχ ha2
    have han : AnalyticAt ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 :=
      (CuspForm.differentiable_L _ _).analyticAt 1
    have h0 : analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 ≠ 0 := by
      rw [Ne, han.analyticOrderAt_eq_zero]
      exact not_not.mpr hL
    have htop : analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 ≠ ⊤ :=
      CuspForm.analyticOrderAt_L_ne_top_of_qExpansion_coeff_ne_zero f.toCuspForm (by norm_num) 1 (n := 1)
        (by
          simp only [CongruenceSubgroup.strictWidthInfty_Gamma1]
          rw [f.isNorm]
          exact one_ne_zero)
    intro hzero
    rcases (ENat.toNat_eq_zero).mp hzero with h | h
    · exact h0 h
    · exact htop h
  obtain ⟨m, hm⟩ := heven
  omega

/-- **389a1 over `ℚ`**: `y² + y = x³ + x² − 2x`. -/
noncomputable abbrev E389Q : WeierstrassCurve ℚ := curve389a1.baseChange ℚ

/-- **The input: modularity of 389a1.** A newform of level 389, weight 2 and trivial nebentypus whose
coefficients are the Dirichlet coefficients of `L(E, s)`, together with the two local facts
`a₂(E) = −2` (good reduction, five points over `𝔽₂`) and `a₃₈₉(E) = 1` (split multiplicative
reduction). Not proved here. -/
structure Modularity389 where
  /-- The newform. -/
  f : Newform 389 2
  /-- Trivial nebentypus (`f` is on `Γ₀(389)`). -/
  hχ : f.χ = 1
  /-- **Modularity**: `a_n(f) = a_n(E)` for every `n`. -/
  coeff : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E389Q.LFunction n : ℂ)
  /-- **The local factor at 2**: `a₂(E) = −2`. -/
  LFunction389_apply_2 : E389Q.LFunction 2 = -2
  /-- **The local factor at 389**: `a₃₈₉(E) = 1` (split multiplicative reduction). -/
  LFunction389_apply_389 : E389Q.LFunction 389 = 1

namespace Modularity389

open TauTrack.ManinSymbols

variable (M : Modularity389)
include M

theorem two_le_analyticRank : 2 ≤ M.f.analyticRank (by norm_num : (0 : ℤ) < 2) :=
  TauTrack.BirchSwinnertonDyer.two_le_analyticRank M.f M.hχ
    (by rw [M.coeff, M.LFunction389_apply_2]; push_cast; ring)
    (by rw [M.coeff, M.LFunction389_apply_389]; push_cast; ring)

/-- Under modularity, every continuation of `L(E, s)` agrees with `L(f, s)` on its domain. -/
theorem isContinuation_eqOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm) U := by
  refine TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hF (CuspForm.differentiable_L _ _) (c := 2)
    fun {s} hs => ?_
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm (s := s)
    (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one,
    Complex.one_cpow, one_mul] at h
  rw [← h]
  congr 1
  funext n
  simp [M.coeff n]

/-- The order of vanishing at `s = 1` of every continuation of `L(389a1, s)` is the analytic rank of
`f`. -/
theorem analyticOrderNatAt_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = M.f.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num]
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (M.isContinuation_eqOn hF)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]

/-- **The analytic half of rank two for 389a1**: every continuation of `L(E, s)` vanishes to order at
least 2 at `s = 1`. -/
theorem two_le_analyticOrder_389a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    2 ≤ analyticOrderNatAt F 1 := by
  rw [M.analyticOrderNatAt_eq hF h₁]
  exact M.two_le_analyticRank

/-- **`rank E(ℚ) ≤ ord_{s=1} L(E, s)` for 389a1**, with the rank 2 of S51 stage 9(d)(ii). -/
theorem finrank_le_analyticOrder_389a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Module.finrank ℤ E389Q.toAffine.Point ≤ analyticOrderNatAt F 1 := by
  rw [finrank_point_curve389a1]
  exact M.two_le_analyticOrder_389a1 hF h₁

end Modularity389

end TauTrack.BirchSwinnertonDyer
