module

public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauTrack.LevelEleven.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.LFunction.Parity
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign
public import TauTrack.RankinSelberg.SymSquare11
public import Mathlib.Tactic

/-!
# `η(z)²η(11z)²` as a TauCeti `Newform 11 2`, of analytic rank 0

The template is S73 round 11 (`S73/LevelTwoTauCetiNewform.lean`, `newformF2`). TauCeti's
`HeckeRing.GL2.Newform N k` is Miyake's primitive form (T. Miyake, *Modular forms*, §4.6
`[memory]`): a nonzero cusp form on `Γ₁(N)` with a nebentypus, an eigenvector of the Hecke ring
away from `N`, in the new subspace, with `a₁ = 1`. For `f = η(z)²η(11z)²` (`eta11Form`) each field
is cheap:

* **character**: trivial, through `cuspFormCharSpaceOneEquiv` (`S₂(Γ₁(11), 1) = S₂(Γ₀(11))`);
* **eigen**: `S₂(Γ₀(11)) = ℂ f` (`cuspForm_eq_coeff_one_smul`, `LevelEleven/Dimension.lean`),
  so every Hecke operator acts on `f` by a scalar;
* **new**: the only proper divisor level of the prime 11 is 1, and `S₂(SL(2, ℤ)) = 0` (Mathlib's
  `CuspForm.rank_eq_zero_of_weight_lt_twelve`), so the old space is 0;
* **normalised**: `a₁(f) = 1` (`eta11Form_coeff_one`).

## Main results

* `newform11TC : Newform 11 2`, with `coe_newform11TC : ⇑newform11TC.toCuspForm = ⇑eta11Form`.
* `L_newform11TC_eq_Lf`: TauCeti's `L` of the newform is S48's `Lf` away from `s = 0`.
* `analyticRank_newform11TC_eq_zero`: **the analytic rank is 0**, by
  `Newform.analyticRank_eq_zero_iff` and S48's `Lf_one_ne_zero` (`L(f, 1) = 2π∫₀^∞ f(iy)dy > 0`).
* `frickeSign_newform11TC`: **the Fricke sign is `−1`**, read off TauCeti's parity theorem
  `(−1)^{rank} = i^k · w` (Atkin–Lehner `[memory]`: `w₁₁ = −1`, `a₁₁ = −w₁₁ = 1` for 11a).
* `atkinLehner_calibration_11`: TauCeti's bad-prime formula `a_p = −ε_p (√p)^{k−2}` at `p = 11`
  gives `a₁₁ = 1`, the value of the pentagonal-number computation (`newform11_eleven`).

No named inputs.

(S77, 7 Dec 2026)
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 Filter
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.Newform11

/-! ### The trivial-character line -/

/-- `f = η(z)²η(11z)²` in the trivial-character space `S₂(Γ₁(11), 1)`. -/
def f11χ : cuspFormCharSpace (N := 11) 2 (1 : (ZMod 11)ˣ →* ℂˣ) :=
  (cuspFormCharSpaceOneEquiv 11 2).symm eta11Form

theorem coe_f11χ : ⇑(f11χ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2) = ⇑eta11Form := by
  rw [f11χ, coe_cuspFormCharSpaceOneEquiv_symm_apply, _root_.CuspForm.coe_restrict]

/-- **The trivial-character space of level 11 and weight 2 is the line `ℂ f`.** -/
theorem charSpace_eq_smul_f11χ (y : cuspFormCharSpace (N := 11) 2 (1 : (ZMod 11)ˣ →* ℂˣ)) :
    y = (qExpansion 1 (cuspFormCharSpaceOneEquiv 11 2 y)).coeff 1 • f11χ := by
  conv_lhs => rw [← (cuspFormCharSpaceOneEquiv 11 2).symm_apply_apply y,
    cuspForm_eq_coeff_one_smul (cuspFormCharSpaceOneEquiv 11 2 y)]
  rw [map_smul]
  rfl

theorem f11χ_ne_zero : (f11χ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2) ≠ 0 := fun h ↦
  eta11Form_ne_zero <| CuspForm.ext fun τ ↦ by
    have h' := congrArg (fun F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 ↦ F τ) h
    simpa [coe_f11χ] using h'

theorem coeff_f11χ_one :
    (qExpansion 1 (f11χ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [coe_f11χ]
  exact eta11Form_coeff_one

/-! ### No oldforms -/

/-- At level one and weight 2 every cusp form vanishes. -/
theorem cuspForm_levelOne_two_eq_zero (g : CuspForm ((Gamma1 1).map (mapGL ℝ)) 2) : g = 0 := by
  have h0 : CuspForm.restrict Gamma1_one_map_eq_SL.ge g = 0 :=
    (rank_zero_iff.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))).elim _ _
  ext τ
  exact congrArg (fun F : CuspForm 𝒮ℒ 2 ↦ F τ) h0

/-- **`f` is new**: the only proper divisor level of 11 is 1, where `S₂ = 0`. -/
theorem f11χ_mem_cuspFormsNew :
    (f11χ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2) ∈ cuspFormsNew 11 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 11) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- The eigenvalue of `heckeTCompositeGamma0 11 n` on the line `ℂ f`. -/
def eigenvalue11 (n : ℕ+) (_hn : Nat.Coprime n.val 11) : ℂ :=
  (qExpansion 1 (cuspFormCharSpaceOneEquiv 11 2
    (heckeRingHomCuspCharSpace (k := 2) (χ := (1 : (ZMod 11)ˣ →* ℂˣ))
      (heckeTCompositeGamma0 11 n.val) f11χ))).coeff 1

/-- **`η(z)²η(11z)²` as a TauCeti newform of level 11, weight 2, trivial nebentypus.** -/
def newform11TC : Newform 11 2 where
  toCuspForm := (f11χ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2)
  χ := 1
  mem_charSpace := f11χ.property
  eigenvalue := eigenvalue11
  isEigen _ _ := charSpace_eq_smul_f11χ _
  ne_zero := f11χ_ne_zero
  isNew := f11χ_mem_cuspFormsNew
  isNorm := coeff_f11χ_one

theorem coe_newform11TC : ⇑newform11TC.toCuspForm = ⇑eta11Form := coe_f11χ

theorem newform11TC_χ : newform11TC.χ = 1 := rfl

/-! ### The analytic rank and the Fricke sign -/

/-- TauCeti's `L` of the newform is S48's `Lf = L(η(z)²η(11z)², ·)` away from `0`: both are the
Mellin transform of `t ↦ f(it)` divided by `Γ_ℂ(s)/2`. -/
theorem L_newform11TC_eq_Lf {s : ℂ} (hs : s ≠ 0) :
    ModularForm.L (by norm_num) newform11TC.toCuspForm s = TauTrack.BirchSwinnertonDyer.Lf s := by
  rw [TauTrack.BirchSwinnertonDyer.Lf, ModularForm.L_apply_of_ne_zero _ _ hs, ModularForm.L_apply_of_ne_zero _ _ hs,
    CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  simp only [coe_newform11TC]

/-- **The analytic rank of `η(z)²η(11z)²` is 0**: `L(f, 1) ≠ 0`. -/
theorem analyticRank_newform11TC_eq_zero : newform11TC.analyticRank (by norm_num) = 0 := by
  rw [Newform.analyticRank_eq_zero_iff, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num,
    L_newform11TC_eq_Lf one_ne_zero]
  exact TauTrack.BirchSwinnertonDyer.Lf_one_ne_zero

/-- **The Fricke sign of `η(z)²η(11z)²` is `−1`**: `1 = (−1)^0 = i² · w`. -/
theorem frickeSign_newform11TC : newform11TC.frickeSign newform11TC_χ = -1 := by
  have h := newform11TC.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign newform11TC_χ
    (by norm_num)
  have hI : Complex.I ^ (2 : ℤ) = -1 := by rw [zpow_two, Complex.I_mul_I]
  rw [analyticRank_newform11TC_eq_zero, pow_zero, hI] at h
  linear_combination h

/-- **Calibration at the bad prime**: Atkin–Lehner's `a₁₁ = −ε₁₁ (√11)⁰ = −w₁₁ = 1`, through
TauCeti's descent, agrees with `a₁₁ = 1` from the product `q∏(1 − qⁿ)²(1 − q¹¹ⁿ)²`. -/
theorem atkinLehner_calibration_11 :
    (qExpansion 1 newform11TC.toCuspForm).coeff 11 = 1 ∧ newform11 11 = 1 := by
  refine ⟨?_, RankinSelberg.newform11_eleven⟩
  rw [newform11TC.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform11TC_χ
    (by norm_num) dvd_rfl (by norm_num), Newform.atkinLehnerSign_self, frickeSign_newform11TC]
  simp

end TauTrack.BSDLadder.Newform11
