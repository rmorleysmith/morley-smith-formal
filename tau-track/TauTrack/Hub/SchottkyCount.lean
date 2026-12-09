module

public import TauTrack.Hub.SerrePoint
public import TauTrack.Siegel.ThetaCoeff
public import TauTrack.Hub.D4Count

/-!
# `J⁽⁴⁾ ≠ 0` by a representation count

The Schottky form `J⁽ⁿ⁾ = Θ⁽ⁿ⁾_{E₈}² − Θ⁽ⁿ⁾_{D₁₆⁺}` (S46) is the difference of the degree-`n` theta
series of `E₈ ⊕ E₈` and `D₁₆⁺`, and its Fourier coefficients are differences of representation
numbers (`coeff_thetaModularForm`). This file proves, with no named input, that `J⁽⁴⁾ ≠ 0`:

* `repNumber_eq_of_schottky_eq_zero`: if `J⁽ⁿ⁾ = 0`, the two lattices represent every `T` equally
  often;
* `repNumber_le_orthSum`: `L` embeds in `L ⊕ M`, so `r(L, T) ≤ r(L ⊕ M, T)`;
* `repNumber_D16_D4`, `repNumber_E8_D4`: `r(D₁₆⁺, D₄) = 2096640` and `r(E₈, D₄) = 3628800`
  (`TauTrack.Hub.D4Count`);
* `schottky_four_ne_zero`: `J⁽⁴⁾ ≠ 0`, since `3628800 > 2096640`.

The full coefficient is `r(E₈ ⊕ E₈, D₄) − r(D₁₆⁺, D₄) = 7257600 − 2096640 = 5160960` (a `D₄`
configuration in `E₈ ⊕ E₈` lies in one summand, its Dynkin diagram being connected); the script
`scripts/numerics/schottky_birth.py` asserts it, and Lean needs only the inequality.

Classical: the genus-4 theta series of `E₈ ⊕ E₈` and `D₁₆⁺` differ (Kneser 1967), and Igusa
(1981) identified their difference with Schottky's (1888) form. Here the difference is seen at the
`D₄` coefficient, by a kernel count over a reflection certificate.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyCount

open Matrix TauTrack.Siegel TauTrack.Schottky TauCeti.IntegralLattice Module
  TauTrack.Hub.RootConfig TauTrack.Hub.D4Count

local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-! ## The Fourier coefficients of `J` -/

theorem isEven_e8 : ZLattice.IsEven ΛE₈ :=
  (typeE₈RootLattice.isEven_realModel_iff _).mpr isEven_typeE₈RootLattice

theorem isUnimodular_e8 : ZLattice.IsUnimodular ΛE₈ :=
  (typeE₈RootLattice.isUnimodular_realModel_iff isPosDef_typeE₈RootLattice).mpr
    isUnimodular_typeE₈RootLattice

/-- The theta series of `E₈ ⊕ E₈` in degree `n`, weight 8. -/
noncomputable def thetaE8E8 (n : Type*) [Fintype n] [DecidableEq n] :
    SiegelModularForm n ((8 : ℕ) : ℤ) :=
  thetaModularForm (k := 8) (ZLattice.isEven_orthSum_iff.2 ⟨isEven_e8, isEven_e8⟩)
    (ZLattice.isUnimodular_orthSum_iff.2 ⟨isUnimodular_e8, isUnimodular_e8⟩)
    (by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ _), Module.finrank_prod]
      simp [RealModelSpace.finrank_eq, finrank_carrier])

/-- `Θ_{E₈ ⊕ E₈} = Θ_{E₈}²` as Siegel modular forms. -/
theorem thetaE8E8_eq (n : Type*) [Fintype n] [DecidableEq n] : thetaE8E8 n = thetaE8sq n := by
  ext Z
  rw [thetaE8E8, thetaModularForm_apply, siegelTheta_orthSum _ _ Z.2.2, thetaE8sq,
    SiegelModularForm.mcast_apply, SiegelModularForm.coe_mul, Pi.mul_apply, thetaE8,
    thetaModularForm_apply]

/-- **If `J⁽ⁿ⁾ = 0`, then `E₈ ⊕ E₈` and `D₁₆⁺` have the same representation numbers in degree
`n`.** -/
theorem repNumber_eq_of_schottky_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (h : schottky n = 0) (M : Matrix n n ℤ) :
    repNumber (ZLattice.orthSum ΛE₈ ΛE₈) (M.map (Int.cast : ℤ → ℝ)) =
      repNumber ΛD₁₆ (M.map (Int.cast : ℤ → ℝ)) := by
  have hF : thetaE8E8 n = thetaD16 n := by
    rw [thetaE8E8_eq, ← sub_eq_zero]
    exact h
  have hc := congrArg (fun F => SiegelModularForm.coeff F M) hF
  simp only [thetaE8E8, thetaD16, coeff_thetaModularForm] at hc
  exact_mod_cast hc

/-! ## One summand embeds -/

/-- **`L` embeds in `L ⊕ M`**, so its representation numbers are at most those of the sum. -/
theorem repNumber_le_orthSum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (L : Submodule ℤ E) (M : Submodule ℤ F) [DiscreteTopology L] [DiscreteTopology M]
    (T : Matrix n n ℝ) : repNumber L T ≤ repNumber (ZLattice.orthSum L M) T := by
  have := finite_gramL_fiber (ZLattice.orthSum L M) T
  refine Nat.card_le_card_of_injective
    (fun x => ⟨fun i => ⟨WithLp.toLp 2 ((x.1 i : E), 0),
      ZLattice.mem_orthSum.2 ⟨(x.1 i).2, M.zero_mem⟩⟩, ?_⟩) ?_
  · refine Eq.trans ?_ x.2
    ext i j
    simp [gramL_apply, WithLp.prod_inner_apply]
  · intro x y h
    apply Subtype.ext; funext i; apply Subtype.ext
    have := congrArg (fun z => ((z.1 i : WithLp 2 (E × F)).fst)) h
    simpa using this

/-! ## `J⁽⁴⁾ ≠ 0` -/

theorem repNumber_D16_D4 :
    repNumber ΛD₁₆ ((CartanMatrix.D 4).map (Int.cast : ℤ → ℝ)) = 2096640 := by
  rw [repNumber_realModel]
  exact card_config_D16

theorem repNumber_E8_D4 :
    repNumber ΛE₈ ((CartanMatrix.D 4).map (Int.cast : ℤ → ℝ)) = 3628800 := by
  rw [repNumber_realModel, card_config_congr typeE₈IsometryD8Plus]
  exact card_config_E8 _

/-- **The Schottky form does not vanish in genus four.** If `J⁽⁴⁾ = 0`, the lattices `E₈ ⊕ E₈`
and `D₁₆⁺` would represent the `D₄` root lattice equally often; but `D₁₆⁺` does so `2096640`
times and already one summand `E₈` of `E₈ ⊕ E₈` does so `3628800` times. -/
theorem schottky_four_ne_zero : schottky (Fin 4) ≠ 0 := by
  intro h
  have h1 := repNumber_eq_of_schottky_eq_zero h (CartanMatrix.D 4)
  have h2 := repNumber_le_orthSum ΛE₈ ΛE₈ ((CartanMatrix.D 4).map (Int.cast : ℤ → ℝ))
  rw [repNumber_E8_D4] at h2
  rw [h1, repNumber_D16_D4] at h2
  omega

end TauTrack.Hub.SchottkyCount
