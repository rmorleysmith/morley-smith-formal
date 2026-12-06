module

public import TauTrack.Manin.Level11Order
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Transformation
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

/-!
# The period group of `X₀(11)` is a lattice

Let `f(z) = η(z)² η(11z)²` (`eta11Form`), `I₀ = ∫₀^{i∞} f(z) dz` and
`Λ_f = ℤ·5I₀ + ℤ·w`, `w = ∫_{−1/3}^0 f(z) dz` (`periodLattice11_eq` in `Level11Order.lean`).
There `I₀ = iκ` with `κ > 0` and `Im w = −5κ/2` were proved. This file proves `Re w ≠ 0`, so
`5I₀` and `w` are linearly independent over `ℝ` and `Λ_f` is a lattice in `ℂ`.

## The argument

The first Eichler integral `E(τ) = ∫_{i∞}^τ f(z) dz` (up to the factor `2πi` of TauCeti's
normalization) satisfies `E(στ) = E(τ) + 2πi·∫_{σ⁻¹ i∞}^{i∞} f` for `σ ∈ Γ₀(11)`. Suppose all
these periods lie in `ℤμ` for one `μ ≠ 0`. Then `φ = exp(E/μ)` is invariant under `Γ₀(11)`,
holomorphic on `ℍ`, and bounded at every cusp (there `E` is a constant plus the Eichler integral
of the translated form, which tends to `0`). So `φ` is a modular form of weight `0`, hence
constant (Mathlib's `ModularForm.eq_const_of_weight_zero`), and differentiating gives `f = 0`
(`CuspForm.eq_zero_of_periods_mem_zmultiples`, for any finite-index `Γ`).

If `Re w = 0`, then `w = −(5/2)I₀` and every period lies in `ℤ·(5/2)I₀`, which would make
`f = 0`. Hence `Re w ≠ 0` (`re_x_three_ne_zero`).

In geometric terms: `φ` would be a nonconstant holomorphic function on the compact curve
`X₀(11)`. The proof is the classical one that the real parts of the periods of a nonzero
holomorphic differential cannot all vanish, specialised to the case where the periods would form
a cyclic group (so that the exponential is single-valued and the compactness of `X₀(11)` enters
through Mathlib's weight-zero theorem instead of a maximum principle).

## Main results

* `TauTrack.Manin.CuspForm.eq_zero_of_periods_mem_zmultiples`: a weight-2 cusp form on a
  finite-index subgroup whose periods lie in a cyclic group `ℤμ`, `μ ≠ 0`, is zero.
* `TauTrack.Manin.re_x_three_ne_zero`: `Re w ≠ 0`.
* `TauTrack.Manin.linearIndependent_periods`: `5I₀` and `w` are `ℝ`-linearly independent.
* `TauTrack.Manin.periodLatticeℤ`, `periodLatticeℤ_toAddSubgroup`: `Λ_f` as the `ℤ`-span of an
  `ℝ`-basis of `ℂ`; Mathlib's instances give `DiscreteTopology` and `IsZLattice ℝ`.

Numerically `Re w = 0.23217787565…` (`scripts/numerics/level11_symbols.py`); it is not needed.

## Not proved here

* `ℂ/Λ_f ≅ X₀(11)` (the Abel–Jacobi map is an isomorphism): needs `X₀(11)` as a compact Riemann
  surface of genus 1.
* The area of `ℂ/Λ_f` against the Petersson norm (Riemann bilinear relation), S36(c).

## References

* M. Eichler, *Eine Verallgemeinerung der Abelschen Integrale*, Math. Z. **67** (1957).
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, §8.2.
  (Both as cited by TauCeti's `ModularSymbols/Period/Injective.lean`, whose proof of the
  injectivity of the period map this file follows in outline.)

Part of S35(i) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex Filter Function MeasureTheory Set OnePoint Matrix.SpecialLinearGroup
open CongruenceSubgroup ConjAct
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate Manifold Pointwise

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Cyclic periods force a cusp form to vanish -/

section Exponential

/-- Weight-zero slash by `σ ∈ SL(2, ℤ)` is composition with `σ`. -/
theorem slash_zero_apply (φ : ℍ → ℂ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (φ ∣[(0 : ℤ)] σ) τ = φ (σ • τ) := by
  rw [ModularForm.SL_slash_apply]
  simp

/-- `exp(g/μ)` is bounded at `i∞` when `g` is. -/
theorem isBoundedAtImInfty_exp_div {g : ℍ → ℂ} (hg : IsBoundedAtImInfty g) (μ : ℂ) :
    IsBoundedAtImInfty (fun τ ↦ exp (g τ / μ)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (show g =O[atImInfty] (1 : ℍ → ℝ) from hg)
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (C / ‖μ‖), ?_⟩
  filter_upwards [hC] with τ hτ
  simp only [Pi.one_apply, norm_one, mul_one] at hτ ⊢
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_right hτ (norm_nonneg μ)

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

/-- The first Eichler integral of a weight-2 cusp form, composed with any `σ ∈ SL(2, ℤ)`, is
bounded at `i∞`: it is the Eichler integral of the translate (which tends to `0`) plus a
constant (`TauCeti.CuspFormClass.eichlerIntegral_slash_apply`). -/
theorem isBoundedAtImInfty_eichlerIntegral_slash (f : CuspForm (Γ.map (mapGL ℝ)) 2) {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ (Γ.map (mapGL ℝ)).strictPeriods) (σ : SL(2, ℤ)) :
    IsBoundedAtImInfty (eichlerIntegral h 1 f ∣[(0 : ℤ)] σ) := by
  let Γ' := toConjAct (mapGL ℝ σ)⁻¹ • Γ.map (mapGL ℝ)
  have : Γ'.IsArithmetic := by
    simpa [Γ', ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
      using Subgroup.IsArithmetic.conj (Γ.map (mapGL ℝ)) (mapGL ℚ σ)⁻¹
  let f' := _root_.CuspForm.translate f (mapGL ℝ σ)
  have hf' : ⇑f' = ⇑f ∣[(2 : ℤ)] σ := by
    rw [CuspForm.coe_translate, ModularForm.SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  have hE : (eichlerIntegral h 1 f ∣[(0 : ℤ)] σ) = fun τ ↦
      eichlerIntegral Γ'.strictWidthInfty 1 f' τ +
        2 * π * I * cuspIntegral f' (mapGL ℚ σ⁻¹ • ∞) ∞ := by
    funext τ
    have := TauCeti.CuspFormClass.eichlerIntegral_slash_apply (n := 0) (by norm_num) f hh hΓ f'
      Γ'.strictWidthInfty_pos Γ'.strictWidthInfty_mem_strictPeriods σ hf' τ
    simp only [zero_add, CharP.cast_eq_zero, neg_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one] at this
    rw [this]
    ring
  rw [hE]
  have hb : IsBoundedAtImInfty (eichlerIntegral Γ'.strictWidthInfty 1 f') :=
    (isZeroAtImInfty_eichlerIntegral Γ'.strictWidthInfty_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f' Γ'.strictWidthInfty_mem_strictPeriods)
      (ModularFormClass.holo f') (ModularFormClass.bdd_at_infty f') 0).isBoundedAtImInfty
  exact hb.add (Filter.const_boundedAtFilter _ _)

/-- **A nonzero weight-2 cusp form cannot have cyclic periods.** If every period
`∫_{σ⁻¹ i∞}^{i∞} f(z) dz`, `σ ∈ Γ`, of a weight-2 cusp form on a finite-index `Γ` lies in
`ℤμ` for one `μ ≠ 0`, then `f = 0`.

Proof: `exp(E/μ)`, with `E` the Eichler integral, is a modular form of weight `0`, hence
constant, so `E' = 2πi f = 0`. -/
theorem CuspForm.eq_zero_of_periods_mem_zmultiples (f : CuspForm (Γ.map (mapGL ℝ)) 2) {μ : ℂ}
    (hμ : μ ≠ 0)
    (hper : ∀ σ ∈ Γ, cuspIntegral f (mapGL ℚ σ⁻¹ • ∞) ∞ ∈ AddSubgroup.zmultiples μ) :
    f = 0 := by
  set h := (Γ.map (mapGL ℝ)).strictWidthInfty
  have hh : 0 < h := (Γ.map (mapGL ℝ)).strictWidthInfty_pos
  have hΓ : h ∈ (Γ.map (mapGL ℝ)).strictPeriods :=
    (Γ.map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
  set E := eichlerIntegral h 1 f with hEdef
  have hEhol : MDiff E := mdifferentiable_eichlerIntegral hh
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) 1
  -- the transformation law on `Γ`
  have htrans : ∀ σ ∈ Γ, ∀ τ : ℍ,
      E (σ • τ) = E τ + 2 * π * I * cuspIntegral f (mapGL ℚ σ⁻¹ • ∞) ∞ := by
    intro σ hσ τ
    have := TauCeti.CuspFormClass.eichlerIntegral_slash_apply_of_mem (n := 0) (by norm_num) f
      hh hΓ (Subgroup.mem_map_of_mem _ hσ) τ
    simp only [zero_add, CharP.cast_eq_zero, neg_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one] at this
    rw [slash_zero_apply] at this
    show eichlerIntegral h 1 f (σ • τ) = eichlerIntegral h 1 f τ + _
    rw [this]
    ring
  let φ : ℍ → ℂ := fun τ ↦ exp (E τ / μ)
  have hφinv : ∀ σ ∈ Γ, ∀ τ, φ (σ • τ) = φ τ := by
    intro σ hσ τ
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hper σ hσ)
    simp only [φ, htrans σ hσ τ, ← hn, zsmul_eq_mul, add_div, Complex.exp_add]
    rw [show 2 * π * I * (n * μ) / μ = n * (2 * π * I) by field_simp,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let Φ : ModularForm (Γ.map (mapGL ℝ)) 0 := {
    toFun := φ
    slash_action_eq' := by
      rintro γ ⟨σ, hσ, rfl⟩
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
      funext τ
      rw [slash_zero_apply]
      exact hφinv σ hσ τ
    holo' := fun τ ↦
      mdifferentiableAt_iff.mpr (((mdifferentiableAt_iff.mp (hEhol τ)).div_const μ).cexp)
    bdd_at_cusps' := by
      intro c hc
      have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
      obtain ⟨σ, hσ⟩ := isCusp_SL2Z_iff'.mp hc'
      refine (isBoundedAt_iff_exists_SL2Z hc').mpr ⟨σ, hσ.symm, ?_⟩
      have hcomp : (φ ∣[(0 : ℤ)] σ) = fun τ ↦ exp ((E ∣[(0 : ℤ)] σ) τ / μ) := by
        funext τ
        rw [slash_zero_apply, slash_zero_apply]
      rw [hcomp]
      exact isBoundedAtImInfty_exp_div (isBoundedAtImInfty_eichlerIntegral_slash f hh hΓ σ) μ }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero Φ
  have hΦ : ∀ τ, φ τ = c := fun τ ↦ congrFun hc τ
  -- differentiate `exp(E/μ) = c`
  ext τ
  have hD := congrFun (TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral
    f hh hΓ 0) τ
  simp only [zero_add, Function.iterate_one] at hD
  rw [← hD, Derivative.normalizedDerivOfComplex]
  have hdiff : DifferentiableAt ℂ (E ∘ ofComplex) τ := mdifferentiableAt_iff.mp (hEhol τ)
  have hderiv := ((hdiff.hasDerivAt.div_const μ).cexp).deriv
  have hconst : (fun z : ℂ ↦ exp ((E ∘ ofComplex) z / μ)) = fun _ ↦ c :=
    funext fun z ↦ hΦ (ofComplex z)
  rw [hconst, deriv_const] at hderiv
  have hd0 : deriv (E ∘ ofComplex) τ = 0 := by
    have := (mul_eq_zero.mp hderiv.symm).resolve_left (Complex.exp_ne_zero _)
    simpa [hμ] using this
  have hd0' : deriv (eichlerIntegral h 1 ⇑f ∘ ofComplex) τ = 0 := hd0
  simp [hd0']

end Exponential

/-! ## `Re w ≠ 0`: the period group is a lattice -/

section Lattice

theorem eta11Form_ne_zero : eta11Form ≠ 0 := by
  intro h0
  have h := (resToImagAxis_eta11Form_pos (t := 1) one_pos).2
  rw [h0] at h
  simp at h

theorem cuspIntegral_zero_infty_eq : cuspIntegral eta11Form 𝟎 ∞ = κ * I := by
  apply Complex.ext
  · rw [re_cuspIntegral_zero_infty]
    simp
  · rw [show (cuspIntegral eta11Form 𝟎 ∞).im = κ from rfl]
    simp

/-- **`Re w ≠ 0`**, for `w = x 3 = ∫_{−1/3}^0 f(z) dz`. -/
theorem re_x_three_ne_zero : (x 3).re ≠ 0 := by
  intro hre
  have hI₀ := cuspIntegral_zero_infty_eq
  have hw : x 3 = -(5 / 2 : ℂ) * cuspIntegral eta11Form 𝟎 ∞ := by
    rw [hI₀]
    apply Complex.ext
    · simp [hre]
    · simp [im_x_three]
      ring
  have hμ : (5 / 2 : ℂ) * cuspIntegral eta11Form 𝟎 ∞ ≠ 0 :=
    mul_ne_zero (by norm_num)
      (by rw [hI₀]; exact mul_ne_zero (ofReal_ne_zero.mpr κ_pos.ne') I_ne_zero)
  set μ : ℂ := (5 / 2 : ℂ) * cuspIntegral eta11Form 𝟎 ∞
  have hle : periodLattice11 ≤ AddSubgroup.zmultiples μ := by
    rw [periodLattice11_eq]
    refine sup_le (AddSubgroup.zmultiples_le.mpr ⟨2, ?_⟩)
      (AddSubgroup.zmultiples_le.mpr ⟨-1, ?_⟩)
    · simp only [μ, zsmul_eq_mul]
      push_cast
      ring
    · simp only [μ, zsmul_eq_mul, hw]
      push_cast
      ring
  refine eta11Form_ne_zero (CuspForm.eq_zero_of_periods_mem_zmultiples (Γ := Gamma0 11)
    eta11Form hμ fun σ hσ ↦ hle ?_)
  rw [cuspIntegral_symm]
  exact neg_mem (period11_mem (Subgroup.inv_mem _ hσ))

/-- **`5I₀` and `w` are linearly independent over `ℝ`.** -/
theorem linearIndependent_periods :
    LinearIndependent ℝ ![5 * cuspIntegral eta11Form 𝟎 ∞, x 3] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  rw [cuspIntegral_zero_infty_eq] at hre him
  simp [im_x_three] at hre him
  have hw := re_x_three_ne_zero
  have hκ := κ_pos
  have ht : t = 0 := by
    rcases hre with h | h
    · exact h
    · exact absurd h hw
  subst ht
  simp at him
  rcases him with h | h
  · exact ⟨h, rfl⟩
  · exact absurd h hκ.ne'

/-- The `ℝ`-basis `(5I₀, w)` of `ℂ`. -/
noncomputable def periodBasis : Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_periods
    (by rw [Fintype.card_fin, Complex.finrank_real_complex])

theorem coe_periodBasis : ⇑periodBasis = ![5 * cuspIntegral eta11Form 𝟎 ∞, x 3] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- `Λ_f` as a `ℤ`-submodule of `ℂ`: the `ℤ`-span of the basis `(5I₀, w)`. Mathlib's instances
make it discrete and a `ℤ`-lattice (`IsZLattice ℝ`). -/
noncomputable def periodLatticeℤ : Submodule ℤ ℂ := Submodule.span ℤ (Set.range periodBasis)

/-- **`Λ_f` is the `ℤ`-span of an `ℝ`-basis of `ℂ`**, so it is a lattice. -/
theorem periodLatticeℤ_toAddSubgroup : periodLatticeℤ.toAddSubgroup = periodLattice11 := by
  rw [periodLatticeℤ, Submodule.span_int_eq_addSubgroupClosure, periodLattice11_eq,
    coe_periodBasis, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, AddSubgroup.closure_union, AddSubgroup.zmultiples_eq_closure,
    AddSubgroup.zmultiples_eq_closure]

instance : DiscreteTopology periodLatticeℤ :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range periodBasis)))

instance : IsZLattice ℝ periodLatticeℤ :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range periodBasis)))

/-- **`Λ_f` is discrete.** -/
instance : DiscreteTopology periodLattice11 := by
  rw [← periodLatticeℤ_toAddSubgroup]
  exact inferInstanceAs (DiscreteTopology periodLatticeℤ)

end Lattice

end TauTrack.Manin
