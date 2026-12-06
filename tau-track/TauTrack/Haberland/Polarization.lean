module

public import TauTrack.Haberland.Isotropy
public import TauTrack.Haberland.Positivity
public import TauTrack.Cohomology.LatticePairing
public import TauCeti.Geometry.Hodge.Polarization
import Mathlib.Tactic

/-!
# The polarization of the Hodge structure on the parabolic cohomology of `SL(2, ℤ)`

For `w` even and positive and `k = w + 2`, the integral Hodge structure of weight `k − 1` on the
lattice `L_w = W_w(ℤ) ⧸ ℤ(X^w − Y^w)` (`parabolicIntegralHodgeStructure`, with Hodge types
`(k − 1, 0)` and `(0, k − 1)`) is **polarized** by the integral pairing `w! {P, Q}`
(`latticePairing`), in TauCeti's sense (`TauCeti.Hodge.IsPolarization`):

* the form is antisymmetric (the weight `k − 1` is odd);
* the first Hodge–Riemann relation: `H^{k−1,0}` is isotropic, i.e. `{r_f, r_g} = 0`
  (`bracket_periodPolynomial_eq_zero`, the holomorphic companion of Haberland's formula);
* the second: `0 < i^{k−1} {x, x̄}` on `H^{k−1,0}` (`hodgeRiemann_pos`, Haberland's formula and
  the positivity of the Petersson norm), and correspondingly on `H^{0,k−1}`;
* the form is nondegenerate, over `ℂ` because the two relations make it a perfect pairing
  between `H^{k−1,0}` and `H^{0,k−1}`, and then over `ℤ` (TauCeti's
  `nondegenerate_of_nondegenerate_baseChange`).

Main results: `isPolarization_latticePairing`, `parabolicPolarization`, and
`parabolicPairing_nondegenerate` (Poincaré duality for `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`, for every
even `w > 0`).

Part of S31(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MvPolynomial IsBaseChange
open TauCeti TauCeti.Hodge TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate ComplexOrder Nat

namespace TauTrack.Haberland

variable {w : ℕ}

/-! ## The complex pairing on the Hodge subspaces -/

section Complex

variable (hw : Even w) (hw0 : w ≠ 0)

/-- On the classes of period polynomials the pairing is the bracket. -/
theorem parabolicPairing_diag (f g : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) :
    parabolicPairing hw (eichlerShimuraPeriod hw hw0 (f, f))
        (eichlerShimuraPeriod hw hw0 (g, g)) =
      bracket ℂ w (periodPolynomial (weight_eq w) f) (periodPolynomial (weight_eq w) g) := by
  rw [eichlerShimuraPeriod_diag, eichlerShimuraPeriod_diag, parabolicPairing_mk,
    periodPairing_apply]
  rfl

/-- The conjugate of the class of `r_f` is the class of `r̄_f`. -/
theorem parabolicConjugation_diag_mk (f : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) :
    (parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (f, f)) =
      Submodule.Quotient.mk ((periodSpaceEquiv ℂ w).symm
        ⟨binaryConj w (periodPolynomial (weight_eq w) f),
          binaryConj_mem_periodPolynomials (periodPolynomial (weight_eq w) f).2⟩) := by
  rw [eichlerShimuraPeriod_diag, parabolicConjugation, Conjugation.quotient_toEquiv_mk]
  congr 1
  apply (periodSpaceEquiv ℂ w).injective
  apply Subtype.ext
  rw [coe_periodConjugation]
  rfl

/-- The pairing of the class of `r_f` with its conjugate is `{r_f, r̄_f}`. -/
theorem parabolicPairing_conj_diag (f : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) :
    parabolicPairing hw (eichlerShimuraPeriod hw hw0 (f, f))
        ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (f, f))) =
      bracket ℂ w (periodPolynomial (weight_eq w) f)
        (binaryConj w (periodPolynomial (weight_eq w) f)) := by
  rw [parabolicConjugation_diag_mk, eichlerShimuraPeriod_diag, parabolicPairing_mk,
    periodPairing_apply]
  rfl

/-- **The first Hodge–Riemann relation**: `H^{k−1,0}` is isotropic. -/
theorem parabolicPairing_hodgeF {x y : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ hodgeF hw hw0) (hy : y ∈ hodgeF hw hw0) : parabolicPairing hw x y = 0 := by
  obtain ⟨_, ⟨f, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hy
  exact (parabolicPairing_diag hw hw0 f g).trans
    (bracket_periodPolynomial_eq_zero (weight_eq w) hw f g)

/-- **The second Hodge–Riemann relation** on `H^{k−1,0}`: `0 < i^{k−1} {x, x̄}`. -/
theorem parabolicPairing_conj_pos {x : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ hodgeF hw hw0) (hx0 : x ≠ 0) :
    0 < I ^ (w + 1) * parabolicPairing hw x ((parabolicConjugation hw).toEquiv x) := by
  obtain ⟨_, ⟨f, rfl⟩, rfl⟩ := hx
  have hf : f ≠ 0 := by
    rintro rfl
    exact hx0 (by simp [diagMap])
  change 0 < I ^ (w + 1) * parabolicPairing hw (eichlerShimuraPeriod hw hw0 (f, f))
    ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (f, f)))
  rw [parabolicPairing_conj_diag]
  exact hodgeRiemann_pos (weight_eq w) hw hf

end Complex

/-! ## The complexified lattice pairing -/

/-- **The complexification of the lattice pairing is `w!` times the pairing on `H¹_par`.** -/
theorem bilinForm_latticePairing (hw : Even w) :
    (isBaseChange_latticeMap hw).bilinForm (latticePairing hw) =
      (w ! : ℂ) • parabolicPairing (K := ℂ) hw := by
  refine (bilinForm_unique _ _ _ fun x y ↦ ?_).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← latticePairing_cast]
  simp

/-- Lattice conjugation is conjugation of coefficients. -/
theorem latticeConj_eq (hw : Even w) (x : PeriodSpace ℂ w ⧸ eisensteinLine hw) :
    latticeConj (isBaseChange_latticeMap hw) x = (parabolicConjugation hw).toEquiv x := by
  rw [← latticeConjugation_toEquiv_apply, latticeConjugation_eq]

/-- The pairing on `H¹_par` is real: conjugating both arguments conjugates the value. -/
theorem parabolicPairing_conj_conj (hw : Even w) (x y : PeriodSpace ℂ w ⧸ eisensteinLine hw) :
    parabolicPairing hw ((parabolicConjugation hw).toEquiv x)
        ((parabolicConjugation hw).toEquiv y) = conj (parabolicPairing hw x y) := by
  have h := bilinForm_latticeConj (isBaseChange_latticeMap hw) (latticePairing hw) x y
  rw [latticeConj_eq, latticeConj_eq, bilinForm_latticePairing] at h
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, map_natCast] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)) h

/-! ## Nondegeneracy -/

section Nondegenerate

variable (hw : Even w)

/-- `H^{0,k−1}` is isotropic too. -/
theorem parabolicPairing_conj_hodgeF (hw0 : w ≠ 0) {x y : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ hodgeF hw hw0) (hy : y ∈ hodgeF hw hw0) :
    parabolicPairing hw ((parabolicConjugation hw).toEquiv x)
      ((parabolicConjugation hw).toEquiv y) = 0 := by
  rw [parabolicPairing_conj_conj, parabolicPairing_hodgeF hw hw0 hx hy, map_zero]

/-- A vector of `H^{k−1,0}` pairing to zero with its conjugate is zero. -/
theorem eq_zero_of_parabolicPairing_conj (hw0 : w ≠ 0) {x : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ hodgeF hw hw0) (h : parabolicPairing hw x ((parabolicConjugation hw).toEquiv x) = 0) :
    x = 0 := by
  by_contra hx0
  have hpos := parabolicPairing_conj_pos hw hw0 hx hx0
  rw [h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **The pairing on `H¹_par` separates points.** -/
theorem parabolicPairing_separatingLeft (hw0 : w ≠ 0) :
    LinearMap.SeparatingLeft (parabolicPairing (K := ℂ) hw) := by
  set σ := (parabolicConjugation hw).toEquiv
  intro x hx
  have hmem : x ∈ hodgeF hw hw0 ⊔ hodgeFbar hw hw0 := by
    rw [(isCompl_hodgeF hw hw0).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
  rw [← conj_hodgeF] at hb
  obtain ⟨c, hc, hcb⟩ := hb
  have hbc : b = σ c := hcb.symm
  subst hbc
  replace hc : c ∈ hodgeF hw hw0 := hc
  have h1 := hx (σ a)
  rw [map_add, LinearMap.add_apply, parabolicPairing_conj_hodgeF hw hw0 hc ha, add_zero] at h1
  have h2 := hx c
  rw [map_add, LinearMap.add_apply, parabolicPairing_hodgeF hw hw0 ha hc, zero_add,
    parabolicPairing_antisymm hw, neg_eq_zero] at h2
  rw [eq_zero_of_parabolicPairing_conj hw hw0 ha h1, eq_zero_of_parabolicPairing_conj hw hw0 hc h2,
    map_zero, add_zero]

/-- **Poincaré duality for `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`**: the pairing is nondegenerate. -/
theorem parabolicPairing_nondegenerate (hw0 : w ≠ 0) :
    LinearMap.BilinForm.Nondegenerate (parabolicPairing (K := ℂ) hw) := by
  refine ⟨parabolicPairing_separatingLeft hw hw0, fun y hy ↦ ?_⟩
  refine parabolicPairing_separatingLeft hw hw0 y fun x ↦ ?_
  rw [parabolicPairing_antisymm hw, hy x, neg_zero]

/-- **The lattice pairing is nondegenerate.** -/
theorem latticePairing_nondegenerate (hw0 : w ≠ 0) : (latticePairing hw).Nondegenerate := by
  have := free_parabolicLattice hw hw0
  have hC : (isBaseChange_latticeMap hw).bilinForm (latticePairing hw) |>.Nondegenerate := by
    rw [bilinForm_latticePairing]
    have h := parabolicPairing_nondegenerate hw hw0
    have hne : (w ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
    refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun y hy ↦ h.2 y fun x ↦ ?_⟩
    · have := hx y
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne
    · have := hy x
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne
  rw [bilinForm_def, LinearMap.BilinForm.nondegenerate_congr_iff] at hC
  exact LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange ℂ _
    (Module.Free.chooseBasis ℤ (PeriodPolyLattice w hw)) hC

end Nondegenerate

/-! ## The polarization -/

section Polarization

variable (hw : Even w) (hw0 : w ≠ 0)

theorem cast_F {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℤ} {ω₁ ω₂ : Conjugation W}
    (h : ω₁ = ω₂) (X : HodgeStructureOn W ω₁ n) (p : ℤ) :
    (cast (congrArg (fun ω => HodgeStructureOn W ω n) h) X).F p = X.F p := by
  subst h
  rfl

/-- The filtration of the integral Hodge structure. -/
theorem parabolicIntegralHodgeStructure_F (p : ℤ) :
    (parabolicIntegralHodgeStructure hw hw0).F p =
      if p ≤ 0 then ⊤ else if p ≤ (w : ℤ) + 1 then hodgeF hw hw0 else ⊥ := by
  rw [parabolicIntegralHodgeStructure, cast_F (latticeConjugation_eq hw).symm]
  rfl

/-- The pieces of the integral Hodge structure: a nonzero vector of a Hodge component lies in
`H^{k−1,0}` (`p = k − 1`) or is conjugate to a vector of it (`p = 0`). -/
theorem mem_piece_cases {p : ℤ} {x : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ (parabolicIntegralHodgeStructure hw hw0).piece p) (hx0 : x ≠ 0) :
    (p = (w : ℤ) + 1 ∧ x ∈ hodgeF hw hw0) ∨
      (p = 0 ∧ (parabolicConjugation hw).toEquiv x ∈ hodgeF hw hw0) := by
  rw [HodgeStructureOn.mem_piece_iff, HodgeStructureOn.mem_conjF_iff,
    latticeConjugation_toEquiv_apply, latticeConj_eq, parabolicIntegralHodgeStructure_F,
    parabolicIntegralHodgeStructure_F] at hx
  obtain ⟨h1, h2⟩ := hx
  have hσ0 : (parabolicConjugation hw).toEquiv x ≠ 0 := by
    rwa [Ne, LinearEquiv.map_eq_zero_iff]
  by_cases hp : p ≤ 0
  · by_cases hq : (w : ℤ) + 1 - p ≤ (w : ℤ) + 1
    · right
      have hp0 : p = 0 := by omega
      have hq0 : ¬ ((w : ℤ) + 1 - p ≤ 0) := by omega
      rw [ite_eq_right hq0, ite_eq_left hq] at h2
      exact ⟨hp0, h2⟩
    · have hq0 : ¬ ((w : ℤ) + 1 - p ≤ 0) := by omega
      rw [ite_eq_right hq0, ite_eq_right hq, Submodule.mem_bot] at h2
      exact absurd h2 hσ0
  · by_cases hp2 : p ≤ (w : ℤ) + 1
    · rw [ite_eq_right hp, ite_eq_left hp2] at h1
      by_cases hq : (w : ℤ) + 1 - p ≤ 0
      · left
        exact ⟨by omega, h1⟩
      · have hq2 : (w : ℤ) + 1 - p ≤ (w : ℤ) + 1 := by omega
        rw [ite_eq_right hq, ite_eq_left hq2] at h2
        -- `x` lies in `H^{k−1,0} ∩ H^{0,k−1} = 0`
        have hbar : x ∈ hodgeFbar hw hw0 := by
          rw [← conj_hodgeF]
          exact ⟨_, h2, (parabolicConjugation hw).involutive x⟩
        exact absurd ((Submodule.disjoint_def.mp (isCompl_hodgeF hw hw0).disjoint) x h1 hbar)
          hx0
    · rw [ite_eq_right hp, ite_eq_right hp2, Submodule.mem_bot] at h1
      exact absurd h1 hx0

/-- **The Hodge–Riemann relations**: `w! {·, ·}` polarizes the integral Hodge structure of weight
`k − 1` on `H¹_par(SL(2, ℤ), V_w)`. -/
theorem isPolarization_latticePairing :
    IsPolarization (isBaseChange_latticeMap hw) (parabolicIntegralHodgeStructure hw hw0)
      (latticePairing hw) where
  symm_weight x y := by
    rw [latticePairing_antisymm hw, Int.negOnePow_odd _ (by
      exact (Int.even_natCast w |>.mpr hw).add_one)]
    simp
  nondegenerate := latticePairing_nondegenerate hw hw0
  orthogonal p x hx y hy := by
    rw [bilinForm_latticePairing, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [parabolicIntegralHodgeStructure_F] at hx hy
    by_cases hp : p ≤ 0
    · have h1 : ¬ ((w : ℤ) + 1 + 1 - p ≤ 0) := by omega
      have h2 : ¬ ((w : ℤ) + 1 + 1 - p ≤ (w : ℤ) + 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, Submodule.mem_bot] at hy
      rw [hy, map_zero, mul_zero]
    · by_cases hp2 : p ≤ (w : ℤ) + 1
      · have h1 : ¬ ((w : ℤ) + 1 + 1 - p ≤ 0) := by omega
        have h2 : (w : ℤ) + 1 + 1 - p ≤ (w : ℤ) + 1 := by omega
        rw [ite_eq_right hp, ite_eq_left hp2] at hx
        rw [ite_eq_right h1, ite_eq_left h2] at hy
        rw [parabolicPairing_hodgeF hw hw0 hx hy, mul_zero]
      · rw [ite_eq_right hp, ite_eq_right hp2, Submodule.mem_bot] at hx
        rw [hx, map_zero, LinearMap.zero_apply, mul_zero]
  positive p x hx hx0 := by
    rw [bilinForm_latticePairing, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      latticeConj_eq]
    have hfac : (0 : ℂ) < (w ! : ℂ) := by exact_mod_cast Nat.factorial_pos w
    have hI : (I ^ (w + 1)) ^ 2 = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, I_sq, hw.add_one.neg_one_pow]
    rcases mem_piece_cases hw hw0 hx hx0 with ⟨rfl, hxF⟩ | ⟨rfl, hxF⟩
    · rw [show 2 * ((w : ℤ) + 1) - ((w : ℤ) + 1) = ((w + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, mul_left_comm]
      exact mul_pos hfac (parabolicPairing_conj_pos hw hw0 hxF hx0)
    · set σ := (parabolicConjugation hw).toEquiv
      have hy0 : σ x ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
      have hpos := parabolicPairing_conj_pos hw hw0 hxF hy0
      rw [(parabolicConjugation hw).involutive x] at hpos
      have hzpow : I ^ (2 * (0 : ℤ) - ((w : ℤ) + 1)) = -I ^ (w + 1) := by
        rw [show 2 * (0 : ℤ) - ((w : ℤ) + 1) = -((w + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast]
        exact inv_eq_of_mul_eq_one_right (by linear_combination -hI)
      rw [hzpow, parabolicPairing_antisymm hw (σ x) x]
      have he : -I ^ (w + 1) * ((w ! : ℂ) * -parabolicPairing hw (σ x) x) =
          (w ! : ℂ) * (I ^ (w + 1) * parabolicPairing hw (σ x) x) := by ring
      rw [he]
      exact mul_pos hfac hpos

/-- **The polarization of the Hodge structure on `H¹_par(SL(2, ℤ), V_w)`.** -/
noncomputable def parabolicPolarization :
    Polarization (isBaseChange_latticeMap hw) (parabolicIntegralHodgeStructure hw hw0) :=
  ⟨latticePairing hw, isPolarization_latticePairing hw hw0⟩

/-- **The Hodge structure on `H¹_par(SL(2, ℤ), V_w)` is polarizable.** -/
theorem isPolarizable_parabolicIntegralHodgeStructure :
    IsPolarizable (isBaseChange_latticeMap hw) (parabolicIntegralHodgeStructure hw hw0) :=
  (parabolicPolarization hw hw0).isPolarizable

end Polarization

end TauTrack.Haberland
