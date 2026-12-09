module

public import TauTrack.ShaThreeDescent.Sha27ThreeRelaxedClass
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# `#Sel_φ̂^{3} = 3`

S56, Ш[3] batch (stage B2c). The class `x₃ = ε_*⁻¹ κ(3)` of B2b also satisfies
the local condition at the real place, so it lies in the `φ̂`-Selmer group relaxed at 3:

* `ℚ` has one infinite place, and it is real (Mathlib's `IsTotallyReal ℚ`), with completion `≅ ℝ`
  (`InfinitePlace.Completion.ringEquivRealOfIsReal`); there `3 = (3^{1/3})³`.
* At any field `L ⊇ ℚ` in which `3` is a cube, `κ(3)` restricts to `0` (TauCeti
  `explicitMap1_kummerMap`, `kummerMap_eq_one_iff`), and B1b's square with the bijective base change
  `μ₃(ℚˢ) → μ₃(Lˢ)` carries this to `x₃`: its restriction is `0`, which lies in every local condition.

Neither `3` nor `9` is a cube in `ℚ` (they are not cubes in `ℚ₃`, stage D), so `x₃` and `2x₃` are
nonzero and `0, x₃, 2x₃` are three distinct classes of `Sel_φ̂^{3}`. With B2a's upper bound,
`#Sel_φ̂^{3} = 3`.

Worked example: at the real place, `3^{1/3} = 1.4422…` is a real cube root of 3, so the Kummer class
of 3 dies in `H¹(ℝ, μ₃)`; at `ℚ₃` it does not (`v(3) = −1` is not divisible by 3), which is why the
group must be relaxed at 3 to contain `x₃`.

## Main results

* `kerRes_classThree_eq_zero_of_cube`: `x₃` restricts to `0` wherever 3 is a cube.
* `kerRes_classThree_mem_localKummerCondition_inr`: the local condition at the real place.
* `classThree_mem_relaxedSelmerDual`, `classThree_ne_zero`, `two_nsmul_classThree_ne_zero`.
* `natCard_relaxedSelmerDual`: **`#Sel_φ̂^{3} = 3`**.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### Where 3 is a cube -/

/-- `(ε⁻¹)_* κ(3)` restricts to `0` at a field `L ⊇ ℚ` in which `3` is a cube. -/
theorem kerRes_explicitCoeff1_kummerMap_three_eq_zero_of_cube (L : Type*) [Field L] [CharZero L]
    [Algebra ℚ L] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) {b : L} (hb : b ^ 3 = 3) :
    phi27.dual.kerRes τ
      (explicitCoeff1 _ _ muThreeInv continuous_of_discreteTopology
        (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd) = 0 := by
  have hnL : IsUnit ((phi27.degree : ℕ) : L) := by
    rw [degree_phi27]; exact IsUnit.mk0 _ (by norm_num)
  have hres := explicitMap1_explicitCoeff1_conj (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange phi27.degree τ) (kummerCoeffBaseChange_smul phi27.degree τ)
    (kummerCoeffBaseChange_bijective τ isUnit_degree_phi27 hnL) (phi27.dual.kerCoeffBaseChange τ)
    (phi27.dual.kerCoeffBaseChange_smul τ) muThreeInv
    (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd
  rw [explicitMap1_kummerMap] at hres
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hcube : kummerMap L phi27.degree (by simp)
      (Units.map (algebraMap ℚ L : ℚ →* L) threeUnit) = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨Units.mk0 b hb0, ?_⟩
    rw [degree_phi27]
    ext
    simp [hb]
  rw [hcube, toAdd_one, map_zero] at hres
  rw [kerRes_eq_explicitMap1]
  exact hres

/-- **`x₃` restricts to `0` wherever `3` is a cube.** -/
theorem kerRes_classThree_eq_zero_of_cube (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) {b : L} (hb : b ^ 3 = 3) :
    phi27.dual.kerRes τ classThree = 0 := by
  rw [classThree, h1MuThree_symm_apply]
  exact kerRes_explicitCoeff1_kummerMap_three_eq_zero_of_cube L τ hb

/-- `3` is a cube in the completion of `ℚ` at each infinite place (which is real). -/
theorem exists_pow_three_eq_three_completion (w : NumberField.InfinitePlace ℚ) :
    ∃ b : w.Completion, b ^ 3 = 3 := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.IsTotallyReal.isReal w)
  refine ⟨e.symm ((3 : ℝ) ^ ((1 : ℝ) / 3)), ?_⟩
  rw [← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num
  exact map_ofNat _ 3

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`x₃` satisfies the local condition at the real place.** -/
theorem kerRes_classThree_mem_localKummerCondition_inr (w : NumberField.InfinitePlace ℚ) :
    phi27.dual.kerRes (L := w.Completion) (τ (.inr w)) classThree ∈
      (phi27.dual.baseChange w.Completion).localKummerCondition := by
  obtain ⟨b, hb⟩ := exists_pow_three_eq_three_completion w
  have : CharZero w.Completion := (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.IsTotallyReal.isReal w)).toRingHom.charZero
  rw [kerRes_classThree_eq_zero_of_cube w.Completion (τ (.inr w)) hb]
  exact zero_mem _

/-! ### `x₃ ∈ Sel_φ̂^{3}` -/

theorem classThree_mem_relaxedSelmerDual : classThree ∈ relaxedSelmerDual τ := by
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
  intro i hi
  rw [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition]
  rcases i with v | w
  · have hv : v ≠ placeThree := fun h ↦ hi ⟨v, h, rfl⟩
    exact kerRes_classThree_mem_localKummerCondition τ v hv
  · exact kerRes_classThree_mem_localKummerCondition_inr τ w

/-! ### `x₃` has order 3 -/

/-- `3` and `9` are not cubes in `ℚ`: their Kummer classes are nontrivial. -/
theorem kummerMap_threeUnit_pow_ne_one {k : ℕ} (hk0 : 0 < k) (hk : k < 3) :
    kummerMap ℚ phi27.degree isUnit_degree_phi27 (threeUnit ^ k) ≠ 1 := by
  intro h
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 h
  rw [degree_phi27] at hb
  have hq : (b : ℚ) ^ 3 = 3 ^ k := by
    have := congrArg Units.val hb
    simpa using this
  have hy : (algebraMap ℚ (placeThree.adicCompletion ℚ) b) ^ 3 = 3 ^ k := by
    rw [← map_pow, hq, map_pow, map_ofNat]
  have := eq_zero_of_pow_three_eq_three_pow hk hy
  omega

theorem classThree_ne_zero : classThree ≠ 0 := by
  intro h
  have h' := congrArg h1MuThree h
  rw [classThree, AddEquiv.apply_symm_apply, map_zero, toAdd_eq_zero] at h'
  exact kummerMap_threeUnit_pow_ne_one (k := 1) (by norm_num) (by norm_num) (by simpa using h')

theorem two_nsmul_classThree_ne_zero : 2 • classThree ≠ 0 := by
  intro h
  have h' := congrArg h1MuThree h
  rw [classThree, map_nsmul, AddEquiv.apply_symm_apply, map_zero, ← toAdd_pow, ← map_pow,
    toAdd_eq_zero] at h'
  exact kummerMap_threeUnit_pow_ne_one (k := 2) (by norm_num) (by norm_num) h'

/-! ### `#Sel_φ̂^{3} = 3` -/

/-- **`#Sel_φ̂^{3} = 3`**: it has at most three classes (B2a) and contains `0, x₃, 2x₃`. -/
theorem natCard_relaxedSelmerDual : Nat.card (relaxedSelmerDual τ) = 3 := by
  refine le_antisymm (natCard_relaxedSelmerDual_le) ?_
  have hx := classThree_mem_relaxedSelmerDual τ
  let g : Fin 3 → relaxedSelmerDual τ := fun k ↦
    ⟨(k : ℕ) • classThree, AddSubgroup.nsmul_mem _ hx _⟩
  have hg : Function.Injective g := by
    have h1 := classThree_ne_zero
    have h2 := two_nsmul_classThree_ne_zero
    have h3 : classThree ≠ 2 • classThree := by
      intro h
      apply h1
      rw [two_nsmul] at h
      exact (left_eq_add.1 h)
    intro i j hij
    have hij' : (i : ℕ) • classThree = (j : ℕ) • classThree := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_nsmul, one_nsmul] at hij'
    all_goals first
      | rfl
      | exact absurd hij' h1 | exact absurd hij'.symm h1
      | exact absurd hij' h2 | exact absurd hij'.symm h2
      | exact absurd hij' h3 | exact absurd hij'.symm h3
  have : Finite (relaxedSelmerDual τ) := finite_relaxedSelmerDual
  calc 3 = Nat.card (Fin 3) := (Nat.card_fin 3).symm
    _ ≤ Nat.card (relaxedSelmerDual τ) := Nat.card_le_card_of_injective g hg

end TauTrack.ShaThreeDescent.Sha27Three
