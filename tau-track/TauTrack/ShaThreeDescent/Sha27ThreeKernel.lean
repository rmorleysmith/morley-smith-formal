module

public import TauTrack.ShaThreeDescent.Sha27ThreeLocal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place

/-!
# The kernel of `φ : 27a3 → 27a1` on points over every field

S56, Ш[3] batch (stage C3a). TauCeti's `Isogeny.ker` is the group of points
whose translations fix the pulled-back function field; its comparison with the point map,
`mem_ker_iff_toPointHom_eq_zero`, is stated over a separably closed field. One direction holds over
every field, by the same argument through places (`Hom.pointMap_ofIsogeny_eq_iff_restrict`): if
`τ_P^*` fixes `φ^*K(E')`, then the place of `P`, carried to the place of `O` by `τ_P`, has the same
restriction as the place of `O`, so `φ(P) = O`.

For `φ = phi27` this puts `T = (0, 0)` and `−T = (0, −1)` in the kernel of `φ` on `E(K)` for every
field `K ⊇ ℚ`; with `natCard_ker_phi27_map_le`, `E(K)[φ]` has exactly three points.

## Main results

* `pointMap_eq_zero_of_mem_ker`: kernel points are killed by the point map, over any field.
* `pointMap_phi27_map_pointT`: `φ(T) = O` over every field of characteristic 0.
* `natCard_ker_phi27_map`: `#E(K)[φ] = 3`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

/-- **A point in the kernel of an isogeny is sent to `O`**, over any field. -/
theorem pointMap_eq_zero_of_mem_ker {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    {P : W₁.Point} (hP : Point.equivBaseChangeSelf W₁ P ∈ φ.ker) :
    (Hom.ofIsogeny φ).pointMap P = 0 := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have := φ.finiteDimensional_functionField fun _ ↦ rfl
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P)
  have hfix : ∀ z : W₂.FunctionField,
      σ.symm (algebraMap W₂.FunctionField W₁.FunctionField z) =
        algebraMap W₂.FunctionField W₁.FunctionField z := fun z ↦
    σ.symm_apply_eq.mpr (Isogeny.mem_ker_iff.mp hP _ ⟨z, rfl⟩).symm
  have hres : ∀ v : Place F W₁.FunctionField,
      (σ • v).restrict F W₂.FunctionField = v.restrict F W₂.FunctionField := fun v ↦ by
    rw [Place.restrict_eq_iff_isEquiv_comap]
    have : (σ • v).valuation.comap (algebraMap W₂.FunctionField W₁.FunctionField) =
        v.valuation.comap (algebraMap W₂.FunctionField W₁.FunctionField) :=
      Valuation.ext fun z ↦ by
        rw [Valuation.comap_apply, Valuation.comap_apply, Place.valuation_smul, hfix]
    rw [this]
    exact (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField v _).mp rfl
  have h0 := (Hom.pointMap_ofIsogeny_eq_iff_restrict φ (P := 0) (Q := 0)).1 (Hom.pointMap_zero _)
  refine (Hom.pointMap_ofIsogeny_eq_iff_restrict φ).2 ?_
  rw [← hres, translation_smul_pointEquivDegreeOnePlace, sub_self]
  exact h0

/-- `T` as a point of `E` (rather than of its trivial base change, where `kerΦ` lives). -/
noncomputable abbrev pointT₀ : WE.Point := (Point.equivBaseChangeSelf WE).symm pointT

/-- `−T` as a point of `E`. -/
noncomputable abbrev pointNegT₀ : WE.Point := (Point.equivBaseChangeSelf WE).symm pointNegT

/-- `φ` kills every point of `kerΦ` (Vélu's kernel is `kerΦ`, TauCeti `ker_veluIsogeny`). -/
theorem pointMap_phi27_of_mem {P : WE.Point} (hP : Point.equivBaseChangeSelf WE P ∈ kerΦ) :
    (Hom.ofIsogeny phi27).pointMap P = 0 := by
  rw [phi27, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    pointMap_eq_zero_of_mem_ker (veluIsogeny WE kerΦ) (by rwa [ker_veluIsogeny]),
    Hom.pointMap_zero]

theorem pointMap_phi27_pointT : (Hom.ofIsogeny phi27).pointMap pointT₀ = 0 :=
  pointMap_phi27_of_mem (by simp [mem_kerΦ])

theorem pointMap_phi27_pointNegT : (Hom.ofIsogeny phi27).pointMap pointNegT₀ = 0 :=
  pointMap_phi27_of_mem (by simp [mem_kerΦ])

variable (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K]

/-- **`φ(T) = O` over every field `K ⊇ ℚ`.** -/
theorem pointMap_phi27_map_pointT :
    (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMap
      (pointT₀.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective) = 0 := by
  rw [← Hom.ofIsogeny_map, Hom.pointMap_map, pointMap_phi27_pointT, Point.mapAlong_zero]

theorem pointMap_phi27_map_pointNegT :
    (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMap
      (pointNegT₀.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective) = 0 := by
  rw [← Hom.ofIsogeny_map, Hom.pointMap_map, pointMap_phi27_pointNegT, Point.mapAlong_zero]

/-- **`E(K)[φ]` has exactly three points**, `O, T, −T`, for every field `K ⊇ ℚ`. -/
theorem natCard_ker_phi27_map :
    Nat.card (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMapHom.ker = 3 := by
  set H := (Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMapHom.ker
  have := finite_ker_phi27_map K
  let _ : Fintype H := Fintype.ofFinite H
  refine le_antisymm (natCard_ker_phi27_map_le K) ?_
  have hinj := Point.mapAlong_injective (algebraMap ℚ K) (algebraMap ℚ K).injective (W := E27Q)
  let a : H := ⟨_, (Hom.mem_ker_pointMapHom_iff _ _).2 (pointMap_phi27_map_pointT K)⟩
  let b : H := ⟨_, (Hom.mem_ker_pointMapHom_iff _ _).2 (pointMap_phi27_map_pointNegT K)⟩
  have hT0 : pointT₀ ≠ 0 := by simpa [pointT₀] using pointT_ne_zero
  have hNT0 : pointNegT₀ ≠ 0 := by simpa [pointNegT₀] using pointNegT_ne_zero
  have hTN : pointT₀ ≠ pointNegT₀ := by simpa [pointT₀, pointNegT₀] using pointT_ne_pointNegT
  have ha : a ≠ 0 := fun h ↦ hT0 (hinj (by
    simpa [a, Point.mapAlong_zero] using congrArg Subtype.val h))
  have hb : b ≠ 0 := fun h ↦ hNT0 (hinj (by
    simpa [b, Point.mapAlong_zero] using congrArg Subtype.val h))
  have hab : a ≠ b := fun h ↦ hTN (hinj (by simpa [a, b] using congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card]
  calc 3 = ({0, a, b} : Finset H).card := by
        rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
          Finset.card_pair hab]
    _ ≤ Fintype.card H := Finset.card_le_univ _

end TauTrack.ShaThreeDescent.Sha27Three
