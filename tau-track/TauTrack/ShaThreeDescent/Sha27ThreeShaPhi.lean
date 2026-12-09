module

public import TauTrack.ShaThreeDescent.Sha27ThreeSelmerBound
public import TauTrack.ShaThreeDescent.Sha27ThreeKernel
public import TauTrack.BirchSwinnertonDyerCM.Curve27Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Finite

/-!
# `Ш(E)[φ] = 0`

S56, Ш[3] batch (stage G). TauCeti's `card_selmerGroup` (Silverman X.4.2)
splits the Selmer group of `φ = phi27 : E → E'` as

  `#Sel_φ = [E'(ℚ) : φE(ℚ)] · #Ш(E)[φ]`.

* `E(ℚ)` has order 3: the rank of `y² + y = x³` is 0 (S52, `mem_torsion_curve27`) and its torsion has
  order 3 (S56, `card_torsion_curve27`). A group of prime order has no subgroups but `0` and itself,
  and `T ∈ ker φ`, so `φ` kills `E(ℚ)`; that is, `φE(ℚ) = 0` (`pointMap_phi27_eq_zero`).
* `E'(ℚ)` contains `O` and the two points `(3, 4)`, `(3, −5)` of `y² + y = x³ − 7`
  (`16 + 4 = 27 − 7`), and the index is finite (TauCeti `finiteIndex_range_pointMapHom`), so
  `[E'(ℚ) : φE(ℚ)] = #E'(ℚ) ≥ 3`.
* `Ш(E)[φ]` is finite: it is the image of the finite group `Sel_φ` (TauCeti
  `finite_selmerGroup_place`, `selmerShaMap_surjective`).

With `#Sel_φ ≤ 3` (stage F), `3 · #Ш(E)[φ] ≤ 3`, so `Ш(E)[φ] = 0`, and also `#E'(ℚ) = 3` and
`#Sel_φ = 3`: the Selmer group is exactly the image of the three rational points of `E'`.

## Main results

* `natCard_point_E27Q`: `#E(ℚ) = 3`.
* `pointMap_phi27_eq_zero`, `range_pointMapHom_phi27`: `φE(ℚ) = 0`.
* `three_le_natCard_point_E27Q'`: `#E'(ℚ) ≥ 3`.
* `shafarevichTateGroupKer_phi27_eq_bot`: **`Ш(E)[φ] = 0`**.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-- **`#E(ℚ) = 3`** for `E : y² + y = x³`. -/
theorem natCard_point_E27Q : Nat.card E27Q.toAffine.Point = 3 := by
  have htop : AddCommGroup.torsion E27Q.toAffine.Point = ⊤ :=
    eq_top_iff.2 fun P _ ↦ mem_torsion_curve27 P
  have h := card_torsion_curve27
  rw [htop, AddSubgroup.card_top] at h
  exact h

theorem pointT₀_ne_zero : pointT₀ ≠ 0 := by
  intro h
  apply pointT_ne_zero
  have := congrArg (Point.equivBaseChangeSelf WE) h
  rwa [AddEquiv.apply_symm_apply, map_zero] at this

/-- **`φ` kills every rational point of `E`.** -/
theorem pointMap_phi27_eq_zero (P : WE.Point) : (Hom.ofIsogeny phi27).pointMap P = 0 := by
  have : Fact (Nat.card WE.Point).Prime := ⟨by rw [natCard_point_E27Q]; exact Nat.prime_three⟩
  rcases (Hom.ofIsogeny phi27).pointMapHom.ker.eq_bot_or_eq_top_of_prime_card with h | h
  · exfalso
    have hT : pointT₀ ∈ (Hom.ofIsogeny phi27).pointMapHom.ker := by
      rw [AddMonoidHom.mem_ker, Hom.pointMapHom_apply]
      exact pointMap_phi27_pointT
    rw [h, AddSubgroup.mem_bot] at hT
    exact pointT₀_ne_zero hT
  · have hP : P ∈ (Hom.ofIsogeny phi27).pointMapHom.ker := h ▸ AddSubgroup.mem_top P
    rwa [AddMonoidHom.mem_ker, Hom.pointMapHom_apply] at hP

/-- **`φE(ℚ) = 0`.** -/
theorem range_pointMapHom_phi27 : (Hom.ofIsogeny phi27).pointMapHom.range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨P, rfl⟩
  rw [AddSubgroup.mem_bot, Hom.pointMapHom_apply]
  exact pointMap_phi27_eq_zero P

theorem nonsingular_three_four : E27Q'.toAffine.Nonsingular 3 4 := by
  show (curve27a1.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 3 4
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

theorem nonsingular_three_neg_five : E27Q'.toAffine.Nonsingular 3 (-5) := by
  show (curve27a1.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 3 (-5)
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

/-- **`#E'(ℚ) ≥ 3`**, given that `E'(ℚ)` is finite: `O`, `(3, 4)` and `(3, −5)`. -/
theorem three_le_natCard_point_E27Q' (hfin : Finite E27Q'.toAffine.Point) :
    3 ≤ Nat.card E27Q'.toAffine.Point := by
  let g : Fin 3 → E27Q'.toAffine.Point :=
    ![0, .some 3 4 nonsingular_three_four, .some 3 (-5) nonsingular_three_neg_five]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g] <;> norm_num at hij
  calc 3 = Nat.card (Fin 3) := (Nat.card_fin 3).symm
    _ ≤ Nat.card E27Q'.toAffine.Point := Nat.card_le_card_of_injective g hg

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Ш(E)[φ] = 0`** for `φ = phi27 : 27a3 → 27a1`. -/
theorem shafarevichTateGroupKer_phi27_eq_bot : phi27.shafarevichTateGroupKer τ = ⊥ := by
  classical
  have hcard := card_selmerGroup phi27 τ
  have := fg_point_of_numberField (W := E27Q'.toAffine)
  have hidx := (Hom.ofIsogeny phi27).finiteIndex_range_pointMapHom (Hom.ofIsogeny_ne_zero phi27)
  have hne := hidx.index_ne_zero
  rw [range_pointMapHom_phi27, AddSubgroup.index_bot] at hcard hne
  have h3 := three_le_natCard_point_E27Q' (Nat.finite_of_card_ne_zero hne)
  have hle := natCard_selmerGroup_phi27_le τ
  have : Finite (phi27.selmerGroup τ) := finite_selmerGroup_place phi27 τ
  have : Finite (phi27.shafarevichTateGroupKer τ) :=
    Finite.of_surjective _ (phi27.selmerShaMap_surjective τ)
  have hpos : 0 < Nat.card (phi27.shafarevichTateGroupKer τ) := Nat.card_pos
  have h1 : Nat.card (phi27.shafarevichTateGroupKer τ) = 1 := by
    rw [hcard] at hle
    nlinarith
  exact AddSubgroup.eq_bot_of_card_eq _ h1

end TauTrack.ShaThreeDescent.Sha27Three
