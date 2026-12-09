module

public import TauTrack.ExteriorBridge.TypePP

/-!
# `E²`, `E³`, `E_i²`, `E_i³` through the bridge

S51 stage 10(b) proved, in the bitmask model, that the Hodge classes of degree 4 on `Eⁿ` and `E_iⁿ`
are spanned by products of divisor classes, for `n = 2, 3`. With the bridge of queue row 8 the
same statements hold in Mathlib's exterior powers.

* `ker_lieMap_complexJ_eq_span_of_model`, `ker_lieMap_sl2_eq_span_of_model`: the transfer, for any
  `n` with the bit facts.
* `E_i²`, `E_i³`: `finrank_rationalHodge_Ei_two_one` (4), `_two_two` (1), `_three_one` (9),
  `_three_two` (9); `rationalHodge_Ei_two_two_eq_span`, `rationalHodge_Ei_three_two_eq_span`.
* `E²`, `E³` without CM: `finrank_hodge_E_two_two` (3), `_two_four` (1), `_three_two` (6),
  `_three_four` (6); `ker_lieMap_sl2_two_eq_span`, `ker_lieMap_sl2_three_eq_span`.

S52 queue row 10 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open TauTrack.HodgeOnPowers.CodimTwo Module

namespace TauTrack.ExteriorBridge

open TauTrack.HodgeOnPowers

/-- The transfer for `E_iⁿ`: from S51's two statements in the model. -/
theorem ker_lieMap_complexJ_eq_span_of_model {n N2 N4 D : ℕ} (hd : BitFacts (2 * n))
    (hb : BelowFact (2 * n)) (hN2 : (masks (2 * n) 2).length = N2)
    (hN4 : (masks (2 * n) (2 + 2)).length = N4)
    (h2 : hodgeCM n 2 N2 = Submodule.span ℚ (Set.range fun i ↦ Int.castRingHom ℚ ∘ divCM n N2 D i))
    (h4 : hodgeCM n 4 N4 =
      Submodule.span ℚ (Set.range fun i ↦ Int.castRingHom ℚ ∘ prodCM n N2 N4 D i)) :
    LinearMap.ker (exteriorPower.lieMap (2 + 2) (complexJ n)) =
      Submodule.span ℚ {z | ∃ p ∈ LinearMap.ker (exteriorPower.lieMap 2 (complexJ n)),
        ∃ q ∈ LinearMap.ker (exteriorPower.lieMap 2 (complexJ n)),
          z = exteriorPower.wedge ℚ (Fin (2 * n) → ℚ) 2 2 p q} := by
  refine eq_span_wedge_of_model hd hb hN2 hN4 _ _
    (fun p hp q hq ↦ wedge_mem_ker_lieMap _ hp hq) (hodgeCM n 2 N2) (hodgeCM n 4 N4)
    (fun x ↦ (maskCoords_mem_hodgeCM_iff hd hN2 x).symm)
    (fun x ↦ (maskCoords_mem_hodgeCM_iff hd hN4 x).symm)
    (divCM n N2 D) id (fun i ↦ ?_) h4
  rw [h2]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The transfer for `Eⁿ` without CM. -/
theorem ker_lieMap_sl2_eq_span_of_model {n N2 N4 D : ℕ} (hd : BitFacts (2 * n))
    (hb : BelowFact (2 * n)) (hN2 : (masks (2 * n) 2).length = N2)
    (hN4 : (masks (2 * n) (2 + 2)).length = N4)
    (h2 : hodgeNoCM n 2 N2 =
      Submodule.span ℚ (Set.range fun i ↦ Int.castRingHom ℚ ∘ divNoCM n N2 D i))
    (h4 : hodgeNoCM n 4 N4 =
      Submodule.span ℚ (Set.range fun i ↦ Int.castRingHom ℚ ∘ prodNoCM n N2 N4 D i)) :
    LinearMap.ker (exteriorPower.lieMap (2 + 2) (raiseE n)) ⊓
        LinearMap.ker (exteriorPower.lieMap (2 + 2) (lowerF n)) =
      Submodule.span ℚ {z | ∃ p ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE n)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF n)),
        ∃ q ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE n)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF n)),
          z = exteriorPower.wedge ℚ (Fin (2 * n) → ℚ) 2 2 p q} := by
  refine eq_span_wedge_of_model hd hb hN2 hN4 _ _
    (fun p hp q hq ↦ ⟨wedge_mem_ker_lieMap _ hp.1 hq.1, wedge_mem_ker_lieMap _ hp.2 hq.2⟩)
    (hodgeNoCM n 2 N2) (hodgeNoCM n 4 N4)
    (fun x ↦ (maskCoords_mem_hodgeNoCM_iff hd hN2 x).symm)
    (fun x ↦ (maskCoords_mem_hodgeNoCM_iff hd hN4 x).symm)
    (divNoCM n N2 D) id (fun i ↦ ?_) h4
  rw [h2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem length_masks_four_two : (masks (2 * 2) 2).length = 6 := by decide +kernel
theorem length_masks_four_four : (masks (2 * 2) 4).length = 1 := by decide +kernel
theorem length_masks_six_two : (masks (2 * 3) 2).length = 15 := by decide +kernel
theorem length_masks_six_four : (masks (2 * 3) 4).length = 15 := by decide +kernel

/-! ### `E_i²` and `E_i³` -/

/-- On `E_i²`, the rational classes of type `(1, 1)` form a space of dimension 4: the
four curves `E × 0`, `0 × E`, the diagonal and the graph of `i`. -/
theorem finrank_rationalHodge_Ei_two_one : finrank ℚ (rationalHodge (complexJ 2) 1) = 4 := by
  rw [rationalHodge_eq_ker]
  exact (finrank_ker_lieMap_complexJ bitFacts_four length_masks_four_two).trans hodgeCM_two_two.2

/-- On `E_i²`, type `(2, 2)`: dimension 1 (the class of a point). -/
theorem finrank_rationalHodge_Ei_two_two : finrank ℚ (rationalHodge (complexJ 2) 2) = 1 := by
  rw [rationalHodge_eq_ker]
  exact (finrank_ker_lieMap_complexJ bitFacts_four length_masks_four_four).trans hodgeCM_two_four.2

/-- On `E_i³`, type `(1, 1)`: dimension 9. -/
theorem finrank_rationalHodge_Ei_three_one : finrank ℚ (rationalHodge (complexJ 3) 1) = 9 := by
  rw [rationalHodge_eq_ker]
  exact (finrank_ker_lieMap_complexJ bitFacts_six length_masks_six_two).trans hodgeCM_three_two.2

/-- On `E_i³`, type `(2, 2)`: dimension 9. -/
theorem finrank_rationalHodge_Ei_three_two : finrank ℚ (rationalHodge (complexJ 3) 2) = 9 := by
  rw [rationalHodge_eq_ker]
  exact (finrank_ker_lieMap_complexJ bitFacts_six length_masks_six_four).trans hodgeCM_three_four.2

/-- **On `E_i²`, the rational classes of type `(2, 2)` are spanned by products of two of type
`(1, 1)`.** -/
theorem rationalHodge_Ei_two_two_eq_span :
    rationalHodge (complexJ 2) 2 = Submodule.span ℚ {z | ∃ p ∈ rationalHodge (complexJ 2) 1,
      ∃ q ∈ rationalHodge (complexJ 2) 1,
        z = exteriorPower.wedge ℚ (Fin (2 * 2) → ℚ) 2 2 p q} := by
  rw [rationalHodge_eq_ker, rationalHodge_eq_ker]
  exact ker_lieMap_complexJ_eq_span_of_model bitFacts_four belowFact_four length_masks_four_two
    length_masks_four_four hodgeCM_two_two.1 hodgeCM_two_four.1

/-- **On `E_i³`, the rational classes of type `(2, 2)` are spanned by products of two of type
`(1, 1)`.** -/
theorem rationalHodge_Ei_three_two_eq_span :
    rationalHodge (complexJ 3) 2 = Submodule.span ℚ {z | ∃ p ∈ rationalHodge (complexJ 3) 1,
      ∃ q ∈ rationalHodge (complexJ 3) 1,
        z = exteriorPower.wedge ℚ (Fin (2 * 3) → ℚ) 2 2 p q} := by
  rw [rationalHodge_eq_ker, rationalHodge_eq_ker]
  exact ker_lieMap_complexJ_eq_span_of_model bitFacts_six belowFact_six length_masks_six_two
    length_masks_six_four hodgeCM_three_two.1 hodgeCM_three_four.1

/-! ### `E²` and `E³` without CM -/

theorem finrank_hodge_E_two_two :
    finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 2 (raiseE 2)) ⊓
      LinearMap.ker (exteriorPower.lieMap 2 (lowerF 2))) = 3 :=
  (finrank_ker_lieMap_sl2 bitFacts_four length_masks_four_two).trans hodgeNoCM_two_two.2

theorem finrank_hodge_E_two_four :
    finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 4 (raiseE 2)) ⊓
      LinearMap.ker (exteriorPower.lieMap 4 (lowerF 2))) = 1 :=
  (finrank_ker_lieMap_sl2 bitFacts_four length_masks_four_four).trans hodgeNoCM_two_four.2

theorem finrank_hodge_E_three_two :
    finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 2 (raiseE 3)) ⊓
      LinearMap.ker (exteriorPower.lieMap 2 (lowerF 3))) = 6 :=
  (finrank_ker_lieMap_sl2 bitFacts_six length_masks_six_two).trans hodgeNoCM_three_two.2

theorem finrank_hodge_E_three_four :
    finrank ℚ ↥(LinearMap.ker (exteriorPower.lieMap 4 (raiseE 3)) ⊓
      LinearMap.ker (exteriorPower.lieMap 4 (lowerF 3))) = 6 :=
  (finrank_ker_lieMap_sl2 bitFacts_six length_masks_six_four).trans hodgeNoCM_three_four.2

/-- **On `E²`, degree 4 is spanned by products of degree 2** (classes killed by `e` and `f`). -/
theorem ker_lieMap_sl2_two_eq_span :
    LinearMap.ker (exteriorPower.lieMap (2 + 2) (raiseE 2)) ⊓
        LinearMap.ker (exteriorPower.lieMap (2 + 2) (lowerF 2)) =
      Submodule.span ℚ {z | ∃ p ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE 2)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF 2)),
        ∃ q ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE 2)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF 2)),
          z = exteriorPower.wedge ℚ (Fin (2 * 2) → ℚ) 2 2 p q} :=
  ker_lieMap_sl2_eq_span_of_model bitFacts_four belowFact_four length_masks_four_two
    length_masks_four_four hodgeNoCM_two_two.1 hodgeNoCM_two_four.1

/-- **On `E³`, degree 4 is spanned by products of degree 2.** -/
theorem ker_lieMap_sl2_three_eq_span :
    LinearMap.ker (exteriorPower.lieMap (2 + 2) (raiseE 3)) ⊓
        LinearMap.ker (exteriorPower.lieMap (2 + 2) (lowerF 3)) =
      Submodule.span ℚ {z | ∃ p ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE 3)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF 3)),
        ∃ q ∈ LinearMap.ker (exteriorPower.lieMap 2 (raiseE 3)) ⊓
          LinearMap.ker (exteriorPower.lieMap 2 (lowerF 3)),
          z = exteriorPower.wedge ℚ (Fin (2 * 3) → ℚ) 2 2 p q} :=
  ker_lieMap_sl2_eq_span_of_model bitFacts_six belowFact_six length_masks_six_two
    length_masks_six_four hodgeNoCM_three_two.1 hodgeNoCM_three_four.1

end TauTrack.ExteriorBridge
