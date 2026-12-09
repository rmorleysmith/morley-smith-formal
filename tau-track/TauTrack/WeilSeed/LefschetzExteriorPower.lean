module

public import TauTrack.ExteriorBridge.HodgeExteriorPower
public import TauTrack.WeilSeed.Lefschetz

/-!
# The Lefschetz step at the seed, in Mathlib's exterior powers

S52 step 6 (`WeilSeed/Lefschetz.lean`) proved, in the bitmask model, that the classes of `Λ² ℚ⁸` and
`Λ⁴ ℚ⁸` killed by ten generators of `sp₄` are spanned by three classes `A`, `B`, `π` and by their
six products. With the bridge of queue row 8 (`ExteriorBridge/MaskBridge.lean`, `ExteriorBridge/MaskWedge.lean`) the same
statements hold for Mathlib's `⋀[ℚ]^k (Fin 8 → ℚ)`, TauCeti's `exteriorPower.lieMap` and
`exteriorPower.wedge`.

`V = M* ⊕ M = ℚ⁸`, with coordinates `0, …, 3` for `M*` and `4, …, 7` for `M = ℚ⁴`.

* `spGen t`: the `t`-th generator as an endomorphism of `ℚ⁸`; `spGen_eq_toLin'`: it is the matrix
  `(−Xᵀ, X)` of the generator `X` of `sp₄` (`LefschetzSeed.spE_mem`: `XᵀJ + JX = 0`).
* `spInvariants k`: the classes of `⋀ᵏ ℚ⁸` killed by the ten derivations.
* `maskCoords_mem_spInv_iff`: the model's `spInv` is `spInvariants` in coordinates.
* `finrank_spInvariants_two`, `finrank_spInvariants_four`: dimensions 3 and 6.
* `lefA`, `lefB`, `lefPi`, and `spInvariants_two_eq_span`: **the invariants of degree 2 are spanned
  by `A = e₀∧e₂ + e₁∧e₃`, `B = e₄∧e₆ + e₅∧e₇` and `π = e₀∧e₄ + e₁∧e₅ + e₂∧e₆ + e₃∧e₇`.**
* `spInvariants_four_eq_span`: **the invariants of degree 4 are spanned by the products of two
  invariants of degree 2.**

Not here: that the ten generators span `sp₄`, and that these invariants are the invariants of the
group `Sp(M)`. S52 queue row 8(d)(ii) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open TauTrack.HodgeOnPowers.CodimTwo TauTrack.HodgeOnPowers.CodimTwoFour TauTrack.WeilSeed.LefschetzSeed Module

namespace TauTrack.WeilSeed

open TauTrack.HodgeOnPowers TauTrack.ExteriorBridge

/-! ### The ten generators as endomorphisms of `V = M* ⊕ M = ℚ⁸` -/

theorem spPi_lt : ∀ (t : Fin 10) (s : Fin (2 * 4)), spPi t.val s.val < 2 * 4 := by decide +kernel

/-- The `t`-th generator of `sp₄` acting on `V = M* ⊕ M = ℚ⁸` by `(−Xᵀ, X)`. -/
noncomputable def spGen (t : Fin 10) : Module.End ℚ (Fin (2 * 4) → ℚ) :=
  monomialEnd (fun u ↦ ⟨spPi t.val u.val, spPi_lt t u⟩) (fun u ↦ spC t.val u.val)

/-- **The generator is the matrix `(−Xᵀ, X)`**: `spGen t` is the linear map of the `8 × 8` matrix
`bigE t`. -/
theorem spGen_eq_toLin' (t : Fin 10) :
    spGen t = Matrix.toLin' (Matrix.of fun r s : Fin (2 * 4) ↦ (bigE t.val r.val s.val : ℚ)) := by
  refine (Pi.basisFun ℚ (Fin (2 * 4))).ext fun s ↦ ?_
  rw [spGen, monomialEnd_apply_basis]
  funext r
  rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.of_apply, tables_spec t.val t.isLt s.val s.isLt r.val r.isLt,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : r.val = spPi t.val s.val
  · rw [if_pos h, if_pos (Fin.ext h), mul_one]
  · rw [if_neg h, if_neg (fun h' ↦ h (congrArg Fin.val h')), mul_zero, Int.cast_zero]

/-- **The invariants of the ten generators in `⋀ᵏ ℚ⁸`**: the classes killed by the derivation of
each. -/
noncomputable def spInvariants (k : ℕ) : Submodule ℚ (⋀[ℚ]^k (Fin (2 * 4) → ℚ)) :=
  ⨅ t : Fin 10, LinearMap.ker (exteriorPower.lieMap k (spGen t))

/-- **`spInv` is `spInvariants`, read in coordinates.** -/
theorem maskCoords_mem_spInv_iff {k N : ℕ} (hN : (masks (2 * 4) k).length = N)
    (x : ⋀[ℚ]^k (Fin (2 * 4) → ℚ)) :
    maskCoords (2 * 4) k N x ∈ spInv k N ↔ x ∈ spInvariants k := by
  rw [spInv, spInvariants, Submodule.mem_iInf, Submodule.mem_iInf]
  refine forall_congr' fun t ↦ ?_
  rw [LinearMap.mem_ker]
  exact (lieMap_eq_zero_iff bitFacts_eight hN (spPi t.val) (spC t.val) (spPi_lt t) x).symm

theorem map_spInvariants {k N : ℕ} (hN : (masks (2 * 4) k).length = N) :
    (spInvariants k).map
      ((maskCoordsEquiv bitFacts_eight hN : _ ≃ₗ[ℚ] _) : _ →ₗ[ℚ] _) = spInv k N := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (maskCoords_mem_spInv_iff hN x).mpr hx
  · intro hv
    obtain ⟨x, rfl⟩ := maskCoords_surjective bitFacts_eight hN v
    exact ⟨x, (maskCoords_mem_spInv_iff hN x).mp hv, rfl⟩

theorem finrank_spInvariants {k N : ℕ} (hN : (masks (2 * 4) k).length = N) :
    finrank ℚ (spInvariants k) = finrank ℚ (spInv k N) := by
  rw [← map_spInvariants hN]
  exact ((maskCoordsEquiv bitFacts_eight hN).submoduleMap _).finrank_eq

/-- **The invariants of degree 2 form a space of dimension 3.** -/
theorem finrank_spInvariants_two : finrank ℚ (spInvariants 2) = 3 :=
  (finrank_spInvariants length_masks_eight_two).trans spInv_two.2

/-- **The invariants of degree 4 form a space of dimension 6.** -/
theorem finrank_spInvariants_four : finrank ℚ (spInvariants (2 + 2)) = 6 :=
  (finrank_spInvariants length_masks_eight_four).trans spInv_four.2

/-- **The invariants of degree 4 are spanned by the products of two invariants of degree 2.** -/
theorem spInvariants_four_eq_span :
    spInvariants (2 + 2) = Submodule.span ℚ {z | ∃ p ∈ spInvariants 2, ∃ q ∈ spInvariants 2,
      z = exteriorPower.wedge ℚ (Fin (2 * 4) → ℚ) 2 2 p q} := by
  refine eq_span_wedge_of_model (d := 2 * 4) bitFacts_eight belowFact_eight length_masks_eight_two
    length_masks_eight_four _ _ (fun p hp q hq ↦ ?_) (spInv 2 28) (spInv 4 70)
    (fun x ↦ (maskCoords_mem_spInv_iff length_masks_eight_two x).symm)
    (fun x ↦ (maskCoords_mem_spInv_iff length_masks_eight_four x).symm)
    lefDiv lefPairs (fun i ↦ ?_) spInv_four.1
  · rw [spInvariants, Submodule.mem_iInf] at hp hq ⊢
    exact fun t ↦ wedge_mem_ker_lieMap _ (hp t) (hq t)
  · rw [spInv_two.1]
    exact Submodule.subset_span ⟨i, rfl⟩

/-! ### The ten generators are independent -/

/-- A position in the `4 × 4` matrix for each generator, at which that generator has entry `1`
and the other nine have entry `0`. -/
def spPos : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (1, 3), (0, 3), (2, 0), (3, 1), (2, 1)]

theorem spE_spPos : ∀ s t : Fin 10,
    spE s.val (spPos t).1 (spPos t).2 = if s = t then 1 else 0 := by decide +kernel

/-- **The ten generators of `sp₄` are linearly independent**: a combination that vanishes at every
entry has all coefficients zero. With `spE_mem` (each lies in `sp₄`) and `dim sp₄ = 10`, they are a
basis of `sp₄`. -/
theorem eq_zero_of_sum_smul_spE_eq_zero (c : Fin 10 → ℚ)
    (h : ∀ i j : ℕ, ∑ s : Fin 10, c s * (spE s.val i j : ℚ) = 0) : c = 0 := by
  funext t
  have ht := h (spPos t).1 (spPos t).2
  simp only [spE_spPos] at ht
  simpa using ht

/-! ### The three invariants of degree 2 -/

/-- `A = e₀ ∧ e₂ + e₁ ∧ e₃`: the symplectic form of `M`, an element of `⋀² M*`. -/
noncomputable def lefA : ⋀[ℚ]^2 (Fin (2 * 4) → ℚ) :=
  pairVec (0 : Fin 8) 2 (by decide) + pairVec (1 : Fin 8) 3 (by decide)

/-- `B = e₄ ∧ e₆ + e₅ ∧ e₇`: the dual form, an element of `⋀² M`. -/
noncomputable def lefB : ⋀[ℚ]^2 (Fin (2 * 4) → ℚ) :=
  pairVec (4 : Fin 8) 6 (by decide) + pairVec (5 : Fin 8) 7 (by decide)

/-- `π = e₀ ∧ e₄ + e₁ ∧ e₅ + e₂ ∧ e₆ + e₃ ∧ e₇`: the pairing of `M*` with `M`. -/
noncomputable def lefPi : ⋀[ℚ]^2 (Fin (2 * 4) → ℚ) :=
  pairVec (0 : Fin 8) 4 (by decide) + pairVec (1 : Fin 8) 5 (by decide) +
    pairVec (2 : Fin 8) 6 (by decide) + pairVec (3 : Fin 8) 7 (by decide)

/-- **The invariants of degree 2 are spanned by `A`, `B` and `π`.** -/
theorem spInvariants_two_eq_span :
    spInvariants 2 = Submodule.span ℚ (Set.range ![lefA, lefB, lefPi]) := by
  have hE : (spInvariants 2).map (maskCoords (2 * 4) 2 28) = spInv 2 28 :=
    map_spInvariants length_masks_eight_two
  apply Submodule.map_injective_of_injective
    (maskCoords_injective bitFacts_eight length_masks_eight_two)
  rw [hE, spInv_two.1, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext b
  funext i
  fin_cases b
  · change (lefDiv 0 i : ℚ) = maskCoords (2 * 4) 2 28 lefA i
    rw [lefA, map_add, Pi.add_apply, maskCoords_pairVec bitFacts_eight,
      maskCoords_pairVec bitFacts_eight, ← Int.cast_add]
    rfl
  · change (lefDiv 1 i : ℚ) = maskCoords (2 * 4) 2 28 lefB i
    rw [lefB, map_add, Pi.add_apply, maskCoords_pairVec bitFacts_eight,
      maskCoords_pairVec bitFacts_eight, ← Int.cast_add]
    rfl
  · change (lefDiv 2 i : ℚ) = maskCoords (2 * 4) 2 28 lefPi i
    rw [lefPi, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      maskCoords_pairVec bitFacts_eight, maskCoords_pairVec bitFacts_eight,
      maskCoords_pairVec bitFacts_eight, maskCoords_pairVec bitFacts_eight, ← Int.cast_add,
      ← Int.cast_add, ← Int.cast_add]
    rfl

end TauTrack.WeilSeed
