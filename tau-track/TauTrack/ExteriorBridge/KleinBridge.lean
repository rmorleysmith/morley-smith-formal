module

public import TauTrack.Siegel.KleinQuadric
public import TauTrack.ExteriorBridge.MaskBridge
public import TauTrack.CyclesOnTori.Subtori
import Mathlib.Tactic

/-!
# Coordinate Bridges for the Klein Quadric `Λ²`

Thin bridge module keeping `TauTrack.Siegel.KleinQuadric` ultra-lightweight while connecting
its lexicographic `Fin 6` Plücker coordinates `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` to:

1. `TauTrack.ExteriorBridge.MaskBridge` (`maskCoordsEquiv` on Mathlib's `⋀[ℚ]^2 (Fin 4 → ℚ)`
   at `d = 4, k = 2`), where increasing bitmasks `[3, 5, 6, 9, 10, 12]` swap indices `2 ↔ 3`
   relative to lexicographic Plücker order (`kleinCoordsEquiv`, `kleinCoordsEquiv_pairVec`,
   `coe_wedge2Vec`, `repr_ι_mul_ι`).
2. `TauTrack.CyclesOnTori.Subtori.pluckerZ` on `StandardWeightOne.Lattice (Fin 3)`
   (`Fin 3 ⊕ Fin 3 → ℤ`), which orders the six coordinates as `12, 13, 14 | 34, 24, 23`
   (`fin4EquivSum`, `fin6EquivSum3`, `pluckerZ_eq_pluckerInt`).
-/

@[expose] public section

namespace TauTrack.ExteriorBridge.KleinBridge

open TauTrack.Siegel
open TauTrack.ExteriorBridge
open TauTrack.HodgeOnPowers.CodimTwo

/-! ## Bridge to `ExteriorBridge.MaskBridge` (`⋀[ℚ]^2 (Fin 4 → ℚ)`) -/

/-- The index permutation relating bitmask order `[3, 5, 6, 9, 10, 12]` (`{0,1}, {0,2}, {1,2},
{0,3}, {1,3}, {2,3}`) to lexicographic Plücker order `KleinQuadric.pluckerPair`
(`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`): it simply swaps indices `2` and `3`. -/
def maskToPluckerIdx : Fin 6 ≃ Fin 6 := Equiv.swap (2 : Fin 6) (3 : Fin 6)

theorem pI_lt_pJ (k : Fin 6) : KleinQuadric.pI k < KleinQuadric.pJ k := by
  fin_cases k <;> decide

/-- Under `maskToPluckerIdx`, the `k`-th bitmask subset of `Fin 4` is `{pI k, pJ k}`. -/
theorem maskSub_four_two (k : Fin 6) :
    maskSub 4 2 6 (maskToPluckerIdx k) = {KleinQuadric.pI k, KleinQuadric.pJ k} := by
  fin_cases k <;> decide

/-- Linear isomorphism `⋀[ℚ]^2 (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ)` in lexicographic Klein-quadric
Plücker order, obtained by reindexing `maskCoordsEquiv` along `maskToPluckerIdx`. -/
noncomputable def kleinCoordsEquiv : ⋀[ℚ]^2 (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ) :=
  (maskCoordsEquiv bitFacts_four (by decide : (masks 4 2).length = 6)).trans
    (LinearEquiv.funCongrLeft ℚ ℚ maskToPluckerIdx)

theorem kleinCoordsEquiv_apply (x : ⋀[ℚ]^2 (Fin 4 → ℚ)) (k : Fin 6) :
    kleinCoordsEquiv x k = maskCoords 4 2 6 x (maskToPluckerIdx k) := rfl

/-- `kleinCoordsEquiv` sends the `k`-th Plücker basis bivector `e_{pI k} ∧ e_{pJ k}` to the
`k`-th standard basis vector `Pi.single k 1`. -/
theorem kleinCoordsEquiv_pairVec (k : Fin 6) :
    kleinCoordsEquiv (pairVec (KleinQuadric.pI k) (KleinQuadric.pJ k) (pI_lt_pJ k)) =
      Pi.single k 1 := by
  ext j
  rw [kleinCoordsEquiv_apply, maskCoords_apply, pairVec, coe_basis_exteriorPower,
    Module.Basis.repr_self, Finsupp.single_apply, maskSub_four_two, Pi.single_apply]
  change (if ({KleinQuadric.pI k, KleinQuadric.pJ k} : Finset (Fin 4)) =
      {KleinQuadric.pI j, KleinQuadric.pJ j} then (1 : ℚ) else 0) = if j = k then 1 else 0
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [ite_eq_right hjk, ite_eq_right]
    intro hset
    apply hjk
    have hsub : maskSub 4 2 6 (maskToPluckerIdx k) = maskSub 4 2 6 (maskToPluckerIdx j) := by
      rw [maskSub_four_two, maskSub_four_two, hset]
    exact (maskToPluckerIdx.injective
      (maskSub_injective (by decide : (masks 4 2).length = 6) hsub)).symm

/-- Expanding a basis product `e_a ∧ e_b` in `ExteriorAlgebra ℚ (Fin 4 → ℚ)` in terms of the
canonical exterior basis `b.ExteriorAlgebra {a, b}`. -/
private theorem iota_basis_mul_iota_basis (a b : Fin 4) :
    ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 4) a) *
        ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 4) b) =
      if a < b then (Pi.basisFun ℚ (Fin 4)).ExteriorAlgebra {a, b}
      else if b < a then -((Pi.basisFun ℚ (Fin 4)).ExteriorAlgebra {b, a})
      else 0 := by
  have hsing : ∀ c : Fin 4,
      ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 4) c) =
        (Pi.basisFun ℚ (Fin 4)).ExteriorAlgebra {c} :=
    fun c ↦ by simp [(Pi.basisFun ℚ (Fin 4)).exteriorAlgebra_eq_prod_map_sort]
  by_cases hab : a < b
  · rw [ite_eq_left hab, hsing b, TauCeti.ExteriorAlgebra.ι_mul_basis,
      ite_eq_right (by simp [hab.ne])]
    have hins : insert a ({b} : Finset (Fin 4)) = {a, b} := rfl
    have hcard : ({a, b} : Finset (Fin 4)).filter (· < a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      rintro (rfl | rfl)
      · exact le_rfl
      · exact hab.le
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hins, hcard,
      Finset.card_empty, pow_zero, one_smul]
  · rw [ite_eq_right hab]
    by_cases hba : b < a
    · rw [ite_eq_left hba, hsing b, TauCeti.ExteriorAlgebra.ι_mul_basis,
        ite_eq_right (by simp [hba.ne'])]
      have hins : insert a ({b} : Finset (Fin 4)) = {b, a} := Finset.pair_comm a b
      have hcard : ({b, a} : Finset (Fin 4)).filter (· < a) = {b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hx, hlt⟩
          rcases hx with rfl | rfl
          · rfl
          · exact absurd hlt (lt_irrefl x)
        · rintro rfl
          exact ⟨Or.inl rfl, hba⟩
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hins, hcard,
        Finset.card_singleton, pow_one, Units.neg_smul, one_smul]
    · rw [ite_eq_right hba]
      have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
      subst heq
      exact ExteriorAlgebra.ι_sq_zero (Pi.basisFun ℚ (Fin 4) a)

/-- The canonical decomposable bivector `u ∧ v` in `⋀[ℚ]^2 (Fin 4 → ℚ)`, written directly in
terms of `KleinQuadric.pluckerVec ![u, v]`. -/
noncomputable def wedge2Vec (u v : Fin 4 → ℚ) : ⋀[ℚ]^2 (Fin 4 → ℚ) :=
  ∑ k : Fin 6, KleinQuadric.pluckerVec ![u, v] k •
    pairVec (KleinQuadric.pI k) (KleinQuadric.pJ k) (pI_lt_pJ k)

/-- `kleinCoordsEquiv` sends `wedge2Vec u v` to `KleinQuadric.pluckerVec ![u, v]`. -/
theorem kleinCoordsEquiv_wedge2Vec (u v : Fin 4 → ℚ) :
    kleinCoordsEquiv (wedge2Vec u v) = KleinQuadric.pluckerVec ![u, v] := by
  ext j
  simp only [wedge2Vec, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    kleinCoordsEquiv_pairVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Inside `ExteriorAlgebra ℚ (Fin 4 → ℚ)`, `wedge2Vec u v` is literally `ι u * ι v`. -/
theorem coe_wedge2Vec (u v : Fin 4 → ℚ) :
    (wedge2Vec u v : ExteriorAlgebra ℚ (Fin 4 → ℚ)) =
      ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v := by
  have hu : u = ∑ a : Fin 4, u a • Pi.basisFun ℚ (Fin 4) a :=
    ((Pi.basisFun ℚ (Fin 4)).sum_repr u).symm
  have hv : v = ∑ b : Fin 4, v b • Pi.basisFun ℚ (Fin 4) b :=
    ((Pi.basisFun ℚ (Fin 4)).sum_repr v).symm
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    iota_basis_mul_iota_basis]
  rw [wedge2Vec, Submodule.coe_sum]
  simp only [Submodule.coe_smul, pairVec, coe_basis_exteriorPower, KleinQuadric.pluckerVec,
    KleinQuadric.pI, KleinQuadric.pJ, Fin.sum_univ_six, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Fin.isValue, show ¬((0 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
    show ¬((2 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
    show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide,
    show ¬((1 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 0) by decide,
    show ¬((3 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
    show ¬((3 : Fin 4) < 1) by decide, show ¬((3 : Fin 4) < 2) by decide,
    ↓reduceIte, smul_zero, smul_neg, add_zero, zero_add]
  module

/-- The exterior-algebra coordinates of `ι u * ι v` at `{pI k, pJ k}` are `KleinQuadric.pluckerVec ![u, v] k`. -/
theorem repr_ι_mul_ι (u v : Fin 4 → ℚ) (k : Fin 6) :
    (Pi.basisFun ℚ (Fin 4)).ExteriorAlgebra.repr
      (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) {KleinQuadric.pI k, KleinQuadric.pJ k} =
      KleinQuadric.pluckerVec ![u, v] k := by
  rw [← coe_wedge2Vec, ← maskSub_four_two k, ← maskCoords_apply, ← kleinCoordsEquiv_apply,
    kleinCoordsEquiv_wedge2Vec]

/-- For every `x : ⋀[ℚ]^2 (Fin 4 → ℚ)`, `kleinCoordsEquiv x` equals `KleinQuadric.coords` of its
associated alternating `4 × 4` matrix. -/
theorem kleinCoordsEquiv_eq_coords_antisym (x : ⋀[ℚ]^2 (Fin 4 → ℚ)) :
    kleinCoordsEquiv x = KleinQuadric.coords (KleinQuadric.antisym (kleinCoordsEquiv x)) :=
  (KleinQuadric.coords_antisym (kleinCoordsEquiv x)).symm

/-! ## Bridge to `CyclesOnTori.Subtori.pluckerZ` -/

/-- Canonical equivalence `Fin 4 ≃ Fin 2 ⊕ Fin 2` matching the coordinate order
`![inl 0, inl 1, inr 0, inr 1]` of `CyclesOnTori.pluckerZ`. -/
def fin4EquivSum : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm

/-- Canonical equivalence `Fin 6 ≃ Fin 3 ⊕ Fin 3` relating lexicographic Plücker order
`(12, 13, 14, 23, 24, 34)` to the `CyclesOnTori.pluckerZ` order `(12, 13, 14 | 34, 24, 23)`. -/
def fin6EquivSum3 : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inr 2
    | 4 => Sum.inr 1
    | 5 => Sum.inr 0
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inr 0 => 5
    | Sum.inr 1 => 4
    | Sum.inr 2 => 3
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by rcases i with j | j <;> fin_cases j <;> rfl

/-- Exact coordinate bridge between `CyclesOnTori.pluckerZ` and `KleinQuadric.pluckerInt`. -/
theorem pluckerZ_eq_pluckerInt (u v : Fin 2 ⊕ Fin 2 → ℤ) (k : Fin 6) :
    TauTrack.CyclesOnTori.pluckerZ u v (fin6EquivSum3 k) =
      KleinQuadric.pluckerInt ![u ∘ fin4EquivSum, v ∘ fin4EquivSum] k := by
  fin_cases k <;> rfl

/-- Inverse form of `pluckerZ_eq_pluckerInt`, indexed by `StandardWeightOne.Lattice (Fin 3)`. -/
theorem pluckerZ_apply_eq_pluckerInt (u v : Fin 2 ⊕ Fin 2 → ℤ) (i : Fin 3 ⊕ Fin 3) :
    TauTrack.CyclesOnTori.pluckerZ u v i =
      KleinQuadric.pluckerInt ![u ∘ fin4EquivSum, v ∘ fin4EquivSum] (fin6EquivSum3.symm i) := by
  simpa using pluckerZ_eq_pluckerInt u v (fin6EquivSum3.symm i)

end TauTrack.ExteriorBridge.KleinBridge
