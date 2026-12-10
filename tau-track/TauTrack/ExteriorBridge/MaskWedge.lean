module

public import TauTrack.ExteriorBridge.MaskBridge
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The wedge of the bitmask model is the product of the exterior algebra

S51's `CodimTwo.wedge` multiplies coordinate vectors indexed by bitmasks: `e_S ∧ e_T` is `0` if the
masks share a bit, and otherwise `wsign` times `e_{S | T}`, where `wsign` is `(−1)` to the number of
pairs `s ∈ S`, `t ∈ T` with `t < s`. This file proves that rule in the exterior algebra and
identifies the model's wedge with TauCeti's `exteriorPower.wedge`.

* `inversions S T`, and `basis_mul_basis`: **in the exterior algebra,
  `e_S · e_T = (−1)^{inversions S T} · e_{S ∪ T}` if `S`, `T` are disjoint, and `0` if not** (any
  commutative ring, any basis indexed by a linear order). The proof is an induction on the least
  element of `S` from TauCeti's `ι_mul_basis` and `basisEraseSign_eq_neg_one_pow_card_filter_lt`.
  Mathlib's `ExteriorAlgebra.basis_mul_of_disjoint` and `basis_mul_of_not_disjoint` state the product
  with the sign as `(permOfDisjoint _).sign`.
* `maskSet_or`, `and_eq_zero_iff_disjoint`: `|||` is union and "`&&&` is zero" is disjointness.
* `BelowFact d` (`belowFact_four`, `_six`, `_eight`, by the kernel) and `wsign_eq`: the model's
  sign is the inversion sign.
* `maskCoords_wedge`: **the wedge of the model is `exteriorPower.wedge` in coordinates.**
* `eq_span_wedge_of_model`: a spanning theorem of the model becomes "`K₄` is spanned by the wedges
  of pairs of elements of `K₂`".

S52 queue row 8(c) (`docs/batches/S52-progress.md`, sheet CS-Bridge).
-/

@[expose] public section

open TauCeti TauCeti.ExteriorAlgebra TauTrack.HodgeOnPowers.CodimTwo

namespace TauTrack.ExteriorBridge

/-! ### The product of two basis vectors -/

/-- The number of inversions between two sets: pairs `s ∈ S`, `t ∈ T` with `t < s`. -/
def inversions {I : Type*} [LinearOrder I] (S T : Finset I) : ℕ :=
  ∑ s ∈ S, (T.filter (· < s)).card

section Product

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Type*} [LinearOrder I]

theorem basis_empty (b : Module.Basis I R M) : b.ExteriorAlgebra ∅ = 1 := by
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
  simp

/-- **The product of two basis vectors of the exterior algebra**: `e_S · e_T` is `0` if `S` and `T`
meet, and otherwise `(−1)` to the number of inversions, times `e_{S ∪ T}`. -/
theorem basis_mul_basis (b : Module.Basis I R M) (S T : Finset I) :
    b.ExteriorAlgebra S * b.ExteriorAlgebra T =
      if Disjoint S T then ((-1 : R) ^ inversions S T) • b.ExteriorAlgebra (S ∪ T) else 0 := by
  classical
  induction S using Finset.induction_on_min with
  | empty => simp [inversions, basis_empty]
  | insert a S ha ih =>
    have ha' : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    have hfil : (insert a S).filter (· < a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx)
      · exact lt_irrefl _
      · exact not_lt.mpr (ha x hx).le
    have hins : b.ExteriorAlgebra (insert a S) =
        ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra S := by
      rw [ι_mul_basis, if_neg ha', basisEraseSign_eq_neg_one_pow_card_filter_lt, hfil,
        Finset.card_empty, pow_zero, one_smul]
    rw [hins, mul_assoc, ih]
    by_cases hd : Disjoint S T
    · rw [if_pos hd, mul_smul_comm, ι_mul_basis]
      by_cases haT : a ∈ T
      · rw [if_pos (Finset.mem_union_right S haT), smul_zero,
          if_neg (fun h ↦ (Finset.disjoint_insert_left.mp h).1 haT)]
      · have haU : a ∉ S ∪ T := fun h ↦ (Finset.mem_union.mp h).elim ha' haT
        have hcard : ((insert a (S ∪ T)).filter (· < a)).card = (T.filter (· < a)).card := by
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hx | hx, hxa⟩
            · exact absurd hxa (lt_irrefl _)
            · exact absurd hxa (not_lt.mpr (ha x hx).le)
            · exact ⟨hx, hxa⟩
          · rintro ⟨hx, hxa⟩
            exact ⟨Or.inr (Or.inr hx), hxa⟩
        have hinv : inversions (insert a S) T = (T.filter (· < a)).card + inversions S T := by
          rw [inversions, Finset.sum_insert ha']
          rfl
        rw [if_neg haU, if_pos (Finset.disjoint_insert_left.mpr ⟨haT, hd⟩),
          basisEraseSign_eq_neg_one_pow_card_filter_lt, neg_one_pow_units_smul (R := R),
          smul_smul, hcard, hinv, Finset.insert_union, pow_add, mul_comm]
    · rw [if_neg hd, mul_zero, if_neg (fun h ↦ hd (Finset.disjoint_insert_left.mp h).2)]

end Product

/-! ### Bits: `&&&`, `|||` and the sign -/

theorem maskSet_or (d A B : ℕ) : maskSet d (A ||| B) = maskSet d A ∪ maskSet d B := by
  ext u
  rw [mem_maskSet, Finset.mem_union, mem_maskSet, mem_maskSet, Nat.testBit_or, Bool.or_eq_true]

/-- Two masks have no common bit exactly when their subsets are disjoint. -/
theorem and_eq_zero_iff_disjoint {d A B : ℕ} (hA : A < 2 ^ d) :
    A &&& B = 0 ↔ Disjoint (maskSet d A) (maskSet d B) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h u hu hu'
    have h1 := congrArg (fun m : ℕ ↦ m.testBit u.val) h
    simp only [Nat.testBit_and, mem_maskSet.mp hu, mem_maskSet.mp hu', Nat.zero_testBit,
      Bool.and_self] at h1
    exact absurd h1 (by decide)
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < d
    · by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact h (a := ⟨i, hi⟩) (mem_maskSet.mpr hc.1) (mem_maskSet.mpr hc.2)
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hA
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))), Bool.false_and]

/-- The bits of `T` below position `s` are the elements of its subset below `s`: a finite fact,
checked by the kernel for `d = 4, 6, 8`. -/
def BelowFact (d : ℕ) : Prop :=
  ∀ (T : Fin (2 ^ d)) (s : Fin d),
    popc d (T.val &&& (2 ^ s.val - 1)) = ((maskSet d T.val).filter (· < s)).card

theorem belowFact_four : BelowFact 4 := by
  unfold BelowFact
  decide +kernel

theorem belowFact_six : BelowFact 6 := by
  unfold BelowFact
  decide +kernel

theorem belowFact_eight : BelowFact 8 := by
  unfold BelowFact
  decide +kernel

theorem foldr_add_eq_sum {α : Type*} (l : List α) (g : α → ℕ) :
    l.foldr (fun s acc ↦ acc + g s) 0 = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, ih, add_comm]

/-- **The sign of the model's wedge is the inversion sign.** -/
theorem wsign_eq {d : ℕ} (hb : BelowFact d) (S : ℕ) {T : ℕ} (hT : T < 2 ^ d) :
    wsign d S T = (-1) ^ inversions (maskSet d S) (maskSet d T) := by
  change (-1 : ℤ) ^ (((List.range d).filter (fun s ↦ S.testBit s)).foldr
    (fun s acc ↦ acc + popc d (T &&& (2 ^ s - 1))) 0) = _
  rw [foldr_add_eq_sum, sum_filter_range_eq d (fun s ↦ S.testBit s), inversions, maskSet,
    Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : S.testBit u.val = true
  · rw [if_pos hu, if_pos hu]
    exact hb ⟨T, hT⟩ u
  · rw [if_neg hu, if_neg hu]

/-! ### The wedge of the model -/

/-- The coordinate of `e_S · e_T` at `e_U`. -/
theorem repr_basis_mul_basis {d : ℕ} (S T U : Finset (Fin d)) :
    (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr
      ((Pi.basisFun ℚ (Fin d)).ExteriorAlgebra S * (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra T) U =
      if Disjoint S T ∧ S ∪ T = U then (-1 : ℚ) ^ inversions S T else 0 := by
  rw [basis_mul_basis]
  by_cases hd : Disjoint S T
  · rw [if_pos hd, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hU : S ∪ T = U
    · rw [if_pos hU, if_pos ⟨hd, hU⟩, mul_one]
    · rw [if_neg hU, if_neg (fun h ↦ hU h.2), mul_zero]
  · rw [if_neg hd, map_zero, Finsupp.zero_apply, if_neg (fun h ↦ hd h.1)]

/-- **The wedge of the model is TauCeti's `exteriorPower.wedge`, in coordinates.** If `x` and `y`
have the integer coordinates `u` and `v`, then `x ∧ y` has the coordinates `wedge … u v`. -/
theorem maskCoords_wedge {d a b Na Nb Nc : ℕ} (hd : BitFacts d) (hb : BelowFact d)
    (hNa : (masks d a).length = Na) (hNb : (masks d b).length = Nb)
    (x : ⋀[ℚ]^a (Fin d → ℚ)) (y : ⋀[ℚ]^b (Fin d → ℚ)) (u : Fin Na → ℤ) (v : Fin Nb → ℤ)
    (hx : ∀ i, maskCoords d a Na x i = (u i : ℚ)) (hy : ∀ j, maskCoords d b Nb y j = (v j : ℚ))
    (r : Fin Nc) :
    maskCoords d (a + b) Nc (exteriorPower.wedge ℚ (Fin d → ℚ) a b x y) r =
      ((wedge d a b Na Nb Nc u v r : ℤ) : ℚ) := by
  rw [maskCoords_apply, exteriorPower.coe_wedge, coe_eq_sum_maskCoords hd hNa x,
    coe_eq_sum_maskCoords hd hNb y, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  change _ = ((∑ i : Fin Na, ∑ j : Fin Nb,
    if mk d a i &&& mk d b j = 0 ∧ mk d a i ||| mk d b j = mk d (a + b) r then
      wsign d (mk d a i) (mk d b j) * u i * v j else 0 : ℤ) : ℚ)
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, repr_basis_mul_basis, hx, hy, smul_eq_mul]
  have h1 : mk d a i &&& mk d b j = 0 ↔ Disjoint (maskSub d a Na i) (maskSub d b Nb j) :=
    and_eq_zero_iff_disjoint (mk_lt d a i)
  have h2 : mk d a i ||| mk d b j = mk d (a + b) r ↔
      maskSub d a Na i ∪ maskSub d b Nb j = maskSub d (a + b) Nc r := by
    rw [maskSub, maskSub, maskSub, ← maskSet_or]
    exact ⟨fun h ↦ by rw [h],
      fun h ↦ maskSet_injOn (Nat.or_lt_two_pow (mk_lt d a i) (mk_lt d b j)) (mk_lt d (a + b) r) h⟩
  by_cases hc : mk d a i &&& mk d b j = 0 ∧ mk d a i ||| mk d b j = mk d (a + b) r
  · rw [if_pos hc, if_pos ⟨h1.mp hc.1, h2.mp hc.2⟩, wsign_eq hb _ (mk_lt d b j)]
    push_cast
    rw [maskSub, maskSub]
    ring
  · rw [if_neg hc, if_neg (fun h ↦ hc ⟨h1.mpr h.1, h2.mpr h.2⟩)]
    simp

/-- **A spanning statement of the model, in the exterior power.** If the model says that the
classes of degree 4 are spanned by wedges of pairs of classes `P i` of degree 2, and the wedge of
two classes of `K₂` lies in `K₄`, then `K₄` is spanned by the wedges of pairs of elements of `K₂`. -/
theorem eq_span_wedge_of_model {d N2 N4 D : ℕ} {r : Type*} (hd : BitFacts d) (hb : BelowFact d)
    (hN2 : (masks d 2).length = N2) (hN4 : (masks d (2 + 2)).length = N4)
    (K2 : Submodule ℚ (⋀[ℚ]^2 (Fin d → ℚ))) (K4 : Submodule ℚ (⋀[ℚ]^(2 + 2) (Fin d → ℚ)))
    (hclosed : ∀ p ∈ K2, ∀ q ∈ K2, exteriorPower.wedge ℚ (Fin d → ℚ) 2 2 p q ∈ K4)
    (H2 : Submodule ℚ (Fin N2 → ℚ)) (H4 : Submodule ℚ (Fin N4 → ℚ))
    (hK2 : ∀ x, x ∈ K2 ↔ maskCoords d 2 N2 x ∈ H2)
    (hK4 : ∀ x, x ∈ K4 ↔ maskCoords d (2 + 2) N4 x ∈ H4)
    (P : Fin D → Fin N2 → ℤ) (sel : r → Fin D × Fin D)
    (hP : ∀ i, (fun a ↦ (P i a : ℚ)) ∈ H2)
    (hspan : H4 = Submodule.span ℚ (Set.range fun b ↦
      Int.castRingHom ℚ ∘ wedge d 2 2 N2 N2 N4 (P (sel b).1) (P (sel b).2))) :
    K4 = Submodule.span ℚ
      {z | ∃ p ∈ K2, ∃ q ∈ K2, z = exteriorPower.wedge ℚ (Fin d → ℚ) 2 2 p q} := by
  apply le_antisymm
  · intro x hx
    let cls : Fin D → ⋀[ℚ]^2 (Fin d → ℚ) := fun i ↦
      (maskCoordsEquiv hd hN2).symm fun a ↦ (P i a : ℚ)
    have hcoord : ∀ i, maskCoords d 2 N2 (cls i) = fun a ↦ (P i a : ℚ) := fun i ↦
      (maskCoordsEquiv hd hN2).apply_symm_apply _
    have hcls : ∀ i, cls i ∈ K2 := fun i ↦ (hK2 _).mpr (by rw [hcoord]; exact hP i)
    have hle : H4 ≤ (Submodule.span ℚ
        {z | ∃ p ∈ K2, ∃ q ∈ K2, z = exteriorPower.wedge ℚ (Fin d → ℚ) 2 2 p q}).map
        (maskCoords d (2 + 2) N4) := by
      rw [hspan, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      refine ⟨exteriorPower.wedge ℚ (Fin d → ℚ) 2 2 (cls (sel b).1) (cls (sel b).2),
        Submodule.subset_span ⟨_, hcls _, _, hcls _, rfl⟩, ?_⟩
      funext t
      exact maskCoords_wedge hd hb hN2 hN2 _ _ _ _ (fun i ↦ congrFun (hcoord _) i)
        (fun j ↦ congrFun (hcoord _) j) t
    obtain ⟨y, hy, hyx⟩ := hle ((hK4 x).mp hx)
    exact maskCoords_injective hd hN4 hyx ▸ hy
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact hclosed p hp q hq

end TauTrack.ExteriorBridge
