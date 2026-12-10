module

public import TauTrack.HodgeOnPowers.CodimTwo
public import TauTrack.ExteriorBridge.FockDerivation

/-!
# The bitmask model is Mathlib's exterior power: `derMat` is the matrix of `exteriorPower.lieMap`

S51's `HodgeOnPowers/CodimTwo.lean` and S52's `HodgeOnPowers/CodimTwoFour.lean`, `WeilSeed/Lefschetz.lean` work in a coordinate
model: a basis `k`-vector of `Λᵏ ℚ^d` is a bitmask with `k` bits, the coordinates are indexed by the
masks in increasing order, and the action of an operator `e_s ↦ c(s)·e_{π s}` is the integer matrix
`derMat d k N π c`. This file identifies the model with Mathlib's `⋀[ℚ]^k (Fin d → ℚ)` and `derMat`
with TauCeti's `exteriorPower.lieMap`.

* `maskSet d m`: the subset of `Fin d` of the set bits of `m`.
* `BitFacts d`: five facts about bits below `2^d` (counting bits; clearing a set bit; setting a
  clear bit; the mask of the positions strictly between two positions). `bitFacts_four`,
  `bitFacts_six`, `bitFacts_eight`: checked by the kernel.
* `lieCoef π c T S`, and `derEntry_eq_lieCoef`: **`derEntry` on masks is a sum over the subset**,
  with the sign "number of elements strictly between".
* `repr_derivationOfEnd_basis`: the coordinate of `D_f e_S` at `e_T`, for TauCeti's derivation and
  Mathlib's basis, is the same `lieCoef` (from `ExteriorBridge/FockDerivation.lean`).
* `maskSub_injective`, `exists_maskSub_eq`: the masks of the model index the `k`-subsets of
  `Fin d`, once each.
* `maskCoords d k N`, `maskCoordsEquiv`: **the coordinates `⋀[ℚ]^k (Fin d → ℚ) ≃ₗ (Fin N → ℚ)`.**
* `maskCoords_lieMap`: **`derMat` is the matrix of `exteriorPower.lieMap k f`**, for every degree
  `k` and every monomial operator.
* `lieMap_eq_zero_iff`: kernels correspond.
* `maskCoords_mem_hodgeCM_iff`, `maskCoords_mem_hodgeNoCM_iff`: **S51's `hodgeCM` and `hodgeNoCM`
  are the kernel of the derivation of `J`, and the common kernel of those of `e` and `f`, on
  `⋀ᵏ ℚ^{2n}`.**

All statements hold for `d` with `BitFacts d`; the general statement for every `d` is five lemmas
on `Nat.testBit` that are not written. S52 queue row 8(b) (`docs/batches/S52-progress.md`, sheet
CS-Bridge).
-/

@[expose] public section

open TauTrack.HodgeOnPowers.CodimTwo

namespace TauTrack.ExteriorBridge

/-! ### Masks as subsets -/

/-- The subset of `Fin d` whose elements are the set bits of `m`. -/
def maskSet (d m : ℕ) : Finset (Fin d) := Finset.univ.filter fun u ↦ m.testBit u.val

theorem mem_maskSet {d m : ℕ} {u : Fin d} : u ∈ maskSet d m ↔ m.testBit u.val = true := by
  simp [maskSet]

/-- Two masks below `2^d` with the same set bits are equal. -/
theorem maskSet_injOn {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (h : maskSet d a = maskSet d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have := congrArg (fun s : Finset (Fin d) ↦ decide ((⟨i, hi⟩ : Fin d) ∈ s)) h
    simp only [mem_maskSet] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · have hd : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hd),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hd)]

/-- **The finite facts about bits**, for one `d`. Each is checked by the kernel for `d = 4, 6, 8`. -/
structure BitFacts (d : ℕ) : Prop where
  /-- `popc` counts the set bits. -/
  popc_eq : ∀ m : Fin (2 ^ d), popc d m.val = (maskSet d m.val).card
  /-- Clearing a set bit. -/
  sub_pow : ∀ (S : Fin (2 ^ d)) (s p : Fin d), S.val.testBit s.val = true →
    (S.val - 2 ^ s.val).testBit p.val = (S.val.testBit p.val && decide (p ≠ s))
  /-- Setting a clear bit. -/
  add_pow : ∀ (X : Fin (2 ^ d)) (p v : Fin d), X.val.testBit p.val = false →
    (X.val + 2 ^ p.val).testBit v.val = (decide (v = p) || X.val.testBit v.val)
  /-- Setting a clear bit stays below `2^d`. -/
  add_pow_lt : ∀ (X : Fin (2 ^ d)) (p : Fin d), X.val.testBit p.val = false →
    X.val + 2 ^ p.val < 2 ^ d
  /-- The mask of the positions strictly between. -/
  between : ∀ (X : Fin (2 ^ d)) (s p : Fin d),
    popc d (X.val &&& (2 ^ max s.val p.val - 2 ^ (min s.val p.val + 1))) =
      ((maskSet d X.val).filter fun v ↦ min s p < v ∧ v < max s p).card

theorem bitFacts_four : BitFacts 4 := by
  constructor <;> decide +kernel

theorem bitFacts_six : BitFacts 6 := by
  constructor <;> decide +kernel

theorem bitFacts_eight : BitFacts 8 := by
  constructor <;> decide +kernel

/-! ### `derEntry` on masks is a sum over a subset -/

/-- The coefficient of `e_T` in `D_f e_S` for the monomial operator `b_u ↦ c(u)·b_{π u}`: the sum over
`u ∈ S` with `π u ∉ S∖{u}` and `T = S∖{u} ∪ {π u}` of `c(u)` times `(−1)` to the number of elements
of `S∖{u}` strictly between `u` and `π u`. -/
def lieCoef {d : ℕ} (π : Fin d → Fin d) (c : Fin d → ℤ) (T S : Finset (Fin d)) : ℤ :=
  ∑ u ∈ S, if π u ∈ S.erase u then 0 else
    if T = insert (π u) (S.erase u) then
      c u * (-1) ^ ((S.erase u).filter fun v ↦ min u (π u) < v ∧ v < max u (π u)).card
    else 0

/-- A fold that adds a term under two conditions is a sum. -/
theorem foldr_ite_eq_sum {α : Type*} (l : List α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (g : α → ℤ) :
    l.foldr (fun s acc ↦ if p s then acc else if q s then acc + g s else acc) 0 =
      (l.map fun s ↦ if p s then 0 else if q s then g s else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

/-- A sum over the positions `s < d` with `b s` is a sum over `Fin d`. -/
theorem sum_filter_range_eq {A : Type*} [AddCommMonoid A] (d : ℕ) (b : ℕ → Bool) (h : ℕ → A) :
    (((List.range d).filter b).map h).sum = ∑ u : Fin d, if b u.val = true then h u.val else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    congr 1
    by_cases hb : b d = true <;> simp [hb]

/-- `derEntry` as a sum over the set bits of `S`. -/
theorem derEntry_eq_sum (d : ℕ) (π : ℕ → ℕ) (c : ℕ → ℤ) (T S : ℕ) :
    derEntry d π c T S = ∑ u : Fin d, if S.testBit u.val = true then
      (if (S - 2 ^ u.val).testBit (π u.val) = true then 0 else
        if T = S - 2 ^ u.val + 2 ^ π u.val then
          c u.val * (-1) ^ popc d ((S - 2 ^ u.val) &&&
            (2 ^ (max u.val (π u.val)) - 2 ^ (min u.val (π u.val) + 1)))
        else 0) else 0 := by
  exact (foldr_ite_eq_sum _ _ _ _).trans (sum_filter_range_eq d (fun s ↦ S.testBit s) _)

/-- **`derEntry` on masks is `lieCoef` on the subsets.** -/
theorem derEntry_eq_lieCoef {d : ℕ} (hd : BitFacts d) (π : ℕ → ℕ) (c : ℕ → ℤ)
    (hπ : ∀ s : Fin d, π s.val < d) {T S : ℕ} (hT : T < 2 ^ d) (hS : S < 2 ^ d) :
    derEntry d π c T S =
      lieCoef (fun u ↦ ⟨π u.val, hπ u⟩) (fun u ↦ c u.val) (maskSet d T) (maskSet d S) := by
  have hsum : ∀ g : Fin d → ℤ,
      ∑ u ∈ maskSet d S, g u = ∑ u, if S.testBit u.val = true then g u else 0 := fun g ↦ by
    rw [maskSet, Finset.sum_filter]
  rw [derEntry_eq_sum, lieCoef, hsum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : S.testBit u.val = true
  swap
  · rw [if_neg hu, if_neg hu]
  rw [if_pos hu, if_pos hu]
  have hX : S - 2 ^ u.val < 2 ^ d := lt_of_le_of_lt (Nat.sub_le _ _) hS
  have F1 : maskSet d (S - 2 ^ u.val) = (maskSet d S).erase u := by
    ext v
    rw [mem_maskSet, Finset.mem_erase, mem_maskSet, hd.sub_pow ⟨S, hS⟩ u v hu]
    simp [and_comm]
  by_cases h1 : (S - 2 ^ u.val).testBit (π u.val) = true
  · have hmem : (⟨π u.val, hπ u⟩ : Fin d) ∈ (maskSet d S).erase u := by
      rw [← F1, mem_maskSet]
      exact h1
    rw [if_pos h1, if_pos hmem]
  · have hmem : (⟨π u.val, hπ u⟩ : Fin d) ∉ (maskSet d S).erase u := by
      rw [← F1, mem_maskSet]
      exact h1
    rw [if_neg h1, if_neg hmem]
    have h1' : (S - 2 ^ u.val).testBit (π u.val) = false := by simpa using h1
    have F2 : maskSet d (S - 2 ^ u.val + 2 ^ π u.val) =
        insert (⟨π u.val, hπ u⟩ : Fin d) (maskSet d (S - 2 ^ u.val)) := by
      ext v
      rw [mem_maskSet, Finset.mem_insert, mem_maskSet,
        hd.add_pow ⟨S - 2 ^ u.val, hX⟩ ⟨π u.val, hπ u⟩ v h1']
      simp
    have hlt := hd.add_pow_lt ⟨S - 2 ^ u.val, hX⟩ ⟨π u.val, hπ u⟩ h1'
    have hiff : T = S - 2 ^ u.val + 2 ^ π u.val ↔
        maskSet d T = insert (⟨π u.val, hπ u⟩ : Fin d) ((maskSet d S).erase u) := by
      rw [← F1, ← F2]
      exact ⟨fun h ↦ h ▸ rfl, maskSet_injOn hT hlt⟩
    by_cases h2 : T = S - 2 ^ u.val + 2 ^ π u.val
    · rw [if_pos h2, if_pos (hiff.mp h2)]
      have hb := hd.between ⟨S - 2 ^ u.val, hX⟩ u ⟨π u.val, hπ u⟩
      rw [F1] at hb
      rw [← hb]
    · rw [if_neg h2, if_neg (mt hiff.mpr h2)]

/-! ### The library side in the same terms -/

section Lie

variable {d : ℕ}

/-- The monomial endomorphism of `ℚ^d`: `e_u ↦ c(u)·e_{π u}`. -/
noncomputable def monomialEnd (π : Fin d → Fin d) (c : Fin d → ℤ) :
    Module.End ℚ (Fin d → ℚ) :=
  (Pi.basisFun ℚ (Fin d)).constr ℚ fun u ↦ (c u : ℚ) • Pi.basisFun ℚ (Fin d) (π u)

theorem monomialEnd_apply_basis (π : Fin d → Fin d) (c : Fin d → ℤ) (u : Fin d) :
    monomialEnd π c (Pi.basisFun ℚ (Fin d) u) = (c u : ℚ) • Pi.basisFun ℚ (Fin d) (π u) := by
  rw [monomialEnd, Module.Basis.constr_basis]

/-- **The coordinate of `D_f e_S` at `e_T` is `lieCoef`.** -/
theorem repr_derivationOfEnd_basis (π : Fin d → Fin d) (c : Fin d → ℤ) (T S : Finset (Fin d)) :
    (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr
      ((ExteriorAlgebra.derivationOfEnd ℚ (Fin d → ℚ) (monomialEnd π c) :
        Module.End ℚ (ExteriorAlgebra ℚ (Fin d → ℚ)))
        ((Pi.basisFun ℚ (Fin d)).ExteriorAlgebra S)) T = (lieCoef π c T S : ℚ) := by
  rw [derivationOfEnd_basis_of_monomial _ _ π (fun u ↦ (c u : ℚ)) (monomialEnd_apply_basis π c),
    map_sum, Finsupp.finsetSum_apply, lieCoef, Int.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h1 : π u ∈ S.erase u
  · rw [if_pos h1, if_pos h1, map_zero, Finsupp.zero_apply, Int.cast_zero]
  · rw [if_neg h1, if_neg h1, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    have hsign : (-1 : ℚ) ^ ((S.filter (· < u)).card + ((S.erase u).filter (· < π u)).card) =
        (-1) ^ ((S.erase u).filter fun v ↦ min u (π u) < v ∧ v < max u (π u)).card := by
      have h0 : S.filter (· < u) = (S.erase u).filter (· < u) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hv, hvu⟩
          exact ⟨⟨hvu.ne, hv⟩, hvu⟩
        · rintro ⟨⟨-, hv⟩, hvu⟩
          exact ⟨hv, hvu⟩
      rw [h0]
      exact neg_one_pow_card_lt_add_card_lt _ (Finset.notMem_erase u S) h1
    rw [hsign]
    by_cases h2 : T = insert (π u) (S.erase u)
    · rw [if_pos h2, if_pos h2.symm]
      push_cast
      ring
    · rw [if_neg h2, if_neg (fun h ↦ h2 h.symm)]
      simp

end Lie

/-! ### The list of masks indexes the `k`-subsets -/

theorem mk_eq_getElem {d k i : ℕ} (hi : i < (masks d k).length) : mk d k i = (masks d k)[i] := by
  change (masks d k).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem mk_eq_zero {d k i : ℕ} (hi : (masks d k).length ≤ i) : mk d k i = 0 := by
  change (masks d k).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem mem_masks {d k m : ℕ} : m ∈ masks d k ↔ m < 2 ^ d ∧ popc d m = k := by
  change m ∈ (List.range (2 ^ d)).filter (fun m ↦ popc d m == k) ↔ _
  rw [List.mem_filter, List.mem_range, beq_iff_eq]

theorem masks_nodup (d k : ℕ) : (masks d k).Nodup := List.nodup_range.filter _

theorem mk_lt (d k i : ℕ) : mk d k i < 2 ^ d := by
  by_cases hi : i < (masks d k).length
  · rw [mk_eq_getElem hi]
    exact (mem_masks.mp (List.getElem_mem hi)).1
  · rw [mk_eq_zero (not_lt.mp hi)]
    positivity

/-- The subset of `Fin d` of the `i`-th coordinate of the model. -/
def maskSub (d k N : ℕ) (i : Fin N) : Finset (Fin d) := maskSet d (mk d k i.val)

/-- Distinct coordinates of the model are distinct subsets. -/
theorem maskSub_injective {d k N : ℕ} (hN : (masks d k).length = N) :
    Function.Injective (maskSub d k N) := by
  intro i j h
  have hi : i.val < (masks d k).length := hN ▸ i.isLt
  have hj : j.val < (masks d k).length := hN ▸ j.isLt
  have hm := maskSet_injOn (mk_lt d k i) (mk_lt d k j) h
  rw [mk_eq_getElem hi, mk_eq_getElem hj] at hm
  exact Fin.ext ((masks_nodup d k).getElem_inj_iff.mp hm)

/-- Every subset of `Fin d` is the set of bits of a mask below `2^d`. -/
theorem exists_maskSet_eq {d : ℕ} (T : Finset (Fin d)) : ∃ m : Fin (2 ^ d), maskSet d m.val = T := by
  have hinj : Function.Injective fun m : Fin (2 ^ d) ↦ maskSet d m.val := fun a b h ↦
    Fin.ext (maskSet_injOn a.isLt b.isLt h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]⟩
  exact hbij.2 T

/-- **Every `k`-subset of `Fin d` is a coordinate of the model.** -/
theorem exists_maskSub_eq {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N)
    (T : Finset (Fin d)) (hT : T.card = k) : ∃ j : Fin N, maskSub d k N j = T := by
  obtain ⟨m, hm⟩ := exists_maskSet_eq T
  have hmem : m.val ∈ masks d k := mem_masks.mpr ⟨m.isLt, by rw [hd.popc_eq m, hm, hT]⟩
  obtain ⟨i, hi, him⟩ := List.getElem_of_mem hmem
  refine ⟨⟨i, hN ▸ hi⟩, ?_⟩
  rw [maskSub, mk_eq_getElem hi, him, hm]

/-! ### `derMat` is the matrix of `lieMap` -/

/-- **The coordinates of the model**: the coefficient of `x` at the basis vector of the `i`-th
mask. -/
noncomputable def maskCoords (d k N : ℕ) : ⋀[ℚ]^k (Fin d → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun x i := (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr
    (x : ExteriorAlgebra ℚ (Fin d → ℚ)) (maskSub d k N i)
  map_add' x y := by
    ext i
    simp
  map_smul' r x := by
    ext i
    simp

theorem maskCoords_apply (d k N : ℕ) (x : ⋀[ℚ]^k (Fin d → ℚ)) (i : Fin N) :
    maskCoords d k N x i = (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr
      (x : ExteriorAlgebra ℚ (Fin d → ℚ)) (maskSub d k N i) := rfl

/-- **`derMat` is the matrix of `exteriorPower.lieMap` in the coordinates of the model.** For a
monomial operator `e_u ↦ c(u)·e_{π u}` of `ℚ^d`, every degree `k`, and `N` the number of
`k`-bit masks. -/
theorem maskCoords_lieMap {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N)
    (π : ℕ → ℕ) (c : ℕ → ℤ) (hπ : ∀ s : Fin d, π s.val < d) (x : ⋀[ℚ]^k (Fin d → ℚ)) :
    maskCoords d k N
        (exteriorPower.lieMap k (monomialEnd (fun u ↦ ⟨π u.val, hπ u⟩) (fun u ↦ c u.val)) x) =
      ((derMat d k N π c).map (Int.castRingHom ℚ)).mulVec (maskCoords d k N x) := by
  suffices h : maskCoords d k N ∘ₗ
      exteriorPower.lieMap k (monomialEnd (fun u ↦ ⟨π u.val, hπ u⟩) (fun u ↦ c u.val)) =
      ((derMat d k N π c).map (Int.castRingHom ℚ)).mulVecLin ∘ₗ maskCoords d k N from
    LinearMap.congr_fun h x
  refine ((Pi.basisFun ℚ (Fin d)).exteriorPower k).ext fun T ↦ ?_
  ext i
  obtain ⟨j₀, hj₀⟩ := exists_maskSub_eq hd hN T.val T.prop
  have hcoord : ∀ j : Fin N, maskCoords d k N ((Pi.basisFun ℚ (Fin d)).exteriorPower k T) j =
      if T.val = maskSub d k N j then 1 else 0 := fun j ↦ by
    rw [maskCoords_apply, coe_basis_exteriorPower, Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, maskCoords_apply,
    ← ExteriorAlgebra.derivationOfEnd_apply_coe, coe_basis_exteriorPower,
    repr_derivationOfEnd_basis, Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
  · rw [hcoord, if_pos hj₀.symm, mul_one, Matrix.map_apply]
    change _ = ((derEntry d π c (mk d k i.val) (mk d k j₀.val) : ℤ) : ℚ)
    rw [derEntry_eq_lieCoef hd π c hπ (mk_lt d k i) (mk_lt d k j₀)]
    change _ = ((lieCoef _ _ (maskSub d k N i) (maskSub d k N j₀) : ℤ) : ℚ)
    rw [hj₀]
  · intro j _ hj
    rw [hcoord, if_neg, mul_zero]
    intro h
    exact hj (maskSub_injective hN (h.symm.trans hj₀.symm))
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-! ### The coordinates are an isomorphism, and kernels correspond -/

/-- The coordinate of `x` at a `k`-subset, in Mathlib's basis of `⋀ᵏ` and in its basis of the
exterior algebra, is the same number. -/
theorem repr_coe_eq {d k : ℕ} (x : ⋀[ℚ]^k (Fin d → ℚ)) (T : Set.powersetCard (Fin d) k) :
    (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr (x : ExteriorAlgebra ℚ (Fin d → ℚ)) T.val =
      ((Pi.basisFun ℚ (Fin d)).exteriorPower k).repr x T := by
  have h : (Finsupp.lapply T.val ∘ₗ (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra.repr.toLinearMap ∘ₗ
        (⋀[ℚ]^k (Fin d → ℚ)).subtype) =
      Finsupp.lapply T ∘ₗ ((Pi.basisFun ℚ (Fin d)).exteriorPower k).repr.toLinearMap := by
    refine ((Pi.basisFun ℚ (Fin d)).exteriorPower k).ext fun S ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply]
    rw [coe_basis_exteriorPower, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  exact LinearMap.congr_fun h x

/-- **The coordinates of the model are injective.** -/
theorem maskCoords_injective {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N) :
    Function.Injective (maskCoords d k N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply ((Pi.basisFun ℚ (Fin d)).exteriorPower k).repr.injective
  ext T
  obtain ⟨j, hj⟩ := exists_maskSub_eq hd hN T.val T.prop
  have h := congrFun hx j
  rw [maskCoords_apply, hj, repr_coe_eq] at h
  rw [h, map_zero]
  rfl

/-- The `i`-th mask has `k` bits. -/
theorem card_maskSub {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N) (i : Fin N) :
    (maskSub d k N i).card = k := by
  have hi : i.val < (masks d k).length := hN ▸ i.isLt
  have hmem := mem_masks.mp (List.getElem_mem hi)
  rw [maskSub, mk_eq_getElem hi, ← hd.popc_eq ⟨_, hmem.1⟩]
  exact hmem.2

/-- The coordinates of a combination of the basis vectors of the masks are its coefficients. -/
theorem maskCoords_sum_smul_basis {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N)
    (v : Fin N → ℚ) :
    maskCoords d k N (∑ j, v j • (Pi.basisFun ℚ (Fin d)).exteriorPower k
      ⟨maskSub d k N j, card_maskSub hd hN j⟩) = v := by
  ext i
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Pi.smul_apply, maskCoords_apply, coe_basis_exteriorPower,
      Module.Basis.repr_self, Finsupp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, Pi.smul_apply, maskCoords_apply, coe_basis_exteriorPower,
      Module.Basis.repr_self, Finsupp.single_apply,
      if_neg (fun h ↦ hj (maskSub_injective hN h)), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The coordinates of the model are onto.** -/
theorem maskCoords_surjective {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N) :
    Function.Surjective (maskCoords d k N) :=
  fun v ↦ ⟨_, maskCoords_sum_smul_basis hd hN v⟩

/-- **An element of `⋀ᵏ ℚ^d` is the combination of the basis vectors of the masks with its
coordinates as coefficients**, inside the exterior algebra. -/
theorem coe_eq_sum_maskCoords {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N)
    (x : ⋀[ℚ]^k (Fin d → ℚ)) :
    (x : ExteriorAlgebra ℚ (Fin d → ℚ)) =
      ∑ i, maskCoords d k N x i • (Pi.basisFun ℚ (Fin d)).ExteriorAlgebra (maskSub d k N i) := by
  have hx : x = ∑ j, maskCoords d k N x j • (Pi.basisFun ℚ (Fin d)).exteriorPower k
      ⟨maskSub d k N j, card_maskSub hd hN j⟩ :=
    maskCoords_injective hd hN (maskCoords_sum_smul_basis hd hN _).symm
  conv_lhs => rw [hx]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, coe_basis_exteriorPower]

/-- **The model is the exterior power**: `⋀ᵏ ℚ^d ≃ ℚ^N`. -/
noncomputable def maskCoordsEquiv {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N) :
    ⋀[ℚ]^k (Fin d → ℚ) ≃ₗ[ℚ] (Fin N → ℚ) :=
  LinearEquiv.ofBijective (maskCoords d k N) ⟨maskCoords_injective hd hN, maskCoords_surjective hd hN⟩

/-- **Kernels correspond**: `x` is killed by `lieMap k f` exactly when its coordinates are killed
by `derMat`. -/
theorem lieMap_eq_zero_iff {d k N : ℕ} (hd : BitFacts d) (hN : (masks d k).length = N)
    (π : ℕ → ℕ) (c : ℕ → ℤ) (hπ : ∀ s : Fin d, π s.val < d) (x : ⋀[ℚ]^k (Fin d → ℚ)) :
    exteriorPower.lieMap k (monomialEnd (fun u ↦ ⟨π u.val, hπ u⟩) (fun u ↦ c u.val)) x = 0 ↔
      maskCoords d k N x ∈
        LinearMap.ker ((derMat d k N π c).map (Int.castRingHom ℚ)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← maskCoords_lieMap hd hN π c hπ x]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ maskCoords_injective hd hN (h.trans (map_zero _).symm)⟩

/-! ### Basis vectors of degree 2 -/

/-- The mask `2^a + 2^b` is the pair `{a, b}`. -/
theorem maskSet_two_pow_add {d : ℕ} (hd : BitFacts d) {a b : Fin d} (hab : a ≠ b) :
    maskSet d (2 ^ a.val + 2 ^ b.val) = {a, b} ∧ 2 ^ a.val + 2 ^ b.val < 2 ^ d := by
  have ha : 2 ^ a.val < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) a.isLt
  have hb : (2 ^ a.val).testBit b.val = false :=
    Nat.testBit_two_pow_of_ne (fun h ↦ hab (Fin.ext h))
  refine ⟨?_, hd.add_pow_lt ⟨2 ^ a.val, ha⟩ b hb⟩
  ext v
  rw [mem_maskSet, hd.add_pow ⟨2 ^ a.val, ha⟩ b v hb, Finset.mem_insert, Finset.mem_singleton,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (Fin.ext h.symm)
  · rintro (h | h)
    · exact Or.inr (congrArg Fin.val h.symm)
    · exact Or.inl h

/-- The basis vector `e_a ∧ e_b` of `⋀² ℚ^d`, for `a < b`. -/
noncomputable def pairVec {d : ℕ} (a b : Fin d) (hab : a < b) : ⋀[ℚ]^2 (Fin d → ℚ) :=
  (Pi.basisFun ℚ (Fin d)).exteriorPower 2 ⟨{a, b}, Finset.card_pair hab.ne⟩

/-- **The coordinates of `e_a ∧ e_b` are the model's `basisVec2`.** -/
theorem maskCoords_pairVec {d N : ℕ} (hd : BitFacts d) (a b : Fin d) (hab : a < b) (i : Fin N) :
    maskCoords d 2 N (pairVec a b hab) i = (basisVec2 d a.val b.val N i : ℚ) := by
  obtain ⟨hset, hlt⟩ := maskSet_two_pow_add hd hab.ne
  rw [maskCoords_apply, pairVec, coe_basis_exteriorPower, Module.Basis.repr_self,
    Finsupp.single_apply]
  change _ = ((if mk d 2 i.val = 2 ^ a.val + 2 ^ b.val then
    (if a.val < b.val then (1 : ℤ) else -1) else 0 : ℤ) : ℚ)
  rw [if_pos (show a.val < b.val from hab)]
  by_cases h : mk d 2 i.val = 2 ^ a.val + 2 ^ b.val
  · rw [if_pos h, if_pos (by rw [maskSub, h, hset]), Int.cast_one]
  · rw [if_neg h, if_neg, Int.cast_zero]
    intro h'
    exact h (maskSet_injOn (mk_lt d 2 i) hlt (h'.symm.trans hset.symm))

/-! ### The Hodge classes of the model, in the exterior power -/

theorem πJ_lt (n : ℕ) (s : Fin (2 * n)) : πJ s.val < 2 * n := by
  change (if s.val % 2 = 0 then s.val + 1 else s.val - 1) < 2 * n
  split_ifs <;> omega

theorem πe_lt (n : ℕ) (s : Fin (2 * n)) : πe s.val < 2 * n := by
  change (if s.val % 2 = 1 then s.val - 1 else s.val) < 2 * n
  split_ifs <;> omega

theorem πf_lt (n : ℕ) (s : Fin (2 * n)) : πf s.val < 2 * n := by
  change (if s.val % 2 = 0 then s.val + 1 else s.val) < 2 * n
  split_ifs <;> omega

/-- The complex structure of `E_iⁿ` on `H¹ = ℚ^{2n}`: `x_j ↦ y_j`, `y_j ↦ −x_j`. -/
noncomputable def complexJ (n : ℕ) : Module.End ℚ (Fin (2 * n) → ℚ) :=
  monomialEnd (fun u ↦ ⟨πJ u.val, πJ_lt n u⟩) (fun u ↦ cJ u.val)

/-- The raising operator of `sl₂` on `ℚ^{2n}`: `y_j ↦ x_j`. -/
noncomputable def raiseE (n : ℕ) : Module.End ℚ (Fin (2 * n) → ℚ) :=
  monomialEnd (fun u ↦ ⟨πe u.val, πe_lt n u⟩) (fun u ↦ ce u.val)

/-- The lowering operator of `sl₂` on `ℚ^{2n}`: `x_j ↦ y_j`. -/
noncomputable def lowerF (n : ℕ) : Module.End ℚ (Fin (2 * n) → ℚ) :=
  monomialEnd (fun u ↦ ⟨πf u.val, πf_lt n u⟩) (fun u ↦ cf u.val)

/-- **`hodgeCM` is the kernel of the derivation of `J` on `⋀ᵏ ℚ^{2n}`**, read in coordinates. -/
theorem maskCoords_mem_hodgeCM_iff {n k N : ℕ} (hd : BitFacts (2 * n))
    (hN : (masks (2 * n) k).length = N) (x : ⋀[ℚ]^k (Fin (2 * n) → ℚ)) :
    maskCoords (2 * n) k N x ∈ hodgeCM n k N ↔ exteriorPower.lieMap k (complexJ n) x = 0 :=
  (lieMap_eq_zero_iff hd hN πJ cJ (πJ_lt n) x).symm

/-- **`hodgeNoCM` is the common kernel of the derivations of `e` and `f` on `⋀ᵏ ℚ^{2n}`**, read in
coordinates. -/
theorem maskCoords_mem_hodgeNoCM_iff {n k N : ℕ} (hd : BitFacts (2 * n))
    (hN : (masks (2 * n) k).length = N) (x : ⋀[ℚ]^k (Fin (2 * n) → ℚ)) :
    maskCoords (2 * n) k N x ∈ hodgeNoCM n k N ↔
      exteriorPower.lieMap k (raiseE n) x = 0 ∧ exteriorPower.lieMap k (lowerF n) x = 0 := by
  change _ ∈ LinearMap.ker _ ⊓ LinearMap.ker _ ↔ _
  rw [Submodule.mem_inf]
  exact and_congr (lieMap_eq_zero_iff hd hN πe ce (πe_lt n) x).symm
    (lieMap_eq_zero_iff hd hN πf cf (πf_lt n) x).symm

end TauTrack.ExteriorBridge
