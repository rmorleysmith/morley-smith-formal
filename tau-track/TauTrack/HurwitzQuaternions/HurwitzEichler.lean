module

public import TauTrack.HurwitzQuaternions.HurwitzCount
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
public import Mathlib.Tactic

/-!
# Eichler's count of optimal embeddings into the Hurwitz order (S73 route B, B7)

For `D < 0` a fundamental discriminant, `O_D` Tau Ceti's quadratic order and `𝒪` the Hurwitz
order:

* `card_classGroup`: `#Pic(O_D) = #(primitive reduced forms of discriminant D)` (Tau Ceti's
  `nat_card_pic`).
* `hurwitzClassNumber_of_fundamental`: for `D = −n` fundamental, `H(n) = 2h(D)/w(D)`: only the
  term `g = 1` of `H(n) = Σ_{g² ∣ n} 2h(−n/g²)/w(−n/g²)` survives, since `−n/g²` is not a
  discriminant for `g > 1`.
* `card_embClass`: `#(Emb/𝒪ˣ) = #(Pic-orbits) · h(D)` (`card_embClass_eq`, with freeness from
  the centraliser of `φ(K)`).
* **`card_emb_eq`**: given one optimal embedding,
  `#Emb(O_D, 𝒪) = 12 (1 − χ₈(D)) H(|D|)`, combining B5 (`card_orbits`), B6 (`card_emb_mul_w`)
  and the class number above.
* `card_emb_eq_of_split`: for `D ≡ 1 (mod 8)` both sides vanish.

Classical: Eichler (1955), *Zur Zahlentheorie der Quaternionen-Algebren*; Vignéras (1980,
Ch. III §5, Thm 5.11); the Hurwitz-order case is Gauss's three-squares count in Venkov's
quaternionic form (Venkov 1929). No novelty is claimed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Quaternion Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.HurwitzQuaternions.HurwitzEichler

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.QuaternionOrders TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
  TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzOrbits
  TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic TauTrack.HurwitzQuaternions.HurwitzCount TauCeti.QuadraticOrder
  TauCeti.BinaryQuadraticForm

/-! ## Class numbers -/

section ClassNumber

/-- **`H(n) = 2h/w` at a fundamental discriminant `−n`**: the terms `g > 1` of Tau Ceti's
`hurwitzClassNumber_eq_sum_card_primitiveReducedForms` vanish. -/
theorem hurwitzClassNumber_of_fundamental {n : ℕ} (hn : n ≠ 0)
    (hfund : Int.IsFundamentalDiscr (-n)) :
    TauCeti.hurwitzClassNumber n = 2 * (TauCeti.primitiveReducedForms n).card /
      (if n = 3 then 6 else if n = 4 then 4 else 2 : ℚ) := by
  rw [TauCeti.hurwitzClassNumber_eq_sum_card_primitiveReducedForms hn, Finset.sum_eq_single 1]
  · simp
  · intro g hg hg1
    obtain ⟨-, m, hm⟩ := Finset.mem_filter.mp hg
    have hg0 : 0 < g ^ 2 := by
      rcases Nat.eq_zero_or_pos g with rfl | h
      · simp at hm
        exact (hn hm).elim
      · positivity
    have hempty : TauCeti.primitiveReducedForms (n / g ^ 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      rw [hm, Nat.mul_div_cancel_left _ hg0] at hf
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hn (by simpa using hm)
      obtain ⟨hd, -, -⟩ := (TauCeti.mem_primitiveReducedForms hm0).1 hf
      have h4 := f.discrim_emod_four_eq_zero_or_one
      rw [hd] at h4
      exact hg1 (hfund.eq_one_of_eq_sq_mul (m := g) (e := -m) (by rw [hm]; push_cast; ring) h4)
    rw [hempty]
    simp
  · intro h1
    exact (h1 (Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn, by simp⟩)).elim

variable (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

instance finite_classGroup : Finite (ClassGroup (toSubalgebra D hD)) := by
  rw [← numberFieldOrder_toSubalgebra D hD]
  exact (inferInstance : Finite (TauCeti.GlobalNumberFields.Pic (numberFieldOrder D hD)))

/-- **`#Pic(O_D)` counts primitive reduced forms** (Tau Ceti's `nat_card_pic`). -/
theorem card_classGroup (hD0 : D < 0) :
    Nat.card (ClassGroup (toSubalgebra D hD)) = (TauCeti.primitiveReducedForms D.natAbs).card := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = -n := ⟨D.natAbs, by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [Int.natAbs_neg, Int.natAbs_natCast, ← numberFieldOrder_toSubalgebra]
  exact nat_card_pic n hD

end ClassNumber

/-! ## Eichler's formula -/

section Eichler

variable (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

/-- **Classes = orbits × class number** for the Hurwitz order. -/
theorem card_embClass (hD0 : D < 0) :
    Nat.card (EmbClass (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) =
      Nat.card (Orbits D hD) * Nat.card (ClassGroup (toSubalgebra D hD)) := by
  have := finite_emb D hD hD0
  exact card_embClass_eq fun φ b hb => centraliser_quadratic hD0 φ.1 b hb

/-- **Eichler's formula for the Hurwitz order (B7)**: given one optimal embedding `O_D → 𝒪`
(`D < 0` fundamental), `#Emb(O_D, 𝒪) = 12 (1 − χ₈(D)) H(|D|)`. -/
theorem card_emb_eq (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) :
    (Nat.card (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) : ℚ) =
      12 * ((1 - ZMod.χ₈ D : ℤ) : ℚ) * TauCeti.hurwitzClassNumber D.natAbs := by
  have hB6 := card_emb_mul_w D hD hD0
  have hB7 := card_embClass D hD hD0
  have hB5 := card_orbits D hD hD0 hfund φ
  have hh := card_classGroup D hD hD0
  generalize Nat.card (ClassGroup (toSubalgebra D hD)) = h at hB7 hh
  generalize Nat.card (Orbits D hD) = O at hB7 hB5
  generalize Nat.card (EmbClass (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) = C
    at hB6 hB7
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = -n := ⟨D.natAbs, by omega⟩
  have hn : n ≠ 0 := by omega
  rw [Int.natAbs_neg, Int.natAbs_natCast] at hh ⊢
  rw [hurwitzClassNumber_of_fundamental hn hfund, ← hB5, ← hh]
  set E := Nat.card (Emb (toSubalgebra (-(n : ℤ)) hD) (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0)
    hurwitz)
  set w : ℕ := if n = 3 then 6 else if n = 4 then 4 else 2 with hw
  have hw1 : (if -(n : ℤ) = -3 then 6 else if -(n : ℤ) = -4 then 4 else 2) = w := by
    rw [hw]
    split_ifs <;> omega
  have hw2 : (if n = 3 then 6 else if n = 4 then 4 else 2 : ℚ) = (w : ℚ) := by
    rw [hw]
    split_ifs <;> norm_num
  have hw0 : (w : ℚ) ≠ 0 := by
    rw [hw]
    split_ifs <;> norm_num
  rw [hw1, hB7] at hB6
  have key : (E : ℚ) * w = O * h * 24 := by
    exact_mod_cast hB6
  rw [hw2]
  push_cast
  calc (E : ℚ) = E * w / w := by field_simp
    _ = _ := by rw [key]; ring

/-- **Eichler's formula when `2` splits**: for `D ≡ 1 (mod 8)` there are no optimal embeddings
and `1 − χ₈(D) = 0`. -/
theorem card_emb_eq_of_split (hD0 : D < 0) (h8 : D % 8 = 1) :
    (Nat.card (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) : ℚ) =
      12 * ((1 - ZMod.χ₈ D : ℤ) : ℚ) * TauCeti.hurwitzClassNumber D.natAbs := by
  have := isEmpty_emb_split D hD hD0 h8
  rw [Nat.card_of_isEmpty, ZMod.χ₈_int_eq_if_mod_eight]
  split_ifs <;> first | (exfalso; omega) | simp

end Eichler

end TauTrack.HurwitzQuaternions.HurwitzEichler
