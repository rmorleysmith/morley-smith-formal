module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-!
# Pham's simplicial join, Fermat quartic Hodge counts, and K3 Frobenius traces

Implementation module for `FermatSimplices.Challenge`.
-/

@[expose] public section

namespace MorleySmithFormal.FermatSimplices

def quarticChars (m w : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun a => (∑ i : Fin m, ((a i).val + 1)) = 4 * w)

private def weightedCount : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s =>
    ∑ x : Fin 3, if x.val + 1 ≤ s then weightedCount m (s - (x.val + 1)) else 0

private lemma card_filter_sum_eq_weightedCount (m s : ℕ) :
    (Finset.univ.filter (fun a : Fin m → Fin 3 => (∑ i : Fin m, ((a i).val + 1)) = s)).card =
      weightedCount m s := by
  induction m generalizing s with
  | zero =>
    by_cases hs : s = 0
    · subst hs
      simp [weightedCount]
    · simp [weightedCount, hs, Ne.symm hs]
  | succ m ih =>
    let e : (Fin (m + 1) → Fin 3) ≃ Fin 3 × (Fin m → Fin 3) :=
      { toFun := fun a => (a 0, fun i => a i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun a => by
          ext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
        right_inv := fun p => by
          rcases p with ⟨x, b⟩
          ext <;> rfl }
    have h1 : (Finset.univ.filter (fun a : Fin (m + 1) → Fin 3 =>
        (∑ i : Fin (m + 1), ((a i).val + 1)) = s)).card =
        (Finset.univ.filter (fun p : Fin 3 × (Fin m → Fin 3) =>
          (p.1.val + 1) + (∑ i : Fin m, ((p.2 i).val + 1)) = s)).card :=
      Finset.card_equiv e fun a => by simp [e, Fin.sum_univ_succ]
    rw [h1]
    have hsplit :
        (Finset.univ.filter (fun p : Fin 3 × (Fin m → Fin 3) =>
          (p.1.val + 1) + (∑ i : Fin m, ((p.2 i).val + 1)) = s)).card =
        ∑ x : Fin 3, (Finset.univ.filter (fun b : Fin m → Fin 3 =>
          (x.val + 1) + (∑ i : Fin m, ((b i).val + 1)) = s)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 3 × (Fin m → Fin 3) => p.1)
        (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hp1, hp2⟩
        rw [hp2] at hp1
        exact hp1
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(x, b), by simp [hb], rfl⟩
    rw [hsplit]
    dsimp [weightedCount]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hle : x.val + 1 ≤ s
    · simp only [hle, ↓reduceIte]
      rw [← ih (s - (x.val + 1))]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp only [hle, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        forall_true_left]
      intro b
      omega

theorem pham_join_alt_sum (d : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * d ^ k) = (1 - d) ^ m := by
  have h := add_pow (-d) (1 : ℤ) m
  rw [neg_add_eq_sub] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
  ring

theorem pham_quartic_surface_counts :
    Nat.choose 3 1 * 4 ^ 1 = 12 ∧ Nat.choose 3 2 * 4 ^ 2 = 48 ∧ Nat.choose 3 3 * 4 ^ 3 = 64 ∧
      (12 - 48 + 64 : ℤ) - 1 = (4 - 1) ^ 3 := by
  decide

theorem fermat_quartic_surface_hodge :
    (quarticChars 4 1).card = 1 ∧ (quarticChars 4 2).card = 19 ∧
      (quarticChars 4 3).card = 1 := by
  simp only [quarticChars, card_filter_sum_eq_weightedCount]
  decide

theorem fermat_quartic_fourfold_hodge :
    (quarticChars 6 2).card = 21 ∧ (quarticChars 6 3).card = 141 ∧
      (quarticChars 6 4).card = 21 := by
  simp only [quarticChars, card_filter_sum_eq_weightedCount]
  decide

theorem fermat_k3_ns_trace (c8 cm8 : ℤ) (h8 : c8 = 1 ∨ c8 = -1) (hm8 : cm8 = 1 ∨ cm8 = -1) :
    let h := 5 + 3 * (c8 * cm8) + 6 * (c8 + cm8)
    h = 20 ∨ h = 2 ∨ h = -4 := by
  rcases h8 with rfl | rfl <;> rcases hm8 with rfl | rfl <;> decide

end MorleySmithFormal.FermatSimplices
