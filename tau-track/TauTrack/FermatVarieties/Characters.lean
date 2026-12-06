module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The characters of a Fermat hypersurface

The group `μ_d^m / μ_d` acts on the Fermat hypersurface `x₁^d + ⋯ + x_m^d = 0` in `ℙ^{m−1}` by
scaling the coordinates. Its characters `a = (a₁, …, a_m) ∈ (ℤ/d)^m` with every `aᵢ ≠ 0` and
`∑ aᵢ = 0` index the primitive middle cohomology, one dimension each (Weil 1949, Shioda; `[memory]`
for the attribution, `scripts/numerics/s42_evidence.py` part D for the counts). Writing each `aᵢ`
as an integer in `{1, …, d − 1}`, the **level** `⟨a⟩ = (∑ aᵢ)/d` is an integer in `{1, …, m − 1}` and
fixes the Hodge type of the eigenline: `H^{p,q}` with `q = ⟨a⟩ − 1`, `p + q = m − 2` (in one of the two
standard conventions).

* `fermatChars d m`, `charLevel a`.
* `dvd_sum_val`: `d ∣ ∑ aᵢ` (as integers in `{1, …, d − 1}`), so `⟨a⟩` is exact.
* `one_le_charLevel`, `charLevel_lt`: `1 ≤ ⟨a⟩ ≤ m − 1`.
* `neg_mem_fermatChars`, `charLevel_neg`: **`⟨−a⟩ = m − ⟨a⟩`**. Complex conjugation sends the
  eigenline of `a` to that of `−a`, so this is the Hodge symmetry `H^{p,q} ↔ H^{q,p}`.
* `unitAct_mem_fermatChars`: the Galois group `(ℤ/d)ˣ` of `ℚ(μ_d)` acts on the characters by
  `a ↦ ua`.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

open Finset

variable {d m : ℕ} [NeZero d]

/-- **The characters of a Fermat hypersurface**: `a ∈ (ℤ/d)^m`, all `aᵢ ≠ 0`, `∑ aᵢ = 0`. -/
def fermatChars (d m : ℕ) [NeZero d] : Finset (Fin m → ZMod d) :=
  univ.filter fun a => (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0

/-- **The level** `⟨a⟩ = (∑ aᵢ)/d`, with `aᵢ ∈ {1, …, d − 1}`. -/
def charLevel (a : Fin m → ZMod d) : ℕ := (∑ i, (a i).val) / d

theorem mem_fermatChars {a : Fin m → ZMod d} :
    a ∈ fermatChars d m ↔ (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0 := by
  simp [fermatChars]

theorem dvd_sum_val {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) : d ∣ ∑ i, (a i).val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]
  exact (mem_fermatChars.mp ha).2

theorem val_pos_of_mem {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) (i : Fin m) :
    0 < (a i).val :=
  Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ((mem_fermatChars.mp ha).1 i))

/-- `1 ≤ ⟨a⟩` when `m ≥ 1`. -/
theorem one_le_charLevel {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) (hm : 0 < m) :
    1 ≤ charLevel a := by
  obtain ⟨k, hk⟩ := dvd_sum_val ha
  have hpos : 0 < ∑ i, (a i).val :=
    Finset.sum_pos (fun i _ ↦ val_pos_of_mem ha i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [charLevel, hk, Nat.mul_div_cancel_left _ hd]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [hk, h0, mul_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact h0

/-- `⟨a⟩ < m`. -/
theorem charLevel_lt {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) (hm : 0 < m) :
    charLevel a < m := by
  obtain ⟨k, hk⟩ := dvd_sum_val ha
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlt : ∑ i, (a i).val < ∑ _i : Fin m, d :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, mem_univ _⟩ fun i _ ↦ ZMod.val_lt (a i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hk] at hlt
  rw [charLevel, hk, Nat.mul_div_cancel_left _ hd]
  nlinarith

theorem neg_mem_fermatChars {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) :
    -a ∈ fermatChars d m := by
  obtain ⟨h1, h2⟩ := mem_fermatChars.mp ha
  refine mem_fermatChars.mpr ⟨fun i ↦ neg_ne_zero.mpr (h1 i), ?_⟩
  simp only [Pi.neg_apply, sum_neg_distrib, h2, neg_zero]

/-- **Conjugation reverses the level**: `⟨−a⟩ = m − ⟨a⟩`, the Hodge symmetry `H^{p,q} ↔ H^{q,p}`. -/
theorem charLevel_neg {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) :
    charLevel (-a) = m - charLevel a := by
  obtain ⟨k, hk⟩ := dvd_sum_val ha
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hterm (i : Fin m) : (-a i).val + (a i).val = d := by
    have : NeZero (a i) := ⟨(mem_fermatChars.mp ha).1 i⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.sub_add_cancel (ZMod.val_lt (a i)).le]
  have hsum : ∑ i, (-a i).val + d * k = d * m := by
    rw [← hk, ← sum_add_distrib, sum_congr rfl fun i _ ↦ hterm i, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hneg : ∑ i, ((-a) i).val = d * (m - k) := by
    simp only [Pi.neg_apply]
    rw [Nat.mul_sub]
    omega
  rw [charLevel, hneg, Nat.mul_div_cancel_left _ hd, charLevel, hk, Nat.mul_div_cancel_left _ hd]

/-- The action of `u ∈ (ℤ/d)ˣ`, the Galois group of `ℚ(μ_d)`, on characters. -/
def unitAct (u : (ZMod d)ˣ) (a : Fin m → ZMod d) : Fin m → ZMod d := fun i ↦ (u : ZMod d) * a i

theorem unitAct_mem_fermatChars (u : (ZMod d)ˣ) {a : Fin m → ZMod d} (ha : a ∈ fermatChars d m) :
    unitAct u a ∈ fermatChars d m := by
  obtain ⟨h1, h2⟩ := mem_fermatChars.mp ha
  refine mem_fermatChars.mpr ⟨fun i ↦ ?_, ?_⟩
  · exact (Units.mul_right_eq_zero u).not.mpr (h1 i)
  · change ∑ i, (u : ZMod d) * a i = 0
    rw [← mul_sum, h2, mul_zero]

end TauTrack.FermatVarieties
