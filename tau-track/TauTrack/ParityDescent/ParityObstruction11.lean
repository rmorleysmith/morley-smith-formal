module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The parity obstruction for the 2-descent of 11a3

Let `β` be a root of `X³ − 2X² + 2` and `η = 1 − β`, a unit of norm 1. For `s = U + Vβ + Wβ²`,

`(1 − β)·s² = iii − ii·β − i·β²`, with

* `i   = V² + 2UV + 2UW + 4VW + 2W²`,
* `ii  = U² − 2UV − 4VW − 2W²`,
* `iii = U² + 2V² + 4W² + 4UW + 4VW`.

So "`x − β/2 = η·s²` for a rational `x`" says `i = 0` and `ii = 1/2`, and "`1 = η·s²`" says
`i = 0`, `ii = 0`, `iii = 1`. Neither system has a rational solution:

* `no_rat_point`: `i = 0`, `ii = 2` has no rational solution (after scaling `s` by 2);
* `no_rat_one`: `i = 0`, `ii = 0`, `iii = 1` has no rational solution.

Both are infinite descents at 2: in integers `(a, b, c, d)` with a common denominator `d`, the
equations modulo 4 force `a`, `b`, `c`, `d` all even. No completion of `ℚ` is used; the local
image at 2 of the construction sheet CS-R1 is replaced by these two lemmas.

S52 step 1 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

namespace TauTrack.ParityDescent

/-- Modulo 4, the equations of a point force every coordinate to be even. -/
theorem even_of_point_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 4, the equations of the trivial class force every coordinate to be even. -/
theorem even_of_one_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- `2a ≡ 0 (mod 4)` means `a` is even. -/
private theorem exists_eq_two_mul {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    ∃ a' : ℤ, a = 2 * a' := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

/-- **The descent for a point.** In integers, `i = 0` and `ii = 2d²` force `d = 0`. -/
theorem int_point_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at e1 e2
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_point_mod_four _ _ _ _ e1 e2
    obtain ⟨a', rfl⟩ := exists_eq_two_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_)
    · linarith
    · linarith

/-- **The descent for the trivial class.** In integers, `i = 0`, `ii = 0` and `iii = d²` force
`d = 0`. -/
theorem int_one_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c = d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2 h3
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    have e3 := congrArg (Int.cast : ℤ → ZMod 4) h3
    push_cast at e1 e2 e3
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_one_mod_four _ _ _ _ e1 e2 e3
    obtain ⟨a', rfl⟩ := exists_eq_two_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_ ?_)
    · linarith
    · linarith
    · linarith

/-- Three rationals over a common non-zero integer denominator. -/
theorem exists_common_denominator (U V W : ℚ) : ∃ a b c d : ℤ, d ≠ 0 ∧
    (a : ℚ) = U * d ∧ (b : ℚ) = V * d ∧ (c : ℚ) = W * d := by
  refine ⟨U.num * V.den * W.den, V.num * U.den * W.den, W.num * U.den * V.den,
    U.den * V.den * W.den, ?_, ?_, ?_, ?_⟩
  · have hU := U.den_pos
    have hV := V.den_pos
    have hW := W.den_pos
    positivity
  · push_cast
    linear_combination -(V.den : ℚ) * W.den * Rat.mul_den_eq_num U
  · push_cast
    linear_combination -(U.den : ℚ) * W.den * Rat.mul_den_eq_num V
  · push_cast
    linear_combination -(U.den : ℚ) * V.den * Rat.mul_den_eq_num W

/-- **No rational point has class `η`**: the system `i = 0`, `ii = 2` has no rational solution. -/
theorem no_rat_point (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 2) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_point_descent _ a b c d rfl ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((2 * d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this

/-- **`η` is not a square**: the system `i = 0`, `ii = 0`, `iii = 1` has no rational solution. -/
theorem no_rat_one (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 0)
    (h3 : U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W = 1) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_one_descent _ a b c d rfl ?_ ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this
  · have : ((a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c : ℤ) : ℚ) = ((d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h3
    exact_mod_cast this

/-! ### The same obstruction over a field with a valuation ring that reduces modulo 4

For the local condition at 2 the unknowns lie in `ℚ₂`. The descent becomes one step: scale the four
unknowns by the one of largest valuation, so that all are integral and one is `1`; reduce modulo 4;
the equations force every reduction to be even, and `1` is not. -/

section ValuationSubring

variable {L : Type*} [Field L] (O : ValuationSubring L)

/-- Four elements, not all zero, can be divided by one of them so that all become integral and one
becomes `1`. -/
theorem exists_scaling (U V W D : L) (hD : D ≠ 0) : ∃ t : L,
    U * t ∈ O ∧ V * t ∈ O ∧ W * t ∈ O ∧ D * t ∈ O ∧
      (U * t = 1 ∨ V * t = 1 ∨ W * t = 1 ∨ D * t = 1) := by
  have max2 : ∀ x y : L, ∃ m : L, (m = x ∨ m = y) ∧ O.valuation x ≤ O.valuation m ∧
      O.valuation y ≤ O.valuation m := by
    intro x y
    rcases le_total (O.valuation x) (O.valuation y) with h | h
    · exact ⟨y, Or.inr rfl, h, le_rfl⟩
    · exact ⟨x, Or.inl rfl, le_rfl, h⟩
  obtain ⟨m₁, hm₁, h1U, h1V⟩ := max2 U V
  obtain ⟨m₂, hm₂, h2W, h2D⟩ := max2 W D
  obtain ⟨m, hm, hm1, hm2⟩ := max2 m₁ m₂
  have hU := h1U.trans hm1
  have hV := h1V.trans hm1
  have hW := h2W.trans hm2
  have hDm := h2D.trans hm2
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [map_zero] at hDm
    exact hD ((map_eq_zero _).mp (le_antisymm hDm zero_le))
  have hpos : 0 < O.valuation m := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hm0)
  have mem : ∀ x : L, O.valuation x ≤ O.valuation m → x * m⁻¹ ∈ O := by
    intro x hx
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, mul_inv_le_iff₀ hpos, one_mul]
    exact hx
  refine ⟨m⁻¹, mem U hU, mem V hV, mem W hW, mem D hDm, ?_⟩
  have hone : m * m⁻¹ = 1 := mul_inv_cancel₀ hm0
  rcases hm with rfl | rfl
  · rcases hm₁ with rfl | rfl
    · exact Or.inl hone
    · exact Or.inr (Or.inl hone)
  · rcases hm₂ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl hone))
    · exact Or.inr (Or.inr (Or.inr hone))

variable (ρ : O →+* ZMod 4)

include ρ

/-- **No point with class `η` over a field whose valuation ring reduces modulo 4**: the system
`i = 0`, `ii = 2D²` with `D ≠ 0` has no solution. -/
theorem no_point_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 2 * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (V * t) ^ 2 + 2 * (U * t) * (V * t) + 2 * (U * t) * (W * t) + 4 * (V * t) * (W * t) +
      2 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * d ^ 2 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 - 2 * (U * t) * (V * t) - 4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 =
      2 * (D * t) ^ 2
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point_mod_four _ _ _ _ E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

/-- **`η` is not a square over a field whose valuation ring reduces modulo 4**: the system `i = 0`,
`ii = 0`, `iii = D²` with `D ≠ 0` has no solution. -/
theorem no_one_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 0)
    (h3 : U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W = D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (V * t) ^ 2 + 2 * (U * t) * (V * t) + 2 * (U * t) * (W * t) + 4 * (V * t) * (W * t) +
      2 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 - 2 * (U * t) * (V * t) - 4 * (V * t) * (W * t) - 2 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have e3 : a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c = d ^ 2 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 + 2 * (V * t) ^ 2 + 4 * (W * t) ^ 2 + 4 * (U * t) * (W * t) +
      4 * (V * t) * (W * t) = (D * t) ^ 2
    linear_combination t ^ 2 * h3
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  have E3 := congrArg ρ e3
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E1 E2 E3
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_one_mod_four _ _ _ _ E1 E2 E3
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

/-- **The cubic `β³ − 2β² + 2` has no root** in a field whose valuation ring reduces modulo 4 (and
in which `2 ≠ 0`): if `β` is integral, reduce the equation; if not, reduce the equation of `β⁻¹`. -/
theorem cubic44_ne_zero_of_valuationSubring (h2 : (2 : L) ≠ 0) (β : L) :
    β ^ 3 - 2 * β ^ 2 + 2 ≠ 0 := by
  intro h
  have key1 : ∀ z : ZMod 4, z ^ 3 - 2 * z ^ 2 + 2 ≠ 0 := by decide
  have key2 : ∀ z : ZMod 4, 1 - 2 * z + 2 * z ^ 3 ≠ 0 := by decide
  rcases O.mem_or_inv_mem β with hβ | hβ
  · let b : O := ⟨β, hβ⟩
    have e : b ^ 3 - 2 * b ^ 2 + 2 = 0 := by
      apply Subtype.ext
      push_cast
      exact h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E
    exact key1 _ E
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      apply h2
      linear_combination h
    let g : O := ⟨β⁻¹, hβ⟩
    have e : 1 - 2 * g + 2 * g ^ 3 = 0 := by
      apply Subtype.ext
      push_cast
      change 1 - 2 * β⁻¹ + 2 * β⁻¹ ^ 3 = 0
      field_simp
      linear_combination h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one] at E
    exact key2 _ E

end ValuationSubring

end TauTrack.ParityDescent
