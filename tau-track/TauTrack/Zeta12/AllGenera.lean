module

public import Mathlib

/-!
# `E_i^a × E_ρ^b` in every codimension: the four rows

ZETA12 task 4. Write `H¹(E_i) ⊗ ℂ = ⟨e⟩ ⊕ ⟨f⟩` with `e` in the `ψ`-line (type `(1,0)`) and `f = F e`
its Frobenius image at an inert prime, and likewise `e′, f′` for `E_ρ`. The Hodge classes of
codimension `k` on `A = E_i^a × E_ρ^b` are spanned by

  `e_R ∧ f_S ∧ e′_U ∧ f′_V`, with `|R| = |S| = r`, `|U| = |V| = u`, `r + u = k`

(the invariants of the Hodge torus `U(1) × U(1)`). At an inert prime `F e = f` and `F f = −p e`
(supersingular, `a_p = 0`). So `F(e_R ∧ f_S) = (−p)^r (−1)^{r²} e_S ∧ f_R = p^r e_S ∧ f_R`, and after
the Tate twist Frobenius **permutes** this basis, swapping `R ↔ S`. At a split prime it acts as the
identity. Hence `Gal(ℚ(ζ₁₂)/ℚ) ≅ (ℤ/2)²` acts on the index set by the two swaps `σ₄` (`R ↔ S`,
for `χ₋₄ = −1`) and `σ₃` (`U ↔ V`, for `χ₋₃ = −1`). `scripts/numerics/zeta12_all_genera.py` checks
this model against exact linear algebra on `Λ^{2k}` for small `a, b, k`.

## What is proved here

The combinatorics of that permutation representation:

* `card_hodgeIdx`: `(a choose r)²` classes in each `(r, r)` block; `card_fixed_swap`: the swap fixes
  `a choose r` of them (`R = S`).
* `fixCount_eq`: the trace of `(ε₄, ε₃)` in codimension `k` is
  `Σ_{r+u=k} N(ε₄, C(a,r)) · N(ε₃, C(b,u))`, with `N(+, n) = n²` and `N(−, n) = n`.
* `trace_rows`: **the trace is `c₁ + ε₄c₄ + ε₃c₃ + ε₄ε₃c₁₂`**, a polynomial in the characters, with
  `c₁ = Σ T₊T₊`, `c₄ = Σ T₋T₊`, `c₃ = Σ T₊T₋`, `c₁₂ = Σ T₋T₋`, `T₊(n) = (n+1 choose 2)`,
  `T₋(n) = (n choose 2)`.
* `burnside_*`: **the averages of the trace over the subgroups fixing `ℚ, ℚ(i), ℚ(√−3), ℚ(√3)` are
  `c₁`, `c₁ + c₄`, `c₁ + c₃`, `c₁ + c₁₂`**: the number of orbits, which is the rank of the
  invariants of a permutation module. Every basis class is a product of the degree-2 classes
  `e_j ∧ f_l`, which are divisor classes, so every Hodge class here is algebraic. `L(H^{2k}(A)/K, s)`
  is a product of Hecke `L`-functions, nonvanishing at the edge `s = k + 1`, so this count is the
  order of its pole there: Tate's conjecture in this case. That reading is not formalised here.
* `rowTwelve_one`: **`c₁₂ = 0` in codimension `1`**: no divisor of any `E_i^a × E_ρ^b` lies on the
  `χ₁₂` row. `rowTwelve_two_two_two`: **in codimension 2 on `(E_i × E_ρ)²` the count is one**.
  Reading (not formalised): the class is the product `D_i · D_ρ` of the anti-invariant divisors
  `D_i = Γ_i − Γ_{−i}` and `D_ρ = Γ_ρ − Γ_ρ̄`, defined over `ℚ(√3)` but over none of
  `ℚ, ℚ(i), ℚ(√−3)`.
* `zeta12_table_codim_one`: in codimension 1 the counts recover the values of `zeta12_table`, all
  five columns; `Table.lean`'s `zeta12_table_eq_rows` matches the two models entry by entry.

Everything here is about the **permutation model** of Frobenius on the Hodge classes described
above: `fixCount`, `trace_rows` and the `burnside_*` counts are theorems about that model; that it
is the Galois action on the cohomology is the input (checked by `zeta12_all_genera.py`).
-/

@[expose] public section

namespace TauTrack.Zeta12

open Finset

/-! ### One CM factor -/

/-- The index set `{(R, S) : |R| = |S| = r}` of the `(r, r)` classes of `E^a`. -/
def hodgeIdx (a r : ℕ) : Finset (Finset (Fin a) × Finset (Fin a)) :=
  (univ.powersetCard r) ×ˢ (univ.powersetCard r)

theorem card_hodgeIdx (a r : ℕ) : (hodgeIdx a r).card = a.choose r ^ 2 := by
  rw [hodgeIdx, card_product, card_powersetCard, card_univ, Fintype.card_fin, sq]

/-- **The swap `R ↔ S` (Frobenius at an inert prime) fixes `a choose r` classes.** -/
theorem card_fixed_swap (a r : ℕ) :
    ((hodgeIdx a r).filter fun x ↦ x.1 = x.2).card = a.choose r := by
  have : (hodgeIdx a r).filter (fun x ↦ x.1 = x.2) = (univ.powersetCard r).diag := by
    ext ⟨R, S⟩
    simp only [hodgeIdx, mem_filter, mem_product, Finset.mem_diag]
    constructor
    · rintro ⟨⟨hR, -⟩, rfl⟩; exact ⟨hR, rfl⟩
    · rintro ⟨hR, rfl⟩; exact ⟨⟨hR, hR⟩, rfl⟩
  rw [this, Finset.diag_card, card_powersetCard, card_univ, Fintype.card_fin]

/-- The number of fixed classes: `n²` for the identity, `n` for the swap. -/
def fixOne (inert : Bool) (n : ℕ) : ℕ := if inert then n else n ^ 2

theorem card_fixed (a r : ℕ) (inert : Bool) :
    ((hodgeIdx a r).filter fun x ↦ inert = false ∨ x.1 = x.2).card = fixOne inert (a.choose r) := by
  cases inert
  · simp [fixOne, card_hodgeIdx]
  · simpa [fixOne] using card_fixed_swap a r

/-! ### Two CM factors: the trace and the four rows -/

/-- The trace of Frobenius of type `(ε₄, ε₃)` on the Hodge classes of codimension `k` of
`E_i^a × E_ρ^b`: the number of fixed basis vectors. -/
def fixCount (a b k : ℕ) (i4 i3 : Bool) : ℕ :=
  ∑ r ∈ range (k + 1),
    ((hodgeIdx a r ×ˢ hodgeIdx b (k - r)).filter fun x ↦
      (i4 = false ∨ x.1.1 = x.1.2) ∧ (i3 = false ∨ x.2.1 = x.2.2)).card

theorem fixCount_eq (a b k : ℕ) (i4 i3 : Bool) :
    fixCount a b k i4 i3 =
      ∑ r ∈ range (k + 1), fixOne i4 (a.choose r) * fixOne i3 (b.choose (k - r)) := by
  refine sum_congr rfl fun r _ ↦ ?_
  rw [filter_product (p := fun x : Finset (Fin a) × Finset (Fin a) ↦ i4 = false ∨ x.1 = x.2)
    (q := fun x : Finset (Fin b) × Finset (Fin b) ↦ i3 = false ∨ x.1 = x.2), card_product,
    card_fixed, card_fixed]

/-- `T₊(n) = n(n+1)/2`: the orbits of the swap on `n²` points. -/
def tPlus (n : ℕ) : ℕ := (n + 1).choose 2

/-- `T₋(n) = n(n−1)/2`: the swapped pairs. -/
def tMinus (n : ℕ) : ℕ := n.choose 2

theorem tPlus_add_tMinus (n : ℕ) : tPlus n + tMinus n = n ^ 2 := by
  rw [tPlus, tMinus, Nat.choose_succ_succ, Nat.choose_one_right]
  have h := Nat.choose_two_right n
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [h]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    nlinarith

theorem tPlus_sub_tMinus (n : ℕ) : (tPlus n : ℤ) - tMinus n = n := by
  rw [tPlus, tMinus, Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

/-- The sign of a character value: `−1` at an inert prime. -/
def sgn (inert : Bool) : ℤ := if inert then -1 else 1

theorem fixOne_eq (inert : Bool) (n : ℕ) :
    (fixOne inert n : ℤ) = tPlus n + sgn inert * tMinus n := by
  cases inert
  · simp only [fixOne, sgn]
    push_cast
    have := tPlus_add_tMinus n
    simp only [one_mul]
    exact_mod_cast this.symm
  · simp only [fixOne, sgn, ↓reduceIte]
    linarith [tPlus_sub_tMinus n]

/-- The coefficient of the trivial row. -/
def rowOne (a b k : ℕ) : ℕ := ∑ r ∈ range (k + 1), tPlus (a.choose r) * tPlus (b.choose (k - r))

/-- The coefficient of the `χ₋₄` row. -/
def rowFour (a b k : ℕ) : ℕ := ∑ r ∈ range (k + 1), tMinus (a.choose r) * tPlus (b.choose (k - r))

/-- The coefficient of the `χ₋₃` row. -/
def rowThree (a b k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), tPlus (a.choose r) * tMinus (b.choose (k - r))

/-- The coefficient of the `χ₁₂ = χ₋₄χ₋₃` row. -/
def rowTwelve (a b k : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), tMinus (a.choose r) * tMinus (b.choose (k - r))

/-- **The trace is a polynomial in the characters**: `c₁ + ε₄c₄ + ε₃c₃ + ε₄ε₃c₁₂`. -/
theorem trace_rows (a b k : ℕ) (i4 i3 : Bool) :
    (fixCount a b k i4 i3 : ℤ) = rowOne a b k + sgn i4 * rowFour a b k + sgn i3 * rowThree a b k +
      sgn i4 * sgn i3 * rowTwelve a b k := by
  rw [fixCount_eq]
  simp only [rowOne, rowFour, rowThree, rowTwelve, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [fixOne_eq, fixOne_eq]
  ring

/-! ### Orbits over the five fields -/

/-- **Over `ℚ`: the average of the trace over `(ℤ/2)²` is `c₁`.** -/
theorem burnside_Q (a b k : ℕ) :
    (fixCount a b k false false + fixCount a b k true false + fixCount a b k false true +
      fixCount a b k true true : ℤ) = 4 * rowOne a b k := by
  rw [trace_rows, trace_rows, trace_rows, trace_rows]
  simp only [sgn]
  norm_num
  ring

/-- **Over `ℚ(i)`** (the subgroup where `χ₋₄ = 1`, acting by `σ₃`): `c₁ + c₄`. -/
theorem burnside_Gauss (a b k : ℕ) :
    (fixCount a b k false false + fixCount a b k false true : ℤ) =
      2 * (rowOne a b k + rowFour a b k) := by
  rw [trace_rows, trace_rows]
  simp only [sgn]
  norm_num
  ring

/-- **Over `ℚ(√−3)`** (the subgroup where `χ₋₃ = 1`, acting by `σ₄`): `c₁ + c₃`. -/
theorem burnside_Eis (a b k : ℕ) :
    (fixCount a b k false false + fixCount a b k true false : ℤ) =
      2 * (rowOne a b k + rowThree a b k) := by
  rw [trace_rows, trace_rows]
  simp only [sgn]
  norm_num
  ring

/-- **Over `ℚ(√3)`** (acting by `σ₄σ₃`): `c₁ + c₁₂`. -/
theorem burnside_Sqrt3 (a b k : ℕ) :
    (fixCount a b k false false + fixCount a b k true true : ℤ) =
      2 * (rowOne a b k + rowTwelve a b k) := by
  rw [trace_rows, trace_rows]
  simp only [sgn]
  norm_num
  ring

/-- **Over `ℚ(ζ₁₂)`**: every class, `c₁ + c₄ + c₃ + c₁₂`. -/
theorem burnside_Zeta12 (a b k : ℕ) :
    (fixCount a b k false false : ℤ) =
      rowOne a b k + rowFour a b k + rowThree a b k + rowTwelve a b k := by
  rw [trace_rows]
  simp only [sgn]
  norm_num

/-! ### The `χ₁₂` row -/

/-- **No divisor lies on the `χ₁₂` row**, for any `E_i^a × E_ρ^b` (in the permutation model). -/
theorem rowTwelve_one (a b : ℕ) : rowTwelve a b 1 = 0 := by
  simp [rowTwelve, sum_range_succ, tMinus]

/-- **One basis class of codimension 2 on `(E_i × E_ρ)²` lies on the `χ₁₂` row** in the permutation
model (reading: `D_i · D_ρ`). -/
theorem rowTwelve_two_two_two : rowTwelve 2 2 2 = 1 := by decide

/-- The full codimension-2 row decomposition of `(E_i × E_ρ)²`: `18 = 11 + 3 + 3 + 1`. -/
theorem rows_two_two_two :
    rowOne 2 2 2 = 11 ∧ rowFour 2 2 2 = 3 ∧ rowThree 2 2 2 = 3 ∧ rowTwelve 2 2 2 = 1 := by
  decide

/-- The count over `ℚ, ℚ(i), ℚ(√−3), ℚ(√3), ℚ(ζ₁₂)`: the rows whose character is trivial on
`Gal(ℚ(ζ₁₂)/K)`. -/
def rowColumns (a b k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (rowOne a b k, rowOne a b k + rowFour a b k, rowOne a b k + rowThree a b k,
    rowOne a b k + rowTwelve a b k, rowOne a b k + rowFour a b k + rowThree a b k + rowTwelve a b k)

/-- In codimension 1 the rows recover `zeta12_table`: over `ℚ, ℚ(i), ℚ(√−3), ℚ(√3), ℚ(ζ₁₂)` the
counts are `3,4,3,3,4` for `E_i²`, `3,3,4,3,4` for `E_ρ²`, `2` for `E_i × E_ρ` and `6,7,7,6,8` for
`(E_i × E_ρ)²`. -/
theorem zeta12_table_codim_one :
    rowColumns 2 0 1 = (3, 4, 3, 3, 4) ∧ rowColumns 0 2 1 = (3, 3, 4, 3, 4) ∧
      rowColumns 1 1 1 = (2, 2, 2, 2, 2) ∧ rowColumns 2 2 1 = (6, 7, 7, 6, 8) := by
  decide

end TauTrack.Zeta12
