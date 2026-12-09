module

public import TauTrack.Zeta12.OddRows

/-!
# Forced central zeros of `E_i^a × E_ρ^b`: the Beilinson–Bloch count in every genus

S68 (`docs/S68-BEILINSON-BLOCH.md`). Odd cohomology `H^n(E_i^a × E_ρ^b)` over `ℚ` is spanned by
the blocks `e_R ∧ f_S ∧ e′_U ∧ f′_V`, `|R| = r, |S| = s, |U| = u, |V| = v`, `r + s + u + v = n`,
`C(a,r)·C(a,s)·C(b,u)·C(b,v)` classes each (`OddRows`). Grouping a block with its swaps gives
three kinds of Galois piece (`j = r − s`, `l = u − v`):

* **mixed**, `s < r`, `v < u`: the Rankin–Selberg form `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}`, dimension 4, the
  same on every row of `ℚ(ζ₁₂)`;
* **`E_i`-single**, `s < r`, `u = v`: `f_{ψ_i^j} ⊗ χ`, where `χ` is a character of the diagonal
  `E_ρ`-block (trivial or `χ₋₃`; the sign does not see it);
* **`E_ρ`-single**, `r = s`, `v < u`: `f_{ψ_ρ^l} ⊗ χ`, where the diagonal `E_i`-block contributes
  `T₊(C(a,r))` trivial and `T₋(C(a,r))` `χ₋₄` characters (`AllGenera`), and the sign does see
  `χ₋₄`.

## Inputs (not formalised here)

The root numbers. In `docs/S68-BEILINSON-BLOCH.md` §1–§2 they are derived from Tate's local
constants and checked exactly (single pieces, `j ≤ 29`) or numerically (mixed pieces, ten cases).
Here they enter only as definitions:

* `bbSignI`, `bbSignRho`: defined **by Tate's recursion** (`ψ^{|μ_K|}` is unramified: one step of
  `4`, resp. `6`, in `j` multiplies the sign by `−1`, resp. by `−1` iff `3 ∣ j`) from the base
  cases `j = 1, 3` (`E_i`) and `j = 1, 3, 5` (`E_ρ`), which come from exact Atkin–Lehner
  eigenvalues. The **closed periodic laws** are then theorems: `bbSignI_eq`, `bbSignRho_eq`.
* `bbSignMixed`: the closed formula of §2 (coprime conductors). **Derived** in
  `MixedSignLocal.lean` (`rootNumberLocal_eq_bbSignMixed`) from the local constants of `GL₂`
  and the conductors of `ψ^j`, which are computed there. The local-constant properties remain
  classical inputs. It is also checked numerically for every pair with `j + l ≤ 9`
  (`scripts/numerics/zeta12_forced_zeros.py --signs`). `H³` uses `(1,2), (2,1)`; `H⁵` adds
  `(1,4), (4,1), (2,3), (3,2)`; `ForcedTotal`'s closed formula uses every pair.

So every count below is a theorem about these definitions, unconditional as combinatorics; that it
counts root numbers `−1` is the input above, and that the zeros come from cycles is the conjecture.

## Results

* `bbSignI_eq`: `w(ψ_i^j ⊗ χ) = +1 ⟺ j ≡ 1, 3 (mod 8)`; `bbSignRho_eq`: rows `1, χ₋₃`:
  `j ≡ 1, 3, 7 (mod 12)`, rows `χ₋₄, χ₁₂`: `j ≡ 1, 7, 9 (mod 12)`; `bbSignRho_rows`: the rows differ
  exactly when `3 ∣ j`.
* `forcedZeros a b n t4`: the number of pieces of `H^n(E_i^a × E_ρ^b) ⊗ χ` with root number `−1`,
  for the row `χ` (`t4` = whether `χ` contains `χ₋₄`). Beilinson–Bloch predicts
  `rank CH^{(n+1)/2}(E_i^a × E_ρ^b / K)_hom ≥ Σ_{rows of K} forcedZeros`.
* **`forcedZeros_three`**: in `H³` over `ℚ`, **`a·C(b,2) + C(a,2)·b`** for every `a, b`: one
  for each copy of `E_i × E_ρ²` and of `E_i² × E_ρ` inside `E_i^a × E_ρ^b`.
* **`forcedZeros_three_four`**: on the `χ₋₄` row, `a·C(b,2) + C(a,2)·b + C(b,3)`. So over `ℚ(i)`,
  `E_ρ³` has exactly one forced zero in `H³`: Schoen's case, `η(3z)⁸ ⊗ χ₋₄`.
* **`forcedZeros_five`**: in `H⁵` over `ℚ`, `C(a,5) + C(b,5) + 2C(a,2)C(b,3) + ab·C(b,3) +
  ab·C(a,3) + (a+b)C(a,2)C(b,2) + a·C(b,4) + b·C(a,4)` for every `a, b`.
* `card_blocks_sum`: the blocks have `C(2a + 2b, n)` classes in all (the Betti number), and
  `blocks_split` (odd `n`): **`C(2a+2b, n) = 4·#mixed + 2·#E_i-single + 2·#E_ρ-single`**, so the
  three kinds of piece exhaust odd cohomology.
-/

@[expose] public section

namespace TauTrack.Zeta12

open Finset

/-! ### The signs: Tate's recursion and the closed laws -/

/-- The root number of `ψ_i^{2m+1} ⊗ χ` (every row), by Tate's recursion `j ↦ j + 4`. -/
def bbSignIm : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | m + 2 => -bbSignIm m

/-- The root number of `ψ_ρ^{2m+1} ⊗ χ`; `t4` says whether the row contains `χ₋₄`. Tate's
recursion `j ↦ j + 6` flips the sign exactly when `3 ∣ j`. -/
def bbSignRhom (t4 : Bool) : ℕ → ℤ
  | 0 => 1
  | 1 => if t4 then -1 else 1
  | 2 => -1
  | m + 3 => if (2 * m + 1) % 3 = 0 then -bbSignRhom t4 m else bbSignRhom t4 m

/-- `w(f_{ψ_i^j} ⊗ χ)` for odd `j`. -/
def bbSignI (j : ℕ) : ℤ := bbSignIm (j / 2)

/-- `w(f_{ψ_ρ^j} ⊗ χ)` for odd `j`. -/
def bbSignRho (t4 : Bool) (j : ℕ) : ℤ := bbSignRhom t4 (j / 2)

theorem bbSignIm_eq (m : ℕ) :
    bbSignIm m = if (2 * m + 1) % 8 = 1 ∨ (2 * m + 1) % 8 = 3 then 1 else -1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      rw [bbSignIm, ih m (by omega)]
      split_ifs <;> first | rfl | omega

/-- **The `E_i` law**: Tate's recursion `bbSignI` has the closed form `+1` iff `j ≡ 1, 3 (mod 8)`,
for every odd `j` (read as `w(f_{ψ_i^j} ⊗ χ)`). -/
theorem bbSignI_eq (j : ℕ) (hj : j % 2 = 1) :
    bbSignI j = if j % 8 = 1 ∨ j % 8 = 3 then 1 else -1 := by
  rw [bbSignI, bbSignIm_eq, show 2 * (j / 2) + 1 = j by omega]

theorem bbSignRhom_eq (t4 : Bool) (m : ℕ) :
    bbSignRhom t4 m =
      if (cond t4 ((2 * m + 1) % 12 = 1 ∨ (2 * m + 1) % 12 = 7 ∨ (2 * m + 1) % 12 = 9)
        ((2 * m + 1) % 12 = 1 ∨ (2 * m + 1) % 12 = 3 ∨ (2 * m + 1) % 12 = 7)) then 1 else -1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => cases t4 <;> rfl
    | 1 => cases t4 <;> rfl
    | 2 => cases t4 <;> rfl
    | m + 3 =>
      rw [bbSignRhom, ih m (by omega)]
      cases t4 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
        by_cases h3 : (2 * m + 1) % 3 = 0 <;> simp only [h3, ↓reduceIte] <;>
        split_ifs <;> first | rfl | omega

/-- **The `E_ρ` law**: Tate's recursion `bbSignRho` has the closed form, rows `1, χ₋₃`: `+1` iff
`j ≡ 1, 3, 7 (mod 12)`; rows `χ₋₄, χ₁₂`: `+1` iff `j ≡ 1, 7, 9 (mod 12)`. -/
theorem bbSignRho_eq (j : ℕ) (hj : j % 2 = 1) :
    bbSignRho false j = (if j % 12 = 1 ∨ j % 12 = 3 ∨ j % 12 = 7 then 1 else -1) ∧
      bbSignRho true j = (if j % 12 = 1 ∨ j % 12 = 7 ∨ j % 12 = 9 then 1 else -1) := by
  simp only [bbSignRho, bbSignRhom_eq, Bool.cond_true, Bool.cond_false,
    show 2 * (j / 2) + 1 = j by omega]
  exact ⟨trivial, trivial⟩

/-- **The rows of `E_ρ` differ exactly when `3 ∣ j`.** -/
theorem bbSignRho_rows (j : ℕ) (hj : j % 2 = 1) :
    bbSignRho true j = if j % 3 = 0 then -bbSignRho false j else bbSignRho false j := by
  obtain ⟨h1, h2⟩ := bbSignRho_eq j hj
  rw [h1, h2]
  split_ifs <;> first | rfl | omega

/-- **Periods `8` and `12`** (`= 2·|μ_K|`). -/
theorem bbSignI_period (j : ℕ) (hj : j % 2 = 1) : bbSignI (j + 8) = bbSignI j := by
  rw [bbSignI_eq j hj, bbSignI_eq (j + 8) (by omega)]
  simp only [show (j + 8) % 8 = j % 8 by omega]

theorem bbSignRho_period (t4 : Bool) (j : ℕ) (hj : j % 2 = 1) :
    bbSignRho t4 (j + 12) = bbSignRho t4 j := by
  obtain ⟨a1, a2⟩ := bbSignRho_eq j hj
  obtain ⟨b1, b2⟩ := bbSignRho_eq (j + 12) (by omega)
  simp only [show (j + 12) % 12 = j % 12 by omega] at b1 b2
  cases t4
  · rw [a1, b1]
  · rw [a2, b2]

/-- The root number of the mixed piece `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}` (`j + l` odd), §2 of the note:
`(−1)^{max(k₁,k₂)}` for odd `j`; `−(−1)^{max(k₁,k₂)}(−1)^{v₃(N_g)}` for even `j`. -/
def bbSignMixed (j l : ℕ) : ℤ :=
  if j % 2 = 1 then (-1) ^ max (j + 1) (l + 1)
  else -(-1) ^ max (j + 1) (l + 1) * (if l % 3 = 0 then 1 else -1)

/-! ### The blocks and the count -/

/-- The blocks `(r, s, u, v)` of `H^n(E_i^a × E_ρ^b)`. -/
def bbBlocks (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter
    fun q ↦ q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = n

/-- The number of classes in the block `(r, s, u, v)`. -/
def bbMult (a b : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  a.choose q.1 * a.choose q.2.1 * b.choose q.2.2.1 * b.choose q.2.2.2

/-- The forced zeros among the mixed pieces. -/
def forcedMixed (a b n : ℕ) : ℕ :=
  ∑ q ∈ bbBlocks n,
    if q.2.1 < q.1 ∧ q.2.2.2 < q.2.2.1 ∧ bbSignMixed (q.1 - q.2.1) (q.2.2.1 - q.2.2.2) = -1
    then bbMult a b q else 0

/-- The forced zeros among the `E_i`-single pieces. -/
def forcedI (a b n : ℕ) : ℕ :=
  ∑ q ∈ bbBlocks n,
    if q.2.1 < q.1 ∧ q.2.2.1 = q.2.2.2 ∧ bbSignI (q.1 - q.2.1) = -1 then bbMult a b q else 0

/-- The forced zeros among the `E_ρ`-single pieces on the row `t4`: the diagonal `E_i`-block gives
`T₊` trivial and `T₋` `χ₋₄` characters, which move the piece to the row `t4` resp. `!t4`. -/
def forcedRho (a b n : ℕ) (t4 : Bool) : ℕ :=
  ∑ q ∈ bbBlocks n,
    if q.1 = q.2.1 ∧ q.2.2.2 < q.2.2.1 then
      (tPlus (a.choose q.1) * (if bbSignRho t4 (q.2.2.1 - q.2.2.2) = -1 then 1 else 0) +
        tMinus (a.choose q.1) * (if bbSignRho (!t4) (q.2.2.1 - q.2.2.2) = -1 then 1 else 0)) *
        (b.choose q.2.2.1 * b.choose q.2.2.2)
    else 0

/-- **The forced central zeros of `H^n(E_i^a × E_ρ^b) ⊗ χ`** on the row `χ` (`t4`: whether `χ`
contains `χ₋₄`). Over a subfield `K` of `ℚ(ζ₁₂)` the Beilinson–Bloch lower bound is the sum over
the rows of `K`. Meaningful for odd `n` only: for even `n` the diagonal (Hodge) blocks are not
counted and the centre is not a critical point of every piece. -/
def forcedZeros (a b n : ℕ) (t4 : Bool) : ℕ := forcedMixed a b n + forcedI a b n + forcedRho a b n t4

/-! ### `H³`: every genus -/

theorem bbBlocks_three : bbBlocks 3 =
    {(3,0,0,0), (0,3,0,0), (0,0,3,0), (0,0,0,3),
     (2,1,0,0), (2,0,1,0), (2,0,0,1), (1,2,0,0), (0,2,1,0), (0,2,0,1),
     (1,0,2,0), (0,1,2,0), (0,0,2,1), (1,0,0,2), (0,1,0,2), (0,0,1,2),
     (1,1,1,0), (1,1,0,1), (1,0,1,1), (0,1,1,1)} := by
  decide

/-- **`H³` over `ℚ`: `a·C(b,2) + C(a,2)·b` forced zeros**, all of them mixed: `(j,l) = (1,2)` on
each `E_i × E_ρ²` and `(2,1)` on each `E_i² × E_ρ`. -/
theorem forcedZeros_three (a b : ℕ) :
    forcedZeros a b 3 false = a * b.choose 2 + a.choose 2 * b := by
  simp only [forcedZeros, forcedMixed, forcedI, forcedRho, bbBlocks_three]
  simp (config := {decide := true}) [bbMult, bbSignMixed, bbSignI, bbSignRho, tPlus, tMinus]
  ring

/-- **In `H³` over `ℚ` the single pieces carry no forced zero**, for every `a, b`: all of
`forcedZeros_three` is mixed. -/
theorem forcedZeros_three_mixed_only (a b : ℕ) :
    forcedI a b 3 = 0 ∧ forcedRho a b 3 false = 0 := by
  simp only [forcedI, forcedRho, bbBlocks_three]
  simp (config := {decide := true}) [bbMult, bbSignI, bbSignRho, tPlus, tMinus]

/-- **`H³` on the `χ₋₄` row**: `a·C(b,2) + C(a,2)·b + C(b,3)`; the extra term is
`f_{ψ_ρ³} ⊗ χ₋₄ = η(3z)⁸ ⊗ χ₋₄` on each `E_ρ³` (Schoen's case). -/
theorem forcedZeros_three_four (a b : ℕ) :
    forcedZeros a b 3 true = a * b.choose 2 + a.choose 2 * b + b.choose 3 := by
  simp only [forcedZeros, forcedMixed, forcedI, forcedRho, bbBlocks_three]
  simp (config := {decide := true}) [bbMult, bbSignMixed, bbSignI, bbSignRho, tPlus, tMinus]
  ring

/-- **Over `ℚ(i)`, `E_ρ³` has exactly one forced zero in `H³`**, and over `ℚ` none. -/
theorem forcedZeros_schoen :
    forcedZeros 0 3 3 false = 0 ∧ forcedZeros 0 3 3 true = 1 := by
  rw [forcedZeros_three, forcedZeros_three_four]; decide

/-- **`E_i × E_ρ²` over `ℚ`: exactly one forced zero in `H³`**, the mixed piece
`f_{ψ_i} ⊗ f_{ψ_ρ²}` (triple product `E_i ⊗ E_ρ ⊗ E_ρ`, sign `−1`). -/
theorem forcedZeros_triple : forcedZeros 1 2 3 false = 1 := by
  rw [forcedZeros_three]; decide

set_option maxRecDepth 8000 in
theorem bbBlocks_five : bbBlocks 5 = {(0,0,0,5), (0,0,1,4), (0,0,2,3), (0,0,3,2), (0,0,4,1), (0,0,5,0), (0,1,0,4), (0,1,1,3), (0,1,2,2), (0,1,3,1), (0,1,4,0), (0,2,0,3), (0,2,1,2), (0,2,2,1), (0,2,3,0), (0,3,0,2), (0,3,1,1), (0,3,2,0), (0,4,0,1), (0,4,1,0), (0,5,0,0), (1,0,0,4), (1,0,1,3), (1,0,2,2), (1,0,3,1), (1,0,4,0), (1,1,0,3), (1,1,1,2), (1,1,2,1), (1,1,3,0), (1,2,0,2), (1,2,1,1), (1,2,2,0), (1,3,0,1), (1,3,1,0), (1,4,0,0), (2,0,0,3), (2,0,1,2), (2,0,2,1), (2,0,3,0), (2,1,0,2), (2,1,1,1), (2,1,2,0), (2,2,0,1), (2,2,1,0), (2,3,0,0), (3,0,0,2), (3,0,1,1), (3,0,2,0), (3,1,0,1), (3,1,1,0), (3,2,0,0), (4,0,0,1), (4,0,1,0), (4,1,0,0), (5,0,0,0)} := by
  decide

/-- **`H⁵` over `ℚ`, every genus.** The terms: `f_{ψ_i⁵}` on each `E_i⁵`, `f_{ψ_ρ⁵}` on each
`E_ρ⁵`, `f_{ψ_ρ³} ⊗ χ₋₄` on each `E_i² × E_ρ³` (the `χ₋₄` coming from the anti-invariant class of
`E_i²`), and the mixed pieces `(1,2), (2,1), (1,4), (4,1), (2,3)`. -/
theorem forcedZeros_five (a b : ℕ) :
    forcedZeros a b 5 false =
      a.choose 5 + b.choose 5 + 2 * (a.choose 2 * b.choose 3) + a * b * b.choose 3 +
        a * b * a.choose 3 + (a + b) * (a.choose 2 * b.choose 2) + a * b.choose 4 +
        b * a.choose 4 := by
  simp only [forcedZeros, forcedMixed, forcedI, forcedRho, bbBlocks_five]
  simp (config := {decide := true}) [bbMult, bbSignMixed, bbSignI, bbSignRho, tPlus, tMinus]
  ring

/-! ### The pieces exhaust odd cohomology -/

theorem card_blocks_sum (a b n : ℕ) :
    ∑ q ∈ bbBlocks n, bbMult a b q = (2 * a + 2 * b).choose n := by
  rw [Nat.add_choose_eq]
  simp_rw [two_mul, Nat.add_choose_eq, sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_nbij' (fun q ↦ ⟨(q.1 + q.2.1, q.2.2.1 + q.2.2.2), ((q.1, q.2.1), (q.2.2.1, q.2.2.2))⟩)
    (fun x ↦ (x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s, u, v⟩ h
    simp only [bbBlocks, mem_filter, mem_product, mem_range] at h
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨x, y⟩, ⟨r, s⟩, ⟨u, v⟩⟩ h
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal] at h
    simp only [bbBlocks, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨r, s, u, v⟩ _; rfl
  · rintro ⟨⟨x, y⟩, ⟨r, s⟩, ⟨u, v⟩⟩ h
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨r, s, u, v⟩ _
    simp only [bbMult]; ring

theorem blocks_split (a b n : ℕ) (hn : n % 2 = 1) :
    (2 * a + 2 * b).choose n =
      4 * (∑ q ∈ bbBlocks n, if q.2.1 < q.1 ∧ q.2.2.2 < q.2.2.1 then bbMult a b q else 0) +
      2 * (∑ q ∈ bbBlocks n, if q.2.1 < q.1 ∧ q.2.2.1 = q.2.2.2 then bbMult a b q else 0) +
      2 * (∑ q ∈ bbBlocks n, if q.1 = q.2.1 ∧ q.2.2.2 < q.2.2.1 then bbMult a b q else 0) := by
  set g := bbMult a b
  -- the two swaps preserve the blocks and the multiplicities
  have sw1 : ∀ P : ℕ → ℕ → Prop, [DecidableRel P] →
      (∑ q ∈ bbBlocks n, if q.1 < q.2.1 ∧ P q.2.2.1 q.2.2.2 then g q else 0) =
        ∑ q ∈ bbBlocks n, if q.2.1 < q.1 ∧ P q.2.2.1 q.2.2.2 then g q else 0 := by
    intro P _
    refine sum_nbij' (fun q ↦ (q.2.1, q.1, q.2.2)) (fun q ↦ (q.2.1, q.1, q.2.2)) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · rintro ⟨r, s, u, v⟩ h
      simp only [bbBlocks, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s, u, v⟩ h
      simp only [bbBlocks, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s, u, v⟩ _
      simp only [g, bbMult]; congr 1; ring
  have sw2 : ∀ P : ℕ → ℕ → Prop, [DecidableRel P] →
      (∑ q ∈ bbBlocks n, if P q.1 q.2.1 ∧ q.2.2.1 < q.2.2.2 then g q else 0) =
        ∑ q ∈ bbBlocks n, if P q.1 q.2.1 ∧ q.2.2.2 < q.2.2.1 then g q else 0 := by
    intro P _
    refine sum_nbij' (fun q ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1))
      (fun q ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · rintro ⟨r, s, u, v⟩ h
      simp only [bbBlocks, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s, u, v⟩ h
      simp only [bbBlocks, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s, u, v⟩ _
      simp only [g, bbMult]; congr 1; ring
  have h1 := sw1 (fun u v ↦ v < u)
  have h2 := sw1 (fun u v ↦ u < v)
  have h3 := sw2 (fun r s ↦ s < r)
  have h4 := sw1 (fun u v ↦ u = v)
  have h5 := sw2 (fun r s ↦ r = s)

  rw [← card_blocks_sum]
  -- split every block by the trichotomies of `(r, s)` and `(u, v)`
  have split : ∀ q ∈ bbBlocks n, g q =
      ((if q.2.1 < q.1 ∧ q.2.2.2 < q.2.2.1 then g q else 0) +
        (if q.1 < q.2.1 ∧ q.2.2.2 < q.2.2.1 then g q else 0) +
        (if q.2.1 < q.1 ∧ q.2.2.1 < q.2.2.2 then g q else 0) +
        (if q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 then g q else 0)) +
      ((if q.2.1 < q.1 ∧ q.2.2.1 = q.2.2.2 then g q else 0) +
        (if q.1 < q.2.1 ∧ q.2.2.1 = q.2.2.2 then g q else 0)) +
      ((if q.1 = q.2.1 ∧ q.2.2.2 < q.2.2.1 then g q else 0) +
        (if q.1 = q.2.1 ∧ q.2.2.1 < q.2.2.2 then g q else 0)) := by
    rintro ⟨r, s, u, v⟩ hq
    simp only [bbBlocks, mem_filter] at hq
    simp only
    rcases lt_trichotomy s r with hrs | hrs | hrs <;> rcases lt_trichotomy v u with huv | huv | huv
    all_goals first
      | omega
      | (simp only [hrs, huv, lt_irrefl, and_true, lt_asymm, ↓reduceIte, and_false, ne_of_lt,
          (ne_of_lt _).symm]; omega)
  rw [sum_congr rfl split]
  simp only [sum_add_distrib]
  rw [h2, h3, h1, h4, h5]
  ring

end TauTrack.Zeta12
