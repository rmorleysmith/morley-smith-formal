module

public import TauTrack.Zeta12.ForcedZeros

/-!
# The forced zeros of `E_i^a × E_ρ^b` summed over all odd degrees: a closed formula

S68 (`docs/S68-BEILINSON-BLOCH.md` §4). `ForcedZeros.lean` counts, degree by degree, the pieces of
odd cohomology of `E_i^a × E_ρ^b` whose root number is `−1`. Summed over all odd degrees, the
degree disappears by Vandermonde's identity
`Σ_s C(a, s + j)·C(a, s) = C(2a, a + j)` (`bb_sum_choose_shift`): a piece is determined by its
`ψ`-exponents `j, l`, and the number of blocks carrying them, over all degrees, is a single
binomial coefficient.

* **`forcedTotal_eq`**: over the row `t4`,
  `Σ_{n odd} forcedZeros a b n t4 = C(2b, b)·A_i(a) + T₊(a)·A_ρ(b, t4) + T₋(a)·A_ρ(b, !t4) + M(a, b)`
  with
  - `A_i(a) = Σ_{j odd, w(ψ_i^j) = −1} C(2a, a + j)`,
  - `A_ρ(b, t) = Σ_{l odd, w(ψ_ρ^l ⊗ row t) = −1} C(2b, b + l)`,
  - `M(a, b) = Σ_{j, l ≥ 1, j + l odd, w = −1} C(2a, a + j)·C(2b, b + l)`,
  - `T₊(a) = Σ_r T₊(C(a, r)) = (C(2a, a) + 2^a)/2`, `T₋(a) = (C(2a, a) − 2^a)/2`
    (`two_mul_sum_tPlus`, `two_mul_sum_tMinus`): the trivial and `χ₋₄` characters on the even
    Hodge classes of `E_i^a`; `2^a` is the number of classes fixed by an inert Frobenius.
* `forcedTotal_Ei_five`, …: values; `E_i⁵` has exactly one forced zero in all, `E_i⁶` has 12.

The counts are unconditional statements about the sign functions of `ForcedZeros.lean`; the
reading of those signs as root numbers is the input stated there.
-/

@[expose] public section

namespace TauTrack.Zeta12

open Finset

/-! ### Vandermonde, shifted -/

/-- **`Σ_s C(a, s + j)·C(a, s) = C(2a, a + j)`.** -/
theorem bb_sum_choose_shift (a j : ℕ) :
    ∑ s ∈ range (a + 1), a.choose (s + j) * a.choose s = (2 * a).choose (a + j) := by
  rcases le_or_gt j a with hj | hj
  · have hsym : (2 * a).choose (a + j) = (2 * a).choose (a - j) := by
      rw [← Nat.choose_symm (show a + j ≤ 2 * a by omega)]
      congr 1; omega
    rw [hsym, two_mul, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← sum_subset (range_subset_range.mpr (show a - j + 1 ≤ a + 1 by omega))]
    · refine sum_congr rfl fun s hs ↦ ?_
      rw [mem_range] at hs
      rw [mul_comm, ← Nat.choose_symm (show s + j ≤ a by omega)]
      congr 2; omega
    · intro s _ hs
      rw [mem_range] at hs
      rw [Nat.choose_eq_zero_of_lt (show a < s + j by omega), zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (show 2 * a < a + j by omega)]
    exact sum_eq_zero fun s _ ↦ by rw [Nat.choose_eq_zero_of_lt (show a < s + j by omega), zero_mul]

/-- **The pair collapse**: summing `C(a, r)·C(a, s)·φ(r − s)` over `s < r` gives
`Σ_{j ≥ 1} C(2a, a + j)·φ(j)`. -/
theorem bb_pair_collapse (a : ℕ) (φ : ℕ → ℕ) :
    ∑ x ∈ range (a + 1) ×ˢ range (a + 1),
        (if x.2 < x.1 then a.choose x.1 * a.choose x.2 * φ (x.1 - x.2) else 0) =
      ∑ j ∈ range (a + 1), if 0 < j then (2 * a).choose (a + j) * φ j else 0 := by
  rw [← sum_filter]
  rw [show ∑ x ∈ (range (a + 1) ×ˢ range (a + 1)).filter (fun x ↦ x.2 < x.1),
        a.choose x.1 * a.choose x.2 * φ (x.1 - x.2) =
      ∑ y ∈ (range (a + 1) ×ˢ range (a + 1)).filter (fun y ↦ 0 < y.1 ∧ y.2 + y.1 ≤ a),
        a.choose (y.2 + y.1) * a.choose y.2 * φ y.1 from ?_]
  · rw [sum_filter, sum_product]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [← bb_sum_choose_shift, sum_mul]
      refine sum_congr rfl fun s _ ↦ ?_
      split_ifs with h
      · ring
      · rw [Nat.choose_eq_zero_of_lt (show a < s + j by omega)]; simp
    · exact sum_eq_zero fun s _ ↦ by simp [show ¬(0 < j) from hj]
  · refine sum_nbij' (fun x ↦ (x.1 - x.2, x.2)) (fun y ↦ (y.2 + y.1, y.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, s⟩ h
      simp only [mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨j, s⟩ h
      simp only [mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s⟩ h
      simp only [mem_filter, mem_product, mem_range, Prod.mk.injEq, and_true] at h ⊢; omega
    · rintro ⟨j, s⟩ h
      simp only [mem_filter, mem_product, mem_range, Prod.mk.injEq, and_true] at h ⊢; omega
    · rintro ⟨r, s⟩ h
      simp only [mem_filter, mem_product, mem_range] at h
      simp only [show s + (r - s) = r by omega]

/-! ### The three kinds of piece, summed over all degrees -/

/-- The index `((r, s), (u, v))` as a block `(r, s, u, v)`. -/
def bbFlat (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ := (x.1.1, x.1.2, x.2.1, x.2.2)

/-- The box `0 ≤ r, s ≤ a`, `0 ≤ u, v ≤ b`. -/
def bbBox (a b : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (range (a + 1) ×ˢ range (a + 1)) ×ˢ (range (b + 1) ×ˢ range (b + 1))

/-- **Regrouping by degree**: the sum over all odd degrees of the block sums is a sum over the box
(blocks outside it carry the factor `C(a, r) = 0`). -/
theorem bb_sum_odd_degrees (a b : ℕ) (F : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hF : ∀ q : ℕ × ℕ × ℕ × ℕ, (a < q.1 ∨ a < q.2.1 ∨ b < q.2.2.1 ∨ b < q.2.2.2) → F q = 0) :
    ∑ n ∈ (range (2 * a + 2 * b + 1)).filter (fun n ↦ n % 2 = 1), ∑ q ∈ bbBlocks n, F q =
      ∑ x ∈ bbBox a b, if (x.1.1 + x.1.2 + x.2.1 + x.2.2) % 2 = 1 then F (bbFlat x) else 0 := by
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 + x.1.2 + x.2.1 + x.2.2)
    (t := (range (2 * a + 2 * b + 1)).filter (fun n ↦ n % 2 = 1))]
  · refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_filter, mem_range] at hn
    rw [← sum_filter_of_ne (p := fun q ↦ q.1 ≤ a ∧ q.2.1 ≤ a ∧ q.2.2.1 ≤ b ∧ q.2.2.2 ≤ b)
      (fun q _ hq ↦ by by_contra h; exact hq (hF q (by omega)))]
    refine sum_nbij' (fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))) bbFlat ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, s, u, v⟩ h
      simp only [bbBlocks, bbBox, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨⟨r, s⟩, ⟨u, v⟩⟩ h
      simp only [bbBlocks, bbBox, bbFlat, mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨r, s, u, v⟩ _; rfl
    · rintro ⟨⟨r, s⟩, ⟨u, v⟩⟩ _; rfl
    · rintro ⟨r, s, u, v⟩ _; rfl
  · rintro ⟨⟨r, s⟩, ⟨u, v⟩⟩ h
    simp only [bbBox, mem_filter, mem_product, mem_range] at h ⊢; omega

/-- `A_i(a) = Σ_{j odd, w(ψ_i^j) = −1} C(2a, a + j)`. -/
def bbAi (a : ℕ) : ℕ :=
  ∑ j ∈ range (a + 1),
    if 0 < j then (2 * a).choose (a + j) * (if j % 2 = 1 ∧ bbSignI j = -1 then 1 else 0) else 0

/-- `A_ρ(b, t) = Σ_{l odd, w(ψ_ρ^l ⊗ row t) = −1} C(2b, b + l)`. -/
def bbArho (b : ℕ) (t : Bool) : ℕ :=
  ∑ l ∈ range (b + 1),
    if 0 < l then (2 * b).choose (b + l) * (if l % 2 = 1 ∧ bbSignRho t l = -1 then 1 else 0)
    else 0

/-- The mixed indicator: `j + l` odd and root number `−1`. -/
def bbMixInd (j l : ℕ) : ℕ := if (j + l) % 2 = 1 ∧ bbSignMixed j l = -1 then 1 else 0

/-- `M(a, b) = Σ_{j, l ≥ 1} C(2a, a + j)·C(2b, b + l)·[j + l odd, w = −1]`. -/
def bbMix (a b : ℕ) : ℕ :=
  ∑ j ∈ range (a + 1), if 0 < j then (2 * a).choose (a + j) *
    (∑ l ∈ range (b + 1), if 0 < l then (2 * b).choose (b + l) * bbMixInd j l else 0) else 0

theorem bb_box_mixed (a b : ℕ) :
    ∑ x ∈ bbBox a b, (if (x.1.1 + x.1.2 + x.2.1 + x.2.2) % 2 = 1 then
      (if (bbFlat x).2.1 < (bbFlat x).1 ∧ (bbFlat x).2.2.2 < (bbFlat x).2.2.1 ∧
        bbSignMixed ((bbFlat x).1 - (bbFlat x).2.1) ((bbFlat x).2.2.1 - (bbFlat x).2.2.2) = -1
      then bbMult a b (bbFlat x) else 0) else 0) = bbMix a b := by
  rw [bbBox, sum_product, bbMix, ← bb_pair_collapse]
  refine sum_congr rfl fun x _ ↦ ?_
  obtain ⟨r, s⟩ := x
  dsimp only
  split_ifs with hrs
  · rw [← bb_pair_collapse b (fun l ↦ bbMixInd (r - s) l), mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    obtain ⟨u, v⟩ := y
    simp only [bbFlat, bbMult, bbMixInd]
    by_cases h2 : v < u
    · have hpar : (r - s + (u - v)) % 2 = 1 ↔ (r + s + u + v) % 2 = 1 := by omega
      simp only [hpar, hrs, h2, true_and, ite_true]
      by_cases h1 : (r + s + u + v) % 2 = 1 <;>
        by_cases h3 : bbSignMixed (r - s) (u - v) = -1 <;> simp [h1, h3] ; ring
    · simp [h2]
  · exact sum_eq_zero fun y _ ↦ by simp [bbFlat, hrs]

theorem bb_box_I (a b : ℕ) :
    ∑ x ∈ bbBox a b, (if (x.1.1 + x.1.2 + x.2.1 + x.2.2) % 2 = 1 then
      (if (bbFlat x).2.1 < (bbFlat x).1 ∧ (bbFlat x).2.2.1 = (bbFlat x).2.2.2 ∧
        bbSignI ((bbFlat x).1 - (bbFlat x).2.1) = -1
      then bbMult a b (bbFlat x) else 0) else 0) = (2 * b).choose b * bbAi a := by
  have hR : (2 * b).choose b * bbAi a = ∑ j ∈ range (a + 1), if 0 < j then (2 * a).choose (a + j) *
      ((2 * b).choose b * (if j % 2 = 1 ∧ bbSignI j = -1 then (1 : ℕ) else 0)) else 0 := by
    rw [bbAi, mul_sum]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hR, ← bb_pair_collapse, bbBox, sum_product]
  refine sum_congr rfl fun x _ ↦ ?_
  obtain ⟨r, s⟩ := x
  dsimp only
  by_cases hrs : s < r
  · simp only [hrs, ↓reduceIte]
    rw [← Nat.sum_range_choose_sq, sum_product, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_eq_single u]
    · simp only [bbFlat, bbMult, true_and, hrs]
      have hpar : (r - s) % 2 = 1 ↔ (r + s + u + u) % 2 = 1 := by omega
      by_cases h1 : (r + s + u + u) % 2 = 1
      · have h1' : (r - s) % 2 = 1 := hpar.mpr h1
        by_cases h3 : bbSignI (r - s) = -1 <;> simp [h1, h1', h3] ; ring
      · have h1' : ¬ (r - s) % 2 = 1 := fun h ↦ h1 (hpar.mp h)
        simp [h1, h1']
    · intro v _ hv; simp [bbFlat, Ne.symm hv]
    · intro hu; simp_all
  · simp only [hrs, ↓reduceIte]
    refine sum_eq_zero fun y _ ↦ ?_
    simp [bbFlat, hrs]

theorem bb_box_rho (a b : ℕ) (t4 : Bool) :
    ∑ x ∈ bbBox a b, (if (x.1.1 + x.1.2 + x.2.1 + x.2.2) % 2 = 1 then
      (if (bbFlat x).1 = (bbFlat x).2.1 ∧ (bbFlat x).2.2.2 < (bbFlat x).2.2.1 then
        (tPlus (a.choose (bbFlat x).1) *
            (if bbSignRho t4 ((bbFlat x).2.2.1 - (bbFlat x).2.2.2) = -1 then 1 else 0) +
          tMinus (a.choose (bbFlat x).1) *
            (if bbSignRho (!t4) ((bbFlat x).2.2.1 - (bbFlat x).2.2.2) = -1 then 1 else 0)) *
          (b.choose (bbFlat x).2.2.1 * b.choose (bbFlat x).2.2.2)
      else 0) else 0) =
      (∑ r ∈ range (a + 1), tPlus (a.choose r)) * bbArho b t4 +
        (∑ r ∈ range (a + 1), tMinus (a.choose r)) * bbArho b (!t4) := by
  rw [bbBox, sum_product, sum_product (s := range (a + 1)) (t := range (a + 1)), sum_mul, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single r]
  · set P := tPlus (a.choose r)
    set Q := tMinus (a.choose r)
    have hR : P * bbArho b t4 + Q * bbArho b (!t4) = ∑ l ∈ range (b + 1), if 0 < l then
        (2 * b).choose (b + l) *
          (P * (if l % 2 = 1 ∧ bbSignRho t4 l = -1 then (1 : ℕ) else 0) +
            Q * (if l % 2 = 1 ∧ bbSignRho (!t4) l = -1 then (1 : ℕ) else 0)) else 0 := by
      rw [bbArho, bbArho, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by split_ifs <;> ring
    rw [hR, ← bb_pair_collapse]
    refine sum_congr rfl fun y _ ↦ ?_
    obtain ⟨u, v⟩ := y
    simp only [bbFlat, true_and]
    by_cases h2 : v < u
    · have hpar : (u - v) % 2 = 1 ↔ (r + r + u + v) % 2 = 1 := by omega
      simp only [h2, ite_true]
      by_cases h1 : (r + r + u + v) % 2 = 1
      · have h1' : (u - v) % 2 = 1 := hpar.mpr h1
        simp only [h1, h1', ite_true, true_and, P, Q]
        by_cases hA : bbSignRho t4 (u - v) = -1 <;> by_cases hB : bbSignRho (!t4) (u - v) = -1 <;>
          simp only [hA, hB, ite_true, ite_false] <;> ring
      · have h1' : ¬ (u - v) % 2 = 1 := fun h ↦ h1 (hpar.mp h)
        simp [h1, h1']
    · simp [h2]
  · intro s _ hs
    exact sum_eq_zero fun y _ ↦ by simp [bbFlat, Ne.symm hs]
  · intro hr; simp_all

/-! ### The closed formula -/

/-- **The total number of forced zeros** of the odd cohomology of `E_i^a × E_ρ^b` on the row `t4`,
over all odd degrees `n ≤ 2a + 2b`. -/
def forcedTotal (a b : ℕ) (t4 : Bool) : ℕ :=
  ∑ n ∈ (range (2 * a + 2 * b + 1)).filter (fun n ↦ n % 2 = 1), forcedZeros a b n t4

/-- **The closed formula**: `C(2b,b)·A_i(a) + T₊·A_ρ(b, t4) + T₋·A_ρ(b, !t4) + M(a, b)`. -/
theorem forcedTotal_eq (a b : ℕ) (t4 : Bool) :
    forcedTotal a b t4 = (2 * b).choose b * bbAi a +
      (∑ r ∈ range (a + 1), tPlus (a.choose r)) * bbArho b t4 +
      (∑ r ∈ range (a + 1), tMinus (a.choose r)) * bbArho b (!t4) + bbMix a b := by
  unfold forcedTotal forcedZeros forcedMixed forcedI forcedRho
  simp_rw [← sum_add_distrib]
  rw [bb_sum_odd_degrees a b]
  · simp_rw [show ∀ (c : Prop) [Decidable c] (x y z : ℕ),
        (if c then x + y + z else 0) = (if c then x else 0) + (if c then y else 0) +
          (if c then z else 0) from fun c _ x y z ↦ by split_ifs <;> simp]
    rw [sum_add_distrib, sum_add_distrib, bb_box_mixed, bb_box_I, bb_box_rho]
    ring
  · rintro ⟨r, s, u, v⟩ h
    simp only at h ⊢
    rcases h with h | h | h | h
    · simp [bbMult, Nat.choose_eq_zero_of_lt h, tPlus, tMinus]
    · have : ∀ hrs : r = s, a < r := fun hrs ↦ hrs ▸ h
      by_cases hrs : r = s
      · simp [bbMult, Nat.choose_eq_zero_of_lt (this hrs), Nat.choose_eq_zero_of_lt h, tPlus, tMinus]
      · simp [bbMult, Nat.choose_eq_zero_of_lt h, hrs]
    · simp [bbMult, Nat.choose_eq_zero_of_lt h]
    · simp [bbMult, Nat.choose_eq_zero_of_lt h]

/-- `2·Σ_r T₊(C(a, r)) = C(2a, a) + 2^a`. -/
theorem two_mul_sum_tPlus (a : ℕ) :
    2 * ∑ r ∈ range (a + 1), tPlus (a.choose r) = (2 * a).choose a + 2 ^ a := by
  rw [← Nat.sum_range_choose_sq, ← Nat.sum_range_choose, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have h1 := tPlus_add_tMinus (a.choose r)
  have h2 := tPlus_sub_tMinus (a.choose r)
  omega

/-- `2·Σ_r T₋(C(a, r)) + 2^a = C(2a, a)`. -/
theorem two_mul_sum_tMinus (a : ℕ) :
    2 * ∑ r ∈ range (a + 1), tMinus (a.choose r) + 2 ^ a = (2 * a).choose a := by
  rw [← Nat.sum_range_choose_sq, ← Nat.sum_range_choose, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have h1 := tPlus_add_tMinus (a.choose r)
  have h2 := tPlus_sub_tMinus (a.choose r)
  omega

/-- **`E_i⁵`: exactly one forced zero in all** (`f_{ψ_i⁵}` in `H⁵`), and `E_i⁶` has 12. -/
theorem forcedTotal_Ei : forcedTotal 5 0 false = 1 ∧ forcedTotal 6 0 false = 12 := by
  simp only [forcedTotal_eq]
  decide

/-- Values from the closed formula: `(E_i × E_ρ)³` has 192 forced zeros over `ℚ` (200 on the `χ₋₄`
row), `(E_i × E_ρ)⁴` has 3696 (3824), `E_ρ³` has 0 over `ℚ` and 1 on the `χ₋₄` row. These agree with
the degree-by-degree sums of `ForcedZeros.lean` (`scripts/numerics/zeta12_forced_zeros.py`). -/
theorem forcedTotal_values :
    forcedTotal 3 3 false = 192 ∧ forcedTotal 3 3 true = 200 ∧
      forcedTotal 4 4 false = 3696 ∧ forcedTotal 4 4 true = 3824 ∧
      forcedTotal 0 3 false = 0 ∧ forcedTotal 0 3 true = 1 := by
  simp only [forcedTotal_eq]
  decide

/-- **The closed formula against the degree-by-degree count**, on `E_i × E_ρ²`: the one forced
zero is the mixed piece in `H³`. -/
theorem forcedTotal_one_two : forcedTotal 1 2 false = forcedZeros 1 2 3 false ∧
    forcedTotal 1 2 false = 1 := by
  refine ⟨?_, by simp only [forcedTotal_eq]; decide⟩
  rw [forcedTotal_eq, forcedZeros_three]
  decide

end TauTrack.Zeta12
