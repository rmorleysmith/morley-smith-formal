module

public import TauTrack.GrossZagier.Brandt37
public import TauTrack.GrossZagier.Orders37
public import Mathlib.Tactic

/-!
# Gross points at 37: optimal embeddings, ternary forms, and the height-pairing form

For a fundamental discriminant `D < 0` with 37 inert in `K = ℚ(√D)`, the ring `O_D` embeds in the
maximal orders of `B = (−2, −37)`. Gross's point `c_D` records, for each left ideal class `Iᵢ`,
the number of (oriented) embeddings of `O_D` into the right order `Rᵢ`, up to `Rᵢ^×`. At 37 all
`|Rᵢ^×| = 2`, so `c_D = (e₁(D), e₂(D), e₂(D))/2` with `eᵢ(D) = #embSet`, `R₃ ≅ R₂`.

* `SA`, `SC`: **Gross's ternary forms** of `R₁`, `R₂`, `T(y) = 4·nrd(y) − tr(y)²` on `R/ℤ`, with
  `det = 4·37²` (`tf`, `ternSet`, `ncard_embSet_eq` are in `GrossZagier/Embeddings`).
* `two_mul_qf_A_sub_sq`, `two_mul_qf_C_sub_sq`: `2·Q(t, y) − tr(t, y)² = T(y)` for every `t`.
* `ncard_embSet_R1`, `ncard_embSet_R2`: **the embeddings of `O_D` into `Rᵢ` are counted by the
  ternary form: `#embSet = #{y : T(y) = |D|}`** (for `D < 0`). The map forgets the coordinate on
  `1`; the trace fixes it back.
* `tf_SA_bound`, `tf_SC_bound`: the coordinate box from sums of squares, and
  `ncard_ternSet_SA`, `ncard_ternSet_SC`: **the counts for `|D| ≤ 120`** (`tableA`, `tableC`,
  kernel-checked).
* `grossTheta_grossPoint`: **Gross's form of `c_D`**:
  `Σ_m ⟨c_D, B(m) c_D⟩ qᵐ = (h²/3)·E + (m_D²/6)·f_b`, with `h = e₁/2 + e₂` and
  `m_D = e₁ − e₂ = ⟨c_D, (2, −1, −1)⟩`; the `37a1` part vanishes for every `D` because
  `R₂ ≅ R₃` (the reason `L(37a1, 1) = 0` appears on this side).
* `grossPoint_table`: the pairs `(e₁, e₂)` for the 23 fundamental `D` with 37 inert and
  `|D| ≤ 120`; `h = e₁/2 + e₂` is the class number in each case (`[script]` for `h(D)`), and
  `mD_eq_zero`: **`m_D = 0` exactly for `D = −23, −31, −59, −87, −116`** in this range; otherwise
  `m_D = ±2`.

Gross's formula (Gross 1987, `[memory]`) then reads
`L(f_b, 1)·L(f_b ⊗ χ_D, 1)·√|D| = C·m_D²` with `C = (f_b, f_b)_Gross/6`; the analytic half is not
proved here (`GrossZagier/Sheet`, step G0(b)). `[script]` `g0/lval37f.py`: the ratio is
`1.2827215882649…` for all 18 nonzero `m_D`, and the five twists with `m_D = 0` have vanishing
central value (floats, exploration only).

Gross points are Gross's (*Heights and special values of L-series*, 1987, §§ 1–4, `[memory]`);
the ternary form is the one of Gross's and of Kohnen–Zagier's weight-3/2 correspondence. No
novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossZagier

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols

/-! ## Gross's ternary forms at 37 -/

/-- Gross's ternary form of `R₁`: `T = 4·nrd − tr²` on `R₁/ℤ`, of determinant `4·37²`. -/
def SA : Matrix (Fin 3) (Fin 3) ℤ := !![8, -2, -4; -2, 19, 1; -4, 1, 39]

/-- Gross's ternary form of `R₂`. -/
def SC : Matrix (Fin 3) (Fin 3) ℤ := !![15, 2, 7; 2, 20, -4; 7, -4, 23]

theorem two_mul_qf_A_sub_sq (t a b c : ℤ) :
    2 * qf gramA.G t a b c - (2 * t + b + c) ^ 2 = tf SA a b c := by
  simp [qf, tf, gramA, SA]
  ring

theorem two_mul_qf_C_sub_sq (t a b c : ℤ) :
    2 * qf gramC.G t a b c - (2 * t + a + c) ^ 2 = tf SC a b c := by
  simp [qf, tf, gramC, SC]
  ring

/-- **The box for `T_A ≤ 120`**: `|a| ≤ 4`, `|b| ≤ 2`, `|c| ≤ 1`, by sums of squares
(`adjᵢᵢ·T − det·yᵢ² ≥ 0`, `det = 5476`, `adj = (740, 296, 148)` on the diagonal). -/
theorem tf_SA_bound (a b c : ℤ) (h : tf SA a b c ≤ 120) :
    (-(4 : ℕ) ≤ a ∧ a ≤ (4 : ℕ)) ∧ (-(2 : ℕ) ≤ b ∧ b ≤ (2 : ℕ)) ∧
      (-(1 : ℕ) ≤ c ∧ c ≤ (1 : ℕ)) := by
  have e : tf SA a b c = 8 * a ^ 2 + 19 * b ^ 2 + 39 * c ^ 2 - 4 * a * b - 8 * a * c +
      2 * b * c := by
    simp [tf, SA]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (-2 * a + 19 * b + c), sq_nonneg (a - 10 * c)]
  · nlinarith [sq_nonneg (4 * a - b - 2 * c), sq_nonneg c]
  · nlinarith [sq_nonneg (4 * a - b - 2 * c), sq_nonneg b]

/-- **The box for `T_C ≤ 120`**: `|a| ≤ 3`, `|b| ≤ 2`, `|c| ≤ 2`. -/
theorem tf_SC_bound (a b c : ℤ) (h : tf SC a b c ≤ 120) :
    (-(3 : ℕ) ≤ a ∧ a ≤ (3 : ℕ)) ∧ (-(2 : ℕ) ≤ b ∧ b ≤ (2 : ℕ)) ∧
      (-(2 : ℕ) ≤ c ∧ c ≤ (2 : ℕ)) := by
  have e : tf SC a b c = 15 * a ^ 2 + 20 * b ^ 2 + 23 * c ^ 2 + 4 * a * b + 14 * a * c -
      8 * b * c := by
    simp [tf, SC]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (a + 10 * b - 2 * c), sq_nonneg (a + 3 * c)]
  · nlinarith [sq_nonneg (15 * a + 2 * b + 7 * c), sq_nonneg (b - 4 * c)]
  · nlinarith [sq_nonneg (15 * a + 2 * b + 7 * c), sq_nonneg (4 * b - c)]

/-- The number of `y` with `T_A(y) = n`, for `n ≤ 120`. -/
def tableA : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
    2, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 2, 4, 0,
    0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4,
    0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 8, 0]

/-- The number of `y` with `T_C(y) = n`, for `n ≤ 120`. -/
def tableC : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0,
    2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0,
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 2, 4,
    0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 6, 0]

theorem ternCount_SA : ∀ n : ℕ, n < 121 → ternCount SA 4 2 1 n = tableA.getD n 0 := by
  decide +kernel

theorem ternCount_SC : ∀ n : ℕ, n < 121 → ternCount SC 3 2 2 n = tableC.getD n 0 := by
  decide +kernel

theorem ncard_ternSet_SA (n : ℕ) (hn : n < 121) : (ternSet SA n).ncard = tableA.getD n 0 := by
  rw [ncard_ternSet_eq SA n 4 2 1 fun a b c h ↦ tf_SA_bound a b c (by rw [h]; exact_mod_cast
    (by omega : n ≤ 120)), ternCount_SA n hn]

theorem ncard_ternSet_SC (n : ℕ) (hn : n < 121) : (ternSet SC n).ncard = tableC.getD n 0 := by
  rw [ncard_ternSet_eq SC n 3 2 2 fun a b c h ↦ tf_SC_bound a b c (by rw [h]; exact_mod_cast
    (by omega : n ≤ 120)), ternCount_SC n hn]

/-! ## Embeddings and ternary vectors -/

/-- `2·nrd` on `R₁`, as an integer form. -/
def QA (x : Fin 4 → ℤ) : ℤ := qf gramA.G (x 0) (x 1) (x 2) (x 3)

/-- `2·nrd` on `R₂`, as an integer form. -/
def QC (x : Fin 4 → ℤ) : ℤ := qf gramC.G (x 0) (x 1) (x 2) (x 3)

/-- **The embeddings of `O_D` into `R₁` are counted by `T_A`.** -/
theorem ncard_embSet_R1 {D : ℤ} (hD : D < 0) :
    (embSet basisR1 D).ncard = (ternSet SA (-D)).ncard := by
  refine ncard_embSet_eq (fun _ b c ↦ b + c) QA (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) hD
  · rw [two_mul_re_R1]
    push_cast
    ring
  · rw [two_mul_nrd_R1, QA]
  · rw [QA]
    linear_combination two_mul_qf_A_sub_sq (x 0) (x 1) (x 2) (x 3)
  · refine ⟨x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + 10 * x 3 ^ 2 + x 0 * x 2 + x 0 * x 3 -
      x 1 * x 2 - 2 * x 1 * x 3 + x 2 * x 3, ?_⟩
    simp [QA, qf, gramA]
    ring

/-- **The embeddings of `O_D` into `R₂` are counted by `T_C`.** -/
theorem ncard_embSet_R2 {D : ℤ} (hD : D < 0) :
    (embSet basisR2 D).ncard = (ternSet SC (-D)).ncard := by
  refine ncard_embSet_eq (fun a _ c ↦ a + c) QC (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) hD
  · rw [two_mul_re_R2]
    push_cast
    ring
  · rw [two_mul_nrd_R2, QC]
  · rw [QC]
    linear_combination two_mul_qf_C_sub_sq (x 0) (x 1) (x 2) (x 3)
  · refine ⟨x 0 ^ 2 + 4 * x 1 ^ 2 + 5 * x 2 ^ 2 + 6 * x 3 ^ 2 + x 0 * x 1 + x 0 * x 3 +
      x 1 * x 2 + 4 * x 1 * x 3 - 2 * x 2 * x 3, ?_⟩
    simp [QC, qf, gramC]
    ring

/-! ## Gross points -/

/-- `e₁(D)`: the number of embeddings of `O_D` into `R₁`. -/
noncomputable def embA (D : ℤ) : ℕ := (embSet basisR1 D).ncard

/-- `e₂(D)`: the number of embeddings of `O_D` into `R₂` (and into `R₃ ≅ R₂`). -/
noncomputable def embC (D : ℤ) : ℕ := (embSet basisR2 D).ncard

theorem embA_eq {n : ℕ} (hn0 : 0 < n) (hn : n < 121) : embA (-n) = tableA.getD n 0 := by
  rw [embA, ncard_embSet_R1 (by omega), neg_neg, ncard_ternSet_SA n hn]

theorem embC_eq {n : ℕ} (hn0 : 0 < n) (hn : n < 121) : embC (-n) = tableC.getD n 0 := by
  rw [embC, ncard_embSet_R2 (by omega), neg_neg, ncard_ternSet_SC n hn]

/-- `m_D = e₁ − e₂ = ⟨c_D, (2, −1, −1)⟩`, the `37b1`-coordinate of Gross's point. -/
noncomputable def grossM (D : ℤ) : ℤ := (embA D : ℤ) - embC D

/-- **Gross's form of `c_D = (e₁, e₂, e₂)/2`**: the `37a1` part vanishes, and
`Σ_m ⟨c_D, B(m) c_D⟩ qᵐ = (h²/3)·E + (m_D²/6)·f_b` with `h = e₁/2 + e₂`. -/
theorem grossTheta_grossPoint (D : ℤ) :
    grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2) =
      ((((embA D : ℚ) / 2 + embC D) ^ 2 / 3 : ℚ) : ℂ) • eis37 +
        (((grossM D : ℚ) ^ 2 / 6 : ℚ) : ℂ) • form37b := by
  rw [grossTheta_eq]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Rat.cast_zero, zero_smul, add_zero, grossM]
  congr 3 <;> push_cast <;> ring

/-- The 23 fundamental discriminants `D` with `−120 ≤ D < 0` and 37 inert in `ℚ(√D)`, with
`(|D|, e₁, e₂)`. -/
def grossTable : List (ℕ × ℕ × ℕ) :=
  [(8, 2, 0), (15, 0, 2), (19, 2, 0), (20, 0, 2), (23, 2, 2), (24, 0, 2), (31, 2, 2), (35, 0, 2),
    (39, 4, 2), (43, 2, 0), (51, 0, 2), (52, 0, 2), (55, 4, 2), (56, 4, 2), (59, 2, 2), (68, 4, 2),
    (79, 2, 4), (87, 4, 4), (88, 0, 2), (91, 0, 2), (103, 2, 4), (116, 4, 4), (119, 8, 6)]

theorem grossTable_spec : ∀ r ∈ grossTable, 0 < r.1 ∧ r.1 < 121 ∧
    tableA.getD r.1 0 = r.2.1 ∧ tableC.getD r.1 0 = r.2.2 := by
  decide

/-- **The embedding counts at the 23 discriminants**: `e₁(D)`, `e₂(D)` as in `grossTable`. -/
theorem grossPoint_table : ∀ r ∈ grossTable, embA (-(r.1 : ℤ)) = r.2.1 ∧
    embC (-(r.1 : ℤ)) = r.2.2 := by
  intro r hr
  obtain ⟨h0, h1, hA, hC⟩ := grossTable_spec r hr
  exact ⟨(embA_eq h0 h1).trans hA, (embC_eq h0 h1).trans hC⟩

/-- **`m_D = 0` for `D = −23, −31, −59, −87, −116`**: by Gross's formula these are the twists
of `37b1` by `χ_D` (with 37 inert) whose central value vanishes. -/
theorem mD_eq_zero : grossM (-23) = 0 ∧ grossM (-31) = 0 ∧ grossM (-59) = 0 ∧
    grossM (-87) = 0 ∧ grossM (-116) = 0 := by
  have e := fun (n : ℕ) (h0 : 0 < n) (h1 : n < 121) ↦
    (show grossM (-(n : ℤ)) = (tableA.getD n 0 : ℤ) - tableC.getD n 0 by
      rw [grossM, embA_eq h0 h1, embC_eq h0 h1])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (e 23 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 31 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 59 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 87 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 116 (by norm_num) (by norm_num)).trans (by decide)

/-- **`m_D = ±2` at the other 18 discriminants of `grossTable`.** -/
theorem mD_sq_eq_four : ∀ r ∈ grossTable, r.1 ∉ [23, 31, 59, 87, 116] →
    ((r.2.1 : ℤ) - r.2.2) ^ 2 = 4 := by
  decide

end TauTrack.GrossZagier
