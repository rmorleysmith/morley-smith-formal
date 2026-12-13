module

public import TauTrack.GrossZagier.Orders11
public import Mathlib.Tactic

/-!
# Gross points at 11: optimal embeddings, ternary forms, and the height-pairing form

For a fundamental discriminant `D < 0` with 11 inert in `K = ℚ(√D)`, the ring `O_D` embeds in
both maximal orders `O₁`, `O₂` of `B = (−1, −11)` (`Orders11`). With `eᵢ(D) = #embSet` (all
embeddings), `u = |O_D^×|/2` and `wᵢ = |Oᵢ^×|/2 = (2, 3)`, the number of oriented embeddings
modulo `Oᵢ^×` is `hᵢ(D) = eᵢ(D)·u/(2wᵢ)`, and Gross's point is `c_D = h₁(D)e₁ + h₂(D)e₂`, of
degree `h₁ + h₂ = h(D)`.

* `S1`, `S2`: **Gross's ternary forms** `T = 4·nrd − tr²` of `O₁`, `O₂` on `Oᵢ/ℤ`, both of
  determinant `4·11²`; `two_mul_qf_1_sub_sq`, `two_mul_qf_2_sub_sq`: `2Q − tr² = T`.
* `ncard_embSet_O1`, `ncard_embSet_O2`: **`#embSet = #{y : T(y) = |D|}`** (for `D < 0`).
* `tf_S1_bound`, `tf_S2_bound`: the coordinate boxes from sums of squares, and
  `ncard_ternSet_S1`, `ncard_ternSet_S2`: **the counts for `|D| ≤ 120`** (`tab1`, `tab2`,
  kernel-checked).
* `grossTheta11_grossPoint`: **Gross's form of `c_D`**: with `h = u(e₁/4 + e₂/6)` and
  `m_D = e₁ − e₂`, `Σ_m ⟨c_D, T_m c_D⟩qᵐ = (6/5)h²·E + (u²m_D²/20)·f₁₁`, so
  `⟨c_f, c_f⟩ = u²m_D²/20`.
* `grossPoint11_table`: `(e₁, e₂)` for the 17 fundamental `D` with 11 inert and `|D| ≤ 120`;
  `h = u(e₁/4 + e₂/6)` is the class number in each case (`[script]` for `h(D)`), and
  `mD11_eq_zero`: **`m_D = 0` exactly for `D = −47, −103, −119`** in this range.

Gross's formula (Gross 1987, Prop. 11.2, `[memory]`) then reads
`L(f₁₁, 1)·L(f₁₁ ⊗ χ_D, 1)·√|D| = κ·m_D²` with `κ = (f₁₁, f₁₁)_Gross/20`, the units cancelling;
the analytic half is not proved here (`GrossZagier/Sheet`, step G0(b)). `[script]`
`g0/gross11.py`: the ratio is `0.185154362345596…` at all 14 discriminants with `m_D ≠ 0`, and
`L(f₁₁ ⊗ χ_D, 1) = 0` at `D = −47, −103, −119` (floats, exploration only).

Gross points are Gross's (*Heights and special values of L-series*, CMS Conf. Proc. 7 (1987),
§§ 1–4, `[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossZagier

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols

/-! ## Gross's ternary forms at 11 -/

/-- Gross's ternary form of `O₁`: `T = 4·nrd − tr²` on `O₁/ℤ`, of determinant `4·11²`. -/
def S1 : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 11, 0; 2, 0, 12]

/-- Gross's ternary form of `O₂`, of determinant `4·11²`. -/
def S2 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 1, 2; 1, 15, 8; 2, 8, 16]

theorem two_mul_qf_1_sub_sq (t a b c : ℤ) :
    2 * qf gram1.G t a b c - (2 * t + b) ^ 2 = tf S1 a b c := by
  simp [qf, tf, gram1, S1]
  ring

theorem two_mul_qf_2_sub_sq (t a b c : ℤ) :
    2 * qf gram2.G t a b c - (2 * t - a - b) ^ 2 = tf S2 a b c := by
  simp [qf, tf, gram2, S2]
  ring

/-- **The box for `T₁ ≤ 120`**: `|a| ≤ 5`, `|b| ≤ 3`, `|c| ≤ 3`, by sums of squares
(`adjᵢᵢ·T − det·yᵢ² ≥ 0`, `det = 484`, `adj = (132, 44, 44)` on the diagonal). -/
theorem tf_S1_bound (a b c : ℤ) (h : tf S1 a b c ≤ 120) :
    (-(5 : ℕ) ≤ a ∧ a ≤ (5 : ℕ)) ∧ (-(3 : ℕ) ≤ b ∧ b ≤ (3 : ℕ)) ∧
      (-(3 : ℕ) ≤ c ∧ c ≤ (3 : ℕ)) := by
  have e : tf S1 a b c = 4 * a ^ 2 + 11 * b ^ 2 + 12 * c ^ 2 + 4 * a * c := by
    simp [tf, S1]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (a + 6 * c), sq_nonneg b]
  · nlinarith [sq_nonneg (2 * a + c), sq_nonneg c]
  · nlinarith [sq_nonneg (2 * a + c), sq_nonneg b]

/-- **The box for `T₂ ≤ 120`**: `|a| ≤ 6`, `|b| ≤ 3`, `|c| ≤ 3` (`adj = (176, 44, 44)`). -/
theorem tf_S2_bound (a b c : ℤ) (h : tf S2 a b c ≤ 120) :
    (-(6 : ℕ) ≤ a ∧ a ≤ (6 : ℕ)) ∧ (-(3 : ℕ) ≤ b ∧ b ≤ (3 : ℕ)) ∧
      (-(3 : ℕ) ≤ c ∧ c ≤ (3 : ℕ)) := by
  have e : tf S2 a b c = 3 * a ^ 2 + 15 * b ^ 2 + 16 * c ^ 2 + 2 * a * b + 4 * a * c +
      16 * b * c := by
    simp [tf, S2]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (a + 15 * b + 8 * c), sq_nonneg (a + 8 * c)]
  · nlinarith [sq_nonneg (3 * a + b + 2 * c), sq_nonneg (b + 2 * c)]
  · nlinarith [sq_nonneg (3 * a + b + 2 * c), sq_nonneg (2 * b + c)]

/-- The number of `y` with `T₁(y) = n`, for `n ≤ 120`. -/
def tab1 : List ℕ :=
  [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 4, 2, 0, 0, 0, 4, 0, 0, 8, 0, 0, 0, 4, 0, 0, 0, 8,
    0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 12, 8, 0, 0, 0, 0, 0, 0, 4, 8, 0, 0, 8, 12, 0, 0,
    0, 10, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 4, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 8, 12,
    0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 12, 16, 0, 0, 0, 12, 0, 0, 20, 0, 0, 0, 4, 0, 0, 0, 24, 0]

/-- The number of `y` with `T₂(y) = n`, for `n ≤ 120`. -/
def tab2 : List ℕ :=
  [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, 6,
    0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 12, 8, 0, 0, 0, 0, 0, 0, 6, 12, 0, 0, 6, 6, 0, 0,
    0, 6, 0, 0, 6, 0, 0, 0, 18, 0, 0, 0, 8, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18,
    0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 12, 12, 0, 0, 0, 14, 0, 0, 18, 0, 0, 0, 6, 0, 0, 0, 24, 0]

theorem ternCount_S1 : ∀ n : ℕ, n < 121 → ternCount S1 5 3 3 n = tab1.getD n 0 := by
  decide +kernel

theorem ternCount_S2 : ∀ n : ℕ, n < 121 → ternCount S2 6 3 3 n = tab2.getD n 0 := by
  decide +kernel

theorem ncard_ternSet_S1 (n : ℕ) (hn : n < 121) : (ternSet S1 n).ncard = tab1.getD n 0 := by
  rw [ncard_ternSet_eq S1 n 5 3 3 fun a b c h ↦ tf_S1_bound a b c (by rw [h]; exact_mod_cast
    (by omega : n ≤ 120)), ternCount_S1 n hn]

theorem ncard_ternSet_S2 (n : ℕ) (hn : n < 121) : (ternSet S2 n).ncard = tab2.getD n 0 := by
  rw [ncard_ternSet_eq S2 n 6 3 3 fun a b c h ↦ tf_S2_bound a b c (by rw [h]; exact_mod_cast
    (by omega : n ≤ 120)), ternCount_S2 n hn]

/-! ## Embeddings and ternary vectors -/

/-- `2·nrd` on `O₁`, as an integer form. -/
def Q1 (x : Fin 4 → ℤ) : ℤ := qf gram1.G (x 0) (x 1) (x 2) (x 3)

/-- `2·nrd` on `O₂`, as an integer form. -/
def Q2 (x : Fin 4 → ℤ) : ℤ := qf gram2.G (x 0) (x 1) (x 2) (x 3)

/-- **The embeddings of `O_D` into `O₁` are counted by `T₁`.** -/
theorem ncard_embSet_O1 {D : ℤ} (hD : D < 0) :
    (embSet basisO1 D).ncard = (ternSet S1 (-D)).ncard := by
  refine ncard_embSet_eq (fun _ b _ ↦ b) Q1 (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) hD
  · rw [two_mul_re_O1]
  · rw [two_mul_nrd_O1, Q1]
  · rw [Q1]
    linear_combination two_mul_qf_1_sub_sq (x 0) (x 1) (x 2) (x 3)
  · refine ⟨x 0 ^ 2 + x 0 * x 2 + x 1 ^ 2 + x 1 * x 3 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2, ?_⟩
    simp [Q1, qf, gram1]
    ring

/-- **The embeddings of `O_D` into `O₂` are counted by `T₂`.** -/
theorem ncard_embSet_O2 {D : ℤ} (hD : D < 0) :
    (embSet basisO2 D).ncard = (ternSet S2 (-D)).ncard := by
  refine ncard_embSet_eq (fun a b _ ↦ -a - b) Q2 (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) hD
  · rw [two_mul_re_O2]
    push_cast
    ring
  · rw [two_mul_nrd_O2, Q2]
  · rw [Q2]
    linear_combination two_mul_qf_2_sub_sq (x 0) (x 1) (x 2) (x 3)
  · refine ⟨x 0 ^ 2 - x 0 * x 1 - x 0 * x 2 + x 1 ^ 2 + x 1 * x 2 + x 1 * x 3 + 4 * x 2 ^ 2 +
      4 * x 2 * x 3 + 4 * x 3 ^ 2, ?_⟩
    simp [Q2, qf, gram2]
    ring

/-! ## Gross points -/

/-- `e₁(D)`: the number of embeddings of `O_D` into `O₁`. -/
noncomputable def emb1 (D : ℤ) : ℕ := (embSet basisO1 D).ncard

/-- `e₂(D)`: the number of embeddings of `O_D` into `O₂`. -/
noncomputable def emb2 (D : ℤ) : ℕ := (embSet basisO2 D).ncard

theorem emb1_eq {n : ℕ} (hn0 : 0 < n) (hn : n < 121) : emb1 (-n) = tab1.getD n 0 := by
  rw [emb1, ncard_embSet_O1 (by omega), neg_neg, ncard_ternSet_S1 n hn]

theorem emb2_eq {n : ℕ} (hn0 : 0 < n) (hn : n < 121) : emb2 (-n) = tab2.getD n 0 := by
  rw [emb2, ncard_embSet_O2 (by omega), neg_neg, ncard_ternSet_S2 n hn]

/-- `m_D = e₁ − e₂`, the `11a1`-coordinate of Gross's point up to the unit factor `u/2`. -/
noncomputable def grossM11 (D : ℤ) : ℤ := (emb1 D : ℤ) - emb2 D

/-- **Gross's form of `c_D = (e₁u/4)e₁ + (e₂u/6)e₂`**:
`Σ_m ⟨c_D, T_m c_D⟩ qᵐ = (6/5)h²·E + (u²m_D²/20)·f₁₁` with `h = u(e₁/4 + e₂/6)`. -/
theorem grossTheta11_grossPoint (u : ℚ) (D : ℤ) :
    grossTheta11 ((emb1 D : ℚ) * u / 4) ((emb2 D : ℚ) * u / 6) =
      ((6 / 5 * (u * ((emb1 D : ℚ) / 4 + (emb2 D : ℚ) / 6)) ^ 2 : ℚ) : ℂ) • eis11 +
        ((u ^ 2 * (grossM11 D : ℚ) ^ 2 / 20 : ℚ) : ℂ) • form11 := by
  rw [grossTheta11_eq, grossM11]
  congr 3 <;> push_cast <;> ring

/-- The 17 fundamental discriminants `D` with `−120 ≤ D < 0` and 11 inert in `ℚ(√D)`, with
`(|D|, e₁, e₂)`. -/
def grossTable11 : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 2), (4, 2, 0), (15, 4, 6), (20, 4, 6), (23, 8, 6), (31, 8, 6), (47, 12, 12),
    (56, 8, 12), (59, 8, 6), (67, 0, 6), (71, 16, 18), (91, 8, 0), (103, 12, 12), (104, 16, 12),
    (111, 20, 18), (115, 4, 6), (119, 24, 24)]

theorem grossTable11_spec : ∀ r ∈ grossTable11, 0 < r.1 ∧ r.1 < 121 ∧
    tab1.getD r.1 0 = r.2.1 ∧ tab2.getD r.1 0 = r.2.2 := by
  decide

/-- **The embedding counts at the 17 discriminants**: `e₁(D)`, `e₂(D)` as in `grossTable11`. -/
theorem grossPoint11_table : ∀ r ∈ grossTable11, emb1 (-(r.1 : ℤ)) = r.2.1 ∧
    emb2 (-(r.1 : ℤ)) = r.2.2 := by
  intro r hr
  obtain ⟨h0, h1, hA, hC⟩ := grossTable11_spec r hr
  exact ⟨(emb1_eq h0 h1).trans hA, (emb2_eq h0 h1).trans hC⟩

/-- **`m_D = 0` for `D = −47, −103, −119`**: by Gross's formula these are the twists of `11a1`
by `χ_D` (with 11 inert) whose central value vanishes. -/
theorem mD11_eq_zero : grossM11 (-47) = 0 ∧ grossM11 (-103) = 0 ∧ grossM11 (-119) = 0 := by
  have e := fun (n : ℕ) (h0 : 0 < n) (h1 : n < 121) ↦
    (show grossM11 (-(n : ℤ)) = (tab1.getD n 0 : ℤ) - tab2.getD n 0 by
      rw [grossM11, emb1_eq h0 h1, emb2_eq h0 h1])
  refine ⟨?_, ?_, ?_⟩
  · exact (e 47 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 103 (by norm_num) (by norm_num)).trans (by decide)
  · exact (e 119 (by norm_num) (by norm_num)).trans (by decide)

/-- **`m_D ≠ 0` at the other 14 discriminants of `grossTable11`.** -/
theorem mD11_ne_zero : ∀ r ∈ grossTable11, r.1 ∉ [47, 103, 119] → (r.2.1 : ℤ) ≠ r.2.2 := by
  decide

end TauTrack.GrossZagier
