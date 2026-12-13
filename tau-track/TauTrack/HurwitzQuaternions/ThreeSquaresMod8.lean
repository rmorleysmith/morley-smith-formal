module

public import TauTrack.HurwitzQuaternions.LatticeShells
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Elementary Three-Squares Existence for `n ≡ 3 (mod 8)`

Proves `r3_ne_zero_of_mod_eight_three : n % 8 = 3 → r3 n ≠ 0` directly from Dirichlet's theorem
on primes in arithmetic progressions, quadratic reciprocity, and Gauss–Seeber `3 × 3` unimodular
lattice reduction (`det S = 1 ⟹ ∃ N, Nᵀ S N = 1`), without invoking Hasse–Minkowski or global
class field theory.

Classical sources: G. L. Dirichlet, *J. Reine Angew. Math.* 40 (1850), 228–232; C. F. Gauss,
*Göttingische gelehrte Anzeigen* (1831), Werke II, 188–196 (review of L. A. Seeber); J.-P. Serre,
*A Course in Arithmetic*, Ch. IV, Appendix.
-/

@[expose] public section

open Matrix

namespace TauTrack.HurwitzQuaternions.ThreeSquaresMod8

open TauTrack.HurwitzQuaternions.LatticeShells

/-! ## Part 1: Gauss–Seeber Reduction of `3 × 3` Positive-Definite Unimodular Matrices -/

/-- A `3 × 3` integer matrix is symmetric and strictly positive-definite on `ℤ³ \ {0}`. -/
def IsPosDefSymm3 (S : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  S.IsSymm ∧ ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)

/-- Trace `S₀₀ + S₁₁ + S₂₂` of a `3 × 3` integer matrix. -/
def tr3 (S : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  S 0 0 + S 1 1 + S 2 2

private lemma isPosDefSymm3_diag_pos {S : Matrix (Fin 3) (Fin 3) ℤ} (hS : IsPosDefSymm3 S)
    (i : Fin 3) : 0 < S i i := by
  have hv : (Pi.single i (1 : ℤ) : Fin 3 → ℤ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have hp := hS.2 (Pi.single i 1) hv
  fin_cases i <;>
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.single_apply] using hp

private lemma tr3_ge_three {S : Matrix (Fin 3) (Fin 3) ℤ} (hS : IsPosDefSymm3 S) :
    3 ≤ tr3 S := by
  have h0 := isPosDefSymm3_diag_pos hS 0
  have h1 := isPosDefSymm3_diag_pos hS 1
  have h2 := isPosDefSymm3_diag_pos hS 2
  unfold tr3
  omega

private lemma isPosDefSymm3_conj {S P : Matrix (Fin 3) (Fin 3) ℤ} (hS : IsPosDefSymm3 S)
    (hP : P.det = 1 ∨ P.det = -1) : IsPosDefSymm3 (Pᵀ * S * P) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.1.eq, Matrix.mul_assoc]
  · have hPv : P.mulVec v ≠ 0 := by
      intro h0
      have hadj : (P.adjugate * P).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
      rcases hP with hd | hd <;> simp [hd, hv] at hadj
    have heq : dotProduct v ((Pᵀ * S * P).mulVec v) =
        dotProduct (P.mulVec v) (S.mulVec (P.mulVec v)) := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [heq]
    exact hS.2 (P.mulVec v) hPv

private lemma det_conj_eq_one {S P : Matrix (Fin 3) (Fin 3) ℤ} (hdet : S.det = 1)
    (hP : P.det = 1 ∨ P.det = -1) : (Pᵀ * S * P).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]
  rcases hP with hd | hd <;> simp [hd]

private lemma det_mul_pm_one {A B : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.det = 1 ∨ A.det = -1) (hB : B.det = 1 ∨ B.det = -1) :
    (A * B).det = 1 ∨ (A * B).det = -1 := by
  rw [Matrix.det_mul]
  rcases hA with ha | ha <;> rcases hB with hb | hb <;> simp [ha, hb]

private def swap01 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
private def swap12 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

private lemma det_swap01 : swap01.det = 1 ∨ swap01.det = -1 := Or.inr (by decide)
private lemma det_swap12 : swap12.det = 1 ∨ swap12.det = -1 := Or.inr (by decide)

private lemma diag_conj_swap01 (S : Matrix (Fin 3) (Fin 3) ℤ) :
    (swap01ᵀ * S * swap01) 0 0 = S 1 1 ∧
    (swap01ᵀ * S * swap01) 1 1 = S 0 0 ∧
    (swap01ᵀ * S * swap01) 2 2 = S 2 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [swap01, Matrix.mul_apply, Fin.sum_univ_three]

private lemma diag_conj_swap12 (S : Matrix (Fin 3) (Fin 3) ℤ) :
    (swap12ᵀ * S * swap12) 0 0 = S 0 0 ∧
    (swap12ᵀ * S * swap12) 1 1 = S 2 2 ∧
    (swap12ᵀ * S * swap12) 2 2 = S 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [swap12, Matrix.mul_apply, Fin.sum_univ_three]

/-- Permuting basis vectors sorts the diagonal `S' 0 0 ≤ S' 1 1 ≤ S' 2 2` without changing `tr3`. -/
private lemma exists_perm_sorted (S : Matrix (Fin 3) (Fin 3) ℤ) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      (P.det = 1 ∨ P.det = -1) ∧
      tr3 (Pᵀ * S * P) = tr3 S ∧
      (Pᵀ * S * P) 0 0 ≤ (Pᵀ * S * P) 1 1 ∧
      (Pᵀ * S * P) 1 1 ≤ (Pᵀ * S * P) 2 2 := by
  have step1 : ∃ P₁ : Matrix (Fin 3) (Fin 3) ℤ,
      (P₁.det = 1 ∨ P₁.det = -1) ∧ tr3 (P₁ᵀ * S * P₁) = tr3 S ∧
      (P₁ᵀ * S * P₁) 0 0 ≤ (P₁ᵀ * S * P₁) 1 1 := by
    by_cases h01 : S 0 0 ≤ S 1 1
    · exact ⟨1, Or.inl Matrix.det_one, by simp, by simpa⟩
    · obtain ⟨e0, e1, e2⟩ := diag_conj_swap01 S
      exact ⟨swap01, det_swap01, by unfold tr3; linarith, by linarith⟩
  obtain ⟨P₁, hP₁_det, hP₁_tr, h01⟩ := step1
  set S₁ := P₁ᵀ * S * P₁
  by_cases h12 : S₁ 1 1 ≤ S₁ 2 2
  · exact ⟨P₁, hP₁_det, hP₁_tr, h01, h12⟩
  · set S₂ := swap12ᵀ * S₁ * swap12
    obtain ⟨f0, f1, f2⟩ := diag_conj_swap12 S₁
    have hP₂_det : (P₁ * swap12).det = 1 ∨ (P₁ * swap12).det = -1 :=
      det_mul_pm_one hP₁_det det_swap12
    have hS₂_eq : (P₁ * swap12)ᵀ * S * (P₁ * swap12) = S₂ := by
      simp [S₂, S₁, Matrix.transpose_mul, Matrix.mul_assoc]
    have htr2 : tr3 S₂ = tr3 S := by
      rw [← hP₁_tr]; unfold tr3; change S₂ 0 0 + S₂ 1 1 + S₂ 2 2 = _; linarith
    by_cases h01' : S₂ 0 0 ≤ S₂ 1 1
    · refine ⟨P₁ * swap12, hP₂_det, ?_, ?_, ?_⟩
      · rw [hS₂_eq]; exact htr2
      · rw [hS₂_eq]; exact h01'
      · rw [hS₂_eq]; linarith
    · set S₃ := swap01ᵀ * S₂ * swap01
      obtain ⟨g0, g1, g2⟩ := diag_conj_swap01 S₂
      have hP₃_det : (P₁ * swap12 * swap01).det = 1 ∨ (P₁ * swap12 * swap01).det = -1 :=
        det_mul_pm_one hP₂_det det_swap01
      have hS₃_eq : (P₁ * swap12 * swap01)ᵀ * S * (P₁ * swap12 * swap01) = S₃ := by
        simp [S₃, ← hS₂_eq, Matrix.transpose_mul, Matrix.mul_assoc]
      have htr3 : tr3 S₃ = tr3 S := by
        rw [← htr2]; unfold tr3; change S₃ 0 0 + S₃ 1 1 + S₃ 2 2 = S₂ 0 0 + S₂ 1 1 + S₂ 2 2
        linarith
      refine ⟨P₁ * swap12 * swap01, hP₃_det, ?_, ?_, ?_⟩
      · rw [hS₃_eq]; exact htr3
      · rw [hS₃_eq]; linarith
      · rw [hS₃_eq]; linarith

private def shear01 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, s, 0; 0, 1, 0; 0, 0, 1]
private def shear02 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, s; 0, 1, 0; 0, 0, 1]
private def shear12 (s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, s; 0, 0, 1]
private def shear012 (s₀ s₁ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, s₀; 0, 1, s₁; 0, 0, 1]

private lemma det_shear01 (s : ℤ) : (shear01 s).det = 1 := by
  simp [shear01, Matrix.det_fin_three]

private lemma det_shear02 (s : ℤ) : (shear02 s).det = 1 := by
  simp [shear02, Matrix.det_fin_three]

private lemma det_shear12 (s : ℤ) : (shear12 s).det = 1 := by
  simp [shear12, Matrix.det_fin_three]

private lemma det_shear012 (s₀ s₁ : ℤ) : (shear012 s₀ s₁).det = 1 := by
  simp [shear012, Matrix.det_fin_three]

private lemma tr3_shear01 {S : Matrix (Fin 3) (Fin 3) ℤ} (hsymm : S.IsSymm) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    tr3 ((shear01 s)ᵀ * S * shear01 s) = tr3 S + (S 0 0 + 2 * s * S 0 1) := by
  have h10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hsymm.eq 0) 1
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold tr3
  simp [shear01, Matrix.mul_apply, Fin.sum_univ_three, h10]
  linear_combination (S 0 0) * hs2

private lemma tr3_shear02 {S : Matrix (Fin 3) (Fin 3) ℤ} (hsymm : S.IsSymm) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    tr3 ((shear02 s)ᵀ * S * shear02 s) = tr3 S + (S 0 0 + 2 * s * S 0 2) := by
  have h20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hsymm.eq 0) 2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold tr3
  simp [shear02, Matrix.mul_apply, Fin.sum_univ_three, h20]
  linear_combination (S 0 0) * hs2

private lemma tr3_shear12 {S : Matrix (Fin 3) (Fin 3) ℤ} (hsymm : S.IsSymm) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    tr3 ((shear12 s)ᵀ * S * shear12 s) = tr3 S + (S 1 1 + 2 * s * S 1 2) := by
  have h21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hsymm.eq 1) 2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold tr3
  simp [shear12, Matrix.mul_apply, Fin.sum_univ_three, h21]
  linear_combination (S 1 1) * hs2

private lemma tr3_shear012 {S : Matrix (Fin 3) (Fin 3) ℤ} (hsymm : S.IsSymm) {s₀ s₁ : ℤ}
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) :
    tr3 ((shear012 s₀ s₁)ᵀ * S * shear012 s₀ s₁) =
      tr3 S + (S 0 0 + S 1 1 + 2 * s₀ * S 0 2 + 2 * s₁ * S 1 2 + 2 * s₀ * s₁ * S 0 1) := by
  have h10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hsymm.eq 0) 1
  have h20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hsymm.eq 0) 2
  have h21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hsymm.eq 1) 2
  have hs₀2 : s₀ ^ 2 = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs₁2 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  unfold tr3
  simp [shear012, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21]
  linear_combination (S 0 0) * hs₀2 + (S 1 1) * hs₁2

/-- **Gauss–Seeber terminal uniqueness for `det = 1`**: a Minkowski-reduced symmetric positive
`3 × 3` integer matrix of determinant `1` is the identity matrix. -/
private lemma eq_one_of_minkowski_reduced {S : Matrix (Fin 3) (Fin 3) ℤ} (hsymm : S.IsSymm)
    (ha1 : 1 ≤ S 0 0) (hab : S 0 0 ≤ S 1 1) (hbc : S 1 1 ≤ S 2 2)
    (hdet : S.det = 1)
    (hd_pos : 0 ≤ S 0 0 + 2 * S 0 1) (hd_neg : 0 ≤ S 0 0 - 2 * S 0 1)
    (he_pos : 0 ≤ S 0 0 + 2 * S 0 2) (he_neg : 0 ≤ S 0 0 - 2 * S 0 2)
    (hf_pos : 0 ≤ S 1 1 + 2 * S 1 2) (hf_neg : 0 ≤ S 1 1 - 2 * S 1 2)
    (h111 : ∀ s₀ s₁ : ℤ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
      0 ≤ S 0 0 + S 1 1 + 2 * s₀ * S 0 2 + 2 * s₁ * S 1 2 + 2 * s₀ * s₁ * S 0 1) :
    S = 1 := by
  set a := S 0 0
  set b := S 1 1
  set c := S 2 2
  set d := S 0 1
  set e := S 0 2
  set f := S 1 2
  have h10 : S 1 0 = d := by simpa [d] using congrFun (congrFun hsymm.eq 0) 1
  have h20 : S 2 0 = e := by simpa [e] using congrFun (congrFun hsymm.eq 0) 2
  have h21 : S 2 1 = f := by simpa [f] using congrFun (congrFun hsymm.eq 1) 2
  have hdet_eq : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 1 := by
    have hd3 := hdet
    rw [Matrix.det_fin_three] at hd3
    simp only [h10, h20, h21] at hd3
    linarith
  set D := |d|
  set E := |e|
  set F := |f|
  have hD0 : 0 ≤ D := abs_nonneg d
  have hE0 : 0 ≤ E := abs_nonneg e
  have hF0 : 0 ≤ F := abs_nonneg f
  have h2D : 2 * D ≤ a := by dsimp [D]; rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h2E : 2 * E ≤ a := by dsimp [E]; rcases abs_cases e with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h2F : 2 * F ≤ b := by dsimp [F]; rcases abs_cases f with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hd2 : d ^ 2 = D ^ 2 := (sq_abs d).symm
  have he2 : e ^ 2 = E ^ 2 := (sq_abs e).symm
  have hf2 : f ^ 2 = F ^ 2 := (sq_abs f).symm
  -- Prove `a = 1`:
  have ha_eq_one : a = 1 := by
    by_contra ha_ne
    have ha2 : 2 ≤ a := by omega
    rcases le_or_gt 0 (d * e * f) with hdef | hdef
    · -- Case 1: `d * e * f ≥ 0`, so `4 * det ≥ a * b * c ≥ 8`.
      have ha0 : 0 ≤ a := by linarith
      have hb0 : 0 ≤ b := by linarith
      have hc0 : 0 ≤ c := by linarith
      have hF_bound : 4 * a * F ^ 2 ≤ a * b * c := by
        calc 4 * a * F ^ 2 = a * (2 * F) ^ 2 := by ring
          _ ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2F 2) ha0
          _ = (a * b) * b := by ring
          _ ≤ (a * b) * c := mul_le_mul_of_nonneg_left hbc (mul_nonneg ha0 hb0)
          _ = a * b * c := by ring
      have hE_bound : 4 * b * E ^ 2 ≤ a * b * c := by
        calc 4 * b * E ^ 2 = b * (2 * E) ^ 2 := by ring
          _ ≤ b * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2E 2) hb0
          _ = (a * b) * a := by ring
          _ ≤ (a * b) * c := mul_le_mul_of_nonneg_left (hab.trans hbc) (mul_nonneg ha0 hb0)
          _ = a * b * c := by ring
      have hD_bound : 4 * c * D ^ 2 ≤ a * b * c := by
        calc 4 * c * D ^ 2 = c * (2 * D) ^ 2 := by ring
          _ ≤ c * a ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2D 2) hc0
          _ = (a * c) * a := by ring
          _ ≤ (a * c) * b := mul_le_mul_of_nonneg_left hab (mul_nonneg ha0 hc0)
          _ = a * b * c := by ring
      have habc8 : 8 ≤ a * b * c := by
        have hbc4 : 4 ≤ b * c := by nlinarith
        have hmul : 2 * 4 ≤ a * (b * c) := mul_le_mul ha2 hbc4 (by norm_num) ha0
        linarith [mul_assoc a b c]
      rw [hd2, he2, hf2] at hdet_eq
      linarith
    · -- Case 2: `d * e * f < 0`, so `d * e * f = -D * E * F` and `2 * (D + E + F) ≤ a + b`.
      have ha0 : 0 ≤ a := by linarith
      have hb0 : 0 ≤ b := by linarith
      have hdef_abs : d * e * f = -(D * E * F) := by
        have h1 : |d * e * f| = D * E * F := by simp [D, E, F, abs_mul]
        rw [abs_of_neg hdef] at h1
        linarith
      let s₀ : ℤ := if 0 ≤ e then -1 else 1
      let s₁ : ℤ := if 0 ≤ f then -1 else 1
      have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp [s₀]; split_ifs <;> simp
      have hs₁ : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
      have hs₀e : s₀ * e = -E := by
        dsimp [s₀, E]
        by_cases he0 : 0 ≤ e
        · simp only [he0, ↓reduceIte, abs_of_nonneg]; ring
        · simp only [he0, ↓reduceIte, abs_of_neg (lt_of_not_ge he0)]; ring
      have hs₁f : s₁ * f = -F := by
        dsimp [s₁, F]
        by_cases hf0 : 0 ≤ f
        · simp only [hf0, ↓reduceIte, abs_of_nonneg]; ring
        · simp only [hf0, ↓reduceIte, abs_of_neg (lt_of_not_ge hf0)]; ring
      have hs₀₁d : s₀ * s₁ * d = -D := by
        have he_ne : e ≠ 0 := by intro h; simp [h] at hdef
        have hf_ne : f ≠ 0 := by intro h; simp [h] at hdef
        dsimp [s₀, s₁, D]
        by_cases he0 : 0 ≤ e <;> by_cases hf0 : 0 ≤ f
        · simp only [he0, hf0, ↓reduceIte]
          have hef_gt : 0 < e * f :=
            mul_pos (lt_of_le_of_ne he0 he_ne.symm) (lt_of_le_of_ne hf0 hf_ne.symm)
          have hd_lt : d < 0 := by
            by_contra hge
            have : 0 ≤ d * (e * f) := mul_nonneg (not_lt.mp hge) hef_gt.le
            linarith
          rw [abs_of_neg hd_lt]; ring
        · simp only [he0, hf0, ↓reduceIte]
          have hef_lt : e * f < 0 :=
            mul_neg_of_pos_of_neg (lt_of_le_of_ne he0 he_ne.symm) (lt_of_not_ge hf0)
          have hd_gt : 0 < d := by
            by_contra hle
            have : 0 ≤ d * (e * f) := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle) hef_lt.le
            linarith
          rw [abs_of_pos hd_gt]; ring
        · simp only [he0, hf0, ↓reduceIte]
          have hef_lt : e * f < 0 :=
            mul_neg_of_neg_of_pos (lt_of_not_ge he0) (lt_of_le_of_ne hf0 hf_ne.symm)
          have hd_gt : 0 < d := by
            by_contra hle
            have : 0 ≤ d * (e * f) := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle) hef_lt.le
            linarith
          rw [abs_of_pos hd_gt]; ring
        · simp only [he0, hf0, ↓reduceIte]
          have hef_gt : 0 < e * f :=
            mul_pos_of_neg_of_neg (lt_of_not_ge he0) (lt_of_not_ge hf0)
          have hd_lt : d < 0 := by
            by_contra hge
            have : 0 ≤ d * (e * f) := mul_nonneg (not_lt.mp hge) hef_gt.le
            linarith
          rw [abs_of_neg hd_lt]; ring
      have hsum_le : 2 * (D + E + F) ≤ a + b := by
        have h := h111 s₀ s₁ hs₀ hs₁
        have h' : 0 ≤ a + b + 2 * (s₀ * e) + 2 * (s₁ * f) + 2 * (s₀ * s₁ * d) := by linarith
        rw [hs₀e, hs₁f, hs₀₁d] at h'
        linarith
      -- Gauss–Seeber inequality `2 * det ≥ a * b * c`:
      have h2det : a * b * c ≤ 2 := by
        set s := D + E
        have hs0 : 0 ≤ s := add_nonneg hD0 hE0
        have hs_le_a : s ≤ a := by linarith
        have h_v2 : 0 ≤ (c - b) * (a * b - 2 * D ^ 2) := by
          have hab_D : 4 * D ^ 2 ≤ a * b := by
            calc 4 * D ^ 2 = (2 * D) ^ 2 := by ring
              _ ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) h2D 2
              _ = a * a := sq a
              _ ≤ a * b := mul_le_mul_of_nonneg_left hab ha0
          exact mul_nonneg (by linarith) (by linarith [sq_nonneg D])
        have h_ident :
            2 * (a * b * c - 2 * (D * E * F) - a * F ^ 2 - b * E ^ 2 - c * D ^ 2) - a * b * c =
              (c - b) * (a * b - 2 * D ^ 2) +
                (a * b ^ 2 - 2 * a * F ^ 2 - 2 * b * s ^ 2 + 4 * D * E * (b - F)) := by
          dsimp [s]
          ring
        have hP0_nonneg : 0 ≤ a * b ^ 2 - 2 * a * F ^ 2 - 2 * b * s ^ 2 + 4 * D * E * (b - F) := by
          rcases le_or_gt (2 * s) a with h2sa | h2sa
          · have h1 : 4 * a * F ^ 2 ≤ a * b ^ 2 := by
              calc 4 * a * F ^ 2 = a * (2 * F) ^ 2 := by ring
                _ ≤ a * b ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith) h2F 2) ha0
            have h2 : 4 * b * s ^ 2 ≤ b * a ^ 2 := by
              calc 4 * b * s ^ 2 = b * (2 * s) ^ 2 := by ring
                _ ≤ b * a ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith) h2sa 2) hb0
            have h3 : 0 ≤ 4 * D * E * (b - F) :=
              mul_nonneg (mul_nonneg (by positivity) hE0) (by linarith)
            have h4 : 0 ≤ a * b ^ 2 - b * a ^ 2 := by
              have : 0 ≤ a * b * (b - a) := mul_nonneg (mul_nonneg ha0 hb0) (by linarith)
              linarith [show a * b * (b - a) = a * b ^ 2 - b * a ^ 2 by ring]
            linarith
          · have hDE_lb : 2 * a * s - a ^ 2 ≤ 4 * D * E := by
              have : 0 ≤ (a - 2 * D) * (a - 2 * E) := mul_nonneg (by linarith) (by linarith)
              have h_exp : (a - 2 * D) * (a - 2 * E) = a ^ 2 - 2 * a * s + 4 * D * E := by
                dsimp [s]; ring
              linarith
            have hbF_nonneg : 0 ≤ b - F := by linarith
            have hDE_term : (2 * a * s - a ^ 2) * (b - F) ≤ 4 * D * E * (b - F) :=
              mul_le_mul_of_nonneg_right hDE_lb hbF_nonneg
            have h2F_ub : 2 * F ≤ a + b - 2 * s := by linarith
            have hcoef : 0 ≤ 2 * a * s - a ^ 2 := by
              have : a * a ≤ a * (2 * s) := mul_le_mul_of_nonneg_left h2sa.le ha0
              linarith [sq a, show a * (2 * s) = 2 * a * s by ring]
            have hF_sq : 4 * a * F ^ 2 ≤ a * (a + b - 2 * s) ^ 2 := by
              calc 4 * a * F ^ 2 = a * (2 * F) ^ 2 := by ring
                _ ≤ a * (a + b - 2 * s) ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith) h2F_ub 2) ha0
            have hF_lin : (2 * a * s - a ^ 2) * (2 * F) ≤ (2 * a * s - a ^ 2) * (a + b - 2 * s) :=
              mul_le_mul_of_nonneg_left h2F_ub hcoef
            have hcore :
                2 * (a * b ^ 2 - 2 * a * F ^ 2 - 2 * b * s ^ 2 + (2 * a * s - a ^ 2) * (b - F)) =
                  (a * (a + b - 2 * s) ^ 2 - 4 * a * F ^ 2) +
                    ((2 * a * s - a ^ 2) * (a + b - 2 * s) - (2 * a * s - a ^ 2) * (2 * F)) +
                    b * (a * (b - a) + (2 * s - a) * (2 * a - 2 * s)) := by
              ring
            have hcore_nonneg :
                0 ≤ b * (a * (b - a) + (2 * s - a) * (2 * a - 2 * s)) :=
              mul_nonneg hb0
                (add_nonneg (mul_nonneg ha0 (by linarith))
                  (mul_nonneg (by linarith) (by linarith)))
            linarith
        have hdet_D : a * b * c - 2 * (D * E * F) - a * F ^ 2 - b * E ^ 2 - c * D ^ 2 = 1 := by
          linear_combination hdet_eq - 2 * hdef_abs + a * hf2 + b * he2 + c * hd2
        linarith
      have habc8 : 8 ≤ a * b * c := by
        have hbc4 : 4 ≤ b * c := by nlinarith
        have hmul : 2 * 4 ≤ a * (b * c) := mul_le_mul ha2 hbc4 (by norm_num) ha0
        linarith [mul_assoc a b c]
      omega
  -- Now `a = 1`, so `d = 0` and `e = 0`, hence `b * c - f^2 = 1`, `b = 1`, `f = 0`, `c = 1`.
  have hd0 : d = 0 := by omega
  have he0 : e = 0 := by omega
  rw [ha_eq_one, hd0, he0] at hdet_eq
  have hbc_f : b * c - f ^ 2 = 1 := by linarith
  have hb_eq_one : b = 1 := by
    have h4f2 : 4 * f ^ 2 ≤ b ^ 2 := by rw [hf2]; nlinarith
    have : 3 * b ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hf0 : f = 0 := by omega
  have hc_eq_one : c = 1 := by
    rw [hb_eq_one, hf0] at hbc_f
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, b, c, d, e, f, ha_eq_one, hb_eq_one, hc_eq_one, hd0, he0, hf0, h10, h20, h21]

/-- Every symmetric positive-definite `3 × 3` integer matrix of determinant `1` is unimodularly
congruent to the identity matrix (`Nᵀ * S * N = 1`). -/
theorem exists_unimodular_conj_eq_one (S : Matrix (Fin 3) (Fin 3) ℤ)
    (hS : IsPosDefSymm3 S) (hdet : S.det = 1) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℤ, (N.det = 1 ∨ N.det = -1) ∧ Nᵀ * S * N = 1 := by
  suffices ∀ t : ℕ, ∀ S : Matrix (Fin 3) (Fin 3) ℤ,
      IsPosDefSymm3 S → S.det = 1 → (tr3 S).toNat = t →
      ∃ N : Matrix (Fin 3) (Fin 3) ℤ, (N.det = 1 ∨ N.det = -1) ∧ Nᵀ * S * N = 1 by
    exact this (tr3 S).toNat S hS hdet rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro S hS hdet ht
    have htr_pos : 3 ≤ tr3 S := tr3_ge_three hS
    obtain ⟨P, hP_det, hP_tr, h01, h12⟩ := exists_perm_sorted S
    set S' := Pᵀ * S * P
    have hS' : IsPosDefSymm3 S' := isPosDefSymm3_conj hS hP_det
    have hdet' : S'.det = 1 := det_conj_eq_one hdet hP_det
    -- Helper: if any unimodular `E` strictly decreases `tr3 S'`, finish by induction hypothesis.
    have step :
        (∃ E : Matrix (Fin 3) (Fin 3) ℤ, (E.det = 1 ∨ E.det = -1) ∧ tr3 (Eᵀ * S' * E) < tr3 S') →
        ∃ N : Matrix (Fin 3) (Fin 3) ℤ, (N.det = 1 ∨ N.det = -1) ∧ Nᵀ * S * N = 1 := by
      rintro ⟨E, hE_det, hlt⟩
      set S'' := Eᵀ * S' * E
      have hS'' : IsPosDefSymm3 S'' := isPosDefSymm3_conj hS' hE_det
      have hdet'' : S''.det = 1 := det_conj_eq_one hdet' hE_det
      have htr''_pos : 3 ≤ tr3 S'' := tr3_ge_three hS''
      have ht_lt : (tr3 S'').toNat < t := by
        rw [← ht, ← hP_tr]
        omega
      obtain ⟨N', hN'_det, hN'_eq⟩ := ih (tr3 S'').toNat ht_lt S'' hS'' hdet'' rfl
      refine ⟨P * E * N', det_mul_pm_one (det_mul_pm_one hP_det hE_det) hN'_det, ?_⟩
      simpa [S'', S', Matrix.transpose_mul, Matrix.mul_assoc] using hN'_eq
    by_cases hd1 : S' 0 0 + 2 * S' 0 1 < 0
    · exact step ⟨shear01 1, Or.inl (det_shear01 1),
        by rw [tr3_shear01 hS'.1 (Or.inl rfl)]; linarith⟩
    by_cases hd2 : S' 0 0 - 2 * S' 0 1 < 0
    · exact step ⟨shear01 (-1), Or.inl (det_shear01 (-1)),
        by rw [tr3_shear01 hS'.1 (Or.inr rfl)]; linarith⟩
    by_cases he1 : S' 0 0 + 2 * S' 0 2 < 0
    · exact step ⟨shear02 1, Or.inl (det_shear02 1),
        by rw [tr3_shear02 hS'.1 (Or.inl rfl)]; linarith⟩
    by_cases he2 : S' 0 0 - 2 * S' 0 2 < 0
    · exact step ⟨shear02 (-1), Or.inl (det_shear02 (-1)),
        by rw [tr3_shear02 hS'.1 (Or.inr rfl)]; linarith⟩
    by_cases hf1 : S' 1 1 + 2 * S' 1 2 < 0
    · exact step ⟨shear12 1, Or.inl (det_shear12 1),
        by rw [tr3_shear12 hS'.1 (Or.inl rfl)]; linarith⟩
    by_cases hf2 : S' 1 1 - 2 * S' 1 2 < 0
    · exact step ⟨shear12 (-1), Or.inl (det_shear12 (-1)),
        by rw [tr3_shear12 hS'.1 (Or.inr rfl)]; linarith⟩
    by_cases h_pp : S' 0 0 + S' 1 1 + 2 * S' 0 2 + 2 * S' 1 2 + 2 * S' 0 1 < 0
    · exact step ⟨shear012 1 1, Or.inl (det_shear012 1 1),
        by rw [tr3_shear012 hS'.1 (Or.inl rfl) (Or.inl rfl)]; linarith⟩
    by_cases h_pm : S' 0 0 + S' 1 1 + 2 * S' 0 2 - 2 * S' 1 2 - 2 * S' 0 1 < 0
    · exact step ⟨shear012 1 (-1), Or.inl (det_shear012 1 (-1)),
        by rw [tr3_shear012 hS'.1 (Or.inl rfl) (Or.inr rfl)]; linarith⟩
    by_cases h_mp : S' 0 0 + S' 1 1 - 2 * S' 0 2 + 2 * S' 1 2 - 2 * S' 0 1 < 0
    · exact step ⟨shear012 (-1) 1, Or.inl (det_shear012 (-1) 1),
        by rw [tr3_shear012 hS'.1 (Or.inr rfl) (Or.inl rfl)]; linarith⟩
    by_cases h_mm : S' 0 0 + S' 1 1 - 2 * S' 0 2 - 2 * S' 1 2 + 2 * S' 0 1 < 0
    · exact step ⟨shear012 (-1) (-1), Or.inl (det_shear012 (-1) (-1)),
        by rw [tr3_shear012 hS'.1 (Or.inr rfl) (Or.inr rfl)]; linarith⟩
    have hS'_one : S' = 1 := by
      refine eq_one_of_minkowski_reduced hS'.1 (isPosDefSymm3_diag_pos hS' 0) h01 h12 hdet'
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
      intro s₀ s₁ hs₀ hs₁
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> linarith
    exact ⟨P, hP_det, hS'_one⟩

/-- When `S` is symmetric positive-definite with `S.det = 1`, `(S.adjugate) 2 2` is a sum of
three integer squares. -/
theorem exists_sum_three_sq_adjugate_22 (S : Matrix (Fin 3) (Fin 3) ℤ)
    (hS : IsPosDefSymm3 S) (hdet : S.det = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = S.adjugate 2 2 := by
  obtain ⟨N, hN_det, hN_eq⟩ := exists_unimodular_conj_eq_one S hS hdet
  let U : Matrix (Fin 3) (Fin 3) ℤ := N.det • N.adjugate
  have hdet_sq : N.det * N.det = 1 := by rcases hN_det with h | h <;> simp [h]
  have hNU : N * U = 1 := by
    dsimp [U]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  have hUN : U * N = 1 := by
    dsimp [U]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  have hS_UU : S = Uᵀ * U := by
    calc S = (N * U)ᵀ * S * (N * U) := by rw [hNU, Matrix.transpose_one, one_mul, mul_one]
      _ = Uᵀ * (Nᵀ * S * N) * U := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hN_eq, mul_one]
  have hS_NNT : S * (N * Nᵀ) = 1 := by
    calc S * (N * Nᵀ) = (Uᵀ * U) * (N * Nᵀ) := by rw [hS_UU]
      _ = Uᵀ * (U * N) * Nᵀ := by simp [Matrix.mul_assoc]
      _ = (N * U)ᵀ := by rw [hUN, mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hNU, Matrix.transpose_one]
  have hadj_eq : S.adjugate = N * Nᵀ := by
    calc S.adjugate = S.adjugate * (S * (N * Nᵀ)) := by rw [hS_NNT, mul_one]
      _ = (S.adjugate * S) * (N * Nᵀ) := by rw [Matrix.mul_assoc]
      _ = N * Nᵀ := by rw [Matrix.adjugate_mul, hdet, one_smul, one_mul]
  refine ⟨N 2 0, N 2 1, N 2 2, ?_⟩
  have h22 := congrFun (congrFun hadj_eq 2) 2
  rw [h22]
  simp [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-! ## Part 2: Dirichlet–Serre Construction of `S` (`det S = 1`, `(adj S)₂₂ = n`) for `n ≡ 3 (mod 8)` -/

private def dirichletMat3 (a b m k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, b, 1; b, m, 0; 1, 0, k]

private lemma isSymm_dirichletMat3 (a b m k : ℤ) : (dirichletMat3 a b m k).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma det_dirichletMat3 (a b m k : ℤ) :
    (dirichletMat3 a b m k).det = (a * m - b ^ 2) * k - m := by
  simp [dirichletMat3, Matrix.det_fin_three]
  ring

private lemma adjugate_dirichletMat3_22 (a b m k : ℤ) :
    (dirichletMat3 a b m k).adjugate 2 2 = a * m - b ^ 2 := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]
  simp [dirichletMat3, Matrix.updateRow_apply]
  ring

private lemma isPosDefSymm3_dirichletMat3 {a b m k N : ℤ} (ha : 0 < a) (hN : 0 < N)
    (hm : b ^ 2 + N = a * m) (hk : m + 1 = N * k) :
    IsPosDefSymm3 (dirichletMat3 a b m k) := by
  refine ⟨isSymm_dirichletMat3 a b m k, fun w hw ↦ ?_⟩
  have haN : 0 < a * N := mul_pos ha hN
  have hcomp :
      a * N * dotProduct w ((dirichletMat3 a b m k).mulVec w) =
        N * (a * w 0 + b * w 1 + w 2) ^ 2 + (N * w 1 - b * w 2) ^ 2 + a * (w 2) ^ 2 := by
    simp [dirichletMat3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    linear_combination (-N * (w 1) ^ 2 - (w 2) ^ 2) * hm + (a * (w 2) ^ 2) * (-hk)
  have hrhs : 0 < N * (a * w 0 + b * w 1 + w 2) ^ 2 + (N * w 1 - b * w 2) ^ 2 + a * (w 2) ^ 2 := by
    by_cases hw2 : w 2 ≠ 0
    · have : 0 < (w 2) ^ 2 := sq_pos_of_ne_zero hw2
      nlinarith [sq_nonneg (a * w 0 + b * w 1 + w 2), sq_nonneg (N * w 1 - b * w 2)]
    · push Not at hw2
      by_cases hw1 : w 1 ≠ 0
      · have : 0 < (N * w 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hN.ne' hw1)
        rw [hw2]
        nlinarith [sq_nonneg (a * w 0 + b * w 1 + 0)]
      · push Not at hw1
        have hw0 : w 0 ≠ 0 := by
          intro hw0
          apply hw
          ext i
          fin_cases i <;> simp [hw0, hw1, hw2]
        have : 0 < (a * w 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hw0)
        rw [hw1, hw2]
        nlinarith
  nlinarith

/-- Every natural number `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_three_sq_of_mod_eight_three {n : ℕ} (hn8 : n % 8 = 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
  by_cases hn3 : n = 3
  · subst hn3
    exact ⟨1, 1, 1, by norm_num⟩
  have hn_gt3 : 3 < n := by omega
  set q8 := n / 8
  have hnq8 : n = 8 * q8 + 3 := by omega
  set a₀ : ℕ := 4 * q8 + 1
  have h2a₀ : 2 * a₀ + 1 = n := by omega
  have ha₀_cop_4 : a₀.Coprime 4 := by
    have : a₀.Coprime 2 := Nat.coprime_two_right.mpr ⟨2 * q8, by omega⟩
    exact this.pow_right 2
  have ha₀_cop_n : a₀.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd a₀ n ∣ a₀ := Nat.gcd_dvd_left a₀ n
    have hd2 : Nat.gcd a₀ n ∣ n := Nat.gcd_dvd_right a₀ n
    obtain ⟨u, hu⟩ := hd1
    obtain ⟨v, hv⟩ := hd2
    refine ⟨v - 2 * u, ?_⟩
    have hle : 2 * u ≤ v := by
      have hpos : 0 < Nat.gcd a₀ n := Nat.gcd_pos_of_pos_left n (by omega)
      nlinarith
    zify [hle] at hu hv ⊢
    nlinarith
  have ha₀_cop : a₀.Coprime (4 * n) := ha₀_cop_4.mul_right ha₀_cop_n
  obtain ⟨p, hpn, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) ha₀_cop
  have hp_mod4 : p % 4 = 1 := by
    have h4 : p ≡ a₀ [MOD 4] := hp_mod.of_dvd ⟨n, rfl⟩
    rw [Nat.ModEq] at h4
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  have hn_mod4 : n % 4 = 3 := by omega
  have hn_dvd_2p1 : (n : ℤ) ∣ 2 * (p : ℤ) + 1 := by
    have hn_mod : p ≡ a₀ [MOD n] := hp_mod.of_dvd ⟨4, mul_comm 4 n⟩
    have h2 : 2 * p + 1 ≡ 2 * a₀ + 1 [MOD n] := (hn_mod.mul_left 2).add_right 1
    rw [h2a₀] at h2
    have hdvd_nat : n ∣ 2 * p + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have := h2
      rw [Nat.ModEq, Nat.mod_self] at this
      exact this
    exact_mod_cast hdvd_nat
  -- Quadratic reciprocity: `jacobiSym (-(n : ℤ)) p = 1`.
  have hjac_neg_n : jacobiSym (-(n : ℤ)) p = 1 := by
    have h1 : jacobiSym (-(n : ℤ)) p = ZMod.χ₄ p * jacobiSym (n : ℤ) p :=
      jacobiSym.neg (n : ℤ) hp_odd
    rw [ZMod.χ₄_nat_one_mod_four hp_mod4, one_mul] at h1
    have hqr : jacobiSym (n : ℤ) p = jacobiSym (p : ℤ) n :=
      jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp_mod4
    have h2pn_mod : (2 * (p : ℤ)) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
      obtain ⟨t, ht⟩ := hn_dvd_2p1
      have : 2 * (p : ℤ) = -1 + (n : ℤ) * t := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have h2p_jac : jacobiSym (2 * (p : ℤ)) n = -1 := by
      rw [jacobiSym.mod_left' h2pn_mod, jacobiSym.at_neg_one hn_odd,
        ZMod.χ₄_nat_three_mod_four hn_mod4]
    have h2_jac : jacobiSym 2 n = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn8]
      decide
    rw [jacobiSym.mul_left, h2_jac] at h2p_jac
    have hpn_jac : jacobiSym (p : ℤ) n = 1 := by linarith
    rw [h1, hqr, hpn_jac]
  -- Extract `b₀ : ℤ` with `(p : ℤ) ∣ b₀^2 + n`:
  have : Fact p.Prime := ⟨hp⟩
  have hnz_mod_p : ((-(n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [Int.cast_neg, neg_eq_zero, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hleg : legendreSym p (-(n : ℤ)) = 1 := by
    rwa [jacobiSym.legendreSym.to_jacobiSym]
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hnz_mod_p).mp hleg
  let b₀ : ℤ := (r.val : ℤ)
  have hp_dvd_b₀ : (p : ℤ) ∣ b₀ ^ 2 + (n : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [b₀]
    rw [ZMod.natCast_zmod_val, sq, ← hr]
    simp
  -- Adjust parity to get `b₁` odd with `(2 * p : ℤ) ∣ b₁^2 + n`:
  let b₁ : ℤ := if b₀ % 2 = 1 then b₀ else b₀ + p
  have hb₁_odd : b₁ % 2 = 1 := by
    have hp2 : (p : ℤ) % 2 = 1 := by omega
    dsimp [b₁]
    split_ifs with h
    · exact h
    · omega
  have hp_dvd_b₁ : (p : ℤ) ∣ b₁ ^ 2 + (n : ℤ) := by
    dsimp [b₁]
    split_ifs with h
    · exact hp_dvd_b₀
    · obtain ⟨w, hw⟩ := hp_dvd_b₀
      exact ⟨w + 2 * b₀ + p, by linarith⟩
  have h2_dvd_b₁ : (2 : ℤ) ∣ b₁ ^ 2 + (n : ℤ) := by
    obtain ⟨w, hw⟩ : ∃ w : ℤ, b₁ = 2 * w + 1 := ⟨b₁ / 2, by omega⟩
    refine ⟨2 * w ^ 2 + 2 * w + 4 * (q8 : ℤ) + 2, ?_⟩
    have hn_int : (n : ℤ) = 8 * (q8 : ℤ) + 3 := by exact_mod_cast hnq8
    rw [hw, hn_int]
    ring
  have h2p_dvd_b₁ : (2 * (p : ℤ)) ∣ b₁ ^ 2 + (n : ℤ) := by
    have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
      exact_mod_cast Nat.coprime_two_left.mpr hp_odd
    exact hcop.mul_dvd h2_dvd_b₁ hp_dvd_b₁
  -- CRT lift to `b ≡ b₁ (mod 2p)` and `b ≡ 1 (mod n)`:
  have hcop_2p_n_nat : Nat.Coprime (2 * p) n := by
    refine (Nat.coprime_two_left.mpr hn_odd).mul_left ?_
    exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd; omega)
  have hbez := Int.gcd_eq_gcd_ab (2 * (p : ℤ)) (n : ℤ)
  have hgcd_one : (Int.gcd (2 * (p : ℤ)) (n : ℤ) : ℤ) = 1 := by
    have : Int.gcd ((2 * p : ℕ) : ℤ) (n : ℤ) = Nat.gcd (2 * p) n := Int.gcd_natCast_natCast _ _
    push_cast at this
    rw [this, hcop_2p_n_nat.gcd_eq_one]
    rfl
  rw [hgcd_one] at hbez
  obtain ⟨b, h2p_dvd_b, hn_dvd_b1⟩ :
      ∃ b : ℤ, (2 * (p : ℤ)) ∣ b ^ 2 + (n : ℤ) ∧ (n : ℤ) ∣ b ^ 2 - 1 := by
    let u := Int.gcdA (2 * (p : ℤ)) (n : ℤ)
    let v := Int.gcdB (2 * (p : ℤ)) (n : ℤ)
    let b := b₁ + 2 * (p : ℤ) * u * (1 - b₁)
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := h2p_dvd_b₁
      refine ⟨w + u * (1 - b₁) * (b + b₁), ?_⟩
      have hb_sub : b - b₁ = 2 * (p : ℤ) * u * (1 - b₁) := by dsimp [b]; ring
      have : b ^ 2 - b₁ ^ 2 = (b - b₁) * (b + b₁) := by ring
      linarith
    · have hb_mod_n : b - 1 = (n : ℤ) * (v * (b₁ - 1)) := by
        dsimp [b]
        linear_combination (b₁ - 1) * hbez
      exact ⟨v * (b₁ - 1) * (b + 1), by linear_combination (b + 1) * hb_mod_n⟩
  obtain ⟨m, hm⟩ := h2p_dvd_b
  have hn_dvd_m1 : (n : ℤ) ∣ m + 1 := by
    have hrel : m + 1 = (2 * (p : ℤ) + 1) * m - (b ^ 2 - 1) - (n : ℤ) := by linarith
    rw [hrel]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hn_dvd_2p1 m) hn_dvd_b1) (dvd_refl _)
  obtain ⟨k, hk⟩ := hn_dvd_m1
  -- Form the unimodular positive-definite `3 × 3` matrix `A₃`:
  have h2p_pos : (0 : ℤ) < 2 * (p : ℤ) := by omega
  have hn_pos_int : (0 : ℤ) < (n : ℤ) := by omega
  have hA₃_det : (dirichletMat3 (2 * (p : ℤ)) b m k).det = 1 := by
    rw [det_dirichletMat3]
    linear_combination (-k) * hm - hk
  have hA₃_pos : IsPosDefSymm3 (dirichletMat3 (2 * (p : ℤ)) b m k) :=
    isPosDefSymm3_dirichletMat3 h2p_pos hn_pos_int hm hk
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_sum_three_sq_adjugate_22 (dirichletMat3 (2 * (p : ℤ)) b m k) hA₃_pos hA₃_det
  have hadj22 : (dirichletMat3 (2 * (p : ℤ)) b m k).adjugate 2 2 = (n : ℤ) := by
    rw [adjugate_dirichletMat3_22]
    linarith
  exact ⟨x, y, z, hxyz.trans hadj22⟩

/-- **Legendre's existence statement at `n ≡ 3 (mod 8)`**: `r₃(n) ≠ 0`. -/
theorem r3_ne_zero_of_mod_eight_three {n : ℕ} (hn8 : n % 8 = 3) : r3 n ≠ 0 := by
  obtain ⟨a, b, c, habc⟩ := exists_sum_three_sq_of_mod_eight_three hn8
  have hmem : ![a, b, c] ∈ shell n := by
    rw [mem_shell_iff, normSq, Fin.sum_univ_three]
    have key : ((a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      simpa [sq_abs] using habc
    simpa using Int.ofNat_inj.mp key
  exact Finset.card_ne_zero_of_mem hmem

end TauTrack.HurwitzQuaternions.ThreeSquaresMod8
