module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.LFunction
import TauTrack.GrossZagier.BirchStephens
import Mathlib.Tactic

/-!
# Solution: Birch–Stephens Functional Equation, Analytic Rank Parity, and Congruent Numbers

Proves all seven statements in `TauTrack.BirchStephensCongruent.Challenge` via
`TauTrack.GrossZagier.AtkinLiTwist`, `TauTrack.GrossZagier.CongruentSixtyFour`,
`TauTrack.GrossZagier.BirchStephens`, `TauTrack.GrossZagier.TunnellCongruentNumber`, and
`TauTrack.Zeta12.Rank288`.
-/

@[expose] public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace BirchStephensCongruent

open TauCeti ModularForm
open TauTrack.GrossZagier
open TauTrack.GrossZagier.AtkinLiTwist hiding two_pos
open TauTrack.GrossZagier.CongruentSixtyFour
open TauTrack.GrossZagier.BirchStephens
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0 qExpansion_eta32FormGamma0_coeff)
open TauTrack.BirchSwinnertonDyerCM

/-- A natural number `n` is a congruent number if `n = a b / 2` is the area of a right triangle
with rational sides `a, b, c : ℚ` satisfying `a² + b² = c²`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- The congruent-number elliptic curve `E_n : y² = x³ − n² x` over `ℚ`. -/
noncomputable def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  (⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- `F : ℂ → ℂ` is an entire analytic continuation of the Hasse–Weil `L`-series `W.LSeries` of
`W / ℚ` if `F` is differentiable on all of `ℂ` and agrees with `W.LSeries` for `Re s > 2`. -/
def IsEntireContinuation (W : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 2 < s.re → F s = W.LSeries s

/-- The rank clause of the Birch and Swinnerton-Dyer conjecture for `W / ℚ`: `W.LSeries` admits an
entire continuation to `ℂ`, and every entire continuation `F` has `ord_{s=1} F = rank W(ℚ)`. -/
def BSDRankClause (W : WeierstrassCurve ℚ) : Prop :=
  (∃ F : ℂ → ℂ, IsEntireContinuation W F) ∧
    ∀ F : ℂ → ℂ, IsEntireContinuation W F →
      analyticOrderAt F 1 = Module.finrank ℤ W.toAffine.Point

/-- Conductor factor appearing in the functional equation of `E_n : y² = x³ − n² x` for squarefree
`n ≥ 1`: `32 n²` for odd `n`, `16 n²` for even `n`. This is the classical conductor of `E_n`; the
results here use it only as the level in the functional equation and do not compare it with a
conductor defined from the reduction of `E_n`. -/
def congruentConductor (n : ℕ) : ℕ :=
  if n % 2 = 1 then 32 * n ^ 2 else 16 * n ^ 2

/-- Functional-equation sign factor for `E_n` (squarefree `n ≥ 1`), equal to the Birch–Stephens
(1966) global root number: `−1` when `n ≡ 5, 6, 7 (mod 8)` and `+1` when `n ≡ 1, 2, 3 (mod 8)`. -/
def birchStephensSign (n : ℕ) : ℂ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

/-- Number of integer solutions to `x² + 2 y² + c z² = n`. -/
noncomputable def oddTernaryCount (c n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (n : ℤ)}.ncard

/-- Number of integer solutions to `x² + 4 y² + c z² = m`. -/
noncomputable def evenTernaryCount (c m : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (m : ℤ)}.ncard

/-! ### Alignment Bridges to `TauTrack.GrossZagier` -/

private theorem isCongruentNumber_eq (n : ℕ) :
    IsCongruentNumber n ↔ TunnellCongruentNumber.IsCongruentNumber n :=
  Iff.rfl

private theorem congruentCurve_eq (n : ℕ) :
    congruentCurve n = TunnellCongruentNumber.congruentCurve n :=
  rfl

private theorem congruentConductor_eq (n : ℕ) :
    congruentConductor n = BirchStephens.congruentConductor n :=
  rfl

private theorem birchStephensSign_eq (n : ℕ) :
    birchStephensSign n = BirchStephens.birchStephensSign n :=
  rfl

private theorem oddTernaryCount_eq (c n : ℕ) :
    oddTernaryCount c n = BirchStephens.oddTernaryCount c n :=
  rfl

private theorem evenTernaryCount_eq (c m : ℕ) :
    evenTernaryCount c m = BirchStephens.evenTernaryCount c m :=
  rfl

private theorem isEntireContinuation_L_eta32 :
    IsEntireContinuation (congruentCurve 1)
      (ModularForm.L AtkinLiTwist.two_pos eta32FormGamma0) := by
  refine ⟨CuspForm.differentiable_L AtkinLiTwist.two_pos eta32FormGamma0, fun s hs ↦ ?_⟩
  have hL := CuspForm.LSeries_qExpansion_coeff_eq AtkinLiTwist.two_pos eta32FormGamma0
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  have hL' : ModularForm.L AtkinLiTwist.two_pos eta32FormGamma0 s =
      LSeries (fun m ↦ (UpperHalfPlane.qExpansion 1 eta32FormGamma0).coeff m) s := by
    simpa using hL.symm
  rw [hL', congruentCurve_eq, congruentCurve_one_eq_E32Q, WeierstrassCurve.LSeries]
  congr 1
  funext m
  simp [qExpansion_eta32FormGamma0_coeff, modularity_32a]

private theorem isEntireContinuation_L_eta64 :
    IsEntireContinuation (congruentCurve 2)
      (ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0) := by
  refine ⟨CuspForm.differentiable_L AtkinLiTwist.two_pos eta64FormGamma0, fun s hs ↦ ?_⟩
  have hL := CuspForm.LSeries_qExpansion_coeff_eq AtkinLiTwist.two_pos eta64FormGamma0
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  have hL' : ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 s =
      LSeries (fun m ↦ (UpperHalfPlane.qExpansion 1 eta64FormGamma0).coeff m) s := by
    simpa using hL.symm
  rw [hL', congruentCurve_eq, WeierstrassCurve.LSeries]
  congr 1
  funext m
  exact (modularity_congruentCurve_two m).symm

/-! ### Main Theorems -/

/-- **1. Explicit level-32 and level-64 Dedekind eta cusp forms for `E₁` and `E₂`**. -/
theorem eta32_eta64_cuspforms_fricke_and_central_values (hk : (0 : ℤ) < 2) :
    (∃ f₃₂ : CuspForm ((Gamma0 32).map (mapGL ℝ)) 2,
      (∀ z : ℍ, f₃₂ z = ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (8 * (z : ℂ)) ^ 2) ∧
      (∀ s : ℂ, ModularForm.Λ hk f₃₂ (2 - s) = (32 : ℂ) ^ (s - 1) * ModularForm.Λ hk f₃₂ s) ∧
      IsEntireContinuation (congruentCurve 1) (ModularForm.L hk f₃₂) ∧
      (∃ r : ℝ, 0 < r ∧ ModularForm.L hk f₃₂ 1 = r) ∧
      (∀ t : ℝ, ((32 : ℂ) ^ ((1 + t * Complex.I) / 2) *
        ModularForm.Λ hk f₃₂ (1 + t * Complex.I)).im = 0)) ∧
    (∃ f₆₄ : CuspForm ((Gamma0 64).map (mapGL ℝ)) 2,
      (∀ z : ℍ, f₆₄ z = ModularForm.eta (8 * (z : ℂ)) ^ 8 /
        (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2)) ∧
      (∀ z : ℍ, f₆₄ z = Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) *
        (ModularForm.eta (4 * ((z : ℂ) + (1 / 8 : ℝ))) ^ 2 *
          ModularForm.eta (8 * ((z : ℂ) + (1 / 8 : ℝ))) ^ 2)) ∧
      (∀ s : ℂ, ModularForm.Λ hk f₆₄ (2 - s) = (64 : ℂ) ^ (s - 1) * ModularForm.Λ hk f₆₄ s) ∧
      IsEntireContinuation (congruentCurve 2) (ModularForm.L hk f₆₄) ∧
      (∃ r : ℝ, 0 < r ∧ ModularForm.L hk f₆₄ 1 = r) ∧
      (∀ t : ℝ, ((64 : ℂ) ^ ((1 + t * Complex.I) / 2) *
        ModularForm.Λ hk f₆₄ (1 + t * Complex.I)).im = 0)) := by
  have hkeq : hk = AtkinLiTwist.two_pos := Subsingleton.elim _ _
  subst hkeq
  refine ⟨⟨eta32FormGamma0, eta32FormGamma0_apply, ?_, isEntireContinuation_L_eta32,
      L_eta32_one_eq_real, im_cpow_mul_Λ_eta32FormGamma0⟩,
    ⟨eta64FormGamma0, eta64FormGamma0_apply, ?_, ?_, isEntireContinuation_L_eta64,
      L_eta64_one_eq_real, im_cpow_mul_Λ_eta64FormGamma0⟩⟩
  · intro s
    have h := Λ_two_sub_of_fricke eta32FormGamma0 (ε := 1)
      (by simpa using eta32FormGamma0_fricke) s
    simpa using h
  · intro z
    rw [eta64FormGamma0_eq_shift_eta32 z, eta32FormGamma0_apply]
    simp only [UpperHalfPlane.coe_vadd]
    ring_nf
  · intro s
    have h := Λ_two_sub_of_fricke eta64FormGamma0 (ε := 1)
      (by simpa using eta64FormGamma0_fricke) s
    simpa using h

/-- **2. All-squarefree Birch–Stephens (1966) functional equation**. -/
theorem birch_stephens_functional_equation {n : ℕ} (hsq : Squarefree n) :
    ∃ F Λ : ℂ → ℂ,
      IsEntireContinuation (congruentCurve n) F ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, (∀ k : ℕ, s ≠ -(k : ℂ)) →
        Λ s = (congruentConductor n : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          Complex.Gamma s * F s) ∧
      (∀ s : ℂ, Λ (2 - s) = birchStephensSign n * Λ s) ∧
      (∀ s : ℂ, Λ (starRingEnd ℂ s) = starRingEnd ℂ (Λ s)) ∧
      analyticOrderAt F 1 ≠ ⊤ ∧
      (∀ t : ℝ, (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) → (Λ (1 + t * Complex.I)).im = 0) ∧
      (∀ t : ℝ, (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → (Λ (1 + t * Complex.I)).re = 0) := by
  obtain ⟨F, Λ, _, hFd, hFe, hΛd, hrel, hfe, hconj, hne⟩ :=
    exists_birchStephens_continuation hsq
  refine ⟨F, Λ, ⟨hFd, hFe⟩, hΛd, hrel, hfe, hconj, hne, ?_, ?_⟩
  · intro t hn8
    rw [← Complex.conj_eq_iff_im, ← hconj]
    have h2 : starRingEnd ℂ (1 + (t : ℂ) * Complex.I) = 2 - (1 + (t : ℂ) * Complex.I) := by
      rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h2, hfe, birchStephensSign_of_mod_eight_123 hn8, one_mul]
  · intro t hn8
    have h2 : starRingEnd ℂ (1 + (t : ℂ) * Complex.I) = 2 - (1 + (t : ℂ) * Complex.I) := by
      rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hneg : starRingEnd ℂ (Λ (1 + (t : ℂ) * Complex.I)) = -(Λ (1 + (t : ℂ) * Complex.I)) := by
      rw [← hconj, h2, hfe, birchStephensSign_of_mod_eight_567 hn8, neg_one_mul]
    have hre := congrArg Complex.re hneg
    simp only [Complex.conj_re, Complex.neg_re] at hre
    linarith

/-- **3. Unconditional analytic rank parity and central vanishing**. -/
theorem birch_stephens_analytic_rank_parity_and_central_vanishing {n : ℕ} (hsq : Squarefree n)
    {F : ℂ → ℂ} (hF : IsEntireContinuation (congruentCurve n) F) :
    analyticOrderAt F 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ analyticOrderNatAt F 1 = birchStephensSign n ∧
      ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
      ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) → Even (analyticOrderNatAt F 1)) := by
  obtain ⟨hne, hpar⟩ := analyticOrderAt_congruentCurve_parity hsq hF.1 hF.2
  exact ⟨hne, hpar,
    fun hn8 ↦ birchStephens_central_vanishing hsq hn8 hF.1 hF.2,
    fun hn8 ↦ birchStephens_even_analytic_rank hsq hn8 hF.1 hF.2⟩

/-- **4. Unconditional classification for `n ∈ {1, 2, 3, 5, 6, 7}` and rank-0 BSD for `E₁, E₂, E₃`**. -/
theorem small_congruent_numbers_and_unconditional_bsd_rank_zero :
    (¬ IsCongruentNumber 1 ∧ Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 1) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → ∃ r : ℝ, 0 < r ∧ F 1 = r) ∧
    (¬ IsCongruentNumber 2 ∧ Module.finrank ℤ (congruentCurve 2).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 2) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 2) F → ∃ r : ℝ, 0 < r ∧ F 1 = r) ∧
    (¬ IsCongruentNumber 3 ∧ Module.finrank ℤ (congruentCurve 3).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 3) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 3) F → F 1 ≠ 0) ∧
    (IsCongruentNumber 5 ∧ Module.finrank ℤ (congruentCurve 5).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 5) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
    (IsCongruentNumber 6 ∧ Module.finrank ℤ (congruentCurve 6).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 6) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
    (IsCongruentNumber 7 ∧ Module.finrank ℤ (congruentCurve 7).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 7) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) := by
  have h1_rank : Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 := by
    rw [congruentCurve_eq, congruentCurve_one_eq_E32Q]
    exact finrank_point_E32Q
  have h1_val : ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F →
      ∃ r : ℝ, 0 < r ∧ F 1 = r := fun F hF ↦ by
    have heq := eq_of_entire_congruentCurve hF.1 hF.2
      isEntireContinuation_L_eta32.1 isEntireContinuation_L_eta32.2
    rw [heq]
    exact L_eta32_one_eq_real
  have h1_bsd : BSDRankClause (congruentCurve 1) := by
    refine ⟨⟨_, isEntireContinuation_L_eta32⟩, fun F hF ↦ ?_⟩
    rw [h1_rank, Nat.cast_zero, (hF.1.analyticAt 1).analyticOrderAt_eq_zero]
    obtain ⟨r, hr, hFr⟩ := h1_val F hF
    rw [hFr]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have h2_val : ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 2) F →
      ∃ r : ℝ, 0 < r ∧ F 1 = r := fun F hF ↦ by
    have heq := eq_of_entire_congruentCurve hF.1 hF.2
      isEntireContinuation_L_eta64.1 isEntireContinuation_L_eta64.2
    rw [heq]
    exact L_eta64_one_eq_real
  have h2_bsd : BSDRankClause (congruentCurve 2) := by
    refine ⟨⟨_, isEntireContinuation_L_eta64⟩, fun F hF ↦ ?_⟩
    rw [congruentCurve_eq, finrank_point_congruentCurve_two, Nat.cast_zero,
      (hF.1.analyticAt 1).analyticOrderAt_eq_zero]
    obtain ⟨r, hr, hFr⟩ := h2_val F hF
    rw [hFr]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
  have h3_val : ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 3) F → F 1 ≠ 0 := fun F hF ↦ by
    obtain ⟨F₀, _, hcont, hF₀d, hF₀e, _⟩ := exists_birchStephens_continuation hsq3
    rw [eq_of_entire_congruentCurve hF.1 hF.2 hF₀d hF₀e]
    exact L_congruentCurve_three_one_ne_zero hcont (Set.mem_univ 1)
  have h3_bsd : BSDRankClause (congruentCurve 3) := by
    obtain ⟨F₀, _, _, hF₀d, hF₀e, _⟩ := exists_birchStephens_continuation hsq3
    refine ⟨⟨F₀, hF₀d, hF₀e⟩, fun F hF ↦ ?_⟩
    rw [congruentCurve_eq, finrank_point_congruentCurve_three, Nat.cast_zero,
      (hF.1.analyticAt 1).analyticOrderAt_eq_zero]
    exact h3_val F hF
  have hsq5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hsq6 : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hsq7 : Squarefree (7 : ℕ) := (by decide : Nat.Prime 7).squarefree
  obtain ⟨h5, h6, h7⟩ := isCongruentNumber_five_six_seven
  refine ⟨⟨not_isCongruentNumber_one, h1_rank, h1_bsd, h1_val⟩,
    ⟨not_isCongruentNumber_two, finrank_point_congruentCurve_two, h2_bsd, h2_val⟩,
    ⟨not_isCongruentNumber_three, finrank_point_congruentCurve_three, h3_bsd, h3_val⟩,
    ⟨h5, (isCongruentNumber_iff_finrank_ne_zero (by norm_num)).mp h5,
      fun F hF ↦ birchStephens_central_vanishing hsq5 (Or.inl rfl) hF.1 hF.2⟩,
    ⟨h6, (isCongruentNumber_iff_finrank_ne_zero (by norm_num)).mp h6,
      fun F hF ↦ birchStephens_central_vanishing hsq6 (Or.inr (Or.inl rfl)) hF.1 hF.2⟩,
    ⟨h7, (isCongruentNumber_iff_finrank_ne_zero (by norm_num)).mp h7,
      fun F hF ↦ birchStephens_central_vanishing hsq7 (Or.inr (Or.inr rfl)) hF.1 hF.2⟩⟩

/-- **5. Birch–Stephens congruence and parity from the BSD rank clause**. -/
theorem birch_stephens_congruent_and_parity_of_bsd {n : ℕ} (hsq : Squarefree n)
    (hBSD : BSDRankClause (congruentCurve n)) :
    ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) →
      Odd (Module.finrank ℤ (congruentCurve n).toAffine.Point) ∧ IsCongruentNumber n) ∧
    ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
      Even (Module.finrank ℤ (congruentCurve n).toAffine.Point)) :=
  birchStephens_congruent_of_bsd_rank_clause hsq fun F hFd hFe ↦ hBSD.2 F ⟨hFd, hFe⟩

/-- **6. Central vanishing against Tunnell's ternary counts (`n ≡ 3, 5, 6, 7 mod 8`)**: the
equivalence for `n ≡ 3`, and vanishing of both counts together with `F(1) = 0` for
`n ≡ 5, 6, 7`. -/
theorem tunnell_central_vanishing_mod8_3_5_6_7 :
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F →
        (F 1 = 0 ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n)) ∧
    (∀ {n : ℕ}, Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
      oddTernaryCount 8 n = 0 ∧ oddTernaryCount 32 n = 0 ∧
        ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F → F 1 = 0) ∧
    (∀ {m : ℕ}, Squarefree (2 * m) → (2 * m) % 8 = 6 →
      evenTernaryCount 8 m = 0 ∧ evenTernaryCount 32 m = 0 ∧
        ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve (2 * m)) F → F 1 = 0) :=
  ⟨fun hsq h3 _ hF ↦ tunnell_central_vanishing_mod8_3_5_7 hsq (Or.inl h3) hF.1 hF.2,
   fun hsq h57 ↦
    ⟨oddTernaryCount_eq_zero_of_mod_eight (by norm_num) h57,
      oddTernaryCount_eq_zero_of_mod_eight (by norm_num) h57,
      fun _ hF ↦ (birchStephens_central_vanishing hsq (by omega) hF.1 hF.2).2⟩,
   fun hsq hm8 ↦
    ⟨evenTernaryCount_eq_zero_of_mod_four (by norm_num) (by omega),
      evenTernaryCount_eq_zero_of_mod_four (by norm_num) (by omega),
      fun _ hF ↦ (birchStephens_central_vanishing hsq (Or.inr (Or.inl hm8)) hF.1 hF.2).2⟩⟩

/-- **7. Tunnell's (1983) congruent-number criterion for `n ≡ 3, 5, 6, 7 (mod 8)` from the BSD rank
clause alone**. -/
theorem tunnell_congruent_number_mod8_3_5_6_7_of_bsd :
    (∀ {n : ℕ}, Squarefree n → (n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) →
      BSDRankClause (congruentCurve n) →
        (IsCongruentNumber n ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n)) ∧
    (∀ {m : ℕ}, Squarefree (2 * m) → (2 * m) % 8 = 6 →
      BSDRankClause (congruentCurve (2 * m)) →
        (IsCongruentNumber (2 * m) ↔ evenTernaryCount 8 m = 2 * evenTernaryCount 32 m)) :=
  ⟨fun hsq hn8 hBSD ↦ tunnell_equivalence_mod8_3_5_7 hsq hn8 fun F hFd hFe ↦ hBSD.2 F ⟨hFd, hFe⟩,
   fun hsq hm8 hBSD ↦ tunnell_equivalence_mod8_6 hsq hm8 fun F hFd hFe ↦ hBSD.2 F ⟨hFd, hFe⟩⟩

end BirchStephensCongruent
