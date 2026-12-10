module

public import TauTrack.Siegel.FourierDegreeTwo
public import TauTrack.Siegel.Fourier
public import TauTrack.Siegel.ThetaHolomorphic

/-!
# Siegel modular forms of degree two from their Fourier coefficients: the analytic part

Let `A : ℤ³ → ℂ` vanish off the positive semidefinite `(n, r, m)` (`n, m ≥ 0`, `r² ≤ 4nm`) and grow
at most polynomially in `n + m` (`PSDSupported`, `PolyBounded`). Then

  `F_A(Z) = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}`

converges absolutely on `ℍ₂` (`hasSum_fser`), is holomorphic (`isHolomorphic_fser`), bounded on
`Im Z ≥ 1` (`isBoundedAtInfinity_fser`), invariant under the translations `Z ↦ Z + S`
(`slash_gT_fser`), and, in even weight, invariant under `Z ↦ UZUᵀ` as soon as `A` is
(`slash_gU_fser`; `conjT U` is the action of `GL₂(ℤ)` on binary forms).

The estimate behind all of this: if `Im Z ≥ c·1` then `n Y₀₀ + r Y₀₁ + m Y₁₁ ≥ c(n + m)` for every
positive semidefinite `(n, r, m)` (`le_pair`), and `|r| ≤ n + m`, so the terms are dominated by
`(1 + n + m)^K e^{−πc(|n| + |r| + |m|)}`, which is summable over `ℤ³` (`summable_maj`).

This is the analytic half of the Maass lift (`MaassLift.lean`).
-/

@[expose] public section

open Matrix Complex
open scoped Real ComplexOrder

namespace TauTrack.Siegel

/-- `A` vanishes off the positive semidefinite triples. -/
def PSDSupported (A : ℤ × ℤ × ℤ → ℂ) : Prop :=
  ∀ t, A t ≠ 0 → 0 ≤ t.1 ∧ 0 ≤ t.2.2 ∧ t.2.1 ^ 2 ≤ 4 * t.1 * t.2.2

/-- `A` grows at most polynomially. -/
def PolyBounded (A : ℤ × ℤ × ℤ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ K : ℕ, ∀ t, ‖A t‖ ≤ C * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) ^ K

/-! ## The basic estimate -/

/-- **`tr(TY) ≥ c·tr T`** for `T = (n, r/2; r/2, m) ≥ 0` and `Y ≥ c·1`. -/
theorem le_pair {Y : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hY : Y 1 0 = Y 0 1)
    (hP : (Y - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) {n r m : ℤ}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hr : r ^ 2 ≤ 4 * n * m) :
    c * (n + m) ≤ n * Y 0 0 + r * Y 0 1 + m * Y 1 1 := by
  have Q : ∀ x y : ℝ, 0 ≤ (Y 0 0 - c) * x ^ 2 + 2 * Y 0 1 * x * y + (Y 1 1 - c) * y ^ 2 := by
    intro x y
    have h := hP.dotProduct_mulVec_nonneg ![x, y]
    simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, hY] at h
    nlinarith [h]
  have ha := Q 1 0
  have hd := Q 0 1
  have h3 := Q (2 * n) r
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (r : ℝ) ^ 2 ≤ 4 * n * m := by exact_mod_cast hr
  rcases hn'.lt_or_eq with hpos | hzero
  · have key : 0 ≤ 4 * n * ((n : ℝ) * (Y 0 0 - c) + r * Y 0 1 + m * (Y 1 1 - c)) := by
      nlinarith
    have : 0 ≤ (n : ℝ) * (Y 0 0 - c) + r * Y 0 1 + m * (Y 1 1 - c) := by
      by_contra hneg
      push_neg at hneg
      nlinarith
    nlinarith
  · have hr0 : (r : ℝ) = 0 := by
      rw [← hzero] at hr'
      nlinarith [sq_nonneg (r : ℝ)]
    rw [← hzero, hr0]
    nlinarith

theorem abs_le_add_of_psd {n r m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hr : r ^ 2 ≤ 4 * n * m) :
    |(r : ℝ)| ≤ n + m := by
  have hr' : (r : ℝ) ^ 2 ≤ 4 * n * m := by exact_mod_cast hr
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((n : ℝ) - m), sq_nonneg ((r : ℝ) + n + m),
    sq_nonneg ((r : ℝ) - n - m)]

theorem norm_qexp (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖qexp t Z‖ = Real.exp (-(2 * π * (t.1 * (Z 0 0).im + t.2.1 * (Z 0 1).im +
      t.2.2 * (Z 1 1).im))) := by
  rw [qexp, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-! ## The majorant -/

/-- `(1 + |n| + |m|)^K e^{−β(|n| + |r| + |m|)}`. -/
noncomputable def maj (β : ℝ) (K : ℕ) (t : ℤ × ℤ × ℤ) : ℝ :=
  (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) ^ K *
    Real.exp (-(β * (|(t.1 : ℝ)| + |(t.2.1 : ℝ)| + |(t.2.2 : ℝ)|)))

theorem maj_nonneg (β : ℝ) (K : ℕ) (t : ℤ × ℤ × ℤ) : 0 ≤ maj β K t := by
  unfold maj; positivity

theorem summable_pow_exp_int {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    Summable fun x : ℤ ↦ (1 + |(x : ℝ)|) ^ K * Real.exp (-(β * |(x : ℝ)|)) := by
  have hN : Summable fun x : ℕ ↦ (1 + (x : ℝ)) ^ K * Real.exp (-(β * x)) := by
    have h := ((summable_nat_add_iff 1).mpr
      (Real.summable_pow_mul_exp_neg_nat_mul K hβ)).mul_left (Real.exp β)
    refine h.congr fun x ↦ ?_
    push_cast
    rw [show -β * ((x : ℝ) + 1) = -(β * x) + -β by ring, Real.exp_add]
    have : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
    rw [add_comm (x : ℝ) 1]
    linear_combination ((1 + (x : ℝ)) ^ K * Real.exp (-(β * x))) * this
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hN.congr fun x ↦ ?_
    simp
  · refine hN.congr fun x ↦ ?_
    simp

theorem maj_le_prod (β : ℝ) (K : ℕ) (n r m : ℤ) :
    maj β K (n, r, m) ≤ ((1 + |(n : ℝ)|) ^ K * Real.exp (-(β * |(n : ℝ)|))) *
      (Real.exp (-(β * |(r : ℝ)|)) * ((1 + |(m : ℝ)|) ^ K * Real.exp (-(β * |(m : ℝ)|)))) := by
  have h1 : (1 + |(n : ℝ)| + |(m : ℝ)|) ^ K ≤ (1 + |(n : ℝ)|) ^ K * (1 + |(m : ℝ)|) ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [abs_nonneg (n : ℝ), abs_nonneg (m : ℝ)]) K
  have h2 : Real.exp (-(β * (|(n : ℝ)| + |(r : ℝ)| + |(m : ℝ)|))) =
      Real.exp (-(β * |(n : ℝ)|)) * Real.exp (-(β * |(r : ℝ)|)) * Real.exp (-(β * |(m : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e : ((1 + |(n : ℝ)|) ^ K * Real.exp (-(β * |(n : ℝ)|))) *
      (Real.exp (-(β * |(r : ℝ)|)) * ((1 + |(m : ℝ)|) ^ K * Real.exp (-(β * |(m : ℝ)|)))) =
      ((1 + |(n : ℝ)|) ^ K * (1 + |(m : ℝ)|) ^ K) * (Real.exp (-(β * |(n : ℝ)|)) *
        Real.exp (-(β * |(r : ℝ)|)) * Real.exp (-(β * |(m : ℝ)|))) := by ring
  rw [e, maj, h2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem summable_maj {β : ℝ} (hβ : 0 < β) (K : ℕ) : Summable (maj β K) := by
  have hu := summable_pow_exp_int hβ K
  have hv := summable_exp_neg_abs_int hβ
  have hvu := Summable.mul_of_nonneg hv hu (fun x ↦ (Real.exp_pos _).le)
    (fun x ↦ by positivity)
  have huvu := Summable.mul_of_nonneg hu hvu (fun x ↦ by positivity)
    (fun y ↦ by positivity)
  refine Summable.of_nonneg_of_le (maj_nonneg β K) (fun t ↦ ?_) huvu
  obtain ⟨n, r, m⟩ := t
  exact maj_le_prod β K n r m

/-! ## The terms -/

variable {A : ℤ × ℤ × ℤ → ℂ}

theorem PolyBounded.nonneg {C : ℝ} {K : ℕ}
    (hB : ∀ t, ‖A t‖ ≤ C * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) ^ K) : 0 ≤ C := by
  have h := hB 0
  simp at h
  exact (norm_nonneg _).trans h

/-- On `Im W ≥ c·1` the terms are dominated by `C · maj(πc, K)`. -/
theorem norm_term_le_maj (hA : PSDSupported A) {C : ℝ} {K : ℕ}
    (hB : ∀ t, ‖A t‖ ≤ C * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) ^ K)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W 1 0 = W 0 1) {c : ℝ} (hc : 0 < c)
    (hP : (W.map Complex.im - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) (t : ℤ × ℤ × ℤ) :
    ‖A t * qexp t W‖ ≤ C * maj (π * c) K t := by
  have hC := PolyBounded.nonneg hB
  by_cases h0 : A t = 0
  · rw [h0, zero_mul, norm_zero]
    exact mul_nonneg hC (maj_nonneg _ _ _)
  obtain ⟨hn, hm, hr⟩ := hA t h0
  have hle := le_pair (Y := W.map Complex.im) (by simp [hW]) hP hn hm hr
  have habs := abs_le_add_of_psd hn hm hr
  have hn' : (0 : ℝ) ≤ t.1 := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ t.2.2 := by exact_mod_cast hm
  rw [norm_mul, norm_qexp, maj, ← mul_assoc]
  refine mul_le_mul (hB t) ?_ (Real.exp_pos _).le (mul_nonneg hC (by positivity))
  rw [Real.exp_le_exp, abs_of_nonneg hn', abs_of_nonneg hm']
  simp only [Matrix.map_apply] at hle
  have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ π * c)
  nlinarith [Real.pi_pos]

/-! ## The function -/

/-- `F_A(Z) = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}`. -/
noncomputable def fser (A : ℤ × ℤ × ℤ → ℂ) (Z : SiegelUpperHalfSpace (Fin 2)) : ℂ :=
  ∑' t, A t * qexp t Z.1

theorem summable_norm_term (hA : PSDSupported A) (hB : PolyBounded A)
    (Z : SiegelUpperHalfSpace (Fin 2)) : Summable fun t ↦ ‖A t * qexp t Z.1‖ := by
  obtain ⟨C, K, hB⟩ := hB
  obtain ⟨c, hc, hP⟩ := exists_pos_posDef_sub Z.2.2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le_maj hA hB (Z.2.1.apply 0 1) hc hP.posSemidef)
    ((summable_maj (by positivity) K).mul_left C)

theorem hasSum_fser (hA : PSDSupported A) (hB : PolyBounded A)
    (Z : SiegelUpperHalfSpace (Fin 2)) : HasSum (fun t ↦ A t * qexp t Z.1) (fser A Z) :=
  (summable_norm_term hA hB Z).of_norm.hasSum

theorem isBoundedAtInfinity_fser (hA : PSDSupported A) (hB : PolyBounded A) :
    IsBoundedAtInfinity (fser A) := by
  obtain ⟨C, K, hB'⟩ := hB
  refine ⟨1, ∑' t, C * maj (π * 1) K t, fun Z hZ ↦ ?_⟩
  have hs := (summable_maj (β := π * 1) (by positivity) K).mul_left C
  have hle := norm_term_le_maj hA hB' (Z.2.1.apply 0 1) one_pos hZ
  calc ‖fser A Z‖ ≤ ∑' t, ‖A t * qexp t Z.1‖ := norm_tsum_le_tsum_norm
        (summable_norm_term hA ⟨C, K, hB'⟩ Z)
    _ ≤ _ := Summable.tsum_le_tsum hle (summable_norm_term hA ⟨C, K, hB'⟩ Z) hs

/-! ## Holomorphy -/

/-- `X ↦ n X₀₀ + r (X₀₁ + X₁₀)/2 + m X₁₁`. -/
noncomputable def fsLin (t : ℤ × ℤ × ℤ) : (Fin 2 → Fin 2 → ℂ) →L[ℂ] ℂ :=
  (t.1 : ℂ) • ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj 0 : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) +
    ((t.2.1 : ℂ) / 2) • (((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj 0 : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) +
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj 1 : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)))) +
    (t.2.2 : ℂ) • ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj 1 : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)))

theorem fsLin_apply (t : ℤ × ℤ × ℤ) (X : Fin 2 → Fin 2 → ℂ) :
    fsLin t X = t.1 * X 0 0 + t.2.1 / 2 * (X 0 1 + X 1 0) + t.2.2 * X 1 1 := by
  simp [fsLin]; ring

theorem norm_fsLin_le (t : ℤ × ℤ × ℤ) :
    ‖fsLin t‖ ≤ |(t.1 : ℝ)| + |(t.2.1 : ℝ)| + |(t.2.2 : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  have hX : ∀ i j, ‖X i j‖ ≤ ‖X‖ := fun i j ↦ (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
  rw [fsLin_apply]
  calc ‖(t.1 : ℂ) * X 0 0 + t.2.1 / 2 * (X 0 1 + X 1 0) + t.2.2 * X 1 1‖
      ≤ ‖(t.1 : ℂ) * X 0 0‖ + ‖(t.2.1 : ℂ) / 2 * (X 0 1 + X 1 0)‖ + ‖(t.2.2 : ℂ) * X 1 1‖ :=
        norm_add₃_le
    _ ≤ |(t.1 : ℝ)| * ‖X‖ + |(t.2.1 : ℝ)| / 2 * (‖X‖ + ‖X‖) + |(t.2.2 : ℝ)| * ‖X‖ := by
        gcongr
        · rw [norm_mul, Complex.norm_intCast]; gcongr; exact hX 0 0
        · rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (hX 0 1) (hX 1 0))
        · rw [norm_mul, Complex.norm_intCast]; gcongr; exact hX 1 1
    _ = _ := by ring

/-- The term of index `t` as a function on `Fin 2 → Fin 2 → ℂ`. -/
noncomputable def tq (A : ℤ × ℤ × ℤ → ℂ) (t : ℤ × ℤ × ℤ) (X : Fin 2 → Fin 2 → ℂ) : ℂ :=
  A t * cexp (2 * π * I * fsLin t X)

theorem tq_eq (t : ℤ × ℤ × ℤ) (X : Fin 2 → Fin 2 → ℂ) :
    tq A t X = A t * qexp t (symPart (Matrix.of X)) := by
  rw [tq, qexp, fsLin_apply]
  congr 2
  simp [symPart]
  ring

theorem hasFDerivAt_tq (t : ℤ × ℤ × ℤ) (X : Fin 2 → Fin 2 → ℂ) :
    HasFDerivAt (tq A t) (A t • (cexp (2 * π * I * fsLin t X) • ((2 * π * I : ℂ) • fsLin t))) X :=
  ((((fsLin t).hasFDerivAt).const_mul (2 * π * I : ℂ)).cexp).const_mul (A t)

theorem symPart_apply_comm (X : Fin 2 → Fin 2 → ℂ) :
    symPart (Matrix.of X) 1 0 = symPart (Matrix.of X) 0 1 := by
  simp [symPart]; ring

theorem norm_fderiv_tq_le (hA : PSDSupported A) {C : ℝ} {K : ℕ}
    (hB : ∀ t, ‖A t‖ ≤ C * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) ^ K)
    {X : Fin 2 → Fin 2 → ℂ} {c : ℝ} (hc : 0 < c)
    (hP : ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
    (t : ℤ × ℤ × ℤ) :
    ‖A t • (cexp (2 * π * I * fsLin t X) • ((2 * π * I : ℂ) • fsLin t))‖ ≤
      (4 * π * C) * maj (π * c) (K + 1) t := by
  have hC := PolyBounded.nonneg hB
  by_cases h0 : A t = 0
  · rw [norm_smul, h0, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (maj_nonneg _ _ _)
  obtain ⟨hn, hm, hr⟩ := hA t h0
  have habs := abs_le_add_of_psd hn hm hr
  have hn' : (0 : ℝ) ≤ t.1 := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ t.2.2 := by exact_mod_cast hm
  have hq : ‖A t * cexp (2 * π * I * fsLin t X)‖ ≤ C * maj (π * c) K t := by
    have := norm_term_le_maj hA hB (symPart_apply_comm X) hc hP t
    rwa [← tq_eq (A := A), tq] at this
  have hl := norm_fsLin_le t
  rw [norm_smul, norm_smul, norm_smul, ← mul_assoc, ← norm_mul]
  have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
  rw [h2pi]
  have hl' : ‖fsLin t‖ ≤ 2 * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|) := by
    rw [abs_of_nonneg hn', abs_of_nonneg hm'] at hl ⊢
    linarith
  calc ‖A t * cexp (2 * π * I * fsLin t X)‖ * (2 * π * ‖fsLin t‖)
      ≤ C * maj (π * c) K t * (2 * π * (2 * (1 + |(t.1 : ℝ)| + |(t.2.2 : ℝ)|))) :=
        mul_le_mul hq (by gcongr) (by positivity) (mul_nonneg hC (maj_nonneg _ _ _))
    _ = (4 * π * C) * maj (π * c) (K + 1) t := by
        simp only [maj, pow_succ]; ring

theorem differentiableOn_fser (hA : PSDSupported A) (hB : PolyBounded A) :
    DifferentiableOn ℂ (fun X : Fin 2 → Fin 2 → ℂ ↦ ∑' t, tq A t X) (domain (Fin 2)) := by
  obtain ⟨C, K, hB'⟩ := hB
  intro X₀ hX₀
  obtain ⟨c, hc, hP⟩ := exists_pos_posDef_sub hX₀.2
  let g : (Fin 2 → Fin 2 → ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := fun X ↦ imSym X - c • 1
  have hg : Continuous g := continuous_imSym.sub continuous_const
  have ho : IsOpen (g ⁻¹' {A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) |
      (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg
  have hmem : ∀ X, X ∈ g ⁻¹' {A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) |
      (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef} ↔
      ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    fun X ↦ by simp [g, imSym]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho X₀ ((hmem X₀).mpr hP)
  have hf0 : Summable fun t ↦ tq A t X₀ := by
    refine Summable.of_norm_bounded ((summable_maj (β := π * c) (by positivity) K).mul_left C)
      fun t ↦ ?_
    rw [tq_eq]
    exact norm_term_le_maj hA hB' (symPart_apply_comm X₀) hc hP.posSemidef t
  exact (hasFDerivAt_tsum_of_isPreconnected
    ((summable_maj (β := π * c) (by positivity) (K + 1)).mul_left (4 * π * C))
    Metric.isOpen_ball (convex_ball X₀ ε).isPreconnected
    (fun t X _ ↦ hasFDerivAt_tq t X)
    (fun t X hX ↦ norm_fderiv_tq_le hA hB' hc ((hmem X).mp (hball hX)).posSemidef t)
    (Metric.mem_ball_self hε) hf0 (Metric.mem_ball_self hε)).differentiableAt.differentiableWithinAt

theorem isHolomorphic_fser (hA : PSDSupported A) (hB : PolyBounded A) :
    IsHolomorphic (fser A) := by
  refine (differentiableOn_fser hA hB).congr fun X hX ↦ ?_
  rw [extend_apply hX]
  exact tsum_congr fun t ↦ (tq_eq t X).symm

/-! ## Translations -/

theorem qexp_add_ci (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) (S : Matrix (Fin 2) (Fin 2) ℤ) :
    qexp t (Z + ci S) = qexp t Z := by
  rw [qexp, qexp]
  have e : 2 * π * I * (t.1 * (Z + ci S) 0 0 + t.2.1 * (Z + ci S) 0 1 + t.2.2 * (Z + ci S) 1 1) =
      2 * π * I * (t.1 * Z 0 0 + t.2.1 * Z 0 1 + t.2.2 * Z 1 1) +
        ((t.1 * S 0 0 + t.2.1 * S 0 1 + t.2.2 * S 1 1 : ℤ) : ℂ) * (2 * π * I) := by
    simp [ci]; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem slash_gT_fser (k : ℤ) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : S.IsSymm) :
    slash k (ofInt (gT S hS)) (fser A) = fser A := by
  funext Z
  have hden : den (ofInt (gT S hS)).1 Z.1 = 1 := by
    rw [gT, den_ofInt_fromBlocks]; simp
  have hnum : num (ofInt (gT S hS)).1 Z.1 = Z.1 + ci S := by
    rw [gT, num_ofInt_fromBlocks]; simp
  have hact : (ofInt (gT S hS) • Z).1 = Z.1 + ci S := by
    rw [smul_val, act, hden, hnum, inv_one, Matrix.mul_one]
  rw [slash_apply, j, hden, det_one, _root_.one_zpow, one_mul, fser, fser, hact]
  exact tsum_congr fun t ↦ by rw [qexp_add_ci]

/-! ## `GL₂(ℤ)` -/

/-- The action of `U` on binary forms: `T ↦ UᵀTU` in the coordinates `(n, r, m)`, so that
`qexp t (U Z Uᵀ) = qexp (conjT U t) Z`. -/
def conjT (U : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t.1 * U 0 0 ^ 2 + t.2.1 * U 0 0 * U 1 0 + t.2.2 * U 1 0 ^ 2,
   2 * t.1 * U 0 0 * U 0 1 + t.2.1 * (U 0 0 * U 1 1 + U 0 1 * U 1 0) + 2 * t.2.2 * U 1 0 * U 1 1,
   t.1 * U 0 1 ^ 2 + t.2.1 * U 0 1 * U 1 1 + t.2.2 * U 1 1 ^ 2)

theorem qexp_conj (U : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ × ℤ × ℤ) {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : Z 1 0 = Z 0 1) : qexp t (ci U * Z * (ci U)ᵀ) = qexp (conjT U t) Z := by
  rw [qexp, qexp]
  congr 1
  simp [conjT, ci, Matrix.mul_apply, Fin.sum_univ_two, hZ]
  ring

theorem conjT_mul (U U' : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ × ℤ × ℤ) :
    conjT U (conjT U' t) = conjT (U' * U) t := by
  simp only [conjT, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem conjT_one (t : ℤ × ℤ × ℤ) : conjT 1 t = t := by
  obtain ⟨n, r, m⟩ := t
  simp [conjT]

/-- `conjT U` as a bijection of `ℤ³`, for `U V = V U = 1`. -/
def conjTEquiv (U V : Matrix (Fin 2) (Fin 2) ℤ) (hUV : U * V = 1) (hVU : V * U = 1) :
    ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun := conjT U
  invFun := conjT V
  left_inv t := by rw [conjT_mul, hUV, conjT_one]
  right_inv t := by rw [conjT_mul, hVU, conjT_one]

theorem slash_gU_fser {k : ℤ} (hk : Even k) (U V : Matrix (Fin 2) (Fin 2) ℤ) (hUV : U * V = 1)
    (hVU : V * U = 1) (hAU : ∀ t, A (conjT U t) = A t) :
    slash k (ofInt (gU U V hVU)) (fser A) = fser A := by
  funext Z
  have hden : den (ofInt (gU U V hVU)).1 Z.1 = (ci V)ᵀ := by
    rw [gU, den_ofInt_fromBlocks]; simp [ci_transpose]
  have hj : j (ofInt (gU U V hVU)).1 Z.1 ^ (-k) = 1 := by
    rw [j, hden, det_transpose, det_ci]
    have hunit : IsUnit V.det :=
      IsUnit.of_mul_eq_one (b := U.det) (by rw [← det_mul, hVU, det_one])
    rcases Int.isUnit_iff.mp hunit with h | h
    · rw [h]; simp
    · rw [h]; push_cast; rw [_root_.zpow_neg, hk.neg_one_zpow, inv_one]
  rw [slash_apply, hj, one_mul, fser, fser, smul_gU_val]
  have hZ : Z.1 1 0 = Z.1 0 1 := Z.2.1.apply 0 1
  rw [show (fun t ↦ A t * qexp t (ci U * Z.1 * (ci U)ᵀ)) =
      (fun s ↦ A s * qexp s Z.1) ∘ conjTEquiv U V hUV hVU from ?_]
  · exact (conjTEquiv U V hUV hVU).tsum_eq (fun s ↦ A s * qexp s Z.1)
  · funext t
    simp only [Function.comp_apply, conjTEquiv, Equiv.coe_fn_mk]
    rw [qexp_conj U t hZ, hAU]

end TauTrack.Siegel
