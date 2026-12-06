module

public import TauTrack.Siegel.BlockRestriction
public import TauTrack.Siegel.CuspForm
import Mathlib.Tactic

/-!
# Siegel's `Φ` operator in every degree: the limit formula

For a Siegel modular form `F` of degree `n + 1` (index type `n ⊕ Fin 1`) and weight `k`, and `Z ∈ ℍ_n`,

  `(ΦF)(Z) = lim_{t → ∞} F(diag(Z, it)) = ∑_{M} a(diag(M, 0)) e^{πi⟨M, Z⟩}`.

The degree-two `Φ` of `SiegelPhi.lean` goes through the Fourier–Jacobi expansion, which exists only in degree two;
here the route is the Fourier expansion in degree `n + 1` (`hasSum_fourier`) and dominated convergence
(Mathlib's `tendsto_tsum_of_dominated_convergence`).

* `pinch Z t`: the point `diag(Z, i·max(t, 1))` of `ℍ_{n+1}`; the elliptic factor `ℂ/(ℤ + itℤ)` degenerates to the
  nodal cubic as `t → ∞`.
* `fpair_fromBlocks`: `⟨M, diag(Z, W)⟩ = ⟨M₁₁, Z⟩ + ⟨M₂₂, W⟩`; the off-diagonal blocks pair with `0`.
* `SiegelModularForm.eq_padZero_of_coeff_ne_zero`: **a coefficient `a(M) ≠ 0` with zero corner `M_{∗∗} = 0` has
  `M = diag(M₁₁, 0)`**: a positive semidefinite matrix with a zero diagonal entry has that row and column zero.
* `phiSum F Z = ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}`, and `tendsto_phiSum`: **the limit formula**. The terms with
  corner `M_{∗∗} ≥ 2` carry `e^{−π M_{∗∗} t} → 0`; for `t ≥ 1` every term is bounded by its value at `t = 1`.
* `norm_phiSum_le`: `phiSum F` is bounded on `Im Z ≥ c·1` (`c > 0`), by the bound for `F`.
* `phiSum_smul`: the transformation law of weight `k` in `Z`, from `restrict_smul` by passing to the limit.

S46 stage 1 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex Filter Topology
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-! ## Blocks -/

/-- `M ↦ diag(M, 0)`. -/
def padZero (M : Matrix n n ℤ) : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ := fromBlocks M 0 0 0

theorem padZero_injective : Function.Injective (padZero (n := n)) := by
  intro M N h
  have := congrArg Matrix.toBlocks₁₁ h
  simpa [padZero] using this

/-- The corner entry `M_{∗∗}` of a matrix indexed by `n ⊕ Fin 1`. -/
def corner (M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ) : ℤ := M (Sum.inr 0) (Sum.inr 0)

/-- The point `it` of `ℍ₁`, as a `1 × 1` matrix. -/
noncomputable def itPt (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  (I : ℂ) • cx (t • (1 : Matrix (Fin 1) (Fin 1) ℝ))

theorem isSiegel_itPt {t : ℝ} (ht : 0 < t) : IsSiegel (itPt t) :=
  isSiegel_I_smul_cx (PosDef.one.smul ht)

/-- **The pinch**: `diag(Z, i·max(t, 1)) ∈ ℍ_{n+1}`. -/
noncomputable def pinch (Z : SiegelUpperHalfSpace n) (t : ℝ) : SiegelUpperHalfSpace (n ⊕ Fin 1) :=
  ⟨fromBlocks Z.1 0 0 (itPt (max t 1)),
    isSiegel_fromBlocks Z.2 (isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1)))⟩

theorem fpair_fromBlocks (M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ) (Z : Matrix n n ℂ)
    (W : Matrix (Fin 1) (Fin 1) ℂ) :
    fpair M (fromBlocks Z 0 0 W) = fpair M.toBlocks₁₁ Z + fpair M.toBlocks₂₂ W := by
  simp [fpair, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

theorem fpair_itPt (M : Matrix (Fin 1) (Fin 1) ℤ) (t : ℝ) :
    fpair M (itPt t) = (M 0 0 : ℂ) * (I * t) := by
  simp [fpair, itPt, cx]

/-- The term of index `M` at the pinch: `a(M) e^{πi⟨M₁₁, Z⟩} e^{−π M_{∗∗} s}`, `s = max(t, 1)`. -/
theorem term_pinch (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : SiegelUpperHalfSpace n) (t : ℝ)
    (M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ) :
    F.coeff M * cexp (π * I * fpair M (pinch Z t).1) =
      F.coeff M * cexp (π * I * fpair M.toBlocks₁₁ Z.1) *
        (Real.exp (-(π * corner M * max t 1)) : ℂ) := by
  have h : fpair M (pinch Z t).1 = fpair M.toBlocks₁₁ Z.1 + (corner M : ℂ) * (I * (max t 1 : ℝ)) := by
    rw [pinch, fpair_fromBlocks, fpair_itPt]
    rfl
  rw [h, mul_add, Complex.exp_add, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## A zero corner forces a zero last row and column -/

/-- **A non-zero coefficient with zero corner sits on `diag(M₁₁, 0)`.** -/
theorem SiegelModularForm.eq_padZero_of_coeff_ne_zero (F : SiegelModularForm (n ⊕ Fin 1) k)
    {M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ} (h : F.coeff M ≠ 0) (hc : corner M = 0) :
    M = padZero M.toBlocks₁₁ := by
  have hP := F.posSemidef_of_coeff_ne_zero h
  have hs : M.IsSymm := by
    by_contra hs
    exact h (F.coeff_eq_zero_of_not_isSymm hs)
  set e : n ⊕ Fin 1 → ℝ := Pi.single (Sum.inr 0) 1 with he
  have hq : star e ⬝ᵥ (M.map (Int.cast : ℤ → ℝ)) *ᵥ e = 0 := by
    simp [he, corner] at hc ⊢
    simp [hc]
  have hcol := (hP.dotProduct_mulVec_zero_iff).1 hq
  have hcol' : ∀ i, M i (Sum.inr 0) = 0 := fun i => by
    have := congrFun hcol i
    simpa [he, mulVec, dotProduct, Pi.single_apply] using this
  have hrow : ∀ j, M (Sum.inr 0) j = 0 := fun j => (hs.apply j (Sum.inr 0)).trans (hcol' j)
  ext (i | i) (j | j)
  · rfl
  · rw [Subsingleton.elim j 0, hcol']; rfl
  · rw [Subsingleton.elim i 0, hrow]; rfl
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hcol']; rfl

/-- The corner of a non-zero coefficient is non-negative. -/
theorem SiegelModularForm.corner_nonneg_of_coeff_ne_zero (F : SiegelModularForm (n ⊕ Fin 1) k)
    {M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ} (h : F.coeff M ≠ 0) : 0 ≤ corner M := by
  have hP := F.posSemidef_of_coeff_ne_zero h
  have h1 : (0 : ℝ) ≤ (M (Sum.inr 0) (Sum.inr 0) : ℝ) := by
    simpa using hP.diag_nonneg (i := Sum.inr 0)
  show 0 ≤ M (Sum.inr 0) (Sum.inr 0)
  exact_mod_cast h1

/-! ## The limit formula -/

/-- **The Fourier sum of `ΦF`**: `∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}`. -/
noncomputable def phiSum (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : Matrix n n ℂ) : ℂ :=
  ∑' M : Matrix n n ℤ, F.coeff (padZero M) * cexp (π * I * fpair M Z)

/-- The limit of the term of index `M`: the term itself if the corner is `0`, else `0`. -/
noncomputable def limTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : Matrix n n ℂ)
    (M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ) : ℂ :=
  if corner M = 0 then F.coeff M * cexp (π * I * fpair M.toBlocks₁₁ Z) else 0

theorem tsum_limTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : Matrix n n ℂ) :
    ∑' M, limTerm F Z M = phiSum F Z := by
  rw [phiSum, ← padZero_injective.tsum_eq]
  · refine tsum_congr fun M => ?_
    simp [limTerm, corner, padZero]
  · intro M hM
    rw [Function.mem_support, limTerm] at hM
    split_ifs at hM with hc
    · have h : F.coeff M ≠ 0 := fun h0 => hM (by rw [h0, zero_mul])
      exact ⟨M.toBlocks₁₁, (F.eq_padZero_of_coeff_ne_zero h hc).symm⟩
    · exact absurd rfl hM

/-- **The limit formula for Siegel's `Φ` in every degree**: `F(diag(Z, it)) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` as
`t → ∞`. -/
theorem tendsto_phiSum (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ => F (pinch Z t)) atTop (𝓝 (phiSum F Z.1)) := by
  rw [← tsum_limTerm]
  have hF : ∀ t, F (pinch Z t) = ∑' M, F.coeff M * cexp (π * I * fpair M (pinch Z t).1) :=
    fun t => (F.hasSum_fourier (pinch Z t)).tsum_eq.symm
  simp_rw [hF]
  refine tendsto_tsum_of_dominated_convergence
    (F.summable_norm_fourier (pinch Z 1).2) (fun M => ?_) ?_
  · -- each term converges
    simp_rw [term_pinch]
    by_cases h0 : F.coeff M = 0
    · simp [limTerm, h0]
    by_cases hc : corner M = 0
    · simp [limTerm, hc]
    · have hpos : (0 : ℝ) < corner M :=
        by exact_mod_cast lt_of_le_of_ne (F.corner_nonneg_of_coeff_ne_zero h0) (Ne.symm hc)
      simp only [limTerm, hc, ↓reduceIte]
      have hmax : Tendsto (fun t : ℝ => max t 1) atTop atTop :=
        tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(π * corner M * max t 1))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
        exact hmax.const_mul_atTop (by positivity)
      have := ((Complex.continuous_ofReal.tendsto 0).comp hexp).const_mul
        (F.coeff M * cexp (π * I * fpair M.toBlocks₁₁ Z.1))
      simpa using this
  · -- the bound for `t ≥ 1`
    filter_upwards [eventually_ge_atTop 1] with t ht M
    rw [term_pinch, term_pinch]
    by_cases h0 : F.coeff M = 0
    · simp [h0]
    have hc := F.corner_nonneg_of_coeff_ne_zero h0
    have h1 : max (1 : ℝ) 1 = 1 := max_self 1
    have h2 : max t 1 = t := max_eq_left ht
    have hc' : (0 : ℝ) ≤ corner M := by exact_mod_cast hc
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), h1, h2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hc') (sub_nonneg.2 ht)]

/-! ## Boundedness and the transformation law -/

/-- **`phiSum F` is bounded on every region `Im Z ≥ c·1`, `c > 0`.** -/
theorem norm_phiSum_le (F : SiegelModularForm (n ⊕ Fin 1) k) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ Z : SiegelUpperHalfSpace n,
      (Z.1.map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef → ‖phiSum F Z.1‖ ≤ B := by
  obtain ⟨B, hB⟩ := F.exists_bound_of_pos hc
  refine ⟨B, fun Z hZ => le_of_tendsto (tendsto_phiSum F Z).norm ?_⟩
  filter_upwards [eventually_ge_atTop (max c 1)] with t ht
  refine hB _ ?_
  have ht1 : max t 1 = t := max_eq_left ((le_max_right c 1).trans ht)
  have hct : c ≤ t := (le_max_left c 1).trans ht
  have e : (pinch Z t).1.map Complex.im - c • (1 : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ) =
      fromBlocks (Z.1.map Complex.im - c • (1 : Matrix n n ℝ)) 0 0 ((t - c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    show (fromBlocks Z.1 0 0 (itPt (max t 1))).map Complex.im - _ = _
    rw [ht1]
    ext (i | i) (j | j) <;> simp [itPt, cx, Matrix.one_apply, sub_smul]
  rw [e]
  exact posSemidef_fromBlocks_diag hZ (PosSemidef.one.smul (sub_nonneg.2 hct))

/-- **The transformation law of `ΦF`**: `ΦF(γZ) = det(CZ + D)^k ΦF(Z)` for `γ ∈ Sp(2n, ℤ)`. -/
theorem phiSum_smul (F : SiegelModularForm (n ⊕ Fin 1) k) (γ : symplecticGroup n ℤ)
    (Z : SiegelUpperHalfSpace n) :
    phiSum F (ofInt γ • Z).1 = j (ofInt γ).1 Z.1 ^ k * phiSum F Z.1 := by
  have h1 := tendsto_phiSum F (ofInt γ • Z)
  have h2 := (tendsto_phiSum F Z).const_mul (j (ofInt γ).1 Z.1 ^ k)
  have heq : (fun t : ℝ => F (pinch (ofInt γ • Z) t)) =
      fun t => j (ofInt γ).1 Z.1 ^ k * F (pinch Z t) := by
    funext t
    exact F.restrict_smul γ Z ⟨itPt (max t 1), isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))⟩
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end TauTrack.Siegel
