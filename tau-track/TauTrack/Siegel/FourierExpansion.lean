module

public import TauTrack.Siegel.FourierCoeff
import Mathlib.Tactic

/-!
# The Fourier expansion of a Siegel modular form: stage D

For a Siegel modular form `F` of degree `n`, with `a(M) = F.coeff M` (`FourierCoeff.lean`) and
`⟨M, Z⟩ = ∑ M_ij Z_ij`:

* `SiegelModularForm.coeff_eq_zero_of_not_isSymm`: `a(M) = 0` unless `M` is symmetric.
* `SiegelModularForm.coeff_eq_zero_of_odd`: `a(M) = 0` unless the diagonal of `M` is even.
* `SiegelModularForm.coeff_eq_zero_of_neg`: `a(M) = 0` if `vᵀ M v < 0` for some real `v`.
* `SiegelModularForm.posSemidef_of_coeff_ne_zero`: so `a(M) ≠ 0` only for `M` positive
  semidefinite.
* `SiegelModularForm.hasSum_fourier`: **`F(Z) = ∑_M a(M) e^{πi ⟨M, Z⟩}`**, absolutely convergent
  (`summable_norm_fourier`), for every `Z ∈ ℍ_n`.
* `SiegelModularForm.exists_bound_of_pos`: **`F` is bounded on every region `Im Z ≥ c·1`,
  `c > 0`.** The definition only asks for one such region.

With `T = M/2` (half-integral, since the diagonal of `M` is even) this is the usual
`F(Z) = ∑_{T ≥ 0} a(T) e^{2πi tr(TZ)}`.

Batch S4, stage D (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex MeasureTheory
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-! ## The real pairing -/

/-- The pairing `∑_{i,j} M_ij Y_ij = tr(Mᵀ Y)` of an integral with a real matrix. -/
def rpair (M : Matrix n n ℤ) (Y : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, (M i j : ℝ) * Y i j

theorem rpair_add (M : Matrix n n ℤ) (Y Y' : Matrix n n ℝ) :
    rpair M (Y + Y') = rpair M Y + rpair M Y' := by
  simp only [rpair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem rpair_smul (M : Matrix n n ℤ) (c : ℝ) (Y : Matrix n n ℝ) :
    rpair M (c • Y) = c * rpair M Y := by
  simp only [rpair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rpair_one (M : Matrix n n ℤ) : rpair M 1 = ((M.trace : ℤ) : ℝ) := by
  simp [rpair, Matrix.one_apply, Matrix.trace]

theorem rpair_eq_trace (M : Matrix n n ℤ) (Y : Matrix n n ℝ) :
    rpair M Y = ((M.map (Int.cast : ℤ → ℝ))ᵀ * Y).trace := by
  simp only [rpair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply]
  exact Finset.sum_comm

theorem rpair_vecMulVec (M : Matrix n n ℤ) (v : n → ℝ) :
    rpair M (vecMulVec v v) = v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v) := by
  simp only [rpair, vecMulVec_apply, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem fpair_im (M : Matrix n n ℤ) (Z : Matrix n n ℂ) :
    (fpair M Z).im = rpair M (Z.map Complex.im) := by
  simp [fpair, rpair, Complex.im_sum]

/-- The size of the exponential `e^{πi ⟨M, Z⟩}` is `e^{−π ⟨M, Im Z⟩}`. -/
theorem norm_cexp_fpair (M : Matrix n n ℤ) (Z : Matrix n n ℂ) :
    ‖cexp (π * I * fpair M Z)‖ = Real.exp (-(π * rpair M (Z.map Complex.im))) := by
  rw [Complex.norm_exp, ← fpair_im]
  congr 1
  simp [mul_assoc]

/-- For `M` and `Y` positive semidefinite, `⟨M, Y⟩ ≥ 0`. -/
theorem rpair_nonneg {M : Matrix n n ℤ} (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef)
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) : 0 ≤ rpair M Y := by
  have hs : (M.map (Int.cast : ℤ → ℝ))ᵀ = M.map (Int.cast : ℤ → ℝ) := by
    have := hM.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [rpair_eq_trace, hs]
  exact trace_mul_nonneg_of_posSemidef hM hY

/-- On the region `Y ≥ c·1`: `⟨M, Y⟩ ≥ c · tr M` for `M` positive semidefinite. -/
theorem le_rpair {M : Matrix n n ℤ} (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef)
    {Y : Matrix n n ℝ} {c : ℝ} (hY : (Y - c • (1 : Matrix n n ℝ)).PosSemidef) :
    c * rpair M 1 ≤ rpair M Y := by
  have h := rpair_nonneg hM hY
  have e : Y = (Y - c • (1 : Matrix n n ℝ)) + c • 1 := by abel
  rw [e, rpair_add, rpair_smul]
  linarith

/-! ## Base points on the imaginary axis -/

theorem map_im_I_smul_cx (Y : Matrix n n ℝ) : ((I : ℂ) • cx Y).map Complex.im = Y := by
  ext i j
  simp [cx]

theorem isSiegel_I_smul_cx {Y : Matrix n n ℝ} (hY : Y.PosDef) : IsSiegel ((I : ℂ) • cx Y) := by
  have hs : Y.IsSymm := by
    have := hY.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_smul, (cx_isSymm hs).eq]
  · rw [map_im_I_smul_cx]
    exact hY

theorem isSiegel_basePoint : IsSiegel ((I : ℂ) • (1 : Matrix n n ℂ)) :=
  ⟨I_smul_one_isSymm, by rw [map_im_I_smul_one]; exact Matrix.PosDef.one⟩

/-- The slice is a value of `F`. -/
theorem slice_eq (F : SiegelUpperHalfSpace n → ℂ) {W : Matrix n n ℂ} (hW : IsSiegel W)
    (x : n × n → ℝ) :
    slice F W x = F ⟨W + cx (symOf x), isSiegel_add_cx hW (symOf_isSymm x)⟩ :=
  extend_of_isSiegel F _

/-- A bound for the slice at `W` bounds every Fourier coefficient:
`|a(M)| e^{−π ⟨M, Im W⟩} ≤ B`. -/
theorem SiegelModularForm.norm_coeff_mul_exp_le (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) {B : ℝ} (hB : ∀ x, ‖slice F W x‖ ≤ B) (M : Matrix n n ℤ) :
    ‖F.coeff M‖ * Real.exp (-(π * rpair M (W.map Complex.im))) ≤ B := by
  have h : ‖fc F W M‖ ≤ B := norm_mFourierCoeff_torusLift_le hB (fun p : n × n => M p.1 p.2)
  rwa [F.fc_eq hW, norm_mul, norm_cexp_fpair] at h

/-! ## The support of the coefficients -/

/-- **`a(M) = 0` if `vᵀ M v < 0` for some real vector `v`.** Move `Im Z` to infinity in the
direction `v vᵀ`: the form stays bounded while `e^{−π ⟨M, Im Z⟩}` grows. -/
theorem SiegelModularForm.coeff_eq_zero_of_neg (F : SiegelModularForm n k) (M : Matrix n n ℤ)
    {v : n → ℝ} (hv : v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v) < 0) : F.coeff M = 0 := by
  obtain ⟨c, B, hbd⟩ := F.bdd
  have hc₁ : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hvv : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have key : ∀ l : ℝ, 0 ≤ l →
      ‖F.coeff M‖ * Real.exp (-(π * max c 1 * rpair M 1)) *
        Real.exp (π * l * (-(v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v)))) ≤ B := by
    intro l hl
    have hY : (max c 1 • (1 : Matrix n n ℝ) + l • vecMulVec v v).PosDef :=
      (Matrix.PosDef.one.smul hc₁).add_posSemidef (hvv.smul hl)
    have hW := isSiegel_I_smul_cx hY
    have hB : ∀ x, ‖slice F (I • cx (max c 1 • (1 : Matrix n n ℝ) + l • vecMulVec v v)) x‖ ≤ B := by
      intro x
      rw [slice_eq F hW]
      apply hbd
      change ((I • cx (max c 1 • (1 : Matrix n n ℝ) + l • vecMulVec v v) +
        cx (symOf x)).map Complex.im - c • 1).PosSemidef
      rw [map_im_add_cx, map_im_I_smul_cx]
      have e : max c 1 • (1 : Matrix n n ℝ) + l • vecMulVec v v - c • 1 =
          (max c 1 - c) • 1 + l • vecMulVec v v := by
        rw [sub_smul]
        abel
      rw [e]
      exact (PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _))).add (hvv.smul hl)
    have h := F.norm_coeff_mul_exp_le hW hB M
    rw [map_im_I_smul_cx, rpair_add, rpair_smul, rpair_smul, rpair_vecMulVec] at h
    have e2 : Real.exp (-(π * (max c 1 * rpair M 1 +
        l * (v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v))))) =
        Real.exp (-(π * max c 1 * rpair M 1)) *
          Real.exp (π * l * (-(v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v)))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e2, ← mul_assoc] at h
    exact h
  by_contra ha
  have hA : 0 < ‖F.coeff M‖ * Real.exp (-(π * max c 1 * rpair M 1)) :=
    mul_pos (norm_pos_iff.mpr ha) (Real.exp_pos _)
  have hq : 0 < -(v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v)) := neg_pos.mpr hv
  generalize ‖F.coeff M‖ * Real.exp (-(π * max c 1 * rpair M 1)) = A at key hA
  generalize -(v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ) *ᵥ v)) = q at key hq
  have hl0 : 0 ≤ (|B| + 1) / (A * π * q) := by positivity
  have h1 := key _ hl0
  have h2 := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (π * ((|B| + 1) / (A * π * q)) * q)) hA.le
  have h3 : A * (π * ((|B| + 1) / (A * π * q)) * q) = |B| + 1 := by
    field_simp
  rw [mul_add, mul_one, h3] at h2
  linarith [le_abs_self B]

/-- The coefficient of the slice at a matrix that is not symmetric vanishes: the slice is
invariant under antisymmetric shifts. -/
theorem SiegelModularForm.fc_eq_zero_of_not_isSymm (F : SiegelModularForm n k)
    {W : Matrix n n ℂ} (hW : IsSiegel W) {M : Matrix n n ℤ} (hM : ¬ M.IsSymm) :
    fc F W M = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M j i ≠ M i j := by
    by_contra h
    push Not at h
    exact hM (Matrix.IsSymm.ext h)
  have hr : ((M i j : ℝ) - M j i) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hij (Int.cast_injective h).symm
  set t : ℝ := 1 / (2 * ((M i j : ℝ) - M j i)) with ht
  have hsym : symOf (Pi.single (i, j) t - Pi.single (j, i) t : n × n → ℝ) = 0 := by
    ext k l
    simp only [symOf, Matrix.of_apply, Pi.sub_apply, Pi.single_apply, Matrix.zero_apply,
      Prod.mk.injEq]
    simp only [and_comm (a := l = i), and_comm (a := l = j)]
    ring
  have hsumR : ∑ p : n × n, (M p.1 p.2 : ℝ) * (Pi.single (i, j) t - Pi.single (j, i) t :
      n × n → ℝ) p = 1 / 2 := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ht]
    field_simp
  have hsum : ∑ p : n × n, (M p.1 p.2 : ℂ) * (((Pi.single (i, j) t - Pi.single (j, i) t :
      n × n → ℝ) p : ℝ) : ℂ) = 1 / 2 := by
    have := congrArg (Complex.ofReal) hsumR
    push_cast at this ⊢
    exact this
  have h := F.fc_add_symOf hW (Pi.single (i, j) t - Pi.single (j, i) t) M
  rw [hsym, cx_zero, add_zero, hsum] at h
  have hexp : cexp (2 * π * I * (1 / 2)) = -1 := by
    have : (2 : ℂ) * π * I * (1 / 2) = π * I := by ring
    rw [this, Complex.exp_pi_mul_I]
  rw [hexp] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **`a(M) = 0` unless `M` is symmetric.** -/
theorem SiegelModularForm.coeff_eq_zero_of_not_isSymm (F : SiegelModularForm n k)
    {M : Matrix n n ℤ} (hM : ¬ M.IsSymm) : F.coeff M = 0 := by
  rw [SiegelModularForm.coeff, F.fc_eq_zero_of_not_isSymm isSiegel_basePoint hM, zero_mul]

/-- Integral symmetric translations of the base point do not change the coefficients. -/
theorem SiegelModularForm.fc_add_ci (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) {S : Matrix n n ℤ} (hS : S.IsSymm) (M : Matrix n n ℤ) :
    fc F (W + ci S) M = fc F W M := by
  unfold fc
  congr 2
  funext x
  have h1 := isSiegel_add_cx hW (symOf_isSymm x)
  have e : W + ci S + cx (symOf x) = W + cx (symOf x) + ci S := by abel
  unfold slice
  rw [e, extend_of_isSiegel F (isSiegel_add_ci h1 hS), extend_of_isSiegel F h1]
  exact F.map_add_ci ⟨_, h1⟩ hS

theorem SiegelModularForm.fc_eq_zero_of_odd (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) {M : Matrix n n ℤ} {i : n} (hi : Odd (M i i)) : fc F W M = 0 := by
  have hS : (Matrix.of fun k l : n => if k = i ∧ l = i then (1 : ℤ) else 0).IsSymm := by
    ext k l
    simp [and_comm]
  have hb : cx (symOf (Pi.single (i, i) (1 / 2) : n × n → ℝ)) =
      ci (Matrix.of fun k l : n => if k = i ∧ l = i then (1 : ℤ) else 0) := by
    ext k l
    simp only [cx, ci, symOf, Matrix.map_apply, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq]
    simp only [and_comm (a := l = i)]
    split_ifs <;> norm_num
  have hsumR : ∑ p : n × n, (M p.1 p.2 : ℝ) * (Pi.single (i, i) (1 / 2) : n × n → ℝ) p =
      (M i i : ℝ) / 2 := by
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hsum : ∑ p : n × n, (M p.1 p.2 : ℂ) * (((Pi.single (i, i) (1 / 2) : n × n → ℝ) p : ℝ) : ℂ) =
      (M i i : ℂ) / 2 := by
    have := congrArg (Complex.ofReal) hsumR
    push_cast at this ⊢
    exact this
  have h := F.fc_add_symOf hW (Pi.single (i, i) (1 / 2)) M
  rw [hb, F.fc_add_ci hW hS, hsum] at h
  obtain ⟨r, hr⟩ := hi
  have hexp : cexp (2 * π * I * ((M i i : ℂ) / 2)) = -1 := by
    rw [hr]
    push_cast
    have : 2 * (π : ℂ) * I * ((2 * (r : ℂ) + 1) / 2) = r * (2 * π * I) + π * I := by ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  rw [hexp] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **`a(M) = 0` unless the diagonal of `M` is even.** -/
theorem SiegelModularForm.coeff_eq_zero_of_odd (F : SiegelModularForm n k) {M : Matrix n n ℤ}
    {i : n} (hi : Odd (M i i)) : F.coeff M = 0 := by
  rw [SiegelModularForm.coeff, F.fc_eq_zero_of_odd isSiegel_basePoint hi, zero_mul]

/-- **The Fourier coefficients are supported on positive semidefinite matrices.** -/
theorem SiegelModularForm.posSemidef_of_coeff_ne_zero (F : SiegelModularForm n k)
    {M : Matrix n n ℤ} (h : F.coeff M ≠ 0) : (M.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  have hs : M.IsSymm := by
    by_contra hs
    exact h (F.coeff_eq_zero_of_not_isSymm hs)
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, hs.eq]
  · by_contra hv
    push Not at hv
    exact h (F.coeff_eq_zero_of_neg M (by simpa using hv))

theorem SiegelModularForm.isSymm_of_coeff_ne_zero (F : SiegelModularForm n k)
    {M : Matrix n n ℤ} (h : F.coeff M ≠ 0) : M.IsSymm := by
  by_contra hs
  exact h (F.coeff_eq_zero_of_not_isSymm hs)

theorem SiegelModularForm.even_of_coeff_ne_zero (F : SiegelModularForm n k)
    {M : Matrix n n ℤ} (h : F.coeff M ≠ 0) (i : n) : Even (M i i) := by
  by_contra hi
  exact h (F.coeff_eq_zero_of_odd (Int.not_even_iff_odd.mp hi))

/-! ## Convergence -/

theorem summable_exp_neg_abs_int {δ : ℝ} (hδ : 0 < δ) :
    Summable fun a : ℤ => Real.exp (-(δ * |(a : ℝ)|)) := by
  have h : Summable fun m : ℕ => Real.exp (-(δ * |((m : ℤ) : ℝ)|)) := by
    have e : (fun m : ℕ => Real.exp (-(δ * |((m : ℤ) : ℝ)|))) = fun m : ℕ => Real.exp (-δ) ^ m := by
      funext m
      rw [← Real.exp_nat_mul]
      congr 1
      have : |((m : ℤ) : ℝ)| = m := by simp
      rw [this]
      ring
    rw [e]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  refine Summable.of_nat_of_neg h ?_
  simpa using h

/-- The majorant `∏_{i,j} e^{−δ |M_ij|}` is summable over all integral matrices. -/
theorem summable_matrix_majorant {δ : ℝ} (hδ : 0 < δ) :
    Summable fun M : Matrix n n ℤ => ∏ i, ∏ j, Real.exp (-(δ * |(M i j : ℝ)|)) := by
  have h1 : Summable fun r : n → ℤ => ∏ j, Real.exp (-(δ * |(r j : ℝ)|)) :=
    summable_pi_prod (f := fun _ (a : ℤ) => Real.exp (-(δ * |(a : ℝ)|)))
      (fun _ _ => (Real.exp_pos _).le) fun _ => summable_exp_neg_abs_int hδ
  exact summable_pi_prod (α := n → ℤ)
    (f := fun _ (r : n → ℤ) => ∏ j, Real.exp (-(δ * |(r j : ℝ)|)))
    (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) fun _ => h1

theorem single_dotProduct_mulVec_single (A : Matrix n n ℝ) (i j : n) :
    (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  simp

theorem rpair_one_eq_sum (M : Matrix n n ℤ) : rpair M 1 = ∑ k, (M k k : ℝ) := by
  simp [rpair, Matrix.one_apply]

/-- The entries of a positive semidefinite integral matrix are bounded by its trace. -/
theorem abs_le_trace_of_posSemidef {M : Matrix n n ℤ} (hs : M.IsSymm)
    (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef) (i j : n) : |(M i j : ℝ)| ≤ rpair M 1 := by
  have hq : ∀ s : ℝ, 0 ≤ (M i i : ℝ) + 2 * s * M i j + s ^ 2 * M j j := by
    intro s
    have h := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
    rw [star_trivial] at h
    simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, single_dotProduct_mulVec_single, smul_eq_mul,
      Matrix.map_apply] at h
    have hji : (M j i : ℝ) = M i j := by rw [hs.apply i j]
    rw [hji] at h
    linarith
  have h1 := hq 1
  have h2 := hq (-1)
  have hd : ∀ k, 0 ≤ (M k k : ℝ) := by
    intro k
    have h := hM.dotProduct_mulVec_nonneg (Pi.single k 1)
    rw [star_trivial, single_dotProduct_mulVec_single] at h
    simpa using h
  have hi : (M i i : ℝ) ≤ rpair M 1 := by
    rw [rpair_one_eq_sum]
    exact Finset.single_le_sum (f := fun k => (M k k : ℝ)) (fun k _ => hd k) (Finset.mem_univ i)
  have hj : (M j j : ℝ) ≤ rpair M 1 := by
    rw [rpair_one_eq_sum]
    exact Finset.single_le_sum (f := fun k => (M k k : ℝ)) (fun k _ => hd k) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith

/-- A bound for the coefficients: for every `ε > 0`, `|a(M)| ≤ C e^{πε tr M}`. The constant is
the supremum of `|F|` on the compact torus `Im Z = ε·1`. -/
theorem SiegelModularForm.exists_coeff_bound (F : SiegelModularForm n k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, ‖F.coeff M‖ ≤ C * Real.exp (π * ε * rpair M 1) := by
  have hY : (ε • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hε
  have hW := isSiegel_I_smul_cx hY
  obtain ⟨C, hC⟩ := exists_bound_of_periodic (F.slice_add_int hW) (continuous_slice F.holo hW)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun M => ?_⟩
  have h := F.norm_coeff_mul_exp_le hW hC M
  rw [map_im_I_smul_cx, rpair_smul] at h
  have e : ‖F.coeff M‖ = ‖F.coeff M‖ * Real.exp (-(π * (ε * rpair M 1))) *
      Real.exp (π * ε * rpair M 1) := by
    have : -(π * (ε * rpair M 1)) + π * ε * rpair M 1 = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, this, Real.exp_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The majorant for the terms of the Fourier series on the region `Im Z ≥ 2ε·1`. -/
theorem SiegelModularForm.norm_term_le (F : SiegelModularForm n k) {ε C : ℝ} (hε : 0 < ε)
    (hC0 : 0 ≤ C) (hC : ∀ M, ‖F.coeff M‖ ≤ C * Real.exp (π * ε * rpair M 1))
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im - (2 * ε) • (1 : Matrix n n ℝ)).PosSemidef)
    (M : Matrix n n ℤ) :
    ‖F.coeff M * cexp (π * I * fpair M Z)‖ ≤
      C * ∏ i, ∏ j, Real.exp (-(π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * |(M i j : ℝ)|)) := by
  by_cases ha : F.coeff M = 0
  · rw [ha, zero_mul, norm_zero]
    exact mul_nonneg hC0
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hM := F.posSemidef_of_coeff_ne_zero ha
  have hs := F.isSymm_of_coeff_ne_zero ha
  rw [norm_mul, norm_cexp_fpair]
  have h1 := le_rpair hM hZ
  have ht : 0 ≤ rpair M 1 := rpair_nonneg hM PosSemidef.one
  have h2 : ∑ i, ∑ j, |(M i j : ℝ)| ≤ (Fintype.card n : ℝ) ^ 2 * rpair M 1 := by
    calc ∑ i, ∑ j, |(M i j : ℝ)| ≤ ∑ _i : n, ∑ _j : n, rpair M 1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            abs_le_trace_of_posSemidef hs hM i j
      _ = (Fintype.card n : ℝ) ^ 2 * rpair M 1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have h3 : ∏ i, ∏ j, Real.exp (-(π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * |(M i j : ℝ)|)) =
      Real.exp (-(π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * ∑ i, ∑ j, |(M i j : ℝ)|)) := by
    simp only [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [h3]
  have hδ0 : 0 ≤ π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) := by positivity
  have hδ : π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * ((Fintype.card n : ℝ) ^ 2 + 1) = π * ε := by
    field_simp
  have h4 : π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * ∑ i, ∑ j, |(M i j : ℝ)| ≤
      π * ε * rpair M 1 := by
    calc π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * ∑ i, ∑ j, |(M i j : ℝ)|
        ≤ π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) *
            (((Fintype.card n : ℝ) ^ 2 + 1) * rpair M 1) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hδ0
      _ = π * ε * rpair M 1 := by rw [← mul_assoc, hδ]
  calc ‖F.coeff M‖ * Real.exp (-(π * rpair M (Z.map Complex.im)))
      ≤ C * Real.exp (π * ε * rpair M 1) * Real.exp (-(π * (2 * ε * rpair M 1))) :=
        mul_le_mul (hC M) (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (Real.exp_pos _).le
          (mul_nonneg hC0 (Real.exp_pos _).le)
    _ = C * Real.exp (-(π * ε * rpair M 1)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ C * Real.exp (-(π * ε / ((Fintype.card n : ℝ) ^ 2 + 1) * ∑ i, ∑ j, |(M i j : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC0

/-- **The Fourier series of a Siegel modular form converges absolutely** at every point of
`ℍ_n`. -/
theorem SiegelModularForm.summable_norm_fourier (F : SiegelModularForm n k) {Z : Matrix n n ℂ}
    (hZ : IsSiegel Z) :
    Summable fun M : Matrix n n ℤ => ‖F.coeff M * cexp (π * I * fpair M Z)‖ := by
  obtain ⟨c, hc, hP⟩ := exists_pos_posSemidef_sub hZ.2
  obtain ⟨C, hC0, hC⟩ := F.exists_coeff_bound (half_pos hc)
  have hP' : (Z.map Complex.im - (2 * (c / 2)) • (1 : Matrix n n ℝ)).PosSemidef := by
    rwa [mul_div_cancel₀ c two_ne_zero]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun M => F.norm_term_le (half_pos hc) hC0 hC hP' M)
    ((summable_matrix_majorant (by positivity)).mul_left C)

theorem symOf_zero : symOf (0 : n × n → ℝ) = 0 := by
  ext i j
  simp [symOf]

/-- **The Fourier expansion of a Siegel modular form**:
`F(Z) = ∑_M a(M) e^{πi ⟨M, Z⟩}`, the sum over all integral `n × n` matrices `M` (only the
symmetric positive semidefinite ones with even diagonal contribute). -/
theorem SiegelModularForm.hasSum_fourier (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n) :
    HasSum (fun M : Matrix n n ℤ => F.coeff M * cexp (π * I * fpair M Z.1)) (F Z) := by
  have hG := F.slice_add_int Z.2
  have hc := continuous_slice F.holo Z.2
  let e : Matrix n n ℤ ≃ (n × n → ℤ) := (Equiv.curry n n ℤ).symm
  have hfc : ∀ M : Matrix n n ℤ,
      UnitAddTorus.mFourierCoeff (torusLift (slice F Z.1)) (e M) =
        F.coeff M * cexp (π * I * fpair M Z.1) := fun M => F.fc_eq Z.2 M
  have hs : Summable (UnitAddTorus.mFourierCoeff (torusLift (slice F Z.1))) := by
    rw [← e.summable_iff]
    have : (UnitAddTorus.mFourierCoeff (torusLift (slice F Z.1)) ∘ e) =
        fun M => F.coeff M * cexp (π * I * fpair M Z.1) := funext hfc
    rw [this]
    exact (F.summable_norm_fourier Z.2).of_norm
  have h := hasSum_mFourier_of_summable hG hc hs 0
  have h0 : slice F Z.1 0 = F Z := by
    rw [slice_eq F Z.2]
    exact congrArg F (Subtype.ext (by simp [symOf_zero, cx_zero]))
  rw [h0] at h
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
    Complex.exp_zero, mul_one] at h
  rw [← e.hasSum_iff] at h
  convert h using 1
  exact funext fun M => (hfc M).symm

/-- **A Siegel modular form is bounded on every region `Im Z ≥ c·1` with `c > 0`.** The
definition asks for this on one region only. -/
theorem SiegelModularForm.exists_bound_of_pos (F : SiegelModularForm n k) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ Z : SiegelUpperHalfSpace n,
      (Z.1.map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef → ‖F Z‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := F.exists_coeff_bound (half_pos hc)
  have hmaj := (summable_matrix_majorant (n := n)
    (δ := π * (c / 2) / ((Fintype.card n : ℝ) ^ 2 + 1)) (by positivity)).mul_left C
  refine ⟨∑' M : Matrix n n ℤ, C * ∏ i, ∏ j,
    Real.exp (-(π * (c / 2) / ((Fintype.card n : ℝ) ^ 2 + 1) * |(M i j : ℝ)|)), fun Z hZ => ?_⟩
  have hP' : (Z.1.map Complex.im - (2 * (c / 2)) • (1 : Matrix n n ℝ)).PosSemidef := by
    rwa [mul_div_cancel₀ c two_ne_zero]
  rw [← (F.hasSum_fourier Z).tsum_eq]
  exact tsum_of_norm_bounded hmaj.hasSum fun M => F.norm_term_le (half_pos hc) hC0 hC hP' M

end TauTrack.Siegel
