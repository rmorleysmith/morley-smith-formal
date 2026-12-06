module

public import TauTrack.Siegel.FourierExpansion
public import TauTrack.Siegel.Theta
import Mathlib.Tactic

/-!
# Φ does not see the matroid of a degeneration

A *maximal degeneration* of principally polarised abelian varieties is modelled near the boundary of `A_g` by the
family `Z + itB`, `t → ∞`, with `B` a positive definite real symmetric matrix: the monodromy (Picard–Lefschetz) form.
For a degeneration of curves, `B = ∑_e t_e x_e x_eᵀ` over the nodes `e`, with `x_e` the vanishing cycles, and the
matroid of the vectors `x_e` is the cographic matroid of the dual graph; Engel–de Gaay Fortman–Schreieder (claimed,
arXiv:2507.15704) read the obstruction to the integral Hodge conjecture in dimension 4 off a degeneration whose matroid
is `M(K₅)`, which no curve degeneration produces.

The Satake boundary, and Siegel's `Φ` with it, forgets all of this:

* `tendsto_degen`: **for every positive definite `B`, `F(Z + itB) → a(0)` as `t → ∞`**, the constant term of the Fourier
  expansion (the iterated `Φ^g F`), the same limit for every `B`, so for every matroid. The terms with `M ≠ 0` carry
  `e^{−π t ⟨M, B⟩}`, and `⟨M, B⟩ > 0` for `M ≥ 0`, `M ≠ 0` (`rpair_pos`); dominated convergence, as for `Φ` itself
  (`Siegel/SiegelPhiN.lean`).

So the toric data that carry the obstruction (the cone of `B`, the matroid) are invisible to `Φ`: the proof of the
obstruction uses the toroidal compactification, not the Satake one.

S46 stage 7(a) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex Filter Topology
open scoped Real

namespace TauTrack.Schottky

open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

theorem fpair_cx (M : Matrix n n ℤ) (Y : Matrix n n ℝ) : fpair M (cx Y) = (rpair M Y : ℂ) := by
  simp [fpair, rpair, cx]

theorem isSiegel_add_I_smul_cx {W : Matrix n n ℂ} (hW : IsSiegel W) {Y : Matrix n n ℝ}
    (hY : Y.PosSemidef) : IsSiegel (W + (I : ℂ) • cx Y) := by
  have hYs : Yᵀ = Y := by
    have := hY.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, hW.1.eq, transpose_smul, cx, ← Matrix.transpose_map, hYs]
  · rw [Matrix.map_add Complex.im Complex.add_im, map_im_I_smul_cx]
    exact hW.2.add_posSemidef hY

/-- **The degeneration `Z + i·max(t, 0)·B`.** -/
noncomputable def degen (Z : SiegelUpperHalfSpace n) {B : Matrix n n ℝ} (hB : B.PosDef) (t : ℝ) :
    SiegelUpperHalfSpace n :=
  ⟨Z.1 + (I : ℂ) • cx (max t 0 • B), isSiegel_add_I_smul_cx Z.2 (hB.posSemidef.smul (le_max_right t 0))⟩

/-- The term of index `M` along the degeneration: `a(M) e^{πi⟨M, Z⟩} e^{−π s ⟨M, B⟩}`, `s = max(t, 0)`. -/
theorem term_degen (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n) {B : Matrix n n ℝ}
    (hB : B.PosDef) (t : ℝ) (M : Matrix n n ℤ) :
    F.coeff M * cexp (π * I * fpair M (degen Z hB t).1) =
      F.coeff M * cexp (π * I * fpair M Z.1) * (Real.exp (-(π * max t 0 * rpair M B)) : ℂ) := by
  have h : fpair M (degen Z hB t).1 = fpair M Z.1 + I * ((max t 0 * rpair M B : ℝ) : ℂ) := by
    show fpair M (Z.1 + (I : ℂ) • cx (max t 0 • B)) = _
    rw [fpair_add, fpair_smul, fpair_cx, rpair_smul, Complex.ofReal_mul]
  rw [h, mul_add, Complex.exp_add, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A non-zero positive semidefinite integral matrix has positive trace. -/
theorem rpair_one_pos {M : Matrix n n ℤ} (hs : M.IsSymm) (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (h0 : M ≠ 0) : 0 < rpair M 1 := by
  rcases (rpair_nonneg hM PosSemidef.one).lt_or_eq with h | h
  · exact h
  · exfalso
    apply h0
    ext i j
    have h1 := abs_le_trace_of_posSemidef hs hM i j
    rw [← h] at h1
    have h2 : (M i j : ℝ) = 0 := abs_nonpos_iff.1 h1
    exact_mod_cast h2

/-- **`⟨M, B⟩ > 0` for `M ≥ 0`, `M ≠ 0` and `B` positive definite.** -/
theorem rpair_pos {M : Matrix n n ℤ} (hs : M.IsSymm) (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (h0 : M ≠ 0) {B : Matrix n n ℝ} (hB : B.PosDef) : 0 < rpair M B := by
  obtain ⟨c, hc, hBc⟩ := exists_pos_posSemidef_sub hB
  have h1 := le_rpair hM hBc
  have h2 := rpair_one_pos hs hM h0
  nlinarith

/-- **Φ does not see the matroid: along every maximal degeneration `Z + itB`, `B > 0`, a Siegel modular form tends
to its constant term `a(0)`.** -/
theorem tendsto_degen (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n) {B : Matrix n n ℝ}
    (hB : B.PosDef) : Tendsto (fun t : ℝ => F (degen Z hB t)) atTop (𝓝 (F.coeff 0)) := by
  have hlim : ∑' M : Matrix n n ℤ,
      (if M = 0 then F.coeff M * cexp (π * I * fpair M Z.1) else 0) = F.coeff 0 := by
    rw [tsum_ite_eq]
    simp [fpair]
  rw [← hlim]
  have hF : ∀ t, F (degen Z hB t) = ∑' M, F.coeff M * cexp (π * I * fpair M (degen Z hB t).1) :=
    fun t => (F.hasSum_fourier (degen Z hB t)).tsum_eq.symm
  simp_rw [hF]
  refine tendsto_tsum_of_dominated_convergence (F.summable_norm_fourier (degen Z hB 0).2)
    (fun M => ?_) ?_
  · -- each term converges: to itself at `M = 0`, to `0` otherwise
    simp_rw [term_degen]
    by_cases hM0 : M = 0
    · subst hM0
      simp [rpair]
    by_cases h0 : F.coeff M = 0
    · simp [h0, hM0]
    · have hpos := rpair_pos (F.isSymm_of_coeff_ne_zero h0) (F.posSemidef_of_coeff_ne_zero h0) hM0 hB
      simp only [hM0, ↓reduceIte]
      have hmax : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
        tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(π * max t 0 * rpair M B))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
        exact (hmax.const_mul_atTop Real.pi_pos).atTop_mul_const hpos
      have := ((Complex.continuous_ofReal.tendsto 0).comp hexp).const_mul
        (F.coeff M * cexp (π * I * fpair M Z.1))
      simpa using this
  · -- the bound for `t ≥ 0`: the term at `t = 0`
    filter_upwards [eventually_ge_atTop 0] with t ht M
    rw [term_degen, term_degen]
    by_cases h0 : F.coeff M = 0
    · simp [h0]
    have hr := rpair_nonneg (F.posSemidef_of_coeff_ne_zero h0) hB.posSemidef
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_self,
      max_eq_left ht]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht) hr]

end TauTrack.Schottky
