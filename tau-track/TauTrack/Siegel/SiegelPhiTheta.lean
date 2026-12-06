module

public import TauTrack.Siegel.CornerCompletion
public import TauTrack.Siegel.ThetaModular
import Mathlib.Tactic

/-!
# Siegel's `Φ` on theta series in every degree, and the cone

For an even unimodular lattice `L` of rank `2k` (a positive definite lattice in a Euclidean space `E`):

* `thetaTerm_itPt`: in degree one at `it`, the term of `x` is `e^{−πt‖x‖²}`;
* `tendsto_siegelTheta_itPt`: **`Θ_L(it) → 1` as `t → ∞`**: only the zero vector survives (dominated convergence);
* `phi_thetaModularForm`: **`ΦΘ_L^{(n+1)} = Θ_L^{(n)}` in every degree**. Proof: the split
  `Θ_L(diag(Z, it)) = Θ_L(Z)·Θ_L(it)` (`siegelTheta_fromBlocks`) and the previous limit.

With `phi_mul`, `phi_const` (`SiegelPhiNHom.lean`) and `siegelTheta_orthSum` (`Θ_{L⊕M} = Θ_L Θ_M`), this is the
**cone**: for every degree `n`, `Φ ∘ Θ^{(n ⊕ 1)} = Θ^{(n)}` as maps from lattices to forms, and each `Θ^{(n)}` is
multiplicative on orthogonal sums. (The ℕ-indexed inverse limit needs forms transported along `Fin (m + 1) ≃ Fin m ⊕
Fin 1`, which this library does not yet have; recorded in `docs/batches/S46-progress.md`.)

S46 stage 2 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex Filter Topology Module
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In degree one at `it`, the term of `x` is `e^{−πt‖x‖²}`. -/
theorem thetaTerm_itPt {L : Submodule ℤ E} (x : Fin 1 → L) (t : ℝ) :
    thetaTerm x (itPt t) = (Real.exp (-(π * t * ‖((x 0 : L) : E)‖ ^ 2)) : ℂ) := by
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, itPt, cx, Matrix.map_apply, Matrix.smul_apply,
    Finset.univ_unique, Finset.sum_singleton, gramL_apply, real_inner_self_eq_norm_sq, Matrix.one_apply_eq,
    smul_eq_mul, Fin.default_eq_zero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`Θ_L(it) → 1` as `t → ∞`**: only the zero vector survives. -/
theorem tendsto_siegelTheta_itPt (L : Submodule ℤ E) [DiscreteTopology L] :
    Tendsto (fun t : ℝ => siegelTheta L (itPt (max t 1))) atTop (𝓝 1) := by
  classical
  have hone : (1 : ℂ) = ∑' x : Fin 1 → L, if x = 0 then (1 : ℂ) else 0 := by
    rw [tsum_ite_eq]
  rw [hone]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_thetaTerm L (isSiegel_itPt one_pos).2)
    (fun x => ?_) ?_
  · simp_rw [thetaTerm_itPt]
    by_cases hx : x = 0
    · subst hx
      simp
    · simp only [hx, ↓reduceIte]
      have hx0 : ((x 0 : L) : E) ≠ 0 := by
        intro h
        apply hx
        funext i
        rw [Subsingleton.elim i 0]
        exact Subtype.ext h
      have hpos : 0 < ‖((x 0 : L) : E)‖ ^ 2 := by positivity
      have hmax : Tendsto (fun t : ℝ => max t 1) atTop atTop :=
        tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(π * max t 1 * ‖((x 0 : L) : E)‖ ^ 2))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
        have := (hmax.const_mul_atTop Real.pi_pos).atTop_mul_const hpos
        simpa [mul_assoc] using this
      have := (Complex.continuous_ofReal.tendsto 0).comp hexp
      rw [Complex.ofReal_zero] at this
      exact this
  · filter_upwards [eventually_ge_atTop 1] with t ht x
    rw [thetaTerm_itPt, thetaTerm_itPt, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, max_eq_left ht]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ‖((x 0 : L) : E)‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht)) this]

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- **Siegel's `Φ` on theta series, in every degree**: `ΦΘ_L^{(n+1)} = Θ_L^{(n)}`. -/
theorem phi_thetaModularForm (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) :
    (thetaModularForm (n := n ⊕ Fin 1) hL hU hk).phi = thetaModularForm (n := n) hL hU hk := by
  ext Z
  rw [thetaModularForm_apply]
  refine SiegelModularForm.phi_eq_of_tendsto _ Z ?_
  have h : ∀ t : ℝ, thetaModularForm (n := n ⊕ Fin 1) hL hU hk (pinch Z t) =
      siegelTheta L Z.1 * siegelTheta L (itPt (max t 1)) := fun t => by
    rw [thetaModularForm_apply]
    exact siegelTheta_fromBlocks L Z.2.2 (isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))).2
  simp_rw [h]
  simpa using (tendsto_siegelTheta_itPt L).const_mul (siegelTheta L Z.1)

end TauTrack.Siegel
