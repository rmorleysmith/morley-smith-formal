module

public import TauTrack.Siegel.ThetaCoeff
public import TauTrack.Siegel.ThetaCoupled
public import TauTrack.Siegel.FourierJacobi
import Mathlib.Tactic

/-!
# The Fourier–Jacobi coefficients of a theta series in degree two

For an even unimodular lattice `L` and its theta series `Θ⁽²⁾_L` of degree two:

  `φ_c(τ, z) = ∑_{v ∈ L, ‖v‖² = c} ϑ_L(τ; z, v)`     (`fjCoeff_thetaModularForm`),

where `ϑ_L(τ; z, v) = ∑_{u ∈ L} e^{πi ‖u‖² τ + 2πi ⟪u, v⟫ z}` is the Jacobi theta function of the
lattice (`ThetaCoupled.lean`). The first vector `u` carries `τ`, the second vector `v` is sorted by
its norm, and `z` couples them through `⟪u, v⟫`.

Proof: both sides are the sum of `e^{πi (‖u‖² τ + 2 ⟪u, v⟫ z)}` over pairs `(u, v)` with
`‖v‖² = c`; the left side groups the pairs by their Gram matrix, the right side by `v`.

Batch S5, S17(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public noncomputable section

open Matrix Complex Module
open scoped Real RealInnerProductSpace

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- The part of the term of the degree-two theta series at the pair `x = (u, v)` that does not
involve `τ'`. -/
def pairTerm (x : Fin 2 → L) (τ z : ℂ) : ℂ :=
  cexp (π * I * (‖(x 0 : E)‖ ^ 2 * τ + 2 * ⟪(x 0 : E), (x 1 : E)⟫ * z))

theorem thetaTerm_eq_pairTerm (x : Fin 2 → L) (τ z τ' : ℂ) :
    thetaTerm x !![τ, z; z, τ'] = pairTerm x τ z * cexp (π * I * (‖(x 1 : E)‖ ^ 2 * τ')) := by
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hx]
  rw [thetaTerm_two, mul_comm]
  rfl

theorem fjTerm_eq_pairTerm {x : Fin 2 → L} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hx : gramL x = M.map (Int.cast : ℤ → ℝ)) (τ z : ℂ) : fjTerm M τ z = pairTerm x τ z := by
  have h00 : ((M 0 0 : ℤ) : ℝ) = ‖(x 0 : E)‖ ^ 2 := by
    have := congrFun (congrFun hx 0) 0
    rw [gramL_apply, real_inner_self_eq_norm_sq, Matrix.map_apply] at this
    exact this.symm
  have h01 : ((M 0 1 : ℤ) : ℝ) = ⟪(x 0 : E), (x 1 : E)⟫ := by
    have := congrFun (congrFun hx 0) 1
    rw [gramL_apply, Matrix.map_apply] at this
    exact this.symm
  have h10 : ((M 1 0 : ℤ) : ℝ) = ⟪(x 0 : E), (x 1 : E)⟫ := by
    have := congrFun (congrFun hx 1) 0
    rw [gramL_apply, Matrix.map_apply, real_inner_comm] at this
    exact this.symm
  have c00 : ((M 0 0 : ℤ) : ℂ) = ((‖(x 0 : E)‖ : ℝ) : ℂ) ^ 2 := by exact_mod_cast h00
  have c01 : ((M 0 1 : ℤ) : ℂ) = ((⟪(x 0 : E), (x 1 : E)⟫ : ℝ) : ℂ) := by exact_mod_cast h01
  have c10 : ((M 1 0 : ℤ) : ℂ) = ((⟪(x 0 : E), (x 1 : E)⟫ : ℝ) : ℂ) := by exact_mod_cast h10
  unfold fjTerm pairTerm
  rw [c00, c01, c10]
  congr 1
  ring

/-- **The Fourier–Jacobi coefficients of the theta series of an even unimodular lattice**:
`φ_c(τ, z) = ∑_{‖v‖² = c} ϑ_L(τ; z, v)`. -/
theorem fjCoeff_thetaModularForm (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    fjCoeff (thetaModularForm (n := Fin 2) hL hU hk) c τ z =
      ∑' v : {v : L // ‖(v : E)‖ ^ 2 = (c : ℝ)}, jacobiThetaL L τ z (v : E) := by
  obtain ⟨τ', hZ⟩ := exists_isSiegel_two hτ z
  let ψ : (Fin 2 → L) → ℂ := fun x =>
    if ‖(x 1 : E)‖ ^ 2 = (c : ℝ) then pairTerm x τ z else 0
  let φ : Matrix (Fin 2) (Fin 2) ℤ → ℂ := fun M => if M 1 1 = c then fjTerm M τ z else 0
  have hψφ : ∀ (x : Fin 2 → L) (M : Matrix (Fin 2) (Fin 2) ℤ),
      gramL x = M.map (Int.cast : ℤ → ℝ) → ψ x = φ M := by
    intro x M hx
    have h11 : ((M 1 1 : ℤ) : ℝ) = ‖(x 1 : E)‖ ^ 2 := by
      have := congrFun (congrFun hx 1) 1
      rw [gramL_apply, real_inner_self_eq_norm_sq, Matrix.map_apply] at this
      exact this.symm
    have hiff : ‖(x 1 : E)‖ ^ 2 = (c : ℝ) ↔ M 1 1 = c := by
      rw [← h11]
      exact Int.cast_inj
    simp only [ψ, φ, hiff, fjTerm_eq_pairTerm hx]
  -- the sum over pairs with `‖v‖² = c` converges
  have hsψ : Summable ψ := by
    have h2 := (summable_thetaTerm L hZ.2).mul_right (cexp (-(π * I * (c * τ'))))
    have h3 := h2.indicator {x : Fin 2 → L | ‖(x 1 : E)‖ ^ 2 = (c : ℝ)}
    refine h3.congr fun x => ?_
    by_cases hx : ‖(x 1 : E)‖ ^ 2 = (c : ℝ)
    · have hxc : ((‖(x 1 : E)‖ : ℝ) : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast hx
      rw [Set.indicator_of_mem hx]
      simp only [ψ, hx, ↓reduceIte]
      rw [thetaTerm_eq_pairTerm, hxc, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]
    · rw [Set.indicator_of_notMem hx]
      simp only [ψ, hx, ↓reduceIte]
  -- the left side: group by the Gram matrix
  have hG := hasSum_repNumber hL φ ψ hψφ hsψ.hasSum
  have hleft : fjCoeff (thetaModularForm (n := Fin 2) hL hU hk) c τ z =
      ∑' M : Matrix (Fin 2) (Fin 2) ℤ, repNumber L (M.map (Int.cast : ℤ → ℝ)) • φ M := by
    have h := tsum_subtype {M : Matrix (Fin 2) (Fin 2) ℤ | M 1 1 = c}
      (fun M => (thetaModularForm (n := Fin 2) hL hU hk).coeff M * fjTerm M τ z)
    refine h.trans (tsum_congr fun M => ?_)
    by_cases hM : M 1 1 = c
    · rw [Set.indicator_of_mem hM, coeff_thetaModularForm, nsmul_eq_mul]
      simp only [φ, hM, ↓reduceIte]
    · rw [Set.indicator_of_notMem hM]
      simp only [φ, hM, ↓reduceIte, smul_zero]
  rw [hleft, hG.tsum_eq]
  -- the right side: group by the second vector
  let e : L × L ≃ (Fin 2 → L) := (Equiv.prodComm L L).trans (finTwoArrowEquiv L).symm
  have hs' : Summable fun p : L × L => ψ (e p) := hsψ.comp_injective e.injective
  rw [← e.tsum_eq, hs'.tsum_prod]
  have hright := tsum_subtype {v : L | ‖(v : E)‖ ^ 2 = (c : ℝ)}
    (fun v : L => jacobiThetaL L τ z (v : E))
  refine Eq.trans (tsum_congr fun v => ?_) hright.symm
  by_cases hv : ‖(v : E)‖ ^ 2 = (c : ℝ)
  · rw [Set.indicator_of_mem hv, jacobiThetaL]
    refine tsum_congr fun u => ?_
    change ψ ![u, v] = _
    have hv' : ‖(((![u, v] : Fin 2 → L) 1 : L) : E)‖ ^ 2 = (c : ℝ) := hv
    simp only [ψ, hv', ↓reduceIte]
    rfl
  · rw [Set.indicator_of_notMem hv]
    have : ∀ u : L, ψ (e (v, u)) = 0 := fun u => by
      change ψ ![u, v] = 0
      have hv' : ¬ ‖(((![u, v] : Fin 2 → L) 1 : L) : E)‖ ^ 2 = (c : ℝ) := hv
      simp only [ψ, hv', ↓reduceIte]
    simp only [this, tsum_zero]

end TauTrack.Siegel
