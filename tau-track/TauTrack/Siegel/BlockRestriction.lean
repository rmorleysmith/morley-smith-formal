module

public import TauTrack.Siegel.BlockDiagonal
public import TauTrack.Siegel.FourierExpansion
import Mathlib.Tactic

/-!
# The restriction of a Siegel modular form to block-diagonal matrices

For a Siegel modular form `F` of degree `n + m` and weight `k`, and a fixed `Z₂ ∈ ℍ_m`,

  `Z₁ ↦ F(diag(Z₁, Z₂))`

is a Siegel modular form of degree `n` and weight `k` (`SiegelModularForm.restrictLeft`).

The transformation law and holomorphy are in `BlockDiagonal.lean`. Boundedness is proved here:
`Im diag(Z₁, Z₂) ≥ c·1` as soon as `Im Z₁ ≥ c·1` and `Im Z₂ ≥ c·1`, and `F` is bounded on every
such region with `c > 0` (`SiegelModularForm.exists_bound_of_pos`, from the Fourier expansion).

Batch S10(d) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {k : ℤ}

theorem posSemidef_fromBlocks_diag {A : Matrix n n ℝ} {D : Matrix m m ℝ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef := by
  have hs₁ : Aᵀ = A := by
    have h := hA.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hs₂ : Dᵀ = D := by
    have h := hD.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
    simp [hs₁, hs₂]
  · obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
    rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have e1 := hA.dotProduct_mulVec_nonneg x
    have e2 := hD.dotProduct_mulVec_nonneg y
    simp only [star_trivial] at e1 e2
    linarith

/-- **The restriction to block-diagonal matrices is bounded at infinity.** -/
theorem isBoundedAtInfinity_restrictLeft (F : SiegelModularForm (n ⊕ m) k)
    (Z₂ : SiegelUpperHalfSpace m) : IsBoundedAtInfinity (restrictLeft F Z₂) := by
  obtain ⟨c, hc, hP⟩ := exists_pos_posSemidef_sub Z₂.2.2
  obtain ⟨B, hB⟩ := F.exists_bound_of_pos hc
  refine ⟨c, B, fun Z₁ hZ₁ => hB _ ?_⟩
  change ((fromBlocks Z₁.1 0 0 Z₂.1).map Complex.im -
    c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosSemidef
  have e : (fromBlocks Z₁.1 0 0 Z₂.1).map Complex.im - c • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
      fromBlocks (Z₁.1.map Complex.im - c • (1 : Matrix n n ℝ)) 0 0
        (Z₂.1.map Complex.im - c • (1 : Matrix m m ℝ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [e]
  exact posSemidef_fromBlocks_diag hZ₁ hP

/-- **The restriction of a Siegel modular form of degree `n + m` to `diag(Z₁, Z₂)`, as a Siegel
modular form of degree `n` in `Z₁`.** -/
noncomputable def SiegelModularForm.restrictLeft (F : SiegelModularForm (n ⊕ m) k)
    (Z₂ : SiegelUpperHalfSpace m) : SiegelModularForm n k where
  toFun := TauTrack.Siegel.restrictLeft F Z₂
  holo := isHolomorphic_restrictLeft F.holo Z₂
  slash_eq γ := by
    funext Z₁
    have h := F.restrict_smul γ Z₁ Z₂
    have hj := j_ne_zero (ofInt γ).2 Z₁.2
    rw [slash_apply]
    change j (ofInt γ).1 Z₁.1 ^ (-k) *
      F ⟨fromBlocks (ofInt γ • Z₁).1 0 0 Z₂.1, isSiegel_fromBlocks (ofInt γ • Z₁).2 Z₂.2⟩ =
      F ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩
    rw [h, ← mul_assoc, ← zpow_add₀ hj, neg_add_cancel, zpow_zero, one_mul]
  bdd := isBoundedAtInfinity_restrictLeft F Z₂

theorem SiegelModularForm.restrictLeft_apply (F : SiegelModularForm (n ⊕ m) k)
    (Z₂ : SiegelUpperHalfSpace m) (Z₁ : SiegelUpperHalfSpace n) :
    F.restrictLeft Z₂ Z₁ = F ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩ := rfl

end TauTrack.Siegel
