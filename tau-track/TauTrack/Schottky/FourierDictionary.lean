module

public import TauTrack.Siegel.SiegelPhiNHom
import Mathlib.Tactic

/-!
# The Fourier dictionary of the two boundary operations

A Siegel modular form of degree `n + m` has the Fourier expansion `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`. Write `M` in blocks
`(M₁₁ M₁₂; M₂₁ M₂₂)`. The two boundary operations act on the indices in dual ways:

* **the split** (`fpair_fromBlocks_diag`, `hasSum_fromBlocks`): at a block-diagonal point `diag(Z₁, Z₂)` the exponent is
  `⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩`; the off-diagonal blocks `M₁₂`, `M₂₁` (which pair with the coupling `Z₁₂`) are invisible, so the
  restriction to the product locus sums over them;
* **the pinch** (`coeff_phi`, `SiegelPhiNHom.lean`): `a_{ΦF}(M) = a_F(diag(M, 0))`; Φ keeps only the indices with last
  row and column zero.

For theta series the index `M` is the Gram matrix of a tuple of lattice vectors, so `M₁₂` is the matrix of inner products
between the two blocks of vectors: the split forgets the cross inner products, the pinch forgets the vectors of the
pinched block. In both, what survives is a statement about the diagonal blocks: theta sees the blocks.

S46 stage 4 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Schottky

open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {k : ℤ}

/-- **At a block-diagonal point the coupling index is invisible**: `⟨M, diag(Z₁, Z₂)⟩ = ⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩`. -/
theorem fpair_fromBlocks_diag (M : Matrix (n ⊕ m) (n ⊕ m) ℤ) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    fpair M (fromBlocks Z₁ 0 0 Z₂) = fpair M.toBlocks₁₁ Z₁ + fpair M.toBlocks₂₂ Z₂ := by
  simp [fpair, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

/-- **The split in Fourier coefficients**: on the product locus `F(diag(Z₁, Z₂)) = ∑_M a(M) e^{πi(⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩)}`,
absolutely convergent; the terms with the same diagonal blocks and different `M₁₂` carry the same exponential. -/
theorem hasSum_fromBlocks (F : SiegelModularForm (n ⊕ m) k) (Z₁ : SiegelUpperHalfSpace n)
    (Z₂ : SiegelUpperHalfSpace m) :
    HasSum (fun M : Matrix (n ⊕ m) (n ⊕ m) ℤ =>
        F.coeff M * cexp (π * I * (fpair M.toBlocks₁₁ Z₁.1 + fpair M.toBlocks₂₂ Z₂.1)))
      (F ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩) := by
  have h := F.hasSum_fourier ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩
  simpa only [fpair_fromBlocks_diag] using h

/-- Two indices with the same diagonal blocks give the same exponential on the product locus. -/
theorem cexp_fromBlocks_eq {M N : Matrix (n ⊕ m) (n ⊕ m) ℤ} (h₁ : M.toBlocks₁₁ = N.toBlocks₁₁)
    (h₂ : M.toBlocks₂₂ = N.toBlocks₂₂) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    cexp (π * I * fpair M (fromBlocks Z₁ 0 0 Z₂)) = cexp (π * I * fpair N (fromBlocks Z₁ 0 0 Z₂)) := by
  rw [fpair_fromBlocks_diag, fpair_fromBlocks_diag, h₁, h₂]

/-- **The pinch in Fourier coefficients** (restated from `SiegelPhiNHom.lean`): `a_{ΦF}(M) = a_F(diag(M, 0))`. -/
theorem coeff_phi_eq (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ) :
    F.phi.coeff M = F.coeff (fromBlocks M 0 0 0) :=
  F.coeff_phi M

end TauTrack.Schottky
