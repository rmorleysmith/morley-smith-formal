module

public import TauTrack.Siegel.SiegelPhiNHom
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

/-!
# The corner completion property, and `ker Φ = cusp forms` in every degree

`SiegelPhiNHom.lean` proves that `ΦF = 0` makes `F` a cusp form once every singular positive semidefinite integral
matrix is carried by some `V ∈ GL(n + 1, ℤ)` to `VᵀMV` with zero corner (`CornerCompletion`). Here that property is
proved in every degree.

* `exists_unimodular_col_mem_ker`: **for an integral matrix `M` with `det M = 0` and any index `l`, there is a
  unimodular `V` (with integral inverse) whose column `l` is killed by `M`.** Proof: take the Smith normal form of the
  kernel `N` of `M` inside `ℤ^ι` (Mathlib's `Submodule.smithNormalForm`): a basis `b` of `ℤ^ι` and a basis `bN` of `N`
  with `bN i = aᵢ·b(f i)`. `N ≠ 0`, so there is an `i₀`; `aᵢ₀ ≠ 0`, and `aᵢ₀·M b(f i₀) = M bN i₀ = 0` gives
  `M b(f i₀) = 0` (no torsion in `ℤ^ι`). The change of basis to `b`, reindexed by the swap `f i₀ ↔ l`, is `V`.
* `cornerCompletion`: **the corner completion property holds in every degree**: a positive semidefinite, non-definite
  `M` has `det M = 0` (`PosSemidef.posDef_iff_det_ne_zero`), and for the `V` above the corner of `VᵀMV` is
  `uᵀMu = 0`, `u` the last column.
* `SiegelModularForm.phi_eq_zero_iff_isCusp'`: **`ker Φ = cusp forms` in every degree**, with no hypothesis.

`docs/batches/S46-package.md` §11 records the classical sources for `Φ` and its kernel as Siegel and Klingen's book.

S46 stage 1(c′) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Module

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-- **A unimodular matrix with a column in the kernel.** For `M` integral with `det M = 0` and any index `l`, there are
`U, V` with `V * U = 1` such that `M` kills column `l` of `V`. -/
theorem exists_unimodular_col_mem_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hM : M.det = 0) (l : ι) :
    ∃ U V : Matrix ι ι ℤ, V * U = 1 ∧ M *ᵥ (fun i => V i l) = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  set N : Submodule ℤ (ι → ℤ) := LinearMap.ker (Matrix.mulVecLin M) with hN
  have hvN : v ∈ N := LinearMap.mem_ker.2 (by simpa using hv)
  obtain ⟨r, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ ι)
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      have h0 : (⟨v, hvN⟩ : N) = 0 := snf.bN.repr.injective (Subsingleton.elim _ _)
      exact absurd (congrArg Subtype.val h0) hv0
    · exact h
  set i0 : Fin r := ⟨0, hr⟩
  set u : ι → ℤ := snf.bM (snf.f i0) with hu_def
  have ha : snf.a i0 ≠ 0 := by
    intro ha
    have h1 := snf.snf i0
    rw [ha, zero_smul] at h1
    exact snf.bN.ne_zero i0 (Subtype.ext h1)
  have hu : M *ᵥ u = 0 := by
    have h1 : ((snf.bN i0 : N) : ι → ℤ) ∈ N := (snf.bN i0).2
    rw [snf.snf i0] at h1
    have h2 : M *ᵥ (snf.a i0 • u) = 0 := by simpa using LinearMap.mem_ker.1 h1
    rw [Matrix.mulVec_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left ha
  set e : ι ≃ ι := Equiv.swap (snf.f i0) l
  set b' : Basis ι ℤ (ι → ℤ) := snf.bM.reindex e
  have hb' : b' l = u := by
    simp [b', e, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right, hu_def]
  refine ⟨b'.toMatrix (Pi.basisFun ℤ ι), (Pi.basisFun ℤ ι).toMatrix b', Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have hcol : (fun i => (Pi.basisFun ℤ ι).toMatrix b' i l) = u := by
    funext i
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, hb']
  rw [hcol, hu]

/-- The `(l, l)` entry of `VᵀMV` is `uᵀ(Mu)` for the column `u` of `V`. -/
theorem transpose_mul_mul_apply_self {ι : Type*} [Fintype ι] (M V : Matrix ι ι ℤ) (l : ι) :
    (Vᵀ * M * V) l l = ∑ i, V i l * (M *ᵥ (fun j => V j l)) i := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The corner completion property holds in every degree.** -/
theorem cornerCompletion : CornerCompletion n := by
  intro M hP hM
  have hdet : M.det = 0 := by
    have h : (M.map (Int.cast : ℤ → ℝ)).det = 0 := by
      by_contra h
      exact hM (hP.posDef_iff_det_ne_zero.2 h)
    have h2 : ((M.det : ℤ) : ℝ) = 0 := by
      have := RingHom.map_det (Int.castRingHom ℝ) M
      simp only [eq_intCast] at this
      rw [this]
      exact h
    exact_mod_cast h2
  obtain ⟨U, V, hVU, hker⟩ := exists_unimodular_col_mem_ker M hdet (Sum.inr 0)
  refine ⟨U, V, hVU, ?_⟩
  rw [corner, transpose_mul_mul_apply_self, hker]
  simp

namespace SiegelModularForm

variable {k : ℤ}

/-- **`ker Φ = cusp forms`, in every degree**: `ΦF = 0` iff the Fourier coefficients of `F` vanish off the positive
definite matrices. -/
theorem phi_eq_zero_iff_isCusp' (F : SiegelModularForm (n ⊕ Fin 1) k) : F.phi = 0 ↔ F.IsCusp :=
  phi_eq_zero_iff_isCusp cornerCompletion F

end SiegelModularForm

end TauTrack.Siegel
