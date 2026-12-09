module

public import TauTrack.Hub.GaussianE8

/-!
# The complex structure of a frame

A symmetric symplectic matrix `S` gives `K = J·S` with `K² = −1`, `Kᵀ S K = S` and `K ∈ Sp`: an integral
complex structure on `(ℤ^{2g}, S)`, which makes it a unimodular Gaussian lattice (a `ℤ[i]`-lattice with
a positive Hermitian form), and `ℝ^{2g}/ℤ^{2g}` with complex structure `K` is a principally polarized
abelian variety isomorphic to `E_i^g` as a variety (Beauville, *Abelian varieties associated to Gaussian
lattices*, arXiv:1112.2843, §1). For a frame, `S = frameGram E 𝒱` and `K = frameK E 𝒱`. This file proves:

* `mul_J_mul_of_symm`, `J_mul_mul_self`, `J_mul_transpose_mul`, `J_mul_mem_symplecticGroup`: the complex
  structure of a symmetric symplectic matrix, over any commutative ring;
* `frameGram_inj`: a frame is determined by its Gram matrix (given the parity `𝒱 ≡ E (mod 2)`);
* `mem_realFrames_iff_conj`: **a frame is realised exactly when its complex structure is conjugate to `J`
  by an integral symplectic matrix**: `𝒱 ∈ realFrames E ↔ ∃ P ∈ Sp(2g, ℤ), P·K = J·P`. Forwards
  `P = Mᵀ`; backwards `S = PᵀP`. In lattice terms: the Gaussian lattice is the standard `ℤ[i]^g`;
* `e8Gauss`, `e8Gauss_mul_self`, `e8Gauss_isometry`, `e8Gauss_eq`: **the `E₈` frame's complex structure,
  written on the simple roots**: an integer matrix `K` with `K² = −1` and `Kᵀ C K = C` for `C` Mathlib's
  Cartan matrix of `E₈`. Its `i`-eigenspace is the tangent space `ℂ⁴` of Varley's abelian fourfold
  (Varley 1986; Beauville §4.1).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

section Complex

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R] {S : Matrix (l ⊕ l) (l ⊕ l) R}

theorem mul_J_mul_of_symm (hS : Sᵀ = S) (hSp : S ∈ symplecticGroup l R) : S * J l R * S = J l R := by
  have h := SymplecticGroup.mem_iff.1 hSp
  rwa [hS] at h

/-- **`K = J·S` squares to `−1`** for symmetric symplectic `S`. -/
theorem J_mul_mul_self (hS : Sᵀ = S) (hSp : S ∈ symplecticGroup l R) :
    (J l R * S) * (J l R * S) = -1 := by
  calc (J l R * S) * (J l R * S) = J l R * (S * J l R * S) := by simp only [Matrix.mul_assoc]
    _ = -1 := by rw [mul_J_mul_of_symm hS hSp, J_squared]

/-- **`K = J·S` preserves `S`.** -/
theorem J_mul_transpose_mul (hS : Sᵀ = S) (hSp : S ∈ symplecticGroup l R) :
    (J l R * S)ᵀ * S * (J l R * S) = S := by
  rw [transpose_mul, J_transpose, hS]
  calc S * -J l R * S * (J l R * S) = -((S * J l R * S) * J l R * S) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = S := by rw [mul_J_mul_of_symm hS hSp, J_squared, Matrix.neg_mul, Matrix.one_mul, neg_neg]

/-- **`K = J·S` is symplectic.** -/
theorem J_mul_mem_symplecticGroup (hS : Sᵀ = S) (hSp : S ∈ symplecticGroup l R) :
    J l R * S ∈ symplecticGroup l R := by
  rw [SymplecticGroup.mem_iff, transpose_mul, J_transpose, hS]
  calc J l R * S * J l R * (S * -J l R) = -(J l R * (S * J l R * S) * J l R) := by
        simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = J l R := by
        rw [mul_J_mul_of_symm hS hSp, J_squared, Matrix.neg_mul, Matrix.one_mul, neg_neg]

end Complex

section Frame

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The complex structure of a frame: `K = J·S` with `S = frameGram E 𝒱`. -/
def frameK (E V : Matrix g g GaussianInt) : Matrix (g ⊕ g) (g ⊕ g) ℤ := J g ℤ * frameGram E V

/-- **A frame is determined by its Gram matrix**, given the parity `𝒱 ≡ E (mod 2)`. -/
theorem frameGram_inj {E V E' V' : Matrix g g GaussianInt} (h : ∃ W, V - E = (2 : GaussianInt) • W)
    (h' : ∃ W, V' - E' = (2 : GaussianInt) • W) (heq : frameGram E V = frameGram E' V') :
    E = E' ∧ V = V' := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨W', hW'⟩ := h'
  have key : ∀ i j, (E i j).re = (E' i j).re ∧ (E i j).im = (E' i j).im ∧
      (V i j).re = (V' i j).re ∧ (V i j).im = (V' i j).im := by
    intro i j
    have p := congrArg (fun X => X i j) hW
    have p' := congrArg (fun X => X i j) hW'
    have a := congrFun (congrFun heq (Sum.inl i)) (Sum.inl j)
    have b := congrFun (congrFun heq (Sum.inl i)) (Sum.inr j)
    have c := congrFun (congrFun heq (Sum.inr i)) (Sum.inl j)
    have d := congrFun (congrFun heq (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Zsqrtd.ext_iff, Zsqrtd.re_sub,
      Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at p p'
    simp only [frameGram, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, of_apply] at a b c d
    norm_num at p p'
    omega
  exact ⟨Matrix.ext fun i j => Zsqrtd.ext (key i j).1 (key i j).2.1,
    Matrix.ext fun i j => Zsqrtd.ext (key i j).2.2.1 (key i j).2.2.2⟩

/-- **A frame is realised exactly when its complex structure is conjugate to `J` in `Sp(2g, ℤ)`.**
Forwards, `M` realising the frame gives `P = Mᵀ`, since `MᵀJM = J`. Backwards, `P·J·S = J·P` with
`P⁻¹ = −JPᵀJ` gives `S = PᵀP`, so `M = Pᵀ` has `MMᵀ = S` and, by `frameGram_inj`, realises the frame. -/
theorem mem_realFrames_iff_conj {E V : Matrix g g GaussianInt} (hV : IsFrame E V) :
    V ∈ realFrames E ↔ ∃ P ∈ symplecticGroup g ℤ, P * frameK E V = J g ℤ * P := by
  constructor
  · rintro ⟨M, hM, rfl, rfl⟩
    refine ⟨Mᵀ, SymplecticGroup.transpose_mem hM, ?_⟩
    rw [frameK, frameGram_energyM_VtM hM]
    have h := SymplecticGroup.mem_iff'.1 hM
    calc Mᵀ * (J g ℤ * (M * Mᵀ)) = (Mᵀ * J g ℤ * M) * Mᵀ := by simp only [Matrix.mul_assoc]
      _ = J g ℤ * Mᵀ := by rw [h]
  · rintro ⟨P, hP, hK⟩
    have hL := SymplecticGroup.inv_left_mul_aux hP
    have h1 : J g ℤ * frameGram E V = J g ℤ * (Pᵀ * P) := by
      calc J g ℤ * frameGram E V = (-(J g ℤ * Pᵀ * J g ℤ * P)) * frameK E V := by
            rw [hL, Matrix.one_mul, frameK]
        _ = -(J g ℤ * Pᵀ * J g ℤ) * (P * frameK E V) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(J g ℤ * Pᵀ * (J g ℤ * J g ℤ) * P) := by
            rw [hK]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = J g ℤ * (Pᵀ * P) := by
            rw [J_squared]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg,
              Matrix.mul_assoc]
    have hS : frameGram E V = Pᵀ * P := by
      have h2 := congrArg (fun X => -J g ℤ * X) h1
      simp only [← Matrix.mul_assoc, Matrix.neg_mul, J_squared, neg_neg, Matrix.one_mul] at h2
      exact h2
    have hM : Pᵀ ∈ symplecticGroup g ℤ := SymplecticGroup.transpose_mem hP
    have hG := frameGram_energyM_VtM hM
    rw [transpose_transpose, ← hS] at hG
    obtain ⟨hE, hV'⟩ := frameGram_inj hV.2.2.2
      (realFrames_subset _ ⟨Pᵀ, hM, rfl, rfl⟩).2.2.2 hG.symm
    exact ⟨Pᵀ, hM, hE.symm, hV'.symm⟩

end Frame

section E8

/-- **The complex structure of `e8Frame`, on the simple roots of `E₈`**: `C·K·B` with `B`, `C` the
matrices of `frameGram_e8Frame`. -/
def e8Gauss : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, -1, 0, 1, 0, 1, -2;
    1, -1, 0, -1, 2, -1, 2, -3;
    2, -2, -1, -1, 3, -1, 2, -3;
    2, -2, -1, -2, 5, -2, 3, -5;
    2, -1, -1, -2, 4, -2, 3, -4;
    1, -1, -1, -1, 3, -2, 3, -3;
    1, -1, -1, 0, 2, -2, 2, -2;
    1, 0, -1, 0, 1, -1, 1, -1]

/-- **`E₈` is a Gaussian lattice:** `K² = −1`. -/
theorem e8Gauss_mul_self : e8Gauss * e8Gauss = -1 := by decide

/-- **`K` is an isometry of `E₈`**, an element of its Weyl group squaring to `−1`. -/
theorem e8Gauss_isometry : e8Gaussᵀ * CartanMatrix.E 8 * e8Gauss = CartanMatrix.E 8 := by decide

/-- **`e8Gauss` is the frame's complex structure `K = J·S`**, moved to the simple roots by `B`. -/
theorem e8Gauss_eq :
    e8Gauss = !![1, 0, 1, 1, 0, 1, 1, 0;
      1, 1, 0, 1, 1, 1, 1, 0;
      1, 1, 1, 1, 0, 1, 2, 1;
      2, 2, 1, 2, 1, 2, 2, 1;
      2, 2, 1, 2, 1, 1, 1, 1;
      1, 1, 1, 1, 1, 1, 1, 0;
      1, 0, 1, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0] * reindex e8Index e8Index (frameK e8Energy e8Frame) *
    !![0, 1, 0, 0, 0, -1, 1, -1;
      -1, 0, 0, 0, 0, 1, 0, -1;
      0, -1, 0, 0, 0, 1, 0, 0;
      1, 0, 0, -1, 1, 0, -1, 1;
      0, 0, 0, 0, 0, 0, 0, 1;
      0, -1, -1, 2, -1, 0, 0, 0;
      0, 1, 1, -1, 0, 0, 0, 0;
      0, -1, 0, 1, 0, -1, 0, 1] := by
  decide

end E8

end TauTrack.Hub.SiegelCayley
