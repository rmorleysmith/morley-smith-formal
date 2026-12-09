module

public import TauTrack.Hub.BlockRealise
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Not every frame is realised: the Gaussian `E₈` from genus four on

A frame `(E, 𝒱)` determines an integral symmetric matrix `S = frameGram E 𝒱` (the inverse of
`P̃(S) = E + 2`, `Q̃(S) = 𝒱`), and for a realised frame `S = MMᵀ` (`frameGram_energyM_VtM`). The
lattice `(ℤ^{2g}, S)` then has the unit vectors `Mᵀ⁻¹e_k`, so it is odd. This file proves:

* `even_dotProduct_mulVec_of_diag`: a symmetric integer form with even diagonal takes only even values;
* `not_mem_realFrames_of_even`: **a frame whose Gram matrix has even diagonal is not realised**, in every
  genus. In terms of `(E, 𝒱)` this is `E_kk + Re 𝒱_kk ≡ E_kk − Re 𝒱_kk ≡ 2 (mod 4)` for every `k`;
* `isFrame_e8`, `e8Frame_not_mem_realFrames`: in genus four, `E = 2·I₄` has the frame
  `𝒱 = 2·(0 A; Aᵀ 0)` with `A = (1 + i, 1; −1, 1 − i)`, `AAᴴ = 3`, and it is not realised;
* `frameGram_e8Frame`: its Gram matrix is the `E₈` lattice, by an explicit `B ∈ GL₈(ℤ)` carrying it to
  Mathlib's Cartan matrix `CartanMatrix.E 8`;
* `exists_frame_not_mem_realFrames`: **in every genus `g ≥ 4` some frame is not realised**:
  `e8Frame ⊕ 0` for `2·I₄ ⊕ 0`, by Eichler's step (`mem_realFrames_of_fromBlocks`).

The frame equations make `K = S⁻¹J` an integral complex structure, so `(ℤ^{2g}, S, J)` is a
unimodular positive definite Hermitian lattice over `ℤ[i]` of rank `g`, and the frame is realised
exactly when that lattice is the standard `ℤ[i]^g`. `E₈` with the complex structure of `e8Frame`
is the first lattice that is not (it is Varley's fourfold, `Hub/FrameComplex.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

section Parity

variable {ι : Type*} [Fintype ι]

/-- **A symmetric integer form with even diagonal takes only even values.** -/
theorem even_dotProduct_mulVec_of_diag (S : Matrix ι ι ℤ) (hS : Sᵀ = S) (hd : ∀ k, Even (S k k))
    (x : ι → ℤ) : Even (x ⬝ᵥ (S *ᵥ x)) := by
  rw [even_iff_two_dvd]
  suffices key : ((x ⬝ᵥ (S *ᵥ x) : ℤ) : ZMod 2) = 0 by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 key
  simp only [dotProduct, mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [← Finset.sum_product' (f := fun k l => ((x k : ZMod 2) * ((S k l : ZMod 2) * (x l : ZMod 2))))]
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => by simp) (fun _ _ => rfl)
  · rintro ⟨k, l⟩ _
    have hkl : S l k = S k l := congrFun (congrFun hS k) l
    simp only [hkl]
    linear_combination ((x k : ZMod 2) * (S k l : ZMod 2) * (x l : ZMod 2)) * h2
  · rintro ⟨k, l⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    apply hne
    obtain ⟨r, hr⟩ := hd l
    simp only [hr, Int.cast_add]
    linear_combination ((x l : ZMod 2) * (r : ZMod 2) * (x l : ZMod 2)) * h2

end Parity

section Obstruction

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- **The diagonal of `MMᵀ` from the frame:** `2S_{kk} = E_kk + 2 ± Re 𝒱_kk`. -/
theorem gram_diag {M : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hM : M ∈ symplecticGroup g ℤ) (k : g) :
    2 * (M * Mᵀ) (.inl k) (.inl k) = (energyM M k k).re + 2 + (VtM M k k).re ∧
      2 * (M * Mᵀ) (.inr k) (.inr k) = (energyM M k k).re + 2 - (VtM M k k).re := by
  rw [← fromBlocks_toBlocks M] at hM
  have hP := Pt_gram hM
  have hQ := Qt_gram hM
  rw [show Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      (Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)ᴴ = energyM M from rfl] at hP
  rw [show Vt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = VtM M from rfl] at hQ
  have h1 := congrArg (fun X => (X k k).re) hP
  have h2 := congrArg (fun X => (X k k).re) hQ
  simp [Pt, Qt, mk, Matrix.ofNat_apply] at h1 h2
  have hG : M * Mᵀ = fromBlocks
      (M.toBlocks₁₁ * M.toBlocks₁₁ᵀ + M.toBlocks₁₂ * M.toBlocks₁₂ᵀ)
      (M.toBlocks₁₁ * M.toBlocks₂₁ᵀ + M.toBlocks₁₂ * M.toBlocks₂₂ᵀ)
      (M.toBlocks₂₁ * M.toBlocks₁₁ᵀ + M.toBlocks₂₂ * M.toBlocks₁₂ᵀ)
      (M.toBlocks₂₁ * M.toBlocks₂₁ᵀ + M.toBlocks₂₂ * M.toBlocks₂₂ᵀ) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [gram_fromBlocks]
  rw [hG]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, Matrix.add_apply]
  constructor <;> linarith

/-- **A frame whose Gram matrix has even diagonal is not realised**, in every genus: `MMᵀ`
represents `1`, while a symmetric form with even diagonal takes only even values. In terms of the frame,
the diagonal is even exactly when `E_kk + Re 𝒱_kk ≡ E_kk − Re 𝒱_kk ≡ 2 (mod 4)` for every `k`. -/
theorem not_mem_realFrames_of_even [Nonempty g] {E V : Matrix g g GaussianInt}
    (h : ∀ k, (E k k).re + (V k k).re ≡ 2 [ZMOD 4] ∧ (E k k).re - (V k k).re ≡ 2 [ZMOD 4]) :
    V ∉ realFrames E := by
  rintro ⟨M, hM, rfl, rfl⟩
  have hSt : (M * Mᵀ)ᵀ = M * Mᵀ := by rw [transpose_mul, transpose_transpose]
  have hd : ∀ k, Even ((M * Mᵀ) k k) := by
    rintro (k | k)
    · have h1 := (gram_diag hM k).1
      have h2 := (h k).1
      rw [Int.ModEq] at h2
      rw [even_iff_two_dvd]
      omega
    · have h1 := (gram_diag hM k).2
      have h2 := (h k).2
      rw [Int.ModEq] at h2
      rw [even_iff_two_dvd]
      omega
  set A : symplecticGroup g ℤ := ⟨M, hM⟩
  have hNM : (A⁻¹ : symplecticGroup g ℤ).1 * M = 1 := congrArg Subtype.val (inv_mul_cancel A)
  set e : g ⊕ g → ℤ := Pi.single (Sum.inl (Classical.arbitrary g)) 1
  set x := (A⁻¹ : symplecticGroup g ℤ).1ᵀ *ᵥ e
  have hx : Mᵀ *ᵥ x = e := by
    rw [mulVec_mulVec, ← transpose_mul, hNM, transpose_one, one_mulVec]
  have h1 : x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = 1 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hx]
    simp [e]
  have := even_dotProduct_mulVec_of_diag _ hSt hd x
  rw [h1] at this
  exact Int.not_even_one this

end Obstruction

section FrameGram

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- **The Gram matrix a frame determines**: `S = (A B; C D)` with `A + D = Re E + 2`, `A − D = Re 𝒱`,
`B − C = Im E` and `B + C = −Im 𝒱` (the inverse of `P̃(S) = E + 2`, `Q̃(S) = 𝒱`). -/
def frameGram (E V : Matrix g g GaussianInt) : Matrix (g ⊕ g) (g ⊕ g) ℤ :=
  fromBlocks (of fun i j => ((E i j).re + (V i j).re) / 2 + if i = j then 1 else 0)
    (of fun i j => ((E i j).im - (V i j).im) / 2)
    (of fun i j => (-(E i j).im - (V i j).im) / 2)
    (of fun i j => ((E i j).re - (V i j).re) / 2 + if i = j then 1 else 0)

/-- **For a realised frame, `frameGram` is `MMᵀ`.** -/
theorem frameGram_energyM_VtM {M : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hM : M ∈ symplecticGroup g ℤ) :
    frameGram (energyM M) (VtM M) = M * Mᵀ := by
  rw [← fromBlocks_toBlocks M] at hM
  have hP := Pt_gram hM
  have hQ := Qt_gram hM
  rw [show Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      (Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)ᴴ = energyM M from rfl] at hP
  rw [show Vt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = VtM M from rfl] at hQ
  have hG : M * Mᵀ = fromBlocks
      (M.toBlocks₁₁ * M.toBlocks₁₁ᵀ + M.toBlocks₁₂ * M.toBlocks₁₂ᵀ)
      (M.toBlocks₁₁ * M.toBlocks₂₁ᵀ + M.toBlocks₁₂ * M.toBlocks₂₂ᵀ)
      (M.toBlocks₂₁ * M.toBlocks₁₁ᵀ + M.toBlocks₂₂ * M.toBlocks₁₂ᵀ)
      (M.toBlocks₂₁ * M.toBlocks₂₁ᵀ + M.toBlocks₂₂ * M.toBlocks₂₂ᵀ) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [gram_fromBlocks]
  rw [hG, frameGram]
  have key : ∀ i j, _ := fun i j =>
    And.intro (congrArg (fun X => (X i j).re) hP) <| And.intro (congrArg (fun X => (X i j).im) hP) <|
      And.intro (congrArg (fun X => (X i j).re) hQ) (congrArg (fun X => (X i j).im) hQ)
  congr 1 <;> ext i j <;> obtain ⟨h1, h2, h3, h4⟩ := key i j <;>
    simp [Pt, Qt, mk, Matrix.ofNat_apply] at h1 h2 h3 h4 ⊢ <;>
    by_cases hij : i = j <;> simp [hij] at h1 h2 h3 h4 ⊢ <;> omega

end FrameGram

section Example

/-- A `2 × 2` Gaussian matrix with `A·Aᴴ = 3`. -/
def gaussA : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨1, 1⟩, 1; -1, ⟨1, -1⟩]

theorem gaussA_mul_conjTranspose : gaussA * gaussAᴴ = 3 := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide

theorem gaussA_transpose_mul_conjTranspose : gaussAᵀ * gaussAᵀᴴ = 3 := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide

/-- The energy `2·I₄` in genus four. -/
def e8Energy : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) GaussianInt := 2

/-- **A frame of `2·I₄` whose Gram matrix is the `E₈` lattice:** `𝒱 = 2·(0 A; Aᵀ 0)`. -/
def e8Frame : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) GaussianInt :=
  fromBlocks 0 (2 • gaussA) (2 • gaussAᵀ) 0

theorem isFrame_e8 : IsFrame e8Energy e8Frame := by
  refine ⟨?_, ?_, ?_, ⟨fromBlocks 0 gaussA gaussAᵀ 0 - 1, ?_⟩⟩ <;>
  · refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> decide

/-- The coordinates `(Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)` of genus four, numbered `0, …, 7`. -/
def e8Index : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 8 :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- **The Gram matrix of `e8Frame` is the `E₈` lattice**: an explicit `B ∈ GL₈(ℤ)` carries it to the
Cartan matrix of `E₈` (Bourbaki's labelling, Mathlib's `CartanMatrix.E 8`). The columns of `B` are
simple roots for the frame's lattice. -/
theorem frameGram_e8Frame :
    ∃ B C : Matrix (Fin 8) (Fin 8) ℤ, B * C = 1 ∧
      Bᵀ * reindex e8Index e8Index (frameGram e8Energy e8Frame) * B = CartanMatrix.E 8 :=
  ⟨!![0, 1, 0, 0, 0, -1, 1, -1;
    -1, 0, 0, 0, 0, 1, 0, -1;
    0, -1, 0, 0, 0, 1, 0, 0;
    1, 0, 0, -1, 1, 0, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, -1, -1, 2, -1, 0, 0, 0;
    0, 1, 1, -1, 0, 0, 0, 0;
    0, -1, 0, 1, 0, -1, 0, 1],
   !![1, 0, 1, 1, 0, 1, 1, 0;
    1, 1, 0, 1, 1, 1, 1, 0;
    1, 1, 1, 1, 0, 1, 2, 1;
    2, 2, 1, 2, 1, 2, 2, 1;
    2, 2, 1, 2, 1, 1, 1, 1;
    1, 1, 1, 1, 1, 1, 1, 0;
    1, 0, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0], by decide, by decide⟩

/-- **The `E₈` frame is not realised:** no `M ∈ Sp(8, ℤ)` has energy `2·I₄` and frame `e8Frame`. -/
theorem e8Frame_not_mem_realFrames : e8Frame ∉ realFrames e8Energy := by
  apply not_mem_realFrames_of_even
  rintro (k | k) <;> fin_cases k <;> decide

end Example

section EveryGenus

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isFrame_zero : IsFrame (0 : Matrix n n GaussianInt) 0 :=
  ⟨transpose_zero, by simp, by simp, ⟨0, by simp⟩⟩

/-- **In every genus `g ≥ 4` some frame is not realised:** `2·I₄ ⊕ 0` has the frame `e8Frame ⊕ 0`, and
by Eichler's step (`mem_realFrames_of_fromBlocks`) its realisation would realise `e8Frame`. -/
theorem exists_frame_not_mem_realFrames :
    ∃ E V : Matrix ((Fin 2 ⊕ Fin 2) ⊕ n) ((Fin 2 ⊕ Fin 2) ⊕ n) GaussianInt,
      IsFrame E V ∧ V ∉ realFrames E :=
  ⟨fromBlocks e8Energy 0 0 0, fromBlocks e8Frame 0 0 0,
    isFrame_fromBlocks_iff.2 ⟨isFrame_e8, isFrame_zero⟩,
    fun h => e8Frame_not_mem_realFrames (mem_realFrames_of_fromBlocks h).1⟩

end EveryGenus

end TauTrack.Hub.SiegelCayley
