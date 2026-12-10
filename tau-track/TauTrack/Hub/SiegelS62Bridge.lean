module

public import TauTrack.Hub.SiegelLinks
public import TauTrack.SiegelEisenstein.LagrangianNonSplit

/-!
# The Cayley frame at `iI₂` and S62's Plücker coordinates

S62 writes the automorphy factor of `γ = (A B; C D) ∈ Sp(4, ℤ)` at `Z = (z τ; τ w)` as
`det(CZ + D) = a(zw − τ²) + bz + cw + d − 2xτ` (`j_coupled'`), with Plücker coordinates `a, b, c, d, x`
of the bottom block `(C D)`; the split Lagrangians are `x = 0`. In the Cayley frame the bottom block
is the Gaussian matrix `G = D − iC`, and `P̃ − Q̄̃ = 2G` (`P_sub_conj_Q`). Here:

* `det_G`: `det G = (d − a) − i(b + c)`;
* `j_at_I`: `det(C·iI + D) = (d − a) + i(b + c) = conj(det G)`. At `iI₂` the coupling `τ` is `0`, so `x`
  drops out of the automorphy factor: the frame at `iI₂` sees `(a, b, c, d)` through `det G` only;
* `det_P_sub_conj_Q`: `det(P̃ − Q̄̃) = 4·conj(j(γ, iI₂))`;
* `plX_eq_im`: **`x = Im(Ḡ₀₀ G₁₀)`**, and `gram_G_one_zero_im`: the second column contributes `−x`, so
  `(GGᴴ)₁₀ = (CCᵀ + DDᵀ)₁₀` is real. The coupling is the imaginary part that cancels between the
  two columns of `G`;
* `cayley_splitSp`: on S62's `splitSp γ₁ γ₂`, `P̃ = diag(A(γ₁), A(γ₂))`, `Q̃ = diag(B(γ₁), B(γ₂))`, the
  energy matrix is diagonal and `x = 0`;
* `coupling_independent`: the two couplings are different invariants. There is `γ` with `x = 0` and
  `E₀₁ = 1`, and `γ'` with `x = 1` and `E₀₁ = 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix TauTrack.Siegel

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The bottom block of `γ` as a Gaussian matrix, `G = D − iC`. -/
def Gm (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  mk γ.1.toBlocks₂₂ (-γ.1.toBlocks₂₁)

theorem det_G (γ : symplecticGroup (Fin 2) ℤ) :
    (Gm γ).det = ⟨plD γ - plA γ, -(plB γ + plC γ)⟩ := by
  obtain ⟨h01, -, h03, h12, -, h23⟩ := pl2_entries γ
  rw [plA, plB, plC, plD, h01, h03, h12, h23, det_fin_two]
  refine Zsqrtd.ext ?_ ?_ <;>
    simp [Gm, toBlocks₂₁, toBlocks₂₂, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- The automorphy factor at `iI₂`: `x` drops out. -/
theorem j_at_I (γ : symplecticGroup (Fin 2) ℤ) :
    j (ofInt γ).1 !![Complex.I, 0; 0, Complex.I] =
      ((plD γ - plA γ : ℤ) : ℂ) + ((plB γ + plC γ : ℤ) : ℂ) * Complex.I := by
  rw [j_coupled']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`j(γ, iI₂) = conj(det G)`.** -/
theorem j_at_I_eq_conj_det (γ : symplecticGroup (Fin 2) ℤ) :
    j (ofInt γ).1 !![Complex.I, 0; 0, Complex.I] =
      (((Gm γ).det.re : ℤ) : ℂ) - (((Gm γ).det.im : ℤ) : ℂ) * Complex.I := by
  rw [j_at_I, det_G]
  push_cast
  ring

/-- **`det(P̃ − Q̄̃) = 4 det G`.** -/
theorem det_P_sub_conj_Q (γ : symplecticGroup (Fin 2) ℤ) :
    (Pt γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂ -
        (Qt γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂).map star).det =
      4 * ⟨plD γ - plA γ, -(plB γ + plC γ)⟩ := by
  rw [P_sub_conj_Q, det_smul, ← Gm, det_G]
  simp only [Fintype.card_fin]
  norm_num

/-- **`x = Im(Ḡ₀₀ G₁₀)`.** -/
theorem plX_eq_im (γ : symplecticGroup (Fin 2) ℤ) :
    (plX γ : ℤ) = (star (Gm γ 0 0) * Gm γ 1 0).im := by
  obtain ⟨-, h02, -, -, -, -⟩ := pl2_entries γ
  rw [plX, h02]
  simp [Gm, toBlocks₂₁, toBlocks₂₂, Zsqrtd.im_mul]
  ring

/-- The second column carries `−x`: `Im(Ḡ₀₁ G₁₁) = −x` (isotropy of the Lagrangian). -/
theorem gram_G_one_zero_im (γ : symplecticGroup (Fin 2) ℤ) :
    (star (Gm γ 0 1) * Gm γ 1 1).im = -plX γ := by
  obtain ⟨-, h02, -, -, h13, -⟩ := pl2_entries γ
  have hiso := pl2_isotropic γ
  rw [plX]
  have e : (star (Gm γ 0 1) * Gm γ 1 1).im = pl2 γ 1 3 (by decide) := by
    rw [h13]; simp [Gm, toBlocks₂₁, toBlocks₂₂, Zsqrtd.im_mul]; ring
  rw [e]; linarith

/-! ### The split part -/

theorem cayley_splitSp (γ₁ γ₂ : SL2) :
    Pt (splitSp γ₁ γ₂).1.toBlocks₁₁ (splitSp γ₁ γ₂).1.toBlocks₁₂ (splitSp γ₁ γ₂).1.toBlocks₂₁
        (splitSp γ₁ γ₂).1.toBlocks₂₂ = diagonal ![CayleyFrame.A γ₁, CayleyFrame.A γ₂] ∧
      Qt (splitSp γ₁ γ₂).1.toBlocks₁₁ (splitSp γ₁ γ₂).1.toBlocks₁₂ (splitSp γ₁ γ₂).1.toBlocks₂₁
        (splitSp γ₁ γ₂).1.toBlocks₂₂ = diagonal ![CayleyFrame.B γ₁, CayleyFrame.B γ₂] ∧
      plX (splitSp γ₁ γ₂) = 0 := by
  have hb : (splitSp γ₁ γ₂).1 = fromBlocks (diagonal ![γ₁ 0 0, γ₂ 0 0]) (diagonal ![γ₁ 0 1, γ₂ 0 1])
      (diagonal ![γ₁ 1 0, γ₂ 1 0]) (diagonal ![γ₁ 1 1, γ₂ 1 1]) := rfl
  have e : ∀ (r s : Fin 2), (diagonal ![(γ₁ : Matrix (Fin 2) (Fin 2) ℤ) r s, γ₂ r s]) =
      diagonal fun k => (![γ₁, γ₂] k) r s := by
    intro r s; congr 1; funext k; fin_cases k <;> rfl
  have eA : (diagonal ![CayleyFrame.A γ₁, CayleyFrame.A γ₂]) =
      diagonal fun k => CayleyFrame.A (![γ₁, γ₂] k) := by
    congr 1; funext k; fin_cases k <;> rfl
  have eB : (diagonal ![CayleyFrame.B γ₁, CayleyFrame.B γ₂]) =
      diagonal fun k => CayleyFrame.B (![γ₁, γ₂] k) := by
    congr 1; funext k; fin_cases k <;> rfl
  simp only [hb, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, e, eA, eB]
  exact ⟨Pt_diagonal _, Qt_diagonal _, (pl2_splitSp γ₁ γ₂).2.1⟩

/-! ### The two couplings are independent -/

/-- `(I B; 0 I)` with `B = (1 1; 1 0)`: `x = 0`, `E₀₁ = 1`. -/
def γx0 : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 1 !![1, 1; 1, 0] 0 1, by
    rw [mem_symplecticGroup_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp⟩

/-- `(0 −I; I S)` with `S = (0 1; 1 0)`: `x = 1`, `E₀₁ = 0`. -/
def γx1 : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 0 (-1) 1 !![0, 1; 1, 0], by
    rw [mem_symplecticGroup_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp⟩

/-- The energy matrix of `γ`. -/
def energyOf (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Qt γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂ *
    (Qt γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂)ᴴ

/-- **The coupling `x` of S62 and the off-diagonal energy `E₀₁` are independent invariants.** -/
theorem coupling_independent :
    plX γx0 = 0 ∧ energyOf γx0 0 1 = 1 ∧ plX γx1 = 1 ∧ energyOf γx1 0 1 = 0 := by
  obtain ⟨-, a0, -, -, -, -⟩ := pl2_entries γx0
  obtain ⟨-, a1, -, -, -, -⟩ := pl2_entries γx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [plX, a0]; simp [γx0]
  · refine Zsqrtd.ext ?_ ?_ <;>
      simp [energyOf, γx0, Qt, mk_conjTranspose, mk_mul, Function.swap, vecHead, vecTail]
  · rw [plX, a1]; simp [γx1]
  · refine Zsqrtd.ext ?_ ?_ <;>
      simp [energyOf, γx1, Qt, mk_conjTranspose, mk_mul, Function.swap, vecHead, vecTail]

end TauTrack.Hub.SiegelCayley
