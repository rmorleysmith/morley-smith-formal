module

public import TauTrack.Schottky.ReflectionLines
public import TauTrack.Siegel.FourierUnique
public import TauTrack.Siegel.BlockDiagonal
import Mathlib.Tactic

/-!
# The product locus as a reflection locus

On the Siegel upper half-space of degree `n + m` let `D = diag(1_n, −1_m)` (`flipD`). The symplectic matrix
`(D 0; 0 D)` (`gU D D`, `Siegel/Generators.lean`) acts by `Z ↦ DZD`, which in blocks is

  `(Z₁ Z₁₂; Z₂₁ Z₂) ↦ (Z₁ −Z₁₂; −Z₂₁ Z₂)`  (`flip_fromBlocks`):

it reverses the coupling. Its fixed set is exactly the product locus `Z₁₂ = 0` (`flip_eq_self_iff`), the split of S44.

* `apply_flip`: **`F(DZD) = (−1)^{k|m|} F(Z)`** for a Siegel modular form of weight `k` (`det D = (−1)^{|m|}`).
* `apply_eq_zero_of_odd`: **if `k` and `|m|` are odd, `F` vanishes on the product locus.** In genus 2 (`n = m = Fin 1`)
  every form of odd weight vanishes at every `diag(τ₁, τ₂)`: the reason Igusa's `χ₃₅` vanishes on `ℍ₁ × ℍ₁`.
* `apply_eq_zero_of_odd_of_fixed`: the general form, for the fixed set of any `Z ↦ UZUᵀ` with `U² = 1`, `det U = −1`;
  `apply_eq_zero_of_odd_of_diag_eq`: with the swap `U = (0 1; 1 0)`, **in genus 2 a form of odd weight vanishes on
  `Z₁₁ = Z₂₂`**. The two loci are the Humbert surfaces `H₁` and `H₄`, and the divisor of `χ₃₅` is `H₁ + H₄` (`[memory]`,
  van der Geer's survey; not re-read).
* `fderiv_extend_coupling`: **if `k|m|` is even, the derivative of `F` at a point of the product locus vanishes in
  every coupling direction** `(0 B; C 0)`: the product locus is the fixed set of a reflection that preserves `F`, so it
  is critical in the normal directions, and the gradient flow of any `Sp(2g, ℤ)`-invariant function built from `F`
  keeps to it (`[hand]` for the passage from `F` to invariant functions such as `det(Im Z)^k |F|²`, which needs the
  same argument for `Im Z`, preserved by `Z ↦ DZD`).

The four-curve point `diag(i, i)` lies on this locus and is fixed by more (the stabiliser of `E_i × E_i`); in genus 1 the
same reflection argument, for `τ ↦ −τ̄`, is `Schottky/ReflectionLines.lean`.

S46 stage 6(b) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Filter Topology

namespace TauTrack.Schottky

open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {k : ℤ}

/-! ## The reflection `D = diag(1, −1)` -/

/-- `D = diag(1_n, −1_m)`. -/
def flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ := fromBlocks 1 0 0 (-1)

theorem flipD_mul_flipD : (flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ) * flipD = 1 := by
  rw [flipD, fromBlocks_multiply]
  simp [fromBlocks_one]

theorem det_flipD : (flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ).det = (-1) ^ Fintype.card m := by
  rw [flipD, det_fromBlocks_zero₂₁, det_one, one_mul, det_neg, det_one, mul_one]

theorem ci_flipD : ci (flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ) = fromBlocks 1 0 0 (-1) := by
  rw [ci, flipD, Matrix.fromBlocks_map]
  congr 1
  · exact ci_one
  · simp
  · simp
  · exact (ci_neg 1).trans (by rw [ci_one])

/-- **`DZD` in blocks: the coupling changes sign.** -/
theorem flip_fromBlocks (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix m n ℂ) (E : Matrix m m ℂ) :
    ci flipD * fromBlocks A B C E * (ci flipD)ᵀ = fromBlocks A (-B) (-C) E := by
  rw [ci_flipD, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem neg_eq_self_iff_matrix {p q : Type*} (X : Matrix p q ℂ) : -X = X ↔ X = 0 := by
  constructor
  · intro h
    have h2 : (2 : ℂ) • X = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel X
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rintro rfl
    simp

/-- **The fixed set of `Z ↦ DZD` is the product locus** `Z₁₂ = Z₂₁ = 0`. -/
theorem flip_eq_self_iff (Z : Matrix (n ⊕ m) (n ⊕ m) ℂ) :
    ci flipD * Z * (ci flipD)ᵀ = Z ↔ Z.toBlocks₁₂ = 0 ∧ Z.toBlocks₂₁ = 0 := by
  obtain ⟨A, B, C, E, rfl⟩ : ∃ A B C E, Z = fromBlocks A B C E :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Z).symm⟩
  rw [flip_fromBlocks, fromBlocks_inj, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    neg_eq_self_iff_matrix, neg_eq_self_iff_matrix]
  tauto

/-- The symplectic matrix `(D 0; 0 D)`. -/
noncomputable abbrev flipG : symplecticGroup (n ⊕ m) ℤ :=
  gU (flipD (n := n) (m := m)) flipD flipD_mul_flipD

/-- **`F(DZD) = (−1)^{k|m|} F(Z)`.** -/
theorem apply_flip (F : SiegelModularForm (n ⊕ m) k) (Z : SiegelUpperHalfSpace (n ⊕ m)) :
    F (ofInt (flipG (n := n) (m := m)) • Z) = ((-1 : ℂ) ^ Fintype.card m) ^ k * F Z := by
  rw [F.map_gU, det_flipD]
  push_cast
  rfl

theorem flip_smul_eq_self {Z : SiegelUpperHalfSpace (n ⊕ m)}
    (h : Z.1.toBlocks₁₂ = 0 ∧ Z.1.toBlocks₂₁ = 0) : ofInt (flipG (n := n) (m := m)) • Z = Z :=
  Subtype.ext (by rw [smul_gU_val]; exact (flip_eq_self_iff _).2 h)

/-- **A form of odd weight vanishes on the product locus when `|m|` is odd.** In genus 2 (`n = m = Fin 1`): every
form of odd weight vanishes at every `diag(τ₁, τ₂)`. -/
theorem apply_eq_zero_of_odd (F : SiegelModularForm (n ⊕ m) k) (hm : Odd (Fintype.card m)) (hk : Odd k)
    {Z : SiegelUpperHalfSpace (n ⊕ m)} (h : Z.1.toBlocks₁₂ = 0 ∧ Z.1.toBlocks₂₁ = 0) : F Z = 0 := by
  have h1 := apply_flip F Z
  rw [flip_smul_eq_self h, hm.neg_one_pow, hk.neg_one_zpow] at h1
  linear_combination h1 / 2

/-- **The general form: a form of odd weight vanishes on the fixed set of any `Z ↦ UZUᵀ` with `U² = 1`,
`det U = −1`.** -/
theorem apply_eq_zero_of_odd_of_fixed {p : Type*} [Fintype p] [DecidableEq p] (F : SiegelModularForm p k)
    (hk : Odd k) (U : Matrix p p ℤ) (hUU : U * U = 1) (hdet : U.det = -1) {Z : SiegelUpperHalfSpace p}
    (hZ : ci U * Z.1 * (ci U)ᵀ = Z.1) : F Z = 0 := by
  have h1 := F.map_gU Z U U hUU
  rw [show ofInt (gU U U hUU) • Z = Z from Subtype.ext ((smul_gU_val Z U U hUU).trans hZ), hdet] at h1
  push_cast at h1
  rw [hk.neg_one_zpow] at h1
  linear_combination h1 / 2

/-- The swap `(0 1; 1 0)` of the two coordinates in genus 2. -/
def swapU : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem swapU_mul_swapU : swapU * swapU = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapU, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_swapU : swapU.det = -1 := by
  simp [swapU, Matrix.det_fin_two]

/-- **In genus 2 a form of odd weight vanishes on `Z₁₁ = Z₂₂`** (the fixed set of the swap; with
`apply_eq_zero_of_odd` for `Z₁₂ = 0`, the two Humbert surfaces `H₄` and `H₁`). -/
theorem apply_eq_zero_of_odd_of_diag_eq (F : SiegelModularForm (Fin 2) k) (hk : Odd k)
    {Z : SiegelUpperHalfSpace (Fin 2)} (h : Z.1 0 0 = Z.1 1 1) : F Z = 0 := by
  refine apply_eq_zero_of_odd_of_fixed F hk swapU swapU_mul_swapU det_swapU ?_
  have hs : Z.1 0 1 = Z.1 1 0 := Z.2.1.apply 1 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ci, swapU, Matrix.mul_apply, Fin.sum_univ_two, h, hs]

/-! ## The coupling derivative on the product locus -/

/-- `X ↦ DXD` on all square matrices, a continuous linear map. -/
noncomputable def flipL : (n ⊕ m → n ⊕ m → ℂ) →L[ℂ] (n ⊕ m → n ⊕ m → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ
      (LinearMap.mulRight ℂ (ci (flipD (n := n) (m := m)))ᵀ ∘ₗ LinearMap.mulLeft ℂ (ci flipD)) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)

theorem flipL_apply (X : n ⊕ m → n ⊕ m → ℂ) :
    flipL X = ci flipD * Matrix.of X * (ci flipD)ᵀ := rfl

theorem ci_flipD_mul_self : ci (flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ) * ci flipD = 1 := by
  rw [← ci_mul, flipD_mul_flipD, ci_one]

theorem ci_flipD_transpose : (ci (flipD : Matrix (n ⊕ m) (n ⊕ m) ℤ))ᵀ = ci flipD := by
  rw [ci_flipD, fromBlocks_transpose]
  simp

/-- `DXD` twice is `X`. -/
theorem flip_flip (Y : Matrix (n ⊕ m) (n ⊕ m) ℂ) :
    ci flipD * (ci flipD * Y * (ci flipD)ᵀ) * (ci flipD)ᵀ = Y := by
  rw [ci_flipD_transpose]
  simp only [← Matrix.mul_assoc, ci_flipD_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, ci_flipD_mul_self, Matrix.mul_one]

theorem symPart_flip (Y : Matrix (n ⊕ m) (n ⊕ m) ℂ) :
    symPart (ci flipD * Y * (ci flipD)ᵀ) = ci flipD * symPart Y * (ci flipD)ᵀ := by
  rw [symPart, symPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, transpose_mul,
    transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem isSiegel_flip {Y : Matrix (n ⊕ m) (n ⊕ m) ℂ} (h : IsSiegel Y) :
    IsSiegel (ci flipD * Y * (ci flipD)ᵀ) := by
  let Z : SiegelUpperHalfSpace (n ⊕ m) := ⟨Y, h⟩
  have := (ofInt (flipG (n := n) (m := m)) • Z).2
  rwa [smul_gU_val] at this

theorem isSiegel_flip_iff (Y : Matrix (n ⊕ m) (n ⊕ m) ℂ) :
    IsSiegel (ci flipD * Y * (ci flipD)ᵀ) ↔ IsSiegel Y :=
  ⟨fun h => by simpa only [flip_flip] using isSiegel_flip h, isSiegel_flip⟩

/-- **`F ∘ (X ↦ DXD) = F`** on all square matrices (through `extend`), when `(−1)^{k|m|} = 1`. -/
theorem extend_flipL (F : SiegelModularForm (n ⊕ m) k) (hk : ((-1 : ℂ) ^ Fintype.card m) ^ k = 1)
    (X : n ⊕ m → n ⊕ m → ℂ) : extend F (flipL X) = extend F X := by
  unfold extend
  have hs : symPart (Matrix.of (flipL X)) = ci flipD * symPart (Matrix.of X) * (ci flipD)ᵀ :=
    symPart_flip (Matrix.of X)
  by_cases h : IsSiegel (symPart (Matrix.of X))
  · have h' : IsSiegel (symPart (Matrix.of (flipL X))) := by rw [hs]; exact isSiegel_flip h
    rw [dite_eq_left h, dite_eq_left h']
    let Z₀ : SiegelUpperHalfSpace (n ⊕ m) := ⟨symPart (Matrix.of X), h⟩
    let Z₁ : SiegelUpperHalfSpace (n ⊕ m) := ⟨symPart (Matrix.of (flipL X)), h'⟩
    have hZ : Z₁ = ofInt (flipG (n := n) (m := m)) • Z₀ :=
      Subtype.ext (by rw [smul_gU_val]; exact hs)
    show F Z₁ = F Z₀
    rw [hZ, apply_flip, hk, one_mul]
  · have h' : ¬ IsSiegel (symPart (Matrix.of (flipL X))) := by rwa [hs, isSiegel_flip_iff]
    rw [dite_eq_right h, dite_eq_right h']

/-- **On the product locus, the derivative of a form vanishes in the directions the reflection reverses**: if
`(−1)^{k|m|} = 1`, `X₀` is fixed by `X ↦ DXD` and `DVD = −V`, then `DF(X₀)(V) = 0`. -/
theorem fderiv_extend_flip (F : SiegelModularForm (n ⊕ m) k) (hk : ((-1 : ℂ) ^ Fintype.card m) ^ k = 1)
    {X₀ : n ⊕ m → n ⊕ m → ℂ} (hX₀ : X₀ ∈ domain (n ⊕ m)) (hfix : flipL X₀ = X₀)
    {V : n ⊕ m → n ⊕ m → ℂ} (hV : flipL V = -V) : fderiv ℂ (extend F) X₀ V = 0 := by
  have hF : HasFDerivAt (extend F) (fderiv ℂ (extend F) X₀) X₀ :=
    (F.holo.differentiableAt (isOpen_domain.mem_nhds hX₀)).hasFDerivAt
  have hinv : extend F ∘ flipL =ᶠ[𝓝 X₀] extend F :=
    Eventually.of_forall fun X => extend_flipL F hk X
  exact apply_eq_zero_of_comp_eq_of_neg
    (comp_fderiv_eq_of_eventuallyEq hF flipL.hasFDerivAt hfix hinv) hV

/-- **The coupling derivative vanishes on the product locus**: at `diag(Z₁, Z₂)`, in every direction `(0 B; C 0)`. -/
theorem fderiv_extend_coupling (F : SiegelModularForm (n ⊕ m) k) (hk : ((-1 : ℂ) ^ Fintype.card m) ^ k = 1)
    {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁) (h₂ : IsSiegel Z₂)
    (B : Matrix n m ℂ) (C : Matrix m n ℂ) :
    fderiv ℂ (extend F) (fromBlocks Z₁ 0 0 Z₂) (fromBlocks 0 B C 0) = 0 := by
  refine fderiv_extend_flip F hk ?_ ?_ ?_
  · show IsSiegel (symPart (Matrix.of (fromBlocks Z₁ 0 0 Z₂)))
    rw [show Matrix.of (fromBlocks Z₁ 0 0 Z₂) = fromBlocks Z₁ 0 0 Z₂ from rfl,
      symPart_of_isSymm (isSiegel_fromBlocks h₁ h₂).1]
    exact isSiegel_fromBlocks h₁ h₂
  · refine (flipL_apply _).trans ?_
    exact (flip_eq_self_iff _).2 ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩
  · refine (flipL_apply _).trans ?_
    show ci flipD * fromBlocks 0 B C 0 * (ci flipD)ᵀ = -fromBlocks 0 B C 0
    rw [flip_fromBlocks, fromBlocks_neg]
    simp

end TauTrack.Schottky
