module

public import TauTrack.Siegel.Form
import Mathlib.Tactic

/-!
# Restriction of a Siegel modular form to block-diagonal matrices

For `Z₁ ∈ ℍ_n` and `Z₂ ∈ ℍ_m` the block-diagonal matrix `diag(Z₁, Z₂)` lies in `ℍ_{n+m}`. The
group `Sp(2n)` embeds in `Sp(2(n+m))` by

  `(A B; C D) ↦ (A⊕1, B⊕0; C⊕0, D⊕1)`,

and under this embedding `γ · diag(Z₁, Z₂) = diag(γ·Z₁, Z₂)` with the same automorphy factor
`det(C Z₁ + D)`. So a Siegel modular form `F` of degree `n + m` and weight `k`, restricted to
block-diagonal matrices, satisfies the transformation law of weight `k` and degree `n` in `Z₁`
(and likewise in `Z₂`).

* `isSiegel_fromBlocks`: `diag(Z₁, Z₂) ∈ ℍ_{n+m}`.
* `blockEmbed m M`, `blockEmbed_mem`: the embedding, symplectic.
* `act_blockEmbed`, `j_blockEmbed`: the action and the automorphy factor on block-diagonal
  matrices.
* `SiegelModularForm.restrict_smul`: `F(diag(γ·Z₁, Z₂)) = det(C Z₁ + D)^k · F(diag(Z₁, Z₂))` for
  `γ ∈ Sp(2n, ℤ)`.

* `isHolomorphic_restrictLeft`: the restriction `Z₁ ↦ F(diag(Z₁, Z₂))` is holomorphic.

Not shown: boundedness of the restriction on `Im Z₁ ≥ c` for fixed `Z₂`. It does not follow from
the definition (which bounds `F` only where the whole of `Im Z` is large); it needs the Fourier
expansion of `F` (Koecher), stage S4.

Batch S10(d) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `diag(Z₁, Z₂)` lies in the Siegel upper half-space. -/
theorem isSiegel_fromBlocks {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁)
    (h₂ : IsSiegel Z₂) : IsSiegel (fromBlocks Z₁ 0 0 Z₂) := by
  refine ⟨IsSymm.fromBlocks h₁.1 (by simp) h₂.1, ?_⟩
  have hmap : (fromBlocks Z₁ 0 0 Z₂).map Complex.im =
      fromBlocks (Z₁.map Complex.im) 0 0 (Z₂.map Complex.im) := by
    rw [fromBlocks_map]; simp
  rw [hmap]
  have hs₁ : (Z₁.map Complex.im)ᵀ = Z₁.map Complex.im := by
    have h := h₁.2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hs₂ : (Z₂.map Complex.im)ᵀ = Z₂.map Complex.im := by
    have h := h₂.2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
    simp [hs₁, hs₂]
  · obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y :=
      ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
    rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        rintro rfl; apply hv; subst hx; ext (i | i) <;> rfl
      subst hx
      have := h₂.2.dotProduct_mulVec_pos hy
      simpa using this
    · have e1 := h₁.2.dotProduct_mulVec_pos hx
      have e2 := h₂.2.posSemidef.dotProduct_mulVec_nonneg y
      simp only [star_trivial] at e1 e2
      linarith

/-- The embedding `(A B; C D) ↦ (A⊕1, B⊕0; C⊕0, D⊕1)` of `2n × 2n` matrices into
`2(n+m) × 2(n+m)` matrices. -/
def blockEmbed {R : Type*} [CommRing R] (m : Type*) [DecidableEq m]
    (M : Matrix (n ⊕ n) (n ⊕ n) R) : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R :=
  fromBlocks (fromBlocks M.toBlocks₁₁ 0 0 1) (fromBlocks M.toBlocks₁₂ 0 0 0)
    (fromBlocks M.toBlocks₂₁ 0 0 0) (fromBlocks M.toBlocks₂₂ 0 0 1)

/-- The embedding preserves the symplectic group. -/
theorem blockEmbed_mem {R : Type*} [CommRing R] {M : Matrix (n ⊕ n) (n ⊕ n) R}
    (hM : M ∈ symplecticGroup n R) : blockEmbed m M ∈ symplecticGroup (n ⊕ m) R := by
  have h : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ ∈
      symplecticGroup n R := by rwa [fromBlocks_toBlocks]
  obtain ⟨r1, r2, r3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  rw [blockEmbed, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [fromBlocks_transpose, fromBlocks_multiply, r1]
  · simp [fromBlocks_transpose, fromBlocks_multiply, r2]
  · rw [fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      ← fromBlocks_one]
    ext (i | i) (j | j) <;> simp [← r3]

theorem blockEmbed_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    (blockEmbed m M).map f = blockEmbed m (M.map f) := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [blockEmbed, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply,
      apply_ite f]

theorem cx_fromBlocks_diag (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    cx (fromBlocks A 0 0 B) = fromBlocks (cx A) 0 0 (cx B) := by
  simp [cx, fromBlocks_map]

theorem num_blockEmbed (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    num (blockEmbed m M) (fromBlocks Z₁ 0 0 Z₂) = fromBlocks (num M Z₁) 0 0 Z₂ := by
  simp only [num, blockEmbed, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, cx_fromBlocks_diag,
    fromBlocks_multiply, fromBlocks_add, cx_one, cx_zero]
  simp

theorem den_blockEmbed (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    den (blockEmbed m M) (fromBlocks Z₁ 0 0 Z₂) = fromBlocks (den M Z₁) 0 0 1 := by
  simp only [den, blockEmbed, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, cx_fromBlocks_diag,
    fromBlocks_multiply, fromBlocks_add, cx_one, cx_zero]
  simp

/-- The automorphy factor is unchanged: `j(ι γ, diag(Z₁, Z₂)) = j(γ, Z₁)`. -/
theorem j_blockEmbed (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    j (blockEmbed m M) (fromBlocks Z₁ 0 0 Z₂) = j M Z₁ := by
  rw [j, den_blockEmbed, det_fromBlocks_zero₂₁, det_one, mul_one, j]

/-- `ι γ · diag(Z₁, Z₂) = diag(γ · Z₁, Z₂)`. -/
theorem act_blockEmbed (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) {Z₁ : Matrix n n ℂ}
    (hden : IsUnit (den M Z₁)) (Z₂ : Matrix m m ℂ) :
    act (blockEmbed m M) (fromBlocks Z₁ 0 0 Z₂) = fromBlocks (act M Z₁) 0 0 Z₂ := by
  have hdet : IsUnit (den M Z₁).det := (isUnit_iff_isUnit_det _).mp hden
  have hinv : (fromBlocks (den M Z₁) 0 0 (1 : Matrix m m ℂ))⁻¹ =
      fromBlocks (den M Z₁)⁻¹ 0 0 1 := by
    apply inv_eq_right_inv
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [mul_nonsing_inv _ hdet]
  rw [act, num_blockEmbed, den_blockEmbed, hinv, fromBlocks_multiply, act]
  simp

namespace SiegelModularForm

variable {k : ℤ}

/-- The image of `γ ∈ Sp(2n, ℤ)` in `Sp(2(n+m), ℤ)`. -/
def blockEmbedInt (m : Type*) [Fintype m] [DecidableEq m] (γ : symplecticGroup n ℤ) :
    symplecticGroup (n ⊕ m) ℤ :=
  ⟨blockEmbed m γ.1, blockEmbed_mem γ.2⟩

theorem ofInt_blockEmbedInt (γ : symplecticGroup n ℤ) :
    (ofInt (blockEmbedInt m γ)).1 = blockEmbed m (ofInt γ).1 :=
  blockEmbed_map (Int.castRingHom ℝ) γ.1

/-- **The transformation law of the restriction to block-diagonal matrices.** For a Siegel
modular form `F` of degree `n + m` and `γ ∈ Sp(2n, ℤ)`:
`F(diag(γ·Z₁, Z₂)) = det(C Z₁ + D)^k · F(diag(Z₁, Z₂))`. -/
theorem restrict_smul (F : SiegelModularForm (n ⊕ m) k) (γ : symplecticGroup n ℤ)
    (Z₁ : SiegelUpperHalfSpace n) (Z₂ : SiegelUpperHalfSpace m) :
    F ⟨fromBlocks (ofInt γ • Z₁).1 0 0 Z₂.1, isSiegel_fromBlocks (ofInt γ • Z₁).2 Z₂.2⟩ =
      j (ofInt γ).1 Z₁.1 ^ k * F ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩ := by
  set W : SiegelUpperHalfSpace (n ⊕ m) :=
    ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩ with hW
  have hden : IsUnit (den (ofInt γ).1 Z₁.1) := isUnit_den (ofInt γ).2 Z₁.2
  have hact : ofInt (blockEmbedInt m γ) • W =
      ⟨fromBlocks (ofInt γ • Z₁).1 0 0 Z₂.1, isSiegel_fromBlocks (ofInt γ • Z₁).2 Z₂.2⟩ := by
    apply Subtype.ext
    rw [smul_val, ofInt_blockEmbedInt, hW]
    exact act_blockEmbed (ofInt γ).1 hden Z₂.1
  have hj : j (ofInt (blockEmbedInt m γ)).1 W.1 = j (ofInt γ).1 Z₁.1 := by
    rw [ofInt_blockEmbedInt, hW]
    exact j_blockEmbed (ofInt γ).1 Z₁.1 Z₂.1
  have hj0 : j (ofInt γ).1 Z₁.1 ≠ 0 := j_ne_zero (ofInt γ).2 Z₁.2
  have hs := congrFun (F.slash_eq (blockEmbedInt m γ)) W
  rw [slash_apply, hact, hj] at hs
  have hs' : j (ofInt γ).1 Z₁.1 ^ (-k) *
      F ⟨fromBlocks (ofInt γ • Z₁).1 0 0 Z₂.1, isSiegel_fromBlocks (ofInt γ • Z₁).2 Z₂.2⟩ =
      F W := hs
  rw [← hs', ← mul_assoc, ← zpow_add₀ hj0, add_neg_cancel, zpow_zero, one_mul]

end SiegelModularForm

/-! ## Holomorphy of the restriction -/

/-- The restriction of a function on `ℍ_{n+m}` to block-diagonal matrices, with the second block
fixed. -/
noncomputable def restrictLeft (F : SiegelUpperHalfSpace (n ⊕ m) → ℂ)
    (Z₂ : SiegelUpperHalfSpace m) : SiegelUpperHalfSpace n → ℂ :=
  fun Z₁ => F ⟨fromBlocks Z₁.1 0 0 Z₂.1, isSiegel_fromBlocks Z₁.2 Z₂.2⟩

/-- `X ↦ diag(X, Z₂)` on arrays of complex numbers. -/
def blockFun (Z₂ : Matrix m m ℂ) (X : n → n → ℂ) : (n ⊕ m) → (n ⊕ m) → ℂ :=
  fromBlocks (Matrix.of X) 0 0 Z₂

theorem symPart_blockFun {Z₂ : Matrix m m ℂ} (hZ₂ : Z₂.IsSymm) (X : n → n → ℂ) :
    symPart (Matrix.of (blockFun Z₂ X)) = fromBlocks (symPart (Matrix.of X)) 0 0 Z₂ := by
  have h : Matrix.of (blockFun Z₂ X) = fromBlocks (Matrix.of X) 0 0 Z₂ := rfl
  rw [h, symPart, fromBlocks_transpose, fromBlocks_add, fromBlocks_smul]
  have h2 : (1 / 2 : ℂ) • (Z₂ + Z₂ᵀ) = Z₂ := symPart_of_isSymm hZ₂
  rw [h2]
  simp [symPart]

theorem blockFun_mem_domain (Z₂ : SiegelUpperHalfSpace m) {X : n → n → ℂ} (hX : X ∈ domain n) :
    blockFun Z₂.1 X ∈ domain (n ⊕ m) := by
  change IsSiegel (symPart (Matrix.of (blockFun Z₂.1 X)))
  rw [symPart_blockFun Z₂.2.1]
  exact isSiegel_fromBlocks hX Z₂.2

theorem differentiable_blockFun (Z₂ : Matrix m m ℂ) :
    Differentiable ℂ (blockFun Z₂ : (n → n → ℂ) → (n ⊕ m) → (n ⊕ m) → ℂ) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
  rcases i with i | i <;> rcases j with j | j
  · change Differentiable ℂ fun X : n → n → ℂ => X i j
    exact differentiable_pi.mp (differentiable_pi.mp differentiable_id i) j
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _

/-- **The restriction of a holomorphic function to block-diagonal matrices is holomorphic.** -/
theorem isHolomorphic_restrictLeft {F : SiegelUpperHalfSpace (n ⊕ m) → ℂ} (hF : IsHolomorphic F)
    (Z₂ : SiegelUpperHalfSpace m) : IsHolomorphic (restrictLeft F Z₂) := by
  have hcomp : DifferentiableOn ℂ (extend F ∘ blockFun Z₂.1) (domain n) :=
    hF.comp (differentiable_blockFun Z₂.1).differentiableOn fun X hX => blockFun_mem_domain Z₂ hX
  refine hcomp.congr fun X hX => ?_
  rw [extend_apply hX, Function.comp_apply, extend_apply (blockFun_mem_domain Z₂ hX)]
  change F _ = F _
  congr 1
  exact Subtype.ext (symPart_blockFun Z₂.2.1 X).symm

end TauTrack.Siegel
