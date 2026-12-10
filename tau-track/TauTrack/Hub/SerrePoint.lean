module

public import TauTrack.Hub.ThetaPoisson
public import TauTrack.Schottky.CuspForm

/-!
# The Serre point: `Θ_L(Z) = θ(Z ⊗ G)`

Serre's tensor construction sends an abelian variety `A_Z` with period matrix `Z ∈ ℍ_n` and a
positive definite lattice `L` with Gram matrix `G` (rank `r`) to `A_Z ⊗_ℤ L`, of dimension `n r`,
with period matrix the Kronecker product `Z ⊗ G` (the **Serre point**, `serrePoint`). The identity
`tr(G(x) Z) = vᵀ (Z ⊗ G) v`, for `x ∈ Lⁿ` with coordinates `v ∈ ℤ^{n × r}` in a basis of `L`, turns
the Siegel theta series of `L` into a thetanull:

* `siegelTheta_eq_thetaNullChar`: **`Θ_L^{(n)}(Z) = θ(Z ⊗ G)`**, for every basis of `L` (only the
  symmetry of `G` is used, not that of `Z`).
* `siegelTheta_e8`: `Θ_{E₈}(Z) = θ(Z ⊗ C₈)`, with `C₈ = CartanMatrix.E 8` in the simple-root basis
  `e8RootBasis` (the coordinates of `Hub/E8Hurwitz.lean`). For `n = 1` this is the thetanull of
  `E_τ ⊗ E₈ ≅ E_τ⁸`.
* `schottky_eq_serrePoint`: **the Schottky form as two tensor products**,
  `J⁽ⁿ⁾(Z) = θ(Z ⊗ (C₈ ⊕ C₈)) − θ(Z ⊗ G_{D₁₆⁺})`, for any basis of `D₁₆⁺`; and
  `schottky_eq_serrePoint_sq` with `θ(Z ⊗ C₈)²`.
* Tools: `basisGram`, `orthSumBasis` (Gram matrix block diagonal, `basisGram_orthSumBasis`),
  `gramRealBasis` (the basis of the real model of TauCeti's `ofGramMatrix b G`, Gram matrix `G`).

So `J⁽⁴⁾` compares the thetanulls of the two 64-dimensional abelian varieties `A_Z ⊗ (E₈ ⊕ E₈)` and
`A_Z ⊗ D₁₆⁺` over the same 4-dimensional `A_Z`. Source: Serre's tensor construction (Serre's
appendix to K. Lauter, Compositio Math. 134 (2002)); the Kronecker period matrix is the standard one
for `E ⊗ L`. Review the unpublished review of 2026-12-04, steps B3 and B4.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SerrePoint

open Complex Matrix TauTrack.Siegel TauTrack.Hub.ThetaPoisson
open scoped Real RealInnerProductSpace

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix `(⟪bₖ, bₗ⟫)` of a basis of a lattice. -/
noncomputable def basisGram {L : Submodule ℤ E} (b : Module.Basis κ ℤ L) : Matrix κ κ ℝ :=
  fun k l => ⟪(b k : E), (b l : E)⟫

/-- **The Serre point** `Z ⊗ G`: for `Z ∈ ℍ_n` the period matrix of an abelian variety `A_Z` and `G`
the Gram matrix of a lattice `L`, the period matrix of `A_Z ⊗ L` (Kronecker product, indexed by
`n × κ`). -/
noncomputable def serrePoint (Z : Matrix n n ℂ) (G : Matrix κ κ ℝ) : Matrix (n × κ) (n × κ) ℂ :=
  kroneckerMap (· * ·) Z (cx G)

/-- Coordinates: `ℤ^{n × κ} ≃ Lⁿ`, `v ↦ (Σₖ v(a, k) bₖ)ₐ`. -/
noncomputable def coordEquiv {L : Submodule ℤ E} (b : Module.Basis κ ℤ L) : (n × κ → ℤ) ≃ (n → L) :=
  (Equiv.curry n κ ℤ).trans (Equiv.piCongrRight fun _ => b.equivFun.symm.toEquiv)

theorem coordEquiv_apply {L : Submodule ℤ E} (b : Module.Basis κ ℤ L) (v : n × κ → ℤ) (a : n) :
    ((coordEquiv b v a : L) : E) = ∑ k, (v (a, k) : ℝ) • (b k : E) := by
  simp [coordEquiv, Module.Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

theorem basisGram_symm {L : Submodule ℤ E} (b : Module.Basis κ ℤ L) (k l : κ) :
    basisGram b k l = basisGram b l k := real_inner_comm _ _

/-- The exponent: `tr(G(x) Z) = vᵀ (Z ⊗ G) v` for `x` with coordinates `v`. -/
theorem trace_gram_eq {L : Submodule ℤ E} (b : Module.Basis κ ℤ L) (v : n × κ → ℤ)
    (Z : Matrix n n ℂ) :
    (cx (gramL (coordEquiv b v)) * Z).trace =
      (fun p => (v p : ℂ)) ⬝ᵥ (serrePoint Z (basisGram b) *ᵥ fun p => (v p : ℂ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cx, Matrix.map_apply, gramL_apply,
    coordEquiv_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
    mulVec, serrePoint, kroneckerMap_apply, Fintype.sum_prod_type]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [basisGram_symm]
  simp only [basisGram]
  ring

/-- **The Siegel theta series of `L` is the thetanull of the Serre point**:
`Θ_L^{(n)}(Z) = θ(Z ⊗ G)`, for any basis of `L` with Gram matrix `G`. -/
theorem siegelTheta_eq_thetaNullChar {L : Submodule ℤ E} (b : Module.Basis κ ℤ L)
    (Z : Matrix n n ℂ) :
    siegelTheta L Z = thetaNullChar (serrePoint Z (basisGram b)) 0 0 := by
  unfold siegelTheta thetaNullChar
  rw [← (coordEquiv b).tsum_eq]
  congr 1
  ext v
  simp only [thetaTerm, thetaNullTerm, trace_gram_eq b v Z, Pi.zero_apply, Int.cast_zero,
    zero_div, add_zero]
  simp

/-! ## B4: the Schottky form as two tensor products -/

section Schottky

open TauCeti.IntegralLattice TauTrack.Schottky

variable {κ' : Type*} [Fintype κ'] [DecidableEq κ']
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The basis of an orthogonal sum `L ⊕ M` from bases of `L` and `M`. -/
noncomputable def orthSumBasis {L : Submodule ℤ E} {M : Submodule ℤ F} (b : Module.Basis κ ℤ L)
    (b' : Module.Basis κ' ℤ M) : Module.Basis (κ ⊕ κ') ℤ (ZLattice.orthSum L M) :=
  (b.prod b').map (ZLattice.orthSumEquivProd L M).symm

/-- The Gram matrix of `L ⊕ M` is block diagonal. -/
theorem basisGram_orthSumBasis {L : Submodule ℤ E} {M : Submodule ℤ F} (b : Module.Basis κ ℤ L)
    (b' : Module.Basis κ' ℤ M) :
    basisGram (orthSumBasis b b') = fromBlocks (basisGram b) 0 0 (basisGram b') := by
  ext (i | i) (j | j) <;> simp [basisGram, orthSumBasis, WithLp.prod_inner_apply]

local notation "C₈" => CartanMatrix.E 8
local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-- The basis of the real model of a Gram-matrix lattice `ofGramMatrix b G` induced by `b`. -/
noncomputable def gramRealBasis {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm)
    (hM : (ofGramMatrix b G hG).IsPosDef) :
    Module.Basis ι ℤ ((ofGramMatrix b G hG).realModel hM) :=
  (ofGramMatrix.basis b G hG).map ((ofGramMatrix b G hG).realModelCarrierEquiv hM)

/-- Its Gram matrix is `G`. -/
theorem basisGram_gramRealBasis {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm)
    (hM : (ofGramMatrix b G hG).IsPosDef) :
    basisGram (gramRealBasis b G hG hM) = G.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [basisGram, gramRealBasis, Module.Basis.map_apply, coe_realModelCarrierEquiv,
    inner_realModelMap]
  rw [← integralForm_cast, integralForm_ofGramMatrix_apply]
  simp

noncomputable def realModelBasisCast {L₁ L₂ : TauCeti.IntegralLattice (Fin 8 → ℚ)}
    (h : L₁ = L₂) (hM₁ : L₁.IsPosDef) (hM₂ : L₂.IsPosDef)
    (b : Module.Basis (Fin 8) ℤ (L₂.realModel hM₂)) :
    Module.Basis (Fin 8) ℤ (L₁.realModel hM₁) := by
  subst h; exact b

theorem basisGram_realModelBasisCast {L₁ L₂ : TauCeti.IntegralLattice (Fin 8 → ℚ)}
    (h : L₁ = L₂) (hM₁ : L₁.IsPosDef) (hM₂ : L₂.IsPosDef)
    (b : Module.Basis (Fin 8) ℤ (L₂.realModel hM₂)) :
    basisGram (realModelBasisCast h hM₁ hM₂ b) = basisGram b := by
  subst h; rfl

/-- The simple-root basis of `E₈` (TauCeti's real model of `CartanMatrix.E 8`), the coordinates of
`Hub/E8Hurwitz.lean`. -/
noncomputable def e8RootBasis : Module.Basis (Fin 8) ℤ ΛE₈ :=
  realModelBasisCast typeE₈RootLattice_def isPosDef_typeE₈RootLattice
    (typeE₈RootLattice_def ▸ isPosDef_typeE₈RootLattice)
    (gramRealBasis (Pi.basisFun ℚ (Fin 8)) C₈ (CartanMatrix.E_isSymm 8)
      (typeE₈RootLattice_def ▸ isPosDef_typeE₈RootLattice))

/-- Its Gram matrix is the Cartan matrix. -/
theorem basisGram_e8RootBasis : basisGram e8RootBasis = (C₈).map (Int.cast : ℤ → ℝ) :=
  (basisGram_realModelBasisCast _ _ _ _).trans (basisGram_gramRealBasis _ _ _ _)

/-- `Θ_{E₈}(Z) = θ(Z ⊗ C₈)`: the theta series of `E₈` is the thetanull of `E_Z ⊗ E₈` (for `n = 1`,
of `E ⊗ E₈ ≅ E⁸`). -/
theorem siegelTheta_e8 (Z : Matrix n n ℂ) :
    siegelTheta ΛE₈ Z = thetaNullChar (serrePoint Z ((C₈).map (Int.cast : ℤ → ℝ))) 0 0 := by
  rw [siegelTheta_eq_thetaNullChar e8RootBasis, basisGram_e8RootBasis]

/-- **The Schottky form as two tensor products.** For any basis of `D₁₆⁺` with Gram matrix `G`,
`J⁽ⁿ⁾(Z) = θ(Z ⊗ (C₈ ⊕ C₈)) − θ(Z ⊗ G)`: the difference of the thetanulls of the two Serre points
`A_Z ⊗ (E₈ ⊕ E₈)` and `A_Z ⊗ D₁₆⁺`. -/
theorem schottky_eq_serrePoint (b : Module.Basis κ ℤ ΛD₁₆) (Z : SiegelUpperHalfSpace n) :
    TauTrack.Schottky.schottky n Z =
      thetaNullChar (serrePoint Z.1
          (fromBlocks ((C₈).map (Int.cast : ℤ → ℝ)) 0 0 ((C₈).map (Int.cast : ℤ → ℝ)))) 0 0 -
        thetaNullChar (serrePoint Z.1 (basisGram b)) 0 0 := by
  rw [TauTrack.Schottky.schottky_apply, schottkyForm_eq_orthSum _ _ Z.2,
    siegelTheta_eq_thetaNullChar (orthSumBasis e8RootBasis e8RootBasis), basisGram_orthSumBasis,
    basisGram_e8RootBasis, siegelTheta_eq_thetaNullChar b]

/-- The same with the `E₈` factor squared: `J⁽ⁿ⁾(Z) = θ(Z ⊗ C₈)² − θ(Z ⊗ G)`. -/
theorem schottky_eq_serrePoint_sq (b : Module.Basis κ ℤ ΛD₁₆) (Z : SiegelUpperHalfSpace n) :
    TauTrack.Schottky.schottky n Z =
      thetaNullChar (serrePoint Z.1 ((C₈).map (Int.cast : ℤ → ℝ))) 0 0 ^ 2 -
        thetaNullChar (serrePoint Z.1 (basisGram b)) 0 0 := by
  rw [TauTrack.Schottky.schottky_apply, schottkyForm, siegelTheta_e8, siegelTheta_eq_thetaNullChar b]

end Schottky

end TauTrack.Hub.SerrePoint
