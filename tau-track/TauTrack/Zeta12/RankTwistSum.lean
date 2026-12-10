module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauTrack.Zeta12.Rank32
public import TauTrack.Zeta12.Rank432b
public import TauTrack.Zeta12.RankFermat

/-!
# Rank over a quadratic extension: `rank E(L) = rank E(K) + rank Eᴸ(K)`

Let `L/K` be a separable quadratic extension with nontrivial automorphism `σ`, `E` a Weierstrass
curve over `K` and `Eᴸ = E.quadraticTwist L` its quadratic twist. The group `M = E(L)` carries the
involution `σ_*`, and

* the `σ`-fixed points are the image of `E(K)` (Galois descent of points, injectivity of base
  change);
* the `σ`-anti-fixed points are the image of `Eᴸ(K)`, through `Eᴸ(K) → Eᴸ(L) ≅ E(L)`, because the
  point isomorphism `Eᴸ(L) ≅ E(L)` turns `σ` into `−σ`;
* `2P = (P + σP) + (P − σP)` and a point both fixed and anti-fixed is `2`-torsion.

So the sum map `E(K) × Eᴸ(K) → E(L)` has kernel and cokernel killed by `2`, hence of rank 0, and
rank-nullity over `ℤ` gives the equality of ranks. No finiteness is needed for the cardinal
statement; the `finrank` statement assumes `E(L)` finitely generated, as it is over a number field.

* `rank_point_eq_add_rank_quadraticTwist`: **`rank E(L) = rank E(K) + rank Eᴸ(K)`**, as
  cardinals, for every Weierstrass curve `E`.
* `finrank_point_eq_add_finrank_quadraticTwist`: the same for `finrank`, when `E(L)` is finitely
  generated; `finrank_point_eq_add_finrank_quadraticTwist_of_numberField` discharges that by
  Mordell–Weil (TauCeti) when `L` is a number field and `E` is elliptic.
* `rank_point_quadraticTwist_eq_of_sq_eq`: for `L = K(√d)` the twist is, up to a change of
  variables over `K`, the explicit twist by `(0, −d)`; for a short Weierstrass equation
  `y² = x³ + ax + b` that is `y² = x³ + d²ax + d³b` (`rtsScaleTwo_smul_quadraticTwistOf`), and for
  `y² + y = x³` it is `y² = x³ + 16d³` (`quadraticTwistOf_curve27a3`).
* `finrank_point_curve32a_of_sq_eq`, `finrank_point_curve27a3_of_sq_eq`: **`y² = x³ − x` (32a2)
  and `y² + y = x³` (27a3) have rank 0 over `ℚ(√d)` for `d = −1, −3, 3`.** The twists are
  `y² = x³ − x`, `y² = x³ − 9x`, `y² = x³ − 9x` for 32a and `y² = x³ − 16`, `y² = x³ − 432` (27a1),
  `y² = x³ + 432` for 27a3, all of rank 0 over `ℚ` by the 2-descents of `Rank32`, `Rank288`,
  `ParityDescent/Rank27`, `Rank432`, `RankFermat` and `Rank432b`.
  The concrete fields are `QSqrtNegOne`, `QSqrtNegThree`, `QSqrtThree`
  (`AdjoinRoot (X² − d)`), with `finrank_point_curve32a_QSqrtNegOne` and its five companions.
* `finrank_point_curve32a_QZeta12`, `finrank_point_curve27a3_QZeta12`: **rank 0 over
  `ℚ(ζ₁₂) = ℚ(i)(√−3)`**, by the theorem applied once more over `K = ℚ(i)`: `−3` is not a square
  in `ℚ(i)` (`rts_not_isSquare_neg_three_of_sq_eq_neg_one`), the `√−3`-twists over `ℚ(i)` are
  `y² = x³ − 9x` and `y² = x³ − 432`, and their ranks over `ℚ(i)` are 0 by the first step, since
  their `−1`-twists are `y² = x³ − 9x` and `y² = x³ + 432`.

The decomposition is the classical one, `E(L) ⊗ ℚ = E(K) ⊗ ℚ ⊕ Eᴸ(K) ⊗ ℚ` (Silverman,
*The Arithmetic of Elliptic Curves*, X.1 and its exercises). The inputs are TauCeti's point
isomorphism `quadraticTwistPointEquiv` with its anti-equivariance
`quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed`, TauCeti's Galois descent of points
`Affine.Point.exists_baseChange_eq_of_map_eq`, and Mathlib's rank-nullity over `ℤ`. It is the
point-side counterpart of the Burnside counts in `Zeta12/AllGenera.lean`: there the count over
`ℚ(i)` is `c₁ + c₄`, the rows of the trivial character and of `χ₋₄`; here the rank over `ℚ(√d)` is
the rank of `E` (the trivial character) plus that of its `χ_d`-twist. For a quadratic extension
this is the rank as a sum over the two characters of `Gal(L/K)`; for `ℚ(ζ₁₂)` the theorem is applied
twice (a tower of quadratic extensions), not as a general sum over characters.
-/

@[expose] public section

open Polynomial WeierstrassCurve Module
open TauTrack.ParityDescent (curve27a3 curve27a3Model variableChange27 variableChange27_smul
  finrank_point_curve27a3Model)

namespace TauTrack.Zeta12

universe u

section General

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L] [DecidableEq K] [DecidableEq L] (E : WeierstrassCurve K)

/-- The base change `E(K) → E(L)`. -/
noncomputable abbrev rtsPlus : (E.baseChange K).toAffine.Point →+ (E.baseChange L).toAffine.Point :=
  Affine.Point.baseChange (W' := E) K L

/-- The twisted inclusion `Eᴸ(K) → Eᴸ(L) ≅ E(L)`. -/
noncomputable abbrev rtsMinus :
    ((E.quadraticTwist L).baseChange K).toAffine.Point →+ (E.baseChange L).toAffine.Point :=
  (E.quadraticTwistPointEquiv L L).toAddMonoidHom.comp
    (Affine.Point.baseChange (W' := E.quadraticTwist L) K L)

variable {E}

omit [Algebra.IsSeparable K L] [DecidableEq K] in
/-- `σ` is an involution on points. -/
theorem rts_map_map_self {W : WeierstrassCurve K} (σ : L ≃ₐ[K] L)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P) = P := by
  rw [Affine.Point.map_map]
  have h : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id K L := by
    ext x
    change σ (σ x) = x
    rw [← AlgEquiv.mul_apply, Algebra.IsQuadraticExtension.algEquiv_mul_self K L σ,
      AlgEquiv.one_apply]
  rw [h]
  cases P <;> rfl

omit [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] [DecidableEq K]
  [DecidableEq L] in
/-- A nontrivial `σ` moves `L`, in the form `quadraticTwistPointEquiv` asks for. -/
theorem rts_not_fixed {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    ¬ ∀ x : L, σ (algebraMap L L x) = algebraMap L L x := by
  intro h
  exact hσ (AlgEquiv.ext fun x ↦ by simpa using h x)

omit [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
/-- Points coming from `E(K)` are `σ`-fixed. -/
theorem rts_map_plus (σ : L ≃ₐ[K] L) (a : (E.baseChange K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (rtsPlus (L := L) E a) = rtsPlus E a :=
  Affine.Point.map_baseChange _ _

/-- Points coming from `Eᴸ(K)` are `σ`-anti-fixed. -/
theorem rts_map_minus {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    (b : ((E.quadraticTwist L).baseChange K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (rtsMinus (L := L) E b) = -rtsMinus E b := by
  have h := E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L L (rts_not_fixed hσ)
    (Affine.Point.baseChange (W' := E.quadraticTwist L) K L b)
  rw [Affine.Point.map_baseChange] at h
  simp only [rtsMinus, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  exact (neg_eq_iff_eq_neg.mpr h).symm

omit [Algebra.IsSeparable K L] in
/-- A `σ`-fixed point comes from `E(K)`. -/
theorem rts_mem_range_plus {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {P : (E.baseChange L).toAffine.Point}
    (hP : Affine.Point.map σ.toAlgHom P = P) : ∃ a, rtsPlus E a = P :=
  Affine.Point.exists_baseChange_eq_of_map_eq L hσ hP

/-- A `σ`-anti-fixed point comes from `Eᴸ(K)`. -/
theorem rts_mem_range_minus {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) {P : (E.baseChange L).toAffine.Point}
    (hP : Affine.Point.map σ.toAlgHom P = -P) : ∃ b, rtsMinus E b = P := by
  set Q := (E.quadraticTwistPointEquiv L L).symm P with hQ
  have hQfix : Affine.Point.map σ.toAlgHom Q = Q := by
    apply (E.quadraticTwistPointEquiv L L).injective
    rw [E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L L (rts_not_fixed hσ), hQ,
      AddEquiv.apply_symm_apply, hP, neg_neg]
  obtain ⟨b, hb⟩ := Affine.Point.exists_baseChange_eq_of_map_eq L hσ hQfix
  refine ⟨b, ?_⟩
  simp only [rtsMinus, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hb, hQ]
  exact AddEquiv.apply_symm_apply _ _

omit [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  [DecidableEq K] [DecidableEq L] in
/-- Rank is additive on products of `ℤ`-modules, free or not. -/
theorem rts_rank_prod (M N : Type u) [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  have h := (LinearMap.fst ℤ M N).rank_range_add_rank_ker
  rw [LinearMap.range_eq_top.mpr LinearMap.fst_surjective, rank_top, LinearMap.ker_fst,
    rank_range_of_injective _ LinearMap.inr_injective] at h
  exact h.symm

variable (E) in
/-- The sum map `E(K) × Eᴸ(K) → E(L)`. -/
noncomputable abbrev rtsSum :
    ((E.baseChange K).toAffine.Point × ((E.quadraticTwist L).baseChange K).toAffine.Point)
      →ₗ[ℤ] (E.baseChange L).toAffine.Point :=
  ((rtsPlus E).coprod (rtsMinus E)).toIntLinearMap

omit [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
theorem rtsPlus_injective : Function.Injective (rtsPlus (L := L) E) :=
  Affine.Point.map_injective _

theorem rtsMinus_injective : Function.Injective (rtsMinus (L := L) E) :=
  (E.quadraticTwistPointEquiv L L).injective.comp (Affine.Point.map_injective _)

/-- The kernel of the sum map is killed by `2`. -/
theorem rts_two_smul_eq_zero_of_mem_ker
    {x : (E.baseChange K).toAffine.Point × ((E.quadraticTwist L).baseChange K).toAffine.Point}
    (hx : rtsSum (L := L) E x = 0) : (2 : ℤ) • x = 0 := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  obtain ⟨a, b⟩ := x
  have hx' : rtsPlus (L := L) E a + rtsMinus E b = 0 := hx
  have h1 : rtsMinus (L := L) E b = -rtsPlus E a := eq_neg_of_add_eq_zero_right hx'
  have h2 := rts_map_minus hσ b
  rw [h1, map_neg, rts_map_plus, neg_neg] at h2
  have hP : rtsPlus (L := L) E a + rtsPlus E a = 0 := neg_eq_iff_add_eq_zero.mp h2
  have ha : rtsPlus (L := L) E ((2 : ℤ) • a) = 0 := by
    rw [map_zsmul, two_zsmul, hP]
  have hb : rtsMinus (L := L) E ((2 : ℤ) • b) = 0 := by
    rw [map_zsmul, two_zsmul, h1, ← neg_add, hP, neg_zero]
  rw [Prod.smul_mk, Prod.mk_eq_zero]
  exact ⟨rtsPlus_injective (by rw [ha, map_zero]), rtsMinus_injective (by rw [hb, map_zero])⟩

/-- The cokernel of the sum map is killed by `2`. -/
theorem rts_two_smul_mem_range (P : (E.baseChange L).toAffine.Point) :
    (2 : ℤ) • P ∈ LinearMap.range (rtsSum (L := L) E) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  obtain ⟨a, ha⟩ := rts_mem_range_plus (E := E) hσ
    (P := P + Affine.Point.map σ.toAlgHom P) (by rw [map_add, rts_map_map_self, add_comm])
  obtain ⟨b, hb⟩ := rts_mem_range_minus (E := E) hσ
    (P := P - Affine.Point.map σ.toAlgHom P) (by rw [map_sub, rts_map_map_self, neg_sub])
  refine ⟨(a, b), ?_⟩
  change rtsPlus E a + rtsMinus E b = _
  rw [ha, hb, two_zsmul]
  abel

/-- **The rank of `E(L)` is the sum of the ranks of `E(K)` and of the twist `Eᴸ(K)`**, as
cardinals, with no finiteness hypothesis. -/
theorem rank_point_eq_add_rank_quadraticTwist :
    Module.rank ℤ (E.baseChange L).toAffine.Point =
      Module.rank ℤ (E.baseChange K).toAffine.Point +
        Module.rank ℤ ((E.quadraticTwist L).baseChange K).toAffine.Point := by
  have hker : Module.rank ℤ (LinearMap.ker (rtsSum (L := L) E)) = 0 :=
    rank_eq_zero_iff.mpr fun x ↦
      ⟨2, two_ne_zero, Subtype.ext (rts_two_smul_eq_zero_of_mem_ker x.2)⟩
  have hcoker : Module.rank ℤ
      ((E.baseChange L).toAffine.Point ⧸ LinearMap.range (rtsSum (L := L) E)) = 0 := by
    refine rank_eq_zero_iff.mpr fun x ↦ ⟨2, two_ne_zero, ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | H P =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact rts_two_smul_mem_range P
  have e1 := (rtsSum (L := L) E).rank_range_add_rank_ker
  have e2 := (LinearMap.range (rtsSum (L := L) E)).rank_quotient_add_rank
  rw [← rts_rank_prod, ← e1, ← e2, hker, hcoker, zero_add, add_zero]

/-- **`rank E(L) = rank E(K) + rank Eᴸ(K)`** for a separable quadratic extension `L/K`, when
`E(L)` is finitely generated. -/
theorem finrank_point_eq_add_finrank_quadraticTwist
    [Module.Finite ℤ (E.baseChange L).toAffine.Point] :
    finrank ℤ (E.baseChange L).toAffine.Point =
      finrank ℤ (E.baseChange K).toAffine.Point +
        finrank ℤ ((E.quadraticTwist L).baseChange K).toAffine.Point := by
  have h := rank_point_eq_add_rank_quadraticTwist (L := L) (E := E)
  have hlt := Module.rank_lt_aleph0 ℤ (E.baseChange L).toAffine.Point
  rw [h] at hlt
  unfold Module.finrank
  rw [h, Cardinal.toNat_add (lt_of_le_of_lt le_self_add hlt)
    (lt_of_le_of_lt le_add_self hlt)]

/-- **`rank E(L) = rank E(K) + rank Eᴸ(K)` over a number field, unconditionally**: for an elliptic
curve the finiteness hypothesis of `finrank_point_eq_add_finrank_quadraticTwist` is the
Mordell–Weil theorem, TauCeti's `moduleFinite_point_of_numberField`. -/
theorem finrank_point_eq_add_finrank_quadraticTwist_of_numberField [NumberField L] [E.IsElliptic] :
    finrank ℤ (E.baseChange L).toAffine.Point =
      finrank ℤ (E.baseChange K).toAffine.Point +
        finrank ℤ ((E.quadraticTwist L).baseChange K).toAffine.Point :=
  finrank_point_eq_add_finrank_quadraticTwist (E := E)

/-- **Rank zero over `L` from rank zero over `K` for `E` and for its twist.** -/
theorem finrank_point_eq_zero_of_rank_eq_zero
    (h₁ : Module.rank ℤ (E.baseChange K).toAffine.Point = 0)
    (h₂ : Module.rank ℤ ((E.quadraticTwist L).baseChange K).toAffine.Point = 0) :
    finrank ℤ (E.baseChange L).toAffine.Point = 0 :=
  finrank_eq_zero_of_rank_eq_zero (by rw [rank_point_eq_add_rank_quadraticTwist, h₁, h₂, add_zero])

end General

/-! ### Transport along changes of variables -/

section Transport

variable {K : Type u} [Field K] [DecidableEq K]

/-- A change of variables does not change the rank. -/
theorem rts_rank_point_smul (W : WeierstrassCurve K) (C : VariableChange K) :
    Module.rank ℤ (C • W).toAffine.Point = Module.rank ℤ W.toAffine.Point :=
  (Affine.Point.addEquivVariableChange W C).toIntLinearEquiv.rank_eq

omit [DecidableEq K] in
theorem rts_baseChange_self (W : WeierstrassCurve K) : W.baseChange K = W := by
  rw [baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]

omit [DecidableEq K] in
theorem rts_rank_eq_zero_of_finrank_eq_zero {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (h : finrank ℤ M = 0) : Module.rank ℤ M = 0 := by
  rw [← Module.finrank_eq_rank, h, Nat.cast_zero]

variable {L : Type u} [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- **The twist by `L = K(√d)` is the twist by `(0, −d)`**, up to a change of variables over `K`,
so the two have the same rank. -/
theorem rank_point_quadraticTwist_eq_of_sq_eq (E : WeierstrassCurve K) {z : L} {d : K}
    (hz : z ∉ Set.range (algebraMap K L)) (hz2 : z ^ 2 = algebraMap K L d) :
    Module.rank ℤ ((E.quadraticTwist L).baseChange K).toAffine.Point =
      Module.rank ℤ (E.quadraticTwistOf 0 (-d)).toAffine.Point := by
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwist_eq hz
  rw [Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hz hz2,
    Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hz hz2] at hC
  rw [rts_baseChange_self, ← rts_rank_point_smul _ C, hC]

/-- **Rank zero over `K(√d)`** from rank zero over `K` of `E` and of its twist by `(0, −d)`. -/
theorem rank_point_eq_zero_of_sq_eq [DecidableEq L] (E : WeierstrassCurve K) {z : L} {d : K}
    (hz : z ∉ Set.range (algebraMap K L)) (hz2 : z ^ 2 = algebraMap K L d)
    (h₁ : Module.rank ℤ E.toAffine.Point = 0)
    (h₂ : Module.rank ℤ (E.quadraticTwistOf 0 (-d)).toAffine.Point = 0) :
    Module.rank ℤ (E.baseChange L).toAffine.Point = 0 := by
  rw [rank_point_eq_add_rank_quadraticTwist, rts_baseChange_self, h₁,
    rank_point_quadraticTwist_eq_of_sq_eq E hz hz2, h₂, add_zero]

/-- The scaling `(x, y) ↦ (x/4, y/8)`, which takes the twist by `(0, −d)` to the twist by `d`. -/
def rtsScaleTwo (h2 : (2 : K) ≠ 0) : VariableChange K := ⟨Units.mk0 2 h2, 0, 0, 0⟩

omit [DecidableEq K] in
/-- The twist of `y² = x³ + ax + b` by `(0, −d)` is `y² = x³ + 16d²ax + 64d³b`, scaled to
`y² = x³ + d²ax + d³b`. -/
theorem rtsScaleTwo_smul_quadraticTwistOf (h2 : (2 : K) ≠ 0) (a b d : K) :
    rtsScaleTwo h2 • (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).quadraticTwistOf 0 (-d)
      = ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ := by
  ext <;> simp only [rtsScaleTwo, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf,
    a₃_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> field_simp <;> ring

/-- **Rank zero over `K(√d)` for a short Weierstrass curve** `y² = x³ + ax + b`, from rank zero over
`K` of it and of `y² = x³ + d²ax + d³b`. -/
theorem rank_point_short_eq_zero_of_sq_eq [DecidableEq L] (h2 : (2 : K) ≠ 0) {a b d : K} {z : L}
    (hz : z ∉ Set.range (algebraMap K L)) (hz2 : z ^ 2 = algebraMap K L d)
    {W₁ W₂ : WeierstrassCurve K} (hW₁ : W₁ = ⟨0, 0, 0, a, b⟩)
    (hW₂ : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve K) = W₂)
    (h₁ : Module.rank ℤ W₁.toAffine.Point = 0) (h₂ : Module.rank ℤ W₂.toAffine.Point = 0) :
    Module.rank ℤ (W₁.baseChange L).toAffine.Point = 0 := by
  subst hW₁ hW₂
  refine rank_point_eq_zero_of_sq_eq _ hz hz2 h₁ ?_
  rw [← rts_rank_point_smul _ (rtsScaleTwo h2), rtsScaleTwo_smul_quadraticTwistOf]
  exact h₂

omit [DecidableEq K] in
/-- The twist of `y² + y = x³` by `(0, −d)` is `y² = x³ + 16d³`. -/
theorem quadraticTwistOf_curve27a3 (d : K) :
    (curve27a3.baseChange K).quadraticTwistOf 0 (-d) = ⟨0, 0, 0, 0, 16 * d ^ 3⟩ := by
  ext <;> simp [curve27a3]
  ring

omit [DecidableEq K] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
theorem rts_baseChange_baseChange (C : WeierstrassCurve ℤ) :
    (C.baseChange K).baseChange L = C.baseChange L := by
  ext <;> simp

end Transport

/-! ### The ranks over `ℚ` -/

section RationalRanks

variable [DecidableEq ℚ]

theorem rts_rank_curve32a : Module.rank ℤ (curve32a.baseChange ℚ).toAffine.Point = 0 := by
  rw [baseChange_curve32a]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curve32aModel

theorem rts_rank_curve288 : Module.rank ℤ (curve288.baseChange ℚ).toAffine.Point = 0 := by
  rw [baseChange_curve288]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curve288Model

theorem rts_rank_curve27a3 : Module.rank ℤ (curve27a3.baseChange ℚ).toAffine.Point = 0 := by
  rw [← rts_rank_point_smul _ variableChange27, variableChange27_smul]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curve27a3Model

theorem rts_rank_curveFermat : Module.rank ℤ (curveFermat.baseChange ℚ).toAffine.Point = 0 := by
  rw [← rts_rank_point_smul _ variableChangeFermat, variableChangeFermat_smul]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curveFermatModel

theorem rts_rank_curve432 : Module.rank ℤ (curve432.baseChange ℚ).toAffine.Point = 0 := by
  rw [← rts_rank_point_smul _ variableChange432, variableChange432_smul]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curve432Model

theorem rts_rank_curve432b : Module.rank ℤ (curve432b.baseChange ℚ).toAffine.Point = 0 := by
  rw [← rts_rank_point_smul _ variableChange432b, variableChange432b_smul]
  exact rts_rank_eq_zero_of_finrank_eq_zero finrank_point_curve432bModel

end RationalRanks

/-! ### Square classes -/

theorem rts_notMem_range_of_sq_eq {K L : Type*} [Field K] [Field L] [Algebra K L] {z : L} {d : K}
    (hd : ¬ IsSquare d) (hz : z ^ 2 = algebraMap K L d) : z ∉ Set.range (algebraMap K L) := by
  rintro ⟨q, rfl⟩
  refine hd ⟨q, (algebraMap K L).injective ?_⟩
  rw [← hz, map_mul, sq]

theorem rts_not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

theorem rts_not_isSquare_neg_three : ¬ IsSquare (-3 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

theorem rts_not_isSquare_three : ¬ IsSquare (3 : ℚ) := by
  have h : ¬ IsSquare ((3 : ℤ) : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    exact Int.prime_three.not_isSquare
  simpa using h

/-- **`−3` is not a square in `ℚ(i)`**: writing a square root as `b + ai`, the `i`-coordinate
`2ab` vanishes, and then `b² = −3` or `a² = 3` in `ℚ`. -/
theorem rts_not_isSquare_neg_three_of_sq_eq_neg_one {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] {i : K} (hi : i ^ 2 = -1) : ¬ IsSquare (-3 : K) := by
  have hi' : i ^ 2 = algebraMap ℚ K (-1) := by rw [hi, map_neg, map_one]
  have hiK := rts_notMem_range_of_sq_eq rts_not_isSquare_neg_one hi'
  rintro ⟨r, hr⟩
  obtain ⟨a, b, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hiK r
  have key : algebraMap ℚ K (2 * a * b) * i = algebraMap ℚ K (a ^ 2 - b ^ 2 - 3) := by
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    linear_combination (-1 : K) * hr - (algebraMap ℚ K a) ^ 2 * hi
  by_cases hab : 2 * a * b = 0
  · rcases mul_eq_zero.mp hab with h | hb
    · have ha : a = 0 := by simpa using h
      subst ha
      refine rts_not_isSquare_neg_three ⟨b, (algebraMap ℚ K).injective ?_⟩
      simp only [map_zero, zero_mul, add_zero] at hr
      rw [map_mul, ← hr, map_neg, map_ofNat]
    · subst hb
      refine rts_not_isSquare_three ⟨a, (algebraMap ℚ K).injective ?_⟩
      simp only [map_zero, zero_add] at hr
      rw [map_mul, map_ofNat]
      linear_combination -hr - (algebraMap ℚ K a) ^ 2 * hi
  · refine hiK ⟨(2 * a * b)⁻¹ * (a ^ 2 - b ^ 2 - 3), ?_⟩
    rw [map_mul, ← key, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hab, map_one, one_mul]

/-! ### Rank zero over quadratic fields -/

section QuadraticFields

variable {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsQuadraticExtension ℚ F] [DecidableEq F]

/-- **`y² = x³ − x` has rank 0 over `ℚ(√d)` for `d = −1, −3, 3`**, as a cardinal: the twists are
`y² = x³ − x` itself and `y² = x³ − 9x`. -/
theorem rank_point_curve32a_of_sq_eq {z : F} {d : ℚ} (hd : d = -1 ∨ d = -3 ∨ d = 3)
    (hz : z ^ 2 = algebraMap ℚ F d) :
    Module.rank ℤ (curve32a.baseChange F).toAffine.Point = 0 := by
  rw [← rts_baseChange_baseChange (K := ℚ)]
  rcases hd with rfl | rfl | rfl
  · exact rank_point_short_eq_zero_of_sq_eq (a := -1) (b := 0) two_ne_zero
      (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_one hz) hz (by ext <;> simp)
      (by ext <;> norm_num) rts_rank_curve32a rts_rank_curve32a
  · exact rank_point_short_eq_zero_of_sq_eq (a := -1) (b := 0) two_ne_zero
      (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_three hz) hz (by ext <;> simp)
      (by ext <;> norm_num) rts_rank_curve32a rts_rank_curve288
  · exact rank_point_short_eq_zero_of_sq_eq (a := -1) (b := 0) two_ne_zero
      (rts_notMem_range_of_sq_eq rts_not_isSquare_three hz) hz (by ext <;> simp)
      (by ext <;> norm_num) rts_rank_curve32a rts_rank_curve288

/-- **`y² + y = x³` has rank 0 over `ℚ(√d)` for `d = −1, −3, 3`**, as a cardinal: the twists are
`y² = x³ − 16`, `y² = x³ − 432` (27a1) and `y² = x³ + 432`. -/
theorem rank_point_curve27a3_of_sq_eq {z : F} {d : ℚ} (hd : d = -1 ∨ d = -3 ∨ d = 3)
    (hz : z ^ 2 = algebraMap ℚ F d) :
    Module.rank ℤ (curve27a3.baseChange F).toAffine.Point = 0 := by
  rw [← rts_baseChange_baseChange (K := ℚ)]
  rcases hd with rfl | rfl | rfl
  · refine rank_point_eq_zero_of_sq_eq _
      (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_one hz) hz rts_rank_curve27a3 ?_
    rw [quadraticTwistOf_curve27a3]
    rw [show (⟨0, 0, 0, 0, 16 * (-1) ^ 3⟩ : WeierstrassCurve ℚ) = curve432.baseChange ℚ by
      ext <;> norm_num [curve432]]
    exact rts_rank_curve432
  · refine rank_point_eq_zero_of_sq_eq _
      (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_three hz) hz rts_rank_curve27a3 ?_
    rw [quadraticTwistOf_curve27a3]
    rw [show (⟨0, 0, 0, 0, 16 * (-3) ^ 3⟩ : WeierstrassCurve ℚ) = curveFermat.baseChange ℚ by
      ext <;> norm_num [curveFermat]]
    exact rts_rank_curveFermat
  · refine rank_point_eq_zero_of_sq_eq _
      (rts_notMem_range_of_sq_eq rts_not_isSquare_three hz) hz rts_rank_curve27a3 ?_
    rw [quadraticTwistOf_curve27a3]
    rw [show (⟨0, 0, 0, 0, 16 * (3) ^ 3⟩ : WeierstrassCurve ℚ) = curve432b.baseChange ℚ by
      ext <;> norm_num [curve432b]]
    exact rts_rank_curve432b

/-- `y² = x³ − 9x` has rank 0 over `ℚ(i)`: its twist by `−1` is itself. -/
theorem rank_point_curve288_of_sq_eq_neg_one {z : F} (hz : z ^ 2 = algebraMap ℚ F (-1)) :
    Module.rank ℤ (curve288.baseChange F).toAffine.Point = 0 := by
  rw [← rts_baseChange_baseChange (K := ℚ)]
  exact rank_point_short_eq_zero_of_sq_eq (a := -9) (b := 0) two_ne_zero
    (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_one hz) hz (by ext <;> simp)
    (by ext <;> norm_num) rts_rank_curve288 rts_rank_curve288

/-- `y² = x³ − 432` (27a1) has rank 0 over `ℚ(i)`: its twist by `−1` is `y² = x³ + 432`. -/
theorem rank_point_curveFermat_of_sq_eq_neg_one {z : F} (hz : z ^ 2 = algebraMap ℚ F (-1)) :
    Module.rank ℤ (curveFermat.baseChange F).toAffine.Point = 0 := by
  rw [← rts_baseChange_baseChange (K := ℚ)]
  exact rank_point_short_eq_zero_of_sq_eq (a := 0) (b := -432) two_ne_zero
    (rts_notMem_range_of_sq_eq rts_not_isSquare_neg_one hz) hz (by ext <;> simp)
    (by ext <;> norm_num) rts_rank_curveFermat rts_rank_curve432b

/-- **`rank (y² = x³ − x)(F) = 0`** for a quadratic field `F = ℚ(√d)`, `d ∈ {−1, −3, 3}`. -/
theorem finrank_point_curve32a_of_sq_eq {z : F} {d : ℚ} (hd : d = -1 ∨ d = -3 ∨ d = 3)
    (hz : z ^ 2 = algebraMap ℚ F d) :
    finrank ℤ (curve32a.baseChange F).toAffine.Point = 0 :=
  finrank_eq_zero_of_rank_eq_zero (rank_point_curve32a_of_sq_eq hd hz)

/-- **`rank (y² + y = x³)(F) = 0`** for a quadratic field `F = ℚ(√d)`, `d ∈ {−1, −3, 3}`. -/
theorem finrank_point_curve27a3_of_sq_eq {z : F} {d : ℚ} (hd : d = -1 ∨ d = -3 ∨ d = 3)
    (hz : z ^ 2 = algebraMap ℚ F d) :
    finrank ℤ (curve27a3.baseChange F).toAffine.Point = 0 :=
  finrank_eq_zero_of_rank_eq_zero (rank_point_curve27a3_of_sq_eq hd hz)

end QuadraticFields

/-! ### The concrete fields `ℚ(i)`, `ℚ(√−3)`, `ℚ(√3)` -/

section Concrete

/-- `AdjoinRoot (X² − d)` is a quadratic extension when `X² − d` is irreducible. -/
theorem rts_isQuadraticExtension_adjoinRoot {K : Type*} [Field K] (d : K)
    [Fact (Irreducible (X ^ 2 - C d))] :
    Algebra.IsQuadraticExtension K (AdjoinRoot (X ^ 2 - C d)) where
  finrank_eq_two' := by
    rw [show finrank K (AdjoinRoot (X ^ 2 - C d)) = (X ^ 2 - C d).natDegree from
      finrank_quotient_span_eq_natDegree, natDegree_X_pow_sub_C]
  toFree := inferInstance

/-- The root of `X² − d` squares to `d`, written without `algebraMap`, so that it does not depend
on which `ℚ`-algebra structure is in play. -/
theorem rts_root_sq_eq {K : Type*} [CommRing K] (d : K) :
    AdjoinRoot.root (X ^ 2 - C d) ^ 2 = AdjoinRoot.of (X ^ 2 - C d) d :=
  AdjoinRoot.root_X_pow_sub_C_pow 2 d

instance rtsFact_irreducible_neg_one : Fact (Irreducible (X ^ 2 - C (-1 : ℚ))) :=
  ⟨(irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
    rts_not_isSquare_neg_one ⟨b, by rw [← hb]; ring⟩⟩

instance rtsFact_irreducible_neg_three : Fact (Irreducible (X ^ 2 - C (-3 : ℚ))) :=
  ⟨(irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
    rts_not_isSquare_neg_three ⟨b, by rw [← hb]; ring⟩⟩

instance rtsFact_irreducible_three : Fact (Irreducible (X ^ 2 - C (3 : ℚ))) :=
  ⟨(irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
    rts_not_isSquare_three ⟨b, by rw [← hb]; ring⟩⟩

/-- `ℚ(i) = ℚ[X]/(X² + 1)`. -/
abbrev QSqrtNegOne : Type := AdjoinRoot (X ^ 2 - C (-1 : ℚ))

/-- `ℚ(√−3) = ℚ[X]/(X² + 3)`. -/
abbrev QSqrtNegThree : Type := AdjoinRoot (X ^ 2 - C (-3 : ℚ))

/-- `ℚ(√3) = ℚ[X]/(X² − 3)`. -/
abbrev QSqrtThree : Type := AdjoinRoot (X ^ 2 - C (3 : ℚ))

instance rtsIsQuadraticExtension_QSqrtNegOne : Algebra.IsQuadraticExtension ℚ QSqrtNegOne :=
  rts_isQuadraticExtension_adjoinRoot _

instance rtsIsQuadraticExtension_QSqrtNegThree : Algebra.IsQuadraticExtension ℚ QSqrtNegThree :=
  rts_isQuadraticExtension_adjoinRoot _

instance rtsIsQuadraticExtension_QSqrtThree : Algebra.IsQuadraticExtension ℚ QSqrtThree :=
  rts_isQuadraticExtension_adjoinRoot _

theorem rts_sq_root_QSqrtNegOne : AdjoinRoot.root (X ^ 2 - C (-1 : ℚ)) ^ 2 = (-1 : QSqrtNegOne) := by
  rw [rts_root_sq_eq, map_neg, map_one]

theorem rts_sq_root_QSqrtNegThree :
    AdjoinRoot.root (X ^ 2 - C (-3 : ℚ)) ^ 2 = (-3 : QSqrtNegThree) := by
  rw [rts_root_sq_eq, map_neg, map_ofNat]

theorem rts_sq_root_QSqrtThree : AdjoinRoot.root (X ^ 2 - C (3 : ℚ)) ^ 2 = (3 : QSqrtThree) := by
  rw [rts_root_sq_eq, map_ofNat]

section

variable [DecidableEq QSqrtNegOne]

/-- **`y² = x³ − x` (32a) has rank 0 over `ℚ(i)`.** -/
theorem finrank_point_curve32a_QSqrtNegOne :
    finrank ℤ (curve32a.baseChange QSqrtNegOne).toAffine.Point = 0 :=
  finrank_point_curve32a_of_sq_eq (F := QSqrtNegOne) (Or.inl rfl)
    (by rw [rts_sq_root_QSqrtNegOne]; simp)

/-- **`y² + y = x³` (27a3) has rank 0 over `ℚ(i)`.** -/
theorem finrank_point_curve27a3_QSqrtNegOne :
    finrank ℤ (curve27a3.baseChange QSqrtNegOne).toAffine.Point = 0 :=
  finrank_point_curve27a3_of_sq_eq (F := QSqrtNegOne) (Or.inl rfl)
    (by rw [rts_sq_root_QSqrtNegOne]; simp)

end

section

variable [DecidableEq QSqrtNegThree]

/-- **`y² = x³ − x` (32a) has rank 0 over `ℚ(√−3)`.** -/
theorem finrank_point_curve32a_QSqrtNegThree :
    finrank ℤ (curve32a.baseChange QSqrtNegThree).toAffine.Point = 0 :=
  finrank_point_curve32a_of_sq_eq (F := QSqrtNegThree) (Or.inr (Or.inl rfl))
    (by rw [rts_sq_root_QSqrtNegThree]; simp)

/-- **`y² + y = x³` (27a3) has rank 0 over `ℚ(√−3)`.** -/
theorem finrank_point_curve27a3_QSqrtNegThree :
    finrank ℤ (curve27a3.baseChange QSqrtNegThree).toAffine.Point = 0 :=
  finrank_point_curve27a3_of_sq_eq (F := QSqrtNegThree) (Or.inr (Or.inl rfl))
    (by rw [rts_sq_root_QSqrtNegThree]; simp)

end

section

variable [DecidableEq QSqrtThree]

/-- **`y² = x³ − x` (32a) has rank 0 over `ℚ(√3)`.** -/
theorem finrank_point_curve32a_QSqrtThree :
    finrank ℤ (curve32a.baseChange QSqrtThree).toAffine.Point = 0 :=
  finrank_point_curve32a_of_sq_eq (F := QSqrtThree) (Or.inr (Or.inr rfl))
    (by rw [rts_sq_root_QSqrtThree]; simp)

/-- **`y² + y = x³` (27a3) has rank 0 over `ℚ(√3)`.** -/
theorem finrank_point_curve27a3_QSqrtThree :
    finrank ℤ (curve27a3.baseChange QSqrtThree).toAffine.Point = 0 :=
  finrank_point_curve27a3_of_sq_eq (F := QSqrtThree) (Or.inr (Or.inr rfl))
    (by rw [rts_sq_root_QSqrtThree]; simp)

end

end Concrete

/-! ### `ℚ(ζ₁₂) = ℚ(i)(√−3)`: Part A over `K = ℚ(i)` -/

section Zeta12

variable {K L : Type} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] [DecidableEq K]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  [DecidableEq L]

omit [Algebra.IsQuadraticExtension ℚ K] [DecidableEq K] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L] [DecidableEq L] in
theorem rts_two_ne_zero : (2 : K) ≠ 0 := by
  rw [← map_ofNat (algebraMap ℚ K) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

/-- **`y² = x³ − x` has rank 0 over `ℚ(i, √−3) = ℚ(ζ₁₂)`**: over `K = ℚ(i)` it has rank 0, and so
has its twist by `√−3`, `y² = x³ − 9x`, whose own twist by `−1` is itself. -/
theorem rank_point_curve32a_of_sq_eq_neg_one_of_sq_eq_neg_three {i : K} (hi : i ^ 2 = -1)
    {w : L} (hw : w ^ 2 = -3) :
    Module.rank ℤ (curve32a.baseChange L).toAffine.Point = 0 := by
  have hi' : i ^ 2 = algebraMap ℚ K (-1) := by rw [hi, map_neg, map_one]
  have hw' : w ^ 2 = algebraMap K L (-3) := by rw [hw, map_neg, map_ofNat]
  have hwK := rts_notMem_range_of_sq_eq (rts_not_isSquare_neg_three_of_sq_eq_neg_one hi) hw'
  rw [← rts_baseChange_baseChange (K := K)]
  exact rank_point_short_eq_zero_of_sq_eq (a := -1) (b := 0) rts_two_ne_zero hwK hw'
    (by ext <;> simp) (W₂ := curve288.baseChange K) (by ext <;> norm_num)
    (rank_point_curve32a_of_sq_eq (Or.inl rfl) hi') (rank_point_curve288_of_sq_eq_neg_one hi')

/-- **`y² + y = x³` has rank 0 over `ℚ(i, √−3) = ℚ(ζ₁₂)`**: over `K = ℚ(i)` it has rank 0, and so
has its twist by `√−3`, `y² = x³ − 432` (27a1), whose own twist by `−1` is `y² = x³ + 432`. -/
theorem rank_point_curve27a3_of_sq_eq_neg_one_of_sq_eq_neg_three {i : K} (hi : i ^ 2 = -1)
    {w : L} (hw : w ^ 2 = -3) :
    Module.rank ℤ (curve27a3.baseChange L).toAffine.Point = 0 := by
  have hi' : i ^ 2 = algebraMap ℚ K (-1) := by rw [hi, map_neg, map_one]
  have hw' : w ^ 2 = algebraMap K L (-3) := by rw [hw, map_neg, map_ofNat]
  have hwK := rts_notMem_range_of_sq_eq (rts_not_isSquare_neg_three_of_sq_eq_neg_one hi) hw'
  rw [← rts_baseChange_baseChange (K := K)]
  refine rank_point_eq_zero_of_sq_eq _ hwK hw' (rank_point_curve27a3_of_sq_eq (Or.inl rfl) hi') ?_
  rw [quadraticTwistOf_curve27a3,
    show (⟨0, 0, 0, 0, 16 * (-3) ^ 3⟩ : WeierstrassCurve K) = curveFermat.baseChange K by
      ext <;> norm_num [curveFermat]]
  exact rank_point_curveFermat_of_sq_eq_neg_one hi'

end Zeta12

section Zeta12Concrete

/-- `ℚ(i)` as the base of the tower `ℚ ⊂ ℚ(i) ⊂ ℚ(ζ₁₂)`: the type `QSqrtNegOne`, carrying only the
field structure, so that polynomials over it and the field `ℚ(ζ₁₂)` built from them see a single
ring structure. -/
def QiBase : Type := QSqrtNegOne

noncomputable instance rtsField_QiBase : Field QiBase := inferInstanceAs (Field QSqrtNegOne)

noncomputable instance rtsAlgebra_QiBase : Algebra ℚ QiBase :=
  inferInstanceAs (Algebra ℚ QSqrtNegOne)

instance rtsIsQuadraticExtension_QiBase : Algebra.IsQuadraticExtension ℚ QiBase :=
  inferInstanceAs (Algebra.IsQuadraticExtension ℚ QSqrtNegOne)

instance rtsCharZero_QiBase : CharZero QiBase :=
  charZero_of_injective_algebraMap (algebraMap ℚ QiBase).injective

/-- The generator `i` of `ℚ(i)`. -/
noncomputable def rtsI : QiBase := AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))

theorem rtsI_sq : rtsI ^ 2 = -1 := rts_sq_root_QSqrtNegOne

instance rtsFact_irreducible_neg_three_QiBase : Fact (Irreducible (X ^ 2 - C (-3 : QiBase))) :=
  ⟨(irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun b hb ↦
    rts_not_isSquare_neg_three_of_sq_eq_neg_one rtsI_sq ⟨b, by rw [← hb]; ring⟩⟩

/-- `ℚ(ζ₁₂) = ℚ(i)[X]/(X² + 3)`. -/
abbrev QZeta12 : Type := AdjoinRoot (X ^ 2 - C (-3 : QiBase))

instance rtsIsQuadraticExtension_QZeta12 : Algebra.IsQuadraticExtension QiBase QZeta12 :=
  rts_isQuadraticExtension_adjoinRoot _

theorem rts_sq_root_QZeta12 :
    AdjoinRoot.root (X ^ 2 - C (-3 : QiBase)) ^ 2 = (-3 : QZeta12) := by
  rw [rts_root_sq_eq, map_neg, map_ofNat]

variable [DecidableEq QZeta12]

/-- **`y² = x³ − x` (32a) has rank 0 over `ℚ(ζ₁₂)`.** -/
theorem finrank_point_curve32a_QZeta12 :
    finrank ℤ (curve32a.baseChange QZeta12).toAffine.Point = 0 := by
  classical
  exact finrank_eq_zero_of_rank_eq_zero
    (rank_point_curve32a_of_sq_eq_neg_one_of_sq_eq_neg_three (K := QiBase) (L := QZeta12)
      rtsI_sq rts_sq_root_QZeta12)

/-- **`y² + y = x³` (27a3) has rank 0 over `ℚ(ζ₁₂)`.** -/
theorem finrank_point_curve27a3_QZeta12 :
    finrank ℤ (curve27a3.baseChange QZeta12).toAffine.Point = 0 := by
  classical
  exact finrank_eq_zero_of_rank_eq_zero
    (rank_point_curve27a3_of_sq_eq_neg_one_of_sq_eq_neg_three (K := QiBase) (L := QZeta12)
      rtsI_sq rts_sq_root_QZeta12)

end Zeta12Concrete

end TauTrack.Zeta12
