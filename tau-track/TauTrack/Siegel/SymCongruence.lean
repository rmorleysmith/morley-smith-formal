module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Congruence on symmetric matrices over any field, and its Jacobian over `ℂ`

A symmetric `m × m` matrix is fixed by its entries on and above the diagonal. So the symmetric
matrices over a field `K` are the coordinate space `K^{m(m+1)/2}`, indexed by TauCeti's
`upperTriangle m`. `symOfUpper s` is the symmetric matrix with coordinates `s`.

Congruence `S ↦ M S Mᵀ` is a linear map `congMap M` of this space, and

  `det (congMap M) = (det M)^{m+1}` (`det_congMap`).

TauCeti proves this over `ℝ` on the self-adjoint submodule
(`Matrix.det_symmetricCongruenceLinearMap`). The proof here works over any field with `2 ≠ 0`, so
over `ℂ` as well.

* `M ↦ det (congMap M)` is multiplicative (`congMap_mul`).
* On a transvection it is `1`. Conjugating by `diag(…, 2, …)` doubles the parameter, and
  the transvections with one pair of indices form a group isomorphic to `(K, +)`. So the value
  `x` satisfies `x = x²`, and `x ≠ 0` (`det_congMap_transvection`).
* On a diagonal matrix `diag(d)` the map multiplies the coordinate `(i, j)` by `d_i d_j`. Each
  index occurs `m + 1` times among the pairs `i ≤ j`. So the determinant is `(∏ d_i)^{m+1}`
  (`det_congMap_diagonal`).
* Every matrix is a product of transvections and a diagonal matrix (Mathlib's
  `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`).

Over `ℂ`, a complex-linear map seen as a real-linear map has determinant the norm of its complex
determinant (Mathlib's `LinearMap.det_restrictScalars`). So

  `det_ℝ (congMap W) = |det W|^{2(m+1)}` (`det_restrictScalars_congMap`).

This is the Jacobian of the action of `Sp(2m, ℝ)` on `ℍ_m`. The derivative of `Z ↦ γZ` is
congruence by `(CZ + D)⁻ᵀ` (`TauTrack.Siegel.hasDerivAt_act`).

## Status (29 Nov 2026)

Complete for fields with `2 ≠ 0`. The identity `det = (det M)^{m+1}` is a polynomial identity,
so it holds over every commutative ring. Our proof divides by `2` at the transvection step, so
characteristic `2` is not covered. It is not needed for `ℝ` or `ℂ`.

The counting lemma `prod_upperTriangle_mul` follows TauCeti's private lemma of the same name in
`TauCeti/MeasureTheory/Measure/SymmetricMatrix/Congruence.lean` (Apache 2.0).
-/

@[expose] public section

open Matrix Finset TauCeti

namespace TauTrack.Siegel

variable {m : ℕ} {K : Type*} [Field K]

set_option linter.unusedSectionVars false

/-! ## Coordinates -/

/-- The symmetric matrix with entries `s` on and above the diagonal. -/
def symOfUpper (s : upperTriangle m → K) : Matrix (Fin m) (Fin m) K :=
  fun i j ↦ if h : i ≤ j then s ⟨(i, j), h⟩ else s ⟨(j, i), (lt_of_not_ge h).le⟩

/-- The entries on and above the diagonal. -/
def upperOf (S : Matrix (Fin m) (Fin m) K) : upperTriangle m → K := fun c ↦ S c.1.1 c.1.2

theorem symOf_apply_of_le (s : upperTriangle m → K) {i j : Fin m} (h : i ≤ j) :
    symOfUpper s i j = s ⟨(i, j), h⟩ := dite_eq_left h

theorem symOfUpper_isSymm (s : upperTriangle m → K) : (symOfUpper s).IsSymm := by
  ext i j
  simp only [transpose_apply, symOfUpper]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · have : i = j := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_total i j) (by tauto)

@[simp]
theorem upperOf_symOf (s : upperTriangle m → K) : upperOf (symOfUpper s) = s := by
  funext c
  exact symOf_apply_of_le s c.2

theorem symOf_upperOf {S : Matrix (Fin m) (Fin m) K} (hS : S.IsSymm) : symOfUpper (upperOf S) = S := by
  ext i j
  simp only [symOfUpper, upperOf]
  split_ifs
  · rfl
  · exact hS.apply i j

/-- `symOfUpper` as a linear map. -/
def symOfₗ : (upperTriangle m → K) →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun := symOfUpper
  map_add' s t := by ext i j; rw [Matrix.add_apply]; unfold symOfUpper; split_ifs <;> rfl
  map_smul' c s := by
    ext i j; rw [Matrix.smul_apply, RingHom.id_apply]; unfold symOfUpper; split_ifs <;> rfl

/-- `upperOf` as a linear map. -/
def upperOfₗ : Matrix (Fin m) (Fin m) K →ₗ[K] (upperTriangle m → K) where
  toFun := upperOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ## Congruence -/

/-- **Congruence** `S ↦ M S Mᵀ` in the coordinates of the symmetric matrices. -/
def congMap (M : Matrix (Fin m) (Fin m) K) : (upperTriangle m → K) →ₗ[K] (upperTriangle m → K) :=
  upperOfₗ ∘ₗ LinearMap.mulRight K Mᵀ ∘ₗ LinearMap.mulLeft K M ∘ₗ symOfₗ

theorem congMap_apply (M : Matrix (Fin m) (Fin m) K) (s : upperTriangle m → K) :
    congMap M s = upperOf (M * symOfUpper s * Mᵀ) := rfl

theorem isSymm_mul_mul_transpose (M : Matrix (Fin m) (Fin m) K) {S : Matrix (Fin m) (Fin m) K}
    (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  unfold IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

theorem symOf_congMap (M : Matrix (Fin m) (Fin m) K) (s : upperTriangle m → K) :
    symOfUpper (congMap M s) = M * symOfUpper s * Mᵀ :=
  symOf_upperOf (isSymm_mul_mul_transpose M (symOfUpper_isSymm s))

theorem congMap_mul (M N : Matrix (Fin m) (Fin m) K) :
    congMap (M * N) = congMap M ∘ₗ congMap N := by
  refine LinearMap.ext fun s ↦ ?_
  rw [LinearMap.comp_apply, congMap_apply, congMap_apply M, symOf_congMap, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem congMap_one : congMap (1 : Matrix (Fin m) (Fin m) K) = LinearMap.id := by
  refine LinearMap.ext fun s ↦ ?_
  rw [congMap_apply, transpose_one, Matrix.one_mul, Matrix.mul_one, upperOf_symOf]
  rfl

theorem det_congMap_mul (M N : Matrix (Fin m) (Fin m) K) :
    LinearMap.det (congMap (M * N)) = LinearMap.det (congMap M) * LinearMap.det (congMap N) := by
  rw [congMap_mul, LinearMap.det_comp]

theorem det_congMap_ne_zero_of_mul_eq_one {M N : Matrix (Fin m) (Fin m) K} (h : M * N = 1) :
    LinearMap.det (congMap M) ≠ 0 := by
  intro h0
  have := det_congMap_mul M N
  rw [h, congMap_one, LinearMap.det_id, h0, zero_mul] at this
  exact one_ne_zero this

/-! ## Diagonal matrices -/

/-- Each index occurs `m + 1` times in the pairs `i ≤ j`. -/
theorem prod_upperTriangle_mul {R : Type*} [CommMonoid R] (d : Fin m → R) :
    ∏ c : upperTriangle m, d c.val.1 * d c.val.2 = (∏ i, d i) ^ (m + 1) := by
  have key : ∏ c : upperTriangle m, d c.val.1 * d c.val.2 =
      ∏ i : Fin m, ∏ j ∈ Finset.Ici i, d i * d j := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 ≤ ij.2)
      (by simp) fun ij => d ij.1 * d ij.2]
    exact Finset.prod_finset_product'
      (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 ≤ ij.2) Finset.univ
      (fun i => Finset.Ici i) (by simp) (f := fun i j => d i * d j)
  rw [key]
  have hsplit : ∀ i : Fin m, ∏ j ∈ Finset.Ici i, d i * d j =
      d i ^ (Finset.Ici i).card * ∏ j ∈ Finset.Ici i, d j := by
    intro i
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
  have hswap : ∏ i : Fin m, ∏ j ∈ Finset.Ici i, d j =
      ∏ j : Fin m, d j ^ (Finset.Iic j).card := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j : Fin m => Finset.Iic j) (by simp)]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_const _
  rw [hswap, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Fin.card_Ici, Fin.card_Iic]
  have := i.isLt
  congr 1
  omega

theorem congMap_diagonal (d : Fin m → K) :
    congMap (diagonal d) = Matrix.toLin' (diagonal fun c : upperTriangle m ↦ d c.1.1 * d c.1.2) := by
  refine LinearMap.ext fun s ↦ funext fun c ↦ ?_
  rw [congMap_apply, toLin'_apply, mulVec_diagonal, upperOf, diagonal_transpose, mul_diagonal,
    diagonal_mul, symOf_apply_of_le s c.2]
  ring

/-- **On `diag(d)`, the determinant of congruence is `(∏ d_i)^{m+1}`.** -/
theorem det_congMap_diagonal (d : Fin m → K) :
    LinearMap.det (congMap (diagonal d)) = (diagonal d).det ^ (m + 1) := by
  rw [congMap_diagonal, LinearMap.det_toLin', det_diagonal, det_diagonal, prod_upperTriangle_mul]

/-! ## Transvections -/

theorem diagonal_update_mul_transvection {i j : Fin m} (hij : i ≠ j) (c : K) :
    diagonal (Function.update (fun _ ↦ (1 : K)) i 2) * transvection i j c =
      transvection i j (2 * c) * diagonal (Function.update (fun _ ↦ (1 : K)) i 2) := by
  ext a b
  simp only [transvection, Matrix.add_apply, diagonal_mul, mul_diagonal, single_apply,
    Function.update_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb; simp [hij, hij.symm]
    · by_cases hba : b = a
      · subst hba; simp [Ne.symm hb]
      · simp [hba, Ne.symm hba]
  · by_cases hb : b = i
    · subst hb; simp [ha, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha]

/-- **On a transvection, the determinant of congruence is `1`.** -/
theorem det_congMap_transvection [NeZero (2 : K)] {i j : Fin m} (hij : i ≠ j) (c : K) :
    LinearMap.det (congMap (transvection i j c)) = 1 := by
  set D : Matrix (Fin m) (Fin m) K := diagonal (Function.update (fun _ ↦ 1) i 2)
  set D' : Matrix (Fin m) (Fin m) K := diagonal (Function.update (fun _ ↦ 1) i 2⁻¹)
  have hDD : D * D' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [two_ne_zero]
    · simp [Function.update_of_ne hk]
  have hconj : D * transvection i j c = transvection i j (2 * c) * D :=
    diagonal_update_mul_transvection hij c
  have hD := det_congMap_ne_zero_of_mul_eq_one hDD
  have h1 := congrArg (fun M ↦ LinearMap.det (congMap M)) hconj
  simp only [det_congMap_mul] at h1
  have h2 : LinearMap.det (congMap (transvection i j c)) =
      LinearMap.det (congMap (transvection i j (2 * c))) := by
    rw [mul_comm (LinearMap.det (congMap (transvection i j (2 * c)))) _] at h1
    exact mul_left_cancel₀ hD h1
  have h3 : LinearMap.det (congMap (transvection i j (2 * c))) =
      LinearMap.det (congMap (transvection i j c)) ^ 2 := by
    rw [two_mul, ← transvection_mul_transvection_same i j hij, det_congMap_mul, sq]
  have hne : LinearMap.det (congMap (transvection i j c)) ≠ 0 :=
    det_congMap_ne_zero_of_mul_eq_one (N := transvection i j (-c))
      (by rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero])
  rw [h3, sq] at h2
  exact (mul_eq_left₀ hne).mp h2.symm

theorem det_congMap_listProd [NeZero (2 : K)] (L : List (TransvectionStruct (Fin m) K)) :
    LinearMap.det (congMap (L.map TransvectionStruct.toMatrix).prod) = 1 ∧
      (L.map TransvectionStruct.toMatrix).prod.det = 1 := by
  induction L with
  | nil => simp [congMap_one]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, det_congMap_mul, det_mul, ih.1, ih.2,
      TransvectionStruct.toMatrix, det_congMap_transvection t.hij, det_transvection_of_ne t.i t.j t.hij]
    simp

/-- **The determinant of congruence on symmetric matrices is `(det M)^{m+1}`**, over any field
with `2 ≠ 0`. -/
theorem det_congMap [NeZero (2 : K)] (M : Matrix (Fin m) (Fin m) K) :
    LinearMap.det (congMap M) = M.det ^ (m + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  rw [det_congMap_mul, det_congMap_mul, det_mul, det_mul, (det_congMap_listProd L).1,
    (det_congMap_listProd L).2, (det_congMap_listProd L').1, (det_congMap_listProd L').2,
    det_congMap_diagonal]
  simp

/-! ## The real Jacobian over `ℂ` -/

/-- **The real determinant of complex congruence**: `det_ℝ (S ↦ W S Wᵀ) = |det W|^{2(m+1)}`. -/
theorem det_restrictScalars_congMap (W : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.det ((congMap W).restrictScalars ℝ) = Complex.normSq W.det ^ (m + 1) := by
  rw [LinearMap.det_restrictScalars, det_congMap, map_pow, Algebra.norm_complex_apply]

end TauTrack.Siegel
