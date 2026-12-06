module

public import TauTrack.Siegel.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic

/-!
# `Sp(4)` acting on `Λ²` of a symplectic 4-space: the orthogonal group of signature `(2, 3)`

An alternating `4 × 4` matrix `A` is a bivector in `Λ²R⁴`, with Plücker coordinates
`a = (a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄)`; `g ∈ GL₄` acts by `A ↦ g A gᵀ`. The Pfaffian
`Pf(a) = a₁₂a₃₄ − a₁₃a₂₄ + a₁₄a₂₃` is the quadratic form of the wedge pairing `Λ² × Λ² → Λ⁴`.

* `pf_act`: **`Pf(g A gᵀ) = det g · Pf(A)`**, so `SL₄` acts on `(Λ², Pf)` by isometries: the
  classical `SL₄ → SO(3, 3)`. The determinant is expanded by TauCeti's `Matrix.det_fin_four`.
* `act_omega`: a symplectic `g` (`gᵀ J g = J`) **fixes the symplectic form `ω = J`** as a bivector;
  `det_eq_one_of_isSp`: then `det g = 1` (from `Pf(ω) = −1 ≠ 0`: the Pfaffian proof).
* `pf_act_of_isSp`, `pfPair_act_of_isSp`, `pfPair_act_omega`: **`Sp(4)` preserves `Pf` and `ω^⊥`**.
* `perpBasis`: an orthogonal basis of `ω^⊥` on which `−Pf` takes the values `1, 1, −1, −1, −1`
  (`neg_pf_perpBasis`, `pfPair_perpBasis`, `eq_sum_perpBasis`, `linearIndependent_perpBasis`):
  **`(ω^⊥, −Pf)` has signature `(2, 3)`**, and `Sp(4) → O(ω^⊥, −Pf) = O(2, 3)`.
* The Siegel upper half-space: for `Z ∈ ℍ₂` the Lagrangian frame `[Z; 1]` has Plücker vector
  `w = plucker Z`, null (`pf_plucker`) and in `ω^⊥ ⊗ ℂ` iff `Z` is symmetric
  (`pfPair_plucker_omega`); its real and imaginary parts `u, v` satisfy
  `−Pf(u) = −Pf(v) = det(Im Z)` and `u ⊥ v` (`neg_pf_re_plucker`, `neg_pf_im_plucker`,
  `pfPair_re_im_plucker`): **`Z ↦ span(u, v)` sends `ℍ₂` to positive-definite 2-planes in
  `(ω^⊥, −Pf)`**, the symmetric domain of `SO(2, 3)`. At `Z = i·1₂` (`isSiegel_I`) the plane is
  spanned by the first two vectors of `perpBasis` (`re_plucker_I`, `im_plucker_I`).

This is the low-dimensional coincidence `Sp(4) ≅ Spin(2, 3)` read on `Λ²` (roadmap S15(f)): the
`SO` and the spin double cover are not proved here.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.HodgeStructures.Wedge

variable {R : Type*} [CommRing R]

/-- The alternating `4 × 4` matrix with Plücker coordinates `(a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄)`. -/
def antisym (a : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a 0, a 1, a 2; -a 0, 0, a 3, a 4; -a 1, -a 3, 0, a 5; -a 2, -a 4, -a 5, 0]

/-- The Plücker coordinates of a `4 × 4` matrix: its entries above the diagonal. -/
def coords (M : Matrix (Fin 4) (Fin 4) R) : Fin 6 → R :=
  ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

/-- **The Pfaffian**, the quadratic form of the wedge pairing on `Λ²R⁴`. -/
def pf (a : Fin 6 → R) : R := a 0 * a 5 - a 1 * a 4 + a 2 * a 3

/-- Its polar form `Pf(a + b) − Pf(a) − Pf(b)`. -/
def pfPair (a b : Fin 6 → R) : R :=
  a 0 * b 5 + a 5 * b 0 - a 1 * b 4 - a 4 * b 1 + a 2 * b 3 + a 3 * b 2

theorem pf_add (a b : Fin 6 → R) : pf (a + b) = pf a + pf b + pfPair a b := by
  simp only [pf, pfPair, Pi.add_apply]
  ring

theorem pfPair_comm (a b : Fin 6 → R) : pfPair a b = pfPair b a := by
  simp only [pfPair]
  ring

/-- `g ∈ GL₄` on `Λ²`: `A ↦ g A gᵀ` in Plücker coordinates. -/
def act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : Fin 6 → R := coords (g * antisym a * gᵀ)

/-- The pairs `i < j` of `Fin 4`, in the order of the Plücker coordinates. -/
def pI : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second index of each Plücker coordinate. -/
def pJ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- `Λ²g`: its `(p, q)` entry is the `2 × 2` minor of `g` on the rows of `p` and columns of `q`. -/
def wedge2 (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun p q ↦ g (pI p) (pI q) * g (pJ p) (pJ q) - g (pI p) (pJ q) * g (pJ p) (pI q)

set_option maxHeartbeats 4000000 in
/-- In Plücker coordinates `A ↦ g A gᵀ` is `Λ²g`. -/
theorem act_eq (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : act g a = wedge2 g *ᵥ a := by
  ext p
  fin_cases p <;>
    simp [act, coords, antisym, wedge2, pI, pJ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_six] <;> ring

set_option maxHeartbeats 4000000 in
theorem antisym_coords_conj (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    antisym (coords (g * antisym a * gᵀ)) = g * antisym a * gᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antisym, coords, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem act_mul (g h : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    act (g * h) a = act g (act h a) := by
  rw [act, act, act, antisym_coords_conj, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem act_one (a : Fin 6 → R) : act 1 a = a := by
  ext i
  fin_cases i <;> simp [act, coords, antisym]

theorem act_add (g : Matrix (Fin 4) (Fin 4) R) (a b : Fin 6 → R) :
    act g (a + b) = act g a + act g b := by
  rw [act_eq, act_eq, act_eq, Matrix.mulVec_add]

set_option maxHeartbeats 4000000 in
/-- **`Pf(g A gᵀ) = det g · Pf(A)`.** -/
theorem pf_act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : pf (act g a) = g.det * pf a := by
  rw [act_eq, Matrix.det_fin_four]
  simp only [pf, wedge2, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply]
  simp
  ring

/-! ## The symplectic form -/

/-- The standard symplectic form on `R⁴` (Mathlib's `J (Fin 2) R` in the order
`inl 0, inl 1, inr 0, inr 1`). -/
def J4 : Matrix (Fin 4) (Fin 4) R := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- `ω = J` as a bivector. -/
def omega : Fin 6 → R := ![0, -1, 0, 0, -1, 0]

theorem antisym_omega : antisym (omega : Fin 6 → R) = J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antisym, omega, J4]

theorem pf_omega : pf (omega : Fin 6 → R) = -1 := by simp [pf, omega]

theorem J4_mul_J4 : (J4 : Matrix (Fin 4) (Fin 4) R) * J4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `g` is symplectic: `gᵀ J g = J`. -/
def IsSp (g : Matrix (Fin 4) (Fin 4) R) : Prop := gᵀ * J4 * g = J4

theorem mul_J4_mul_transpose {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) : g * J4 * gᵀ = J4 := by
  have h1 : (-(J4 * gᵀ * J4)) * g = 1 := by
    rw [neg_mul, Matrix.mul_assoc (J4 * gᵀ), show J4 * gᵀ * (J4 * g) = J4 * (gᵀ * J4 * g) by
      simp only [Matrix.mul_assoc], hg, J4_mul_J4, neg_neg]
  have h2 : g * (-(J4 * gᵀ * J4)) = 1 := mul_eq_one_comm.mp h1
  have h3 : g * J4 * gᵀ * J4 = -1 := by
    rw [← neg_neg (g * J4 * gᵀ * J4), ← h2]
    simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  calc g * J4 * gᵀ = g * J4 * gᵀ * (J4 * (-J4)) := by
        rw [Matrix.mul_neg, J4_mul_J4, neg_neg, Matrix.mul_one]
    _ = (g * J4 * gᵀ * J4) * (-J4) := by simp only [Matrix.mul_assoc]
    _ = J4 := by rw [h3, neg_mul_neg, Matrix.one_mul]

/-- **A symplectic matrix fixes `ω`.** -/
theorem act_omega {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) : act g omega = omega := by
  rw [act, antisym_omega, mul_J4_mul_transpose hg]
  ext i
  fin_cases i <;> simp [coords, J4, omega]

/-- **A symplectic matrix has determinant `1`** (the Pfaffian proof). -/
theorem det_eq_one_of_isSp {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) : g.det = 1 := by
  have h := pf_act g (omega : Fin 6 → R)
  rw [act_omega hg, pf_omega] at h
  linear_combination h

/-- **`Sp(4)` preserves the Pfaffian.** -/
theorem pf_act_of_isSp {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) (a : Fin 6 → R) :
    pf (act g a) = pf a := by
  rw [pf_act, det_eq_one_of_isSp hg, one_mul]

/-- **`Sp(4)` preserves the wedge pairing.** -/
theorem pfPair_act_of_isSp {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) (a b : Fin 6 → R) :
    pfPair (act g a) (act g b) = pfPair a b := by
  have h := pf_act_of_isSp hg (a + b)
  rw [act_add, pf_add, pf_add, pf_act_of_isSp hg, pf_act_of_isSp hg] at h
  linear_combination h

/-- **`Sp(4)` preserves `ω^⊥`.** -/
theorem pfPair_act_omega {g : Matrix (Fin 4) (Fin 4) R} (hg : IsSp g) (a : Fin 6 → R) :
    pfPair (act g a) omega = pfPair a omega := by
  conv_lhs => rw [← act_omega hg]
  exact pfPair_act_of_isSp hg a omega

theorem pfPair_omega (a : Fin 6 → R) : pfPair a omega = a 1 + a 4 := by
  simp [pfPair, omega]

/-! ## Signature `(2, 3)` on `ω^⊥` -/

/-- An orthogonal basis of `ω^⊥ = {a₁₃ + a₂₄ = 0}`. -/
def perpBasis : Fin 5 → Fin 6 → R :=
  ![![1, 0, 0, 0, 0, -1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 0, -1, 0]]

theorem pfPair_perpBasis_omega (i : Fin 5) : pfPair (perpBasis i) (omega : Fin 6 → R) = 0 := by
  rw [pfPair_omega]
  fin_cases i <;> simp [perpBasis]

/-- **`−Pf` on `perpBasis` is `1, 1, −1, −1, −1`.** -/
theorem neg_pf_perpBasis : (fun i ↦ -pf (perpBasis i : Fin 6 → R)) = ![1, 1, -1, -1, -1] := by
  ext i
  fin_cases i <;> simp [pf, perpBasis]

theorem pfPair_perpBasis (i j : Fin 5) (hij : i ≠ j) :
    pfPair (perpBasis i : Fin 6 → R) (perpBasis j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [pfPair, perpBasis]

/-- **`perpBasis` spans `ω^⊥`**, with explicit coefficients. -/
theorem eq_sum_perpBasis {K : Type*} [Field K] [NeZero (2 : K)] {a : Fin 6 → K}
    (ha : pfPair a omega = 0) :
    a = ((a 0 - a 5) / 2) • perpBasis 0 + ((a 2 - a 3) / 2) • perpBasis 1 +
      ((a 0 + a 5) / 2) • perpBasis 2 + ((a 2 + a 3) / 2) • perpBasis 3 + a 1 • perpBasis 4 := by
  rw [pfPair_omega] at ha
  have h4 : a 4 = -a 1 := by linear_combination ha
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  ext i
  fin_cases i <;> simp [perpBasis, h4] <;> field_simp <;> ring

theorem linearIndependent_perpBasis {K : Type*} [Field K] [NeZero (2 : K)] :
    LinearIndependent K (perpBasis : Fin 5 → Fin 6 → K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have e := fun i ↦ congrFun hc i
  simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e5 := e 5
  simp [perpBasis] at e0 e1 e2 e3 e5
  have c0 : c 0 = 0 := by
    have : 2 * c 0 = 0 := by linear_combination e0 - e5
    exact (mul_eq_zero.mp this).resolve_left h2
  have c1 : c 1 = 0 := by
    have : 2 * c 1 = 0 := by linear_combination e2 - e3
    exact (mul_eq_zero.mp this).resolve_left h2
  intro i
  fin_cases i
  · exact c0
  · exact c1
  · simpa [c0] using e0
  · simpa [c1] using e2
  · simpa using e1

/-! ## The Siegel upper half-space `ℍ₂` -/

/-- The Plücker vector of the Lagrangian frame `[Z; 1]` (columns `(z₁₁, z₂₁, 1, 0)` and
`(z₁₂, z₂₂, 0, 1)`). -/
def plucker (Z : Matrix (Fin 2) (Fin 2) ℂ) : Fin 6 → ℂ :=
  ![Z.det, -Z 0 1, Z 0 0, -Z 1 1, Z 1 0, 1]

/-- The Plücker vector is null: `Pf(w) = 0` (it is decomposable). -/
theorem pf_plucker (Z : Matrix (Fin 2) (Fin 2) ℂ) : pf (plucker Z) = 0 := by
  simp [pf, plucker, Matrix.det_fin_two]

/-- `w ∈ ω^⊥` exactly when `Z` is symmetric (the frame is Lagrangian). -/
theorem pfPair_plucker_omega (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    pfPair (plucker Z) omega = Z 1 0 - Z 0 1 := by
  rw [pfPair_omega]
  simp [plucker]
  ring

section ReIm

variable {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm)
include hZ

theorem neg_pf_re_plucker :
    -pf (fun i ↦ (plucker Z i).re) = (Z.map Complex.im).det := by
  have h := hZ.apply 0 1
  simp only [pf, plucker, Matrix.det_fin_two, Matrix.map_apply]
  simp [Complex.mul_re, h]
  ring

theorem neg_pf_im_plucker :
    -pf (fun i ↦ (plucker Z i).im) = (Z.map Complex.im).det := by
  have h := hZ.apply 0 1
  simp only [pf, plucker, Matrix.det_fin_two, Matrix.map_apply]
  simp [h]
  ring

theorem pfPair_re_im_plucker :
    pfPair (fun i ↦ (plucker Z i).re) (fun i ↦ (plucker Z i).im) = 0 := by
  have h := hZ.apply 0 1
  simp only [pfPair, plucker, Matrix.det_fin_two]
  simp [Complex.mul_re, Complex.mul_im, h]
  ring

end ReIm

/-- **`Z = i·1₂` is in `ℍ₂`.** -/
theorem isSiegel_I : Siegel.IsSiegel (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_smul]
  · have : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact Matrix.PosDef.one

theorem re_plucker_I :
    (fun i ↦ (plucker (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i).re) = -perpBasis 0 := by
  ext i
  fin_cases i <;> simp [plucker, perpBasis]

theorem im_plucker_I :
    (fun i ↦ (plucker (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i).im) = perpBasis 1 := by
  ext i
  fin_cases i <;> simp [plucker, perpBasis]

end TauTrack.HodgeStructures.Wedge
