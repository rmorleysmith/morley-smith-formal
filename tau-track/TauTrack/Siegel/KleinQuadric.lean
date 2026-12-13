module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# The Klein Quadric `Λ² R⁴ ≅ R⁶`

Canonical lightweight coordinate model of the exterior square `Λ² R⁴ ≅ R⁶` and the Klein
quadric `{Pf = 0}`, shared across:

* `TauTrack.HodgeStructures.SymplecticOrthogonal` (`Sp(4) → O(2, 3)` on `ω^⊥ ⊂ Λ²`),
* `TauTrack.GrossZagier.KleinOrbitalBocherer` & `OrbitalBocherer37` (`Λ²`-isometry orbital
  Böcherer cancellation via Cauchy–Binet and `SL(4, ℤ)` normal form),
* `TauTrack.ExteriorBridge.KleinBridge` (coordinate bridges to `⋀[ℚ]^2 (Fin 4 → ℚ)` and
  `CyclesOnTori.pluckerZ`).

Coordinates are ordered lexicographically as `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace TauTrack.Siegel.KleinQuadric

section CommRing

variable {R : Type*} [CommRing R]

/-- The alternating `4 × 4` matrix with Plücker coordinates `(a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄)`. -/
def antisym (a : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a 0, a 1, a 2; -a 0, 0, a 3, a 4; -a 1, -a 3, 0, a 5; -a 2, -a 4, -a 5, 0]

/-- The Plücker coordinates of a `4 × 4` matrix: its entries above the diagonal. -/
def coords (M : Matrix (Fin 4) (Fin 4) R) : Fin 6 → R :=
  ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

theorem coords_antisym (a : Fin 6 → R) : coords (antisym a) = a := by
  ext i
  fin_cases i <;> rfl

/-- **The Pfaffian**, the quadratic form of the wedge pairing on `Λ² R⁴`:
`Pf(a) = a₁₂ a₃₄ − a₁₃ a₂₄ + a₁₄ a₂₃`. -/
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
def act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : Fin 6 → R :=
  coords (g * antisym a * gᵀ)

/-- The first index of each Plücker coordinate pair `i < j` of `Fin 4`. -/
def pI : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second index of each Plücker coordinate pair `i < j` of `Fin 4`. -/
def pJ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The six ordered index pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` of `Λ²(R⁴)`. -/
def pluckerPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem pluckerPair_fst (k : Fin 6) : (pluckerPair k).1 = pI k := by
  fin_cases k <;> rfl

theorem pluckerPair_snd (k : Fin 6) : (pluckerPair k).2 = pJ k := by
  fin_cases k <;> rfl

/-- `Λ² g`: its `(p, q)` entry is the `2 × 2` minor of `g` on the rows of `p` and columns of `q`. -/
def wedge2 (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun p q ↦
    g (pI p) (pI q) * g (pJ p) (pJ q) - g (pI p) (pJ q) * g (pJ p) (pI q)

set_option maxHeartbeats 4000000 in
/-- In Plücker coordinates, `A ↦ g A gᵀ` is `Λ² g`. -/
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

private theorem det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

set_option maxHeartbeats 4000000 in
/-- **`Pf(g A gᵀ) = det g · Pf(A)`.** -/
theorem pf_act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : pf (act g a) = g.det * pf a := by
  rw [act_eq, det_fin_four_expand]
  simp only [pf, wedge2, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## Plücker vectors of 2-frames and Cauchy–Binet -/

/-- The Plücker vector `X₀ ∧ X₁ ∈ R⁶` of a `2 × 4` frame `X : Fin 2 → Fin 4 → R`. -/
def pluckerVec (X : Fin 2 → Fin 4 → R) : Fin 6 → R :=
  ![X 0 0 * X 1 1 - X 0 1 * X 1 0,
    X 0 0 * X 1 2 - X 0 2 * X 1 0,
    X 0 0 * X 1 3 - X 0 3 * X 1 0,
    X 0 1 * X 1 2 - X 0 2 * X 1 1,
    X 0 1 * X 1 3 - X 0 3 * X 1 1,
    X 0 2 * X 1 3 - X 0 3 * X 1 2]

/-- Every Plücker vector of a 2-frame lies on the Klein quadric `Pf = 0`. -/
theorem pf_pluckerVec (X : Fin 2 → Fin 4 → R) : pf (pluckerVec X) = 0 := by
  simp only [pf, pluckerVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The `2 × 2` Gram matrix `(X_i · G · X_j)_{i,j}` of a `2 × 4` frame with respect to `G`. -/
def gramMat2 (G : Matrix (Fin 4) (Fin 4) R) (X : Fin 2 → Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ dotProduct (X i) (G.mulVec (X j))

/-- **Cauchy–Binet identity**: `det(X · G · Xᵀ) = (X₀ ∧ X₁)ᵀ · (Λ² G) · (X₀ ∧ X₁)`. -/
theorem det_gramMat2_eq_wedge2 (G : Matrix (Fin 4) (Fin 4) R) (X : Fin 2 → Fin 4 → R) :
    (gramMat2 G X).det = dotProduct (pluckerVec X) ((wedge2 G).mulVec (pluckerVec X)) := by
  simp only [gramMat2, Matrix.det_fin_two, dotProduct, Matrix.mulVec, wedge2, pI, pJ,
    pluckerVec, Matrix.of_apply, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ## Right `4 × 4` action on frames and Plücker vectors -/

/-- Right multiplication of `X : Fin 2 → Fin 4 → R` by a `4 × 4` matrix `M` (`X ↦ X M`). -/
def actMat4 (M : Matrix (Fin 4) (Fin 4) R) (X : Fin 2 → Fin 4 → R) : Fin 2 → Fin 4 → R :=
  fun i ↦ Mᵀ.mulVec (X i)

theorem actMat4_one (X : Fin 2 → Fin 4 → R) : actMat4 (1 : Matrix (Fin 4) (Fin 4) R) X = X := by
  ext i k
  simp [actMat4]

theorem actMat4_mul (M N : Matrix (Fin 4) (Fin 4) R) (X : Fin 2 → Fin 4 → R) :
    actMat4 (M * N) X = actMat4 N (actMat4 M X) := by
  ext i k
  simp [actMat4, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Induced `Λ²` congruence action `A ↦ Mᵀ A M` on `p : Fin 6 → R` (equals `act Mᵀ p`). -/
def actPlucker4 (M : Matrix (Fin 4) (Fin 4) R) (p : Fin 6 → R) : Fin 6 → R :=
  act Mᵀ p

theorem antisym_actPlucker4 (M : Matrix (Fin 4) (Fin 4) R) (p : Fin 6 → R) :
    antisym (actPlucker4 M p) = Mᵀ * antisym p * M := by
  simpa [actPlucker4, act] using antisym_coords_conj Mᵀ p

theorem actPlucker4_one (p : Fin 6 → R) : actPlucker4 (1 : Matrix (Fin 4) (Fin 4) R) p = p := by
  rw [actPlucker4, Matrix.transpose_one, act_one]

theorem actPlucker4_mul (M N : Matrix (Fin 4) (Fin 4) R) (p : Fin 6 → R) :
    actPlucker4 (M * N) p = actPlucker4 N (actPlucker4 M p) := by
  rw [actPlucker4, Matrix.transpose_mul, act_mul]
  rfl

/-- Equivariance of `pluckerVec` under `actMat4`. -/
theorem pluckerVec_actMat4 (M : Matrix (Fin 4) (Fin 4) R) (X : Fin 2 → Fin 4 → R) :
    pluckerVec (actMat4 M X) = actPlucker4 M (pluckerVec X) := by
  ext k
  fin_cases k <;>
    simp [pluckerVec, actMat4, actPlucker4, act, coords, antisym, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Pfaffian equivariance: `pf (actPlucker4 M p) = M.det * pf p`. -/
theorem pf_actPlucker4 (M : Matrix (Fin 4) (Fin 4) R) (p : Fin 6 → R) :
    pf (actPlucker4 M p) = M.det * pf p := by
  rw [actPlucker4, pf_act, Matrix.det_transpose]

end CommRing

/-! ## Integral Plücker vectors and content (`gcd6`) -/

/-- The integer Plücker vector `X₀ ∧ X₁ ∈ ℤ⁶` of `X : Fin 2 → Fin 4 → ℤ`. -/
abbrev pluckerInt (X : Fin 2 → Fin 4 → ℤ) : Fin 6 → ℤ := pluckerVec X

/-- Content `gcd(|p₀|, …, |p₅|)` of an integer `6`-vector. -/
def gcd6 (p : Fin 6 → ℤ) : ℕ :=
  Finset.univ.gcd fun i : Fin 6 ↦ (p i).natAbs

theorem dvd_gcd6_iff {d : ℕ} {p : Fin 6 → ℤ} :
    d ∣ gcd6 p ↔ ∀ i : Fin 6, (d : ℤ) ∣ p i := by
  rw [gcd6, Finset.dvd_gcd_iff]
  refine ⟨fun h i ↦ Int.ofNat_dvd_left.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ Int.ofNat_dvd_left.mp (h i)⟩

theorem gcd6_dvd_entry (p : Fin 6 → ℤ) (i : Fin 6) : ((gcd6 p : ℕ) : ℤ) ∣ p i :=
  (dvd_gcd6_iff.mp dvd_rfl) i

theorem gcd6_ne_zero_of_ne_zero {p : Fin 6 → ℤ} (hp : p ≠ 0) : gcd6 p ≠ 0 := by
  intro h0
  apply hp
  ext i
  have hd := gcd6_dvd_entry p i
  rw [h0, Nat.cast_zero, zero_dvd_iff] at hd
  exact hd

theorem gcd6_stdBasis0 (n : ℕ) : gcd6 ![(n : ℤ), 0, 0, 0, 0, 0] = n := by
  apply Nat.dvd_antisymm
  · have h0 := gcd6_dvd_entry ![(n : ℤ), 0, 0, 0, 0, 0] 0
    exact Int.ofNat_dvd.mp h0
  · rw [dvd_gcd6_iff]
    intro i
    fin_cases i <;> simp

theorem gcd6_dvd_actPlucker4 (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) :
    gcd6 p ∣ gcd6 (actPlucker4 M p) := by
  rw [dvd_gcd6_iff]
  have hA : ∀ r s : Fin 4, ((gcd6 p : ℕ) : ℤ) ∣ antisym p r s := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [antisym, gcd6_dvd_entry p]
  have hMAM : ∀ i j : Fin 4, ((gcd6 p : ℕ) : ℤ) ∣ (Mᵀ * antisym p * M) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.dvd_sum fun s _ ↦
      dvd_mul_of_dvd_left
        (Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_right (hA r s) _) _
  intro k
  fin_cases k <;> simpa [actPlucker4, act, coords] using hMAM _ _

theorem gcd6_actPlucker4_sl4 (g : SL(4, ℤ)) (p : Fin 6 → ℤ) :
    gcd6 (actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p) = gcd6 p := by
  apply Nat.dvd_antisymm
  · have h := gcd6_dvd_actPlucker4 ((g⁻¹ : SL(4, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ)
      (actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p)
    rwa [← actPlucker4_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, actPlucker4_one] at h
  · exact gcd6_dvd_actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p

end TauTrack.Siegel.KleinQuadric
