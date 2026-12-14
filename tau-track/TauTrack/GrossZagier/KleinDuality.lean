module

public import TauTrack.GrossZagier.KleinOrbitalBocherer
public import TauTrack.GrossZagier.OrbitalBocherer37
import Mathlib.Tactic

/-!
# Duality for the orbital sums of a quaternary form of square determinant

Let `G` be a positive definite even `4 × 4` integer matrix with `det G = N²`, and let
`A = N · G⁻¹` be integral and even (an `EvenQuatGram N`). For `D < 0` put

`S_G(D) = ∑_{T ∈ reducedEvenForms D} r_G⁽²⁾(T) / #Aut⁺(T)`.

This file proves `S_G(D) = S_A(D)` for every `D < 0` (`orbitalRepSum_eq_dual`).

The proof applies `KleinOrbitalBocherer.orbitalRepSum_eq_of_kleinIso` to the Hodge star
`hodgeStar` on `Λ² ℤ⁴ = ℤ⁶`, the signed permutation exchanging complementary Plücker
coordinates. It preserves `pf` and `gcd6`, and it carries `wedge2 G` to `wedge2 A`
(`wedge2_dual`): this is Jacobi's theorem on the minors of an inverse matrix, obtained here
from `pf (act g a) = det g * pf a` by polarisation.

At level `37` the form `gramD` is the rescaled dual `gramC.A` of `gramC` in another basis
(`gramD_eq_dual_gramC`), so `OrbitalBocherer37.orbitalRepSum_gramC_eq_gramD` is an instance of
the duality (`orbitalRepSum_gramC_eq_gramD_of_dual`); `kleinIso37` is `hodgeStar` followed by
that change of basis, up to sign.
-/

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Matrix

namespace TauTrack.GrossZagier.KleinDuality

open TauTrack.Siegel
open TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.KleinOrbitalBocherer
open TauTrack.LevelThirtySeven

/-! ## The Hodge star on `ℤ⁶` -/

/-- The Hodge star on `Λ² ℤ⁴ = ℤ⁶`: it exchanges complementary Plücker coordinates,
`(p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃) ↦ (p₂₃, −p₁₃, p₁₂, p₀₃, −p₀₂, p₀₁)`. -/
def hodgeStar : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun p := ![p 5, -p 4, p 3, p 2, -p 1, p 0]
  invFun q := ![q 5, -q 4, q 3, q 2, -q 1, q 0]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv q := by ext k; fin_cases k <;> simp

/-- The Hodge star is an involution. -/
theorem hodgeStar_hodgeStar (p : Fin 6 → ℤ) : hodgeStar (hodgeStar p) = p :=
  hodgeStar.left_inv p

/-- The Hodge star preserves the Pfaffian. -/
theorem pf_hodgeStar (p : Fin 6 → ℤ) : pf (hodgeStar p) = pf p := by
  simp only [pf, hodgeStar, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The Hodge star preserves the content `gcd6`. -/
theorem gcd6_hodgeStar (p : Fin 6 → ℤ) : gcd6 (hodgeStar p) = gcd6 p := by
  apply Nat.dvd_antisymm
  · rw [dvd_gcd6_iff]
    intro i
    have h0 := gcd6_dvd_entry (hodgeStar p) 0
    have h1 := gcd6_dvd_entry (hodgeStar p) 1
    have h2 := gcd6_dvd_entry (hodgeStar p) 2
    have h3 := gcd6_dvd_entry (hodgeStar p) 3
    have h4 := gcd6_dvd_entry (hodgeStar p) 4
    have h5 := gcd6_dvd_entry (hodgeStar p) 5
    simp only [hodgeStar, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, dvd_neg] at h0 h1 h2 h3 h4 h5
    fin_cases i
    exacts [h5, h4, h3, h2, h1, h0]
  · rw [dvd_gcd6_iff]
    intro i
    fin_cases i <;>
      simp [hodgeStar, gcd6_dvd_entry p]

/-- The polar form of the Pfaffian is the pairing against the Hodge star. -/
theorem pfPair_eq_dotProduct_hodgeStar (a x : Fin 6 → ℤ) :
    pfPair a x = dotProduct (hodgeStar a) x := by
  simp only [pfPair, hodgeStar, Equiv.coe_fn_mk, dotProduct, Fin.sum_univ_six, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## Jacobi's theorem on complementary minors, in polar form -/

/-- **`pfPair (g a gᵀ) (g b gᵀ) = det g · pfPair a b`**, the polarisation of `pf_act`. -/
theorem pfPair_act (g : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 6 → ℤ) :
    pfPair (act g a) (act g b) = g.det * pfPair a b := by
  have h := pf_act g (a + b)
  have ha := pf_act g a
  have hb := pf_act g b
  rw [act_add, pf_add, pf_add] at h
  linear_combination h - ha - hb

/-- A scalar matrix `n · 1` acts on `Λ²` by `n²`. -/
theorem act_diagonal_const (n : ℤ) (p : Fin 6 → ℤ) :
    act (Matrix.diagonal fun _ ↦ n) p = fun k ↦ n ^ 2 * p k := by
  ext k
  fin_cases k <;>
    simp [KleinQuadric.act, coords, antisym, Matrix.diagonal_transpose, Matrix.diagonal_mul,
      Matrix.mul_diagonal] <;>
    ring

/-- **`Λ²(N · G⁻¹) = ⋆ (Λ² G) ⋆` when `det G = N²`**, as an identity of quadratic forms: if
`A * G = N` and `det A = N²` with `N ≠ 0`, the Hodge star carries `wedge2 G` to `wedge2 A`. -/
theorem wedge2_dual (G A : Matrix (Fin 4) (Fin 4) ℤ) {N : ℤ} (hN : N ≠ 0)
    (hAG : A * G = Matrix.diagonal fun _ ↦ N) (hdetA : A.det = N ^ 2) (p : Fin 6 → ℤ) :
    dotProduct (hodgeStar p) ((wedge2 A).mulVec (hodgeStar p)) =
      dotProduct p ((wedge2 G).mulVec p) := by
  have h := pfPair_act A (act G p) (hodgeStar p)
  rw [← KleinQuadric.act_mul, hAG, act_diagonal_const, hdetA, pfPair_comm (act G p),
    pfPair_eq_dotProduct_hodgeStar (hodgeStar p), hodgeStar_hodgeStar, act_eq, act_eq] at h
  have hl : pfPair (fun k ↦ N ^ 2 * p k) ((wedge2 A).mulVec (hodgeStar p)) =
      N ^ 2 * dotProduct (hodgeStar p) ((wedge2 A).mulVec (hodgeStar p)) := by
    rw [← pfPair_eq_dotProduct_hodgeStar]
    simp only [pfPair]
    ring
  rw [hl] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hN) h

/-! ## The dual of an `EvenQuatGram` -/

section Dual

variable {N : ℕ} (c : EvenQuatGram N)

private theorem diagonal_const_eq_smul (n : ℤ) :
    (Matrix.diagonal fun _ : Fin 4 ↦ n) = n • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  simp [Matrix.diagonal, Matrix.one_apply]

/-- `A * G = N`: the scaled inverse is also a left inverse. -/
theorem A_mul_G (hN : 0 < N) : c.A * c.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ((N : ℤ) ^ 2) • c.A = (N : ℤ) • c.G.adjugate := by
    have h := congrArg (fun M ↦ c.G.adjugate * M) c.mul
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, c.det, diagonal_const_eq_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  have h2 : (N : ℤ) • c.A = c.G.adjugate := by
    apply smul_right_injective _ hN'
    change (N : ℤ) • ((N : ℤ) • c.A) = (N : ℤ) • c.G.adjugate
    rw [smul_smul, ← pow_two]
    exact h1
  have h3 : (N : ℤ) • (c.A * c.G) = (N : ℤ) • ((N : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
    rw [← Matrix.smul_mul, h2, Matrix.adjugate_mul, c.det, pow_two, mul_smul]
  rw [diagonal_const_eq_smul]
  exact smul_right_injective _ hN' h3

/-- The scaled inverse `A = N · G⁻¹` is symmetric. -/
theorem A_isSymm (hN : 0 < N) : c.A.IsSymm := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : c.Aᵀ * c.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
    have h := congrArg Matrix.transpose c.mul
    rwa [Matrix.transpose_mul, c.symm.eq, Matrix.diagonal_transpose] at h
  have h2 : c.Aᵀ * (c.G * c.A) = c.A * (c.G * c.A) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, A_mul_G c hN]
  rw [c.mul, diagonal_const_eq_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at h2
  exact smul_right_injective _ hN' h2

/-- `det A = N²`. -/
theorem det_A (hN : 0 < N) : c.A.det = (N : ℤ) ^ 2 := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := congrArg Matrix.det c.mul
  rw [Matrix.det_mul, c.det, Matrix.det_diagonal, Fin.prod_univ_four] at h
  have h' : (N : ℤ) ^ 2 * c.A.det = (N : ℤ) ^ 2 * (N : ℤ) ^ 2 := by rw [h]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hN') h'

private theorem sum_eq_dotProduct (M : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℚ) :
    ∑ i, x i * ∑ j, ((M i j : ℤ) : ℚ) * x j =
      dotProduct x ((M.map (Int.castRingHom ℚ)).mulVec x) := by
  simp [dotProduct, Matrix.mulVec]

/-- The scaled inverse `A = N · G⁻¹` is positive definite. -/
theorem A_pos (hN : 0 < N) (v : Fin 4 → ℚ) (hv : v ≠ 0) :
    0 < ∑ i, v i * ∑ j, ((c.A i j : ℤ) : ℚ) * v j := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  set Gq : Matrix (Fin 4) (Fin 4) ℚ := c.G.map (Int.castRingHom ℚ) with hGq
  set Aq : Matrix (Fin 4) (Fin 4) ℚ := c.A.map (Int.castRingHom ℚ) with hAq
  have hGA : Gq * Aq = (N : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [hGq, hAq, ← Matrix.map_mul, c.mul]
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  have hw : Aq.mulVec v ≠ 0 := by
    intro h0
    have h1 : Gq.mulVec (Aq.mulVec v) = (N : ℚ) • v := by
      rw [Matrix.mulVec_mulVec, hGA, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact hv ((smul_eq_zero.mp h1.symm).resolve_left hNq.ne')
  have hpos := c.pos (Aq.mulVec v) hw
  rw [sum_eq_dotProduct, ← hGq, Matrix.mulVec_mulVec, hGA, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm] at hpos
  rw [sum_eq_dotProduct, ← hAq]
  exact (mul_pos_iff_of_pos_left hNq).mp hpos

end Dual

/-! ## The duality -/

/-- **Duality of the orbital sums.** For an even positive definite quaternary Gram matrix `G` of
determinant `N²` with even scaled inverse `A = N · G⁻¹`, the class-weighted genus-2
representation sums of `G` and of `A` over the reduced even binary forms of discriminant `D`
agree for every `D < 0`. -/
theorem orbitalRepSum_eq_dual {N : ℕ} (hN : 0 < N) (c : EvenQuatGram N) {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 c.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 c.A T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalRepSum_eq_of_kleinIso c.symm c.even hN c.mul c.pos
    (A_isSymm c hN) c.evenA hN (A_mul_G c hN) (A_pos c hN)
    hodgeStar pf_hodgeStar gcd6_hodgeStar
    (wedge2_dual c.G c.A (by exact_mod_cast hN.ne') (A_mul_G c hN) (det_A c hN)) hD

/-! ## Change of basis -/

private theorem dotProduct_basisChange (G h : Matrix (Fin 4) (Fin 4) ℤ) (x y : Fin 4 → ℤ) :
    dotProduct x ((hᵀ * G * h).mulVec y) = dotProduct (h.mulVec x) (G.mulVec (h.mulVec y)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- **Change of basis**: `r⁽²⁾` of `hᵀ G h` and of `G` agree when `h` is invertible over `ℤ`. -/
theorem quatRep2_basisChange (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ)
    {h h' : Matrix (Fin 4) (Fin 4) ℤ} (hh : h * h' = 1) (hh' : h' * h = 1) :
    quatRep2 (hᵀ * G * h) T = quatRep2 G T := by
  unfold quatRep2
  refine Set.ncard_congr (fun X _ i ↦ h.mulVec (X i)) ?_ ?_ ?_
  · intro X hX i j
    rw [← hX i j, dotProduct_basisChange]
  · intro X Y _ _ hXY
    funext i
    have h1 := congrArg (fun Z : Fin 2 → Fin 4 → ℤ ↦ h'.mulVec (Z i)) hXY
    simpa [Matrix.mulVec_mulVec, hh'] using h1
  · intro Y hY
    refine ⟨fun i ↦ h'.mulVec (Y i), ?_, ?_⟩
    · intro i j
      rw [dotProduct_basisChange]
      simpa [Matrix.mulVec_mulVec, hh] using hY i j
    · funext i
      simp [Matrix.mulVec_mulVec, hh]

/-- **Duality up to a change of basis.** If `G₂ = hᵀ · (N · G₁⁻¹) · h` with `h` invertible over
`ℤ`, the class-weighted genus-2 representation sums of `G₁` and `G₂` agree for every `D < 0`. -/
theorem orbitalRepSum_eq_of_dual_basisChange {N : ℕ} (hN : 0 < N) (c : EvenQuatGram N)
    {G₂ h h' : Matrix (Fin 4) (Fin 4) ℤ} (hh : h * h' = 1) (hh' : h' * h = 1)
    (hG₂ : G₂ = hᵀ * c.A * h) {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 c.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 G₂ T : ℚ) / (autSL2Card T : ℚ) := by
  rw [orbitalRepSum_eq_dual hN c hD]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hG₂, quatRep2_basisChange c.A T hh hh']

/-! ## Level `37` -/

/-- The signed permutation matrix carrying the rescaled dual of `gramC` to `gramD`. -/
def dualBasis37 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -1; 0, 0, -1, 0; -1, 0, 0, 0; 0, 1, 0, 0]

/-- **`gramD` is the rescaled dual of `gramC`**: `G_D = hᵀ · (37 · G_C⁻¹) · h` with
`h = dualBasis37`. -/
theorem gramD_eq_dual_gramC : gramD.G = dualBasis37ᵀ * gramC.A * dualBasis37 := by
  decide

/-- The identity `orbitalRepSum_gramC_eq_gramD` of `OrbitalBocherer37`, as an instance of the
duality. -/
theorem orbitalRepSum_gramC_eq_gramD_of_dual {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 gramC.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 gramD.G T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalRepSum_eq_of_dual_basisChange (by decide) gramC
    (h := dualBasis37) (h' := dualBasis37ᵀ) (by decide) (by decide) gramD_eq_dual_gramC hD

end TauTrack.GrossZagier.KleinDuality
