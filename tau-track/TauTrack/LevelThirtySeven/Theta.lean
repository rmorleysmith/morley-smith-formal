module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.D4
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Four lattices of rank 4 and level 37, and their theta series on `Γ₀(37)`

No eta quotient of weight 2 lives on `Γ₀(37)` (S51 stage 14, by `scripts/numerics/eta_span.py`). The forms of level 37 come from
theta series instead. The first lattice is the maximal order of the quaternion algebra
`(−2, −37)` over `ℚ` (ramified at 37 and at infinity) with twice its reduced norm; the other three
are its neighbours at 2 (Kneser), found by `scripts/numerics/genus37.py`. Each has determinant
`37²` and level 37.

* `Gram37`: a symmetric even integer matrix `G` of size 4 with `G·A = 37`, `A` integral with even
  diagonal, `det G = 37²`, and `G` positive definite.
* `Gram37.lattice`: the lattice `ℤ⁴ ⊂ ℚ⁴` with this form. It is even, positive definite, and of
  level exactly 37 (`Gram37.level_lattice`).
* `Gram37.thetaForm : ModularForm (Γ₀(37)) 2`: its theta series, from TauCeti's general-level
  theorem `ZLattice.thetaFormGamma0`; the nebentypus is trivial because the discriminant `37²` is
  a square.
* `Gram37.qExpansion_thetaForm_coeff`: the `m`-th coefficient is the number of lattice vectors
  with `Q = 2m`.
* `gramA`, `gramB`, `gramC`, `gramD`: the four lattices. Positivity is by completing the square
  (`pos_of_squares`); for `gramA`,
  `Q = 2(a + c/2 + d/2)² + 4(b − c/4 − d/2)² + (37/4)c² + (37/2)d²`.
* `form37a = (θ_C − θ_D)/2` and `form37b = (θ_A − θ_B)/2`: two modular forms of weight 2 on
  `Γ₀(37)` with constant term 0 (`qExpansion_form37a_coeff`, `qExpansion_form37a_coeff_zero`).

S52 step 3(a) (`docs/batches/S52-progress.md`, CS-L37).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.LevelThirtySeven

open TauCeti.IntegralLattice

/-- A sum of four squares in triangular form is positive away from 0. -/
theorem pos_of_squares (x : Fin 4 → ℚ) (hx : x ≠ 0) {d0 d1 d2 d3 : ℚ} (h0 : 0 < d0) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) (l01 l02 l03 l12 l13 l23 : ℚ) :
    0 < d0 * (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3) ^ 2 +
      d1 * (x 1 + l12 * x 2 + l13 * x 3) ^ 2 + d2 * (x 2 + l23 * x 3) ^ 2 + d3 * x 3 ^ 2 := by
  have e0 := mul_nonneg h0.le (sq_nonneg (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3))
  have e1 := mul_nonneg h1.le (sq_nonneg (x 1 + l12 * x 2 + l13 * x 3))
  have e2 := mul_nonneg h2.le (sq_nonneg (x 2 + l23 * x 3))
  have e3 := mul_nonneg h3.le (sq_nonneg (x 3))
  by_contra hle
  have z3 : d3 * x 3 ^ 2 = 0 := by linarith
  have z2 : d2 * (x 2 + l23 * x 3) ^ 2 = 0 := by linarith
  have z1 : d1 * (x 1 + l12 * x 2 + l13 * x 3) ^ 2 = 0 := by linarith
  have z0 : d0 * (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3) ^ 2 = 0 := by linarith
  have x3 : x 3 = 0 := by simpa [h3.ne'] using z3
  have x2 : x 2 = 0 := by
    rw [x3] at z2
    simpa [h2.ne'] using z2
  have x1 : x 1 = 0 := by
    rw [x2, x3] at z1
    simpa [h1.ne'] using z1
  have x0 : x 0 = 0 := by
    rw [x1, x2, x3] at z0
    simpa [h0.ne'] using z0
  apply hx
  ext i
  fin_cases i <;> simp [x0, x1, x2, x3]

/-- The data of an even positive definite quaternary form of determinant `37²` and level
dividing 37: a Gram matrix `G` and the integral matrix `A = 37·G⁻¹` with even diagonal. -/
structure Gram37 where
  /-- The Gram matrix. -/
  G : Matrix (Fin 4) (Fin 4) ℤ
  /-- `37·G⁻¹`. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.IsSymm
  even : ∀ i, Even (G i i)
  evenA : ∀ i, Even (A i i)
  mul : G * A = Matrix.diagonal fun _ ↦ 37
  det : G.det = 1369
  pos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j

namespace Gram37

variable (c : Gram37)

/-- The lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `c.G`. -/
noncomputable def lattice : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm

theorem isEven_lattice : c.lattice.IsEven :=
  (isEven_ofGramMatrix_iff _ _ _).mpr c.even

theorem isPosDef_lattice : c.lattice.IsPosDef := by
  rw [isPosDef_iff]
  intro x hx
  rw [lattice, form_ofGramMatrix_basisFun_apply]
  exact c.pos x hx

theorem determinant_lattice : c.lattice.determinant = 1369 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

instance : c.lattice.IsNondegenerate :=
  ⟨(c.lattice.determinant_ne_zero_iff).mp (by rw [determinant_lattice]; norm_num)⟩

/-- The level divides 37: `37·G⁻¹` is integral with even diagonal. -/
theorem level_lattice_dvd : c.lattice.level ∣ 37 := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) 37).mpr ?_
  · exact_mod_cast h
  refine ⟨c.A, c.evenA, ?_⟩
  have hG : c.lattice.gramMatrix (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) = c.G :=
    gramMatrix_ofGramMatrix _ _ _
  rw [hG]
  have hmul : c.G.map (Int.cast : ℤ → ℚ) * ((1 / 37 : ℚ) • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> norm_num
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  norm_num

/-- **The level is 37.** It divides 37, and it is not 1 because the lattice is not unimodular. -/
theorem level_lattice : c.lattice.level = 37 := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp c.level_lattice_dvd with h | h
  · exfalso
    have hu := (c.lattice.level_eq_one_iff.mp h).2
    have hc := (c.lattice.isUnimodular_iff_natCard_discriminantGroup_eq_one).mp hu
    rw [c.lattice.natCard_discriminantGroup, discriminant_def, determinant_lattice] at hc
    norm_num at hc
  · exact h

theorem finrank_lattice : finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

/-- The signed discriminant of the real model is `37²`. -/
theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef_lattice) = 1369 := by
  rw [signedDiscr_realModel, finrank_lattice, determinant_lattice]
  norm_num

/-- The nebentypus is trivial: the discriminant `37²` is a square. -/
theorem nebentypus_realModel_lattice :
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice).nebentypus ℂ
      ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨37, by rw [signedDiscr_realModel_lattice]; norm_num⟩

/-- **The theta series of the lattice as a modular form of weight 2 on `Γ₀(37)`.** -/
noncomputable def thetaForm : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  (ZLattice.thetaFormGamma0
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice)
    (k := 2) (by simp [finrank_carrier])
    c.nebentypus_realModel_lattice).mcast rfl
    (by rw [level_realModel, level_lattice])

theorem coe_thetaForm :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  funext z
  unfold thetaForm
  exact (ModularForm.mcast_apply _ _ _ z).trans (congrFun (ZLattice.coe_thetaFormGamma0 _ _ _) z)

/-- **The coefficients are representation numbers**: the `m`-th coefficient of the `q`-expansion
is the number of vectors of the lattice with `Q = 2m`. -/
theorem qExpansion_thetaForm_coeff (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) := by
  rw [coe_thetaForm]
  exact c.isEven_lattice.qExpansion_thetaSeries_realModel_coeff c.isPosDef_lattice m

/-- Only the zero vector has `Q = 0`. -/
theorem representationNumber_lattice_zero : c.lattice.representationNumber 0 = 1 := by
  rw [representationNumber_def]
  have h : c.lattice.vectorsOfNorm 0 = {0} := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have hne' : (x : Fin 4 → ℚ) ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      have hp := c.isPosDef_lattice
      rw [isPosDef_iff] at hp
      have := hp x hne'
      rw [norm_apply] at hx
      linarith
    · rintro rfl
      simp
  rw [h, Set.ncard_singleton]

/-- Half the difference of two of the theta series. -/
noncomputable def halfDiff (d : Gram37) : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (c.thetaForm - d.thetaForm)

/-- The coefficients of half the difference of two theta series. -/
theorem qExpansion_halfDiff_coeff (d : Gram37) (m : ℕ) :
    (qExpansion 1 (c.halfDiff d)).coeff m =
      ((c.lattice.representationNumber (2 * m) : ℂ) - d.lattice.representationNumber (2 * m)) / 2 := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map 37
  have hc := ModularFormClass.analyticAt_cuspFunction_zero c.thetaForm one_pos h1
  have hd := ModularFormClass.analyticAt_cuspFunction_zero d.thetaForm one_pos h1
  have hs := ModularFormClass.analyticAt_cuspFunction_zero (c.thetaForm - d.thetaForm) one_pos h1
  have e : ⇑(c.halfDiff d) = (1 / 2 : ℂ) • (⇑c.thetaForm - ⇑d.thetaForm) := rfl
  rw [FunLike.coe_sub] at hs
  rw [e, qExpansion_smul hs, qExpansion_sub hc hd, PowerSeries.coeff_smul, map_sub,
    qExpansion_thetaForm_coeff, qExpansion_thetaForm_coeff, smul_eq_mul]
  ring

/-- The constant term of half the difference is 0. -/
theorem qExpansion_halfDiff_coeff_zero (d : Gram37) :
    (qExpansion 1 (c.halfDiff d)).coeff 0 = 0 := by
  rw [qExpansion_halfDiff_coeff]
  simp [representationNumber_lattice_zero]

end Gram37

/-- The maximal order of the quaternion algebra `(−2, −37)` with twice its reduced norm. -/
def gramA : Gram37 where
  G := !![2, 0, 1, 1; 0, 4, -1, -2; 1, -1, 10, 1; 1, -2, 1, 20]
  A := !![20, -1, -2, -1; -1, 10, 1, 1; -2, 1, 4, 0; -1, 1, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 4) (d2 := 37 / 4) (d3 := 37 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (1 / 2) (1 / 2) (-1 / 4) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The second lattice of the genus (no vector with `Q = 2`). -/
def gramB : Gram37 where
  G := !![4, 1, -1, -1; 1, 6, -3, 2; -1, -3, 8, 4; -1, 2, 4, 14]
  A := !![10, -2, 0, 1; -2, 10, 5, -3; 0, 5, 8, -3; 1, -3, -3, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 23 / 4) (d2 := 148 / 23)
      (d3 := 37 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 4) (-1 / 4) (-1 / 4) (-11 / 23) (9 / 23) (3 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The third lattice of the genus (two vectors with `Q = 2`). -/
def gramC : Gram37 where
  G := !![2, 1, 0, 1; 1, 8, 1, 4; 0, 1, 10, -2; 1, 4, -2, 12]
  A := !![20, -2, 0, -1; -2, 6, -1, -2; 0, -1, 4, 1; -1, -2, 1, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 15 / 2) (d2 := 148 / 15)
      (d3 := 37 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (1 / 2) (2 / 15) (7 / 15) (-1 / 4)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The fourth lattice of the genus (no vector with `Q = 2`). -/
def gramD : Gram37 where
  G := !![4, -1, -1, 0; -1, 4, 2, 1; -1, 2, 6, -2; 0, 1, -2, 20]
  A := !![10, 2, 1, 0; 2, 12, -4, -1; 1, -4, 8, 1; 0, -1, 1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 15 / 4) (d2 := 74 / 15)
      (d3 := 37 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 4) (-1 / 4) 0 (7 / 15) (4 / 15) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- **The candidate for the rank-1 form of level 37**: `(θ_C − θ_D)/2`, a modular form of weight 2
on `Γ₀(37)` whose `q`-expansion begins `q − 2q² − 3q³ + 2q⁴ − 2q⁵ + …`
(`scripts/numerics/genus37.py`). -/
noncomputable def form37a : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramC.halfDiff gramD

/-- **The candidate for the rank-0 form of level 37**: `(θ_A − θ_B)/2`, with `q`-expansion
beginning `q + q³ − 2q⁴ − q⁷ + …`. -/
noncomputable def form37b : ModularForm ((Gamma0 37).map (mapGL ℝ)) 2 := gramA.halfDiff gramB

/-- The coefficients of `form37a` are half-differences of representation numbers. -/
theorem qExpansion_form37a_coeff (m : ℕ) :
    (qExpansion 1 form37a).coeff m =
      ((gramC.lattice.representationNumber (2 * m) : ℂ) -
        gramD.lattice.representationNumber (2 * m)) / 2 :=
  gramC.qExpansion_halfDiff_coeff gramD m

theorem qExpansion_form37a_coeff_zero : (qExpansion 1 form37a).coeff 0 = 0 :=
  gramC.qExpansion_halfDiff_coeff_zero gramD

theorem qExpansion_form37b_coeff (m : ℕ) :
    (qExpansion 1 form37b).coeff m =
      ((gramA.lattice.representationNumber (2 * m) : ℂ) -
        gramB.lattice.representationNumber (2 * m)) / 2 :=
  gramA.qExpansion_halfDiff_coeff gramB m

theorem qExpansion_form37b_coeff_zero : (qExpansion 1 form37b).coeff 0 = 0 :=
  gramA.qExpansion_halfDiff_coeff_zero gramB

end TauTrack.LevelThirtySeven
