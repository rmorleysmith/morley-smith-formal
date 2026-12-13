module

public import TauTrack.Siegel.LatticeCholesky
public import TauTrack.Siegel.ThetaOrthogonal
public import TauTrack.Siegel.SiegelPhiTower
public import TauTrack.Siegel.FourierUnique
public import TauTrack.GrossZagier.QuaternionBrandtSystem
public import Mathlib.Tactic

/-!
# S87 Bridge 3b: Quaternary Euclidean Lattices, All-Genera Yoshida Lifts, and Genus-2 Birth

This module builds the analytic Siegel-tower half of S87 Bridge 3 at levels `11`, `32`, and `37`:

1. **Rank-4 Rational-Cholesky Euclidean Lattice Engine (`PosDefEvenQuaternary`,
   `evenQuaternaryLattice`)**:
   Embeds any symmetric even `4 × 4` integer Gram matrix `G = Uᵀ · diag(d) · U` (`d_k > 0` in `ℚ`,
   `U` unit upper-triangular over `ℚ`) as a full even `ℤ`-lattice in `EuclideanSpace ℝ (Fin 4)`,
   providing coordinate `ℤ`-linear equivalence `quatCoordEquiv`, metaplectic even-rank triviality
   (`gaussSign = 4 : ZMod 8`, `weilRep (s⁴) = 1`), all-genera Gram representation numbers,
   Fourier `HasSum` expansions, Fricke / Poisson inversion, Cauchy–Schwarz box bounds for genus-2
   shell counting, and instantiations for all ten quaternary quaternion lattices at levels
   `11` (`gram1, gram2, gram12`), `32` (`gramR1, gramR2, gramI12`), and `37` (`gramA..gramD`).

2. **All-Genera Saito–Kurokawa–Yoshida Lifts at Levels `11` and `32` (`yoshidaCusp11`,
   `yoshidaCusp32`)**:
   Proves exact genus-0 and genus-1 vanishing, compatibility with Siegel's `Φ` operator (`pinch`
   degeneration `n ⊕ Fin 1 → n` and `Fin 1 ⊕ Fin 1 → 0`), and non-vanishing in genus 2
   (`a(!![2, 1; 1, 2]) = -2` at level `11`; `a(!![2, 1; 1, 2]) = +2` at level `32`), establishing
   exact genus of birth `= 2` inside `ker Φ`.

3. **Level-`37` `3 × 3` Yoshida Bilinear Table and the `37b1` vs `37a1` Tower Dichotomy**:
   Decomposes `yoshidaLift37` on the Brandt eigenbasis `(e₁, e_a, e_b)` across all genera:
   vanishing of `(1, 37a1)` and `(37a1, 37b1)`, genus-2 birth in `ker Φ` of `yoshidaCusp37b`
   (`a(!![2, 0; 0, 4]) = +2`), non-zero interior genus-2 Fourier support of `yoshidaDiag37a`
   (`a(!![2, 1; 1, 8]) = +2`) projecting under `Φ` to `cusp37a`, and permanent all-genera
   vanishing of `37a1` in the trace-zero ternary Siegel tower via `siegelTheta_map_isometry`.
-/

@[expose] public section

open Matrix Complex Filter Topology Module
open UpperHalfPlane hiding I
open scoped Real RealInnerProductSpace MatrixGroups BigOperators

namespace TauTrack.GrossZagier.YoshidaGenusTwo

open TauCeti FiniteQuadraticModule TauCeti.IntegralLattice
open TauTrack.GrossZagier
open TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols

/-! ## Section 1: General Rank-4 Even Euclidean Lattice Engine

The rank-4 and rank-3 rational-Cholesky Euclidean lattice engines live in
`TauTrack.Siegel.LatticeCholesky` and are re-exported here for backwards compatibility. -/

export TauTrack.Siegel (PosDefEvenQuaternary upperUnit4 choleskyD choleskyU
  quatCholeskyVec inner_quatCholeskyVec linearIndependent_quatCholeskyVec quatCholeskyBasis
  evenQuaternaryLattice quatLatticeLinearMap quatLatticeLinearMap_injective
  range_quatLatticeLinearMap quatCoordEquiv coe_quatCoordEquiv inner_quatCoordEquiv
  inner_quatCoordEquiv_eq_dotProduct isEven_evenQuaternaryLattice
  instDiscreteTopologyEvenQuaternaryLattice instIsZLatticeEvenQuaternaryLattice
  repNumber_evenQuaternaryLattice hasSum_siegelTheta_evenQuaternaryLattice
  summable_norm_fourier_evenQuaternaryLattice covolume_evenQuaternaryLattice
  siegelTheta_fricke_evenQuaternaryLattice siegelTheta_m1_eq_thetaSeries_realModel
  coord_sq_le_of_mul_diag
  PosDefTernary ternaryCholeskyVec inner_ternaryCholeskyVec ternaryLatticeVec
  norm_sq_ternaryLatticeVec_dotProduct evenTernaryLattice ternaryLatticeVec_mem
  mem_evenTernaryLattice_iff isEven_evenTernaryLattice instDiscreteTopologyEvenTernaryLattice
  linearIndependent_ternaryCholeskyVec ternaryCholeskyBasis ternaryLatticeVec_injective
  ternaryLatticeEquiv instIsZLatticeEvenTernaryLattice representationNumber_evenTernaryLattice)

/-- `dotProduct x (G.mulVec x)` agrees with `TauTrack.LevelThirtySeven.qf G`. -/
theorem dotProduct_mulVec_eq_qf (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    dotProduct x (G.mulVec x) = qf G (x 0) (x 1) (x 2) (x 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, qf]
  ring

/-! ### Instantiations for All Ten Quaternary Lattices at Levels `11`, `32`, and `37` -/

instance instPosDefGram1 : PosDefEvenQuaternary gram1.G := gram1.posDefEvenQuaternary
instance instPosDefGram2 : PosDefEvenQuaternary gram2.G := gram2.posDefEvenQuaternary
instance instPosDefGram12 : PosDefEvenQuaternary gram12.G := gram12.posDefEvenQuaternary
instance instPosDefGramR1 : PosDefEvenQuaternary gramR1.G := gramR1.posDefEvenQuaternary
instance instPosDefGramR2 : PosDefEvenQuaternary gramR2.G := gramR2.posDefEvenQuaternary
instance instPosDefGramI12 : PosDefEvenQuaternary gramI12.G := gramI12.posDefEvenQuaternary
instance instPosDefGramA : PosDefEvenQuaternary gramA.G := gramA.posDefEvenQuaternary
instance instPosDefGramB : PosDefEvenQuaternary gramB.G := gramB.posDefEvenQuaternary
instance instPosDefGramC : PosDefEvenQuaternary gramC.G := gramC.posDefEvenQuaternary
instance instPosDefGramD : PosDefEvenQuaternary gramD.G := gramD.posDefEvenQuaternary

/-- Level-`11` Euclidean lattices `O₁`, `O₂`, `I₁₂` in `ℝ⁴`. -/
noncomputable abbrev quatLattice11_1 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gram1.G

noncomputable abbrev quatLattice11_2 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gram2.G

noncomputable abbrev quatLattice11_12 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gram12.G

/-- Level-`32` Euclidean lattices `R₁`, `R₂`, `I₁₂` in `ℝ⁴`. -/
noncomputable abbrev quatLattice32_R1 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramR1.G

noncomputable abbrev quatLattice32_R2 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramR2.G

noncomputable abbrev quatLattice32_I12 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramI12.G

/-- Level-`37` Euclidean lattices `A` (`R₁`), `B` (`I₁₂, I₁₃`), `C` (`R₂, R₃`), `D` (`I₂₃`)
in `ℝ⁴`. -/
noncomputable abbrev quatLattice37_A : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramA.G

noncomputable abbrev quatLattice37_B : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramB.G

noncomputable abbrev quatLattice37_C : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramC.G

noncomputable abbrev quatLattice37_D : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  evenQuaternaryLattice gramD.G

/-- Genus-1 agreement of all ten Euclidean quaternary lattices with their `Γ₀(N)` modular theta
forms (`N = 11, 32, 37`). -/
theorem siegelTheta_quatLattice11_1_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice11_1 (Siegel.DegreeOne.m1 (τ : ℂ)) = gram1.thetaForm τ :=
  gram1.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice11_2_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice11_2 (Siegel.DegreeOne.m1 (τ : ℂ)) = gram2.thetaForm τ :=
  gram2.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice11_12_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice11_12 (Siegel.DegreeOne.m1 (τ : ℂ)) = gram12.thetaForm τ :=
  gram12.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice32_R1_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_R1 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramR1.thetaForm τ :=
  gramR1.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice32_R2_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_R2 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramR2.thetaForm τ :=
  gramR2.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice32_I12_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_I12 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramI12.thetaForm τ :=
  gramI12.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice37_A_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_A (Siegel.DegreeOne.m1 (τ : ℂ)) = gramA.thetaForm τ :=
  gramA.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice37_B_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_B (Siegel.DegreeOne.m1 (τ : ℂ)) = gramB.thetaForm τ :=
  gramB.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice37_C_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_C (Siegel.DegreeOne.m1 (τ : ℂ)) = gramC.thetaForm τ :=
  gramC.siegelTheta_m1_eq_thetaForm τ

theorem siegelTheta_quatLattice37_D_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_D (Siegel.DegreeOne.m1 (τ : ℂ)) = gramD.thetaForm τ :=
  gramD.siegelTheta_m1_eq_thetaForm τ

/-! ## Section 1B: Siegel Tower Utilities, Fourier Uniqueness, and Genus-2 Box Shell Counter -/

section SiegelTowerHelpers

/-- In genus 0 (`[IsEmpty n]`), `siegelTheta L Z = 1` for every lattice `L`. -/
theorem siegelTheta_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (Z : Matrix n n ℂ) :
    Siegel.siegelTheta L Z = 1 := by
  have huniv : (Finset.univ : Finset (n → L)) = {0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact isEmptyElim i
  rw [Siegel.siegelTheta, tsum_fintype, huniv, Finset.sum_singleton, Siegel.thetaTerm]
  have htr : (Siegel.cx (Siegel.gramL (0 : n → L)) * Z).trace = 0 := by
    simp [Matrix.trace]
  rw [htr, mul_zero, Complex.exp_zero]

/-- Reindexing the matrix argument along an equivalence `e : m ≃ n` preserves `siegelTheta`. -/
theorem siegelTheta_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (e : m ≃ n) (Z : Matrix n n ℂ) :
    Siegel.siegelTheta L (Z.submatrix e e) = Siegel.siegelTheta L Z := by
  let pe : (n → L) ≃ (m → L) := Equiv.piCongrLeft' (fun _ ↦ L) e.symm
  unfold Siegel.siegelTheta
  rw [← pe.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hpe : ∀ i : m, pe x i = x (e i) := fun i ↦ by
    simp [pe, Equiv.piCongrLeft'_apply]
  rw [Siegel.thetaTerm, Siegel.thetaTerm]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Siegel.cx, Matrix.map_apply,
    Siegel.gramL_apply, Matrix.submatrix_apply, hpe]
  calc
    (∑ i : m, ∑ j : m, (⟪(x (e i) : E), (x (e j) : E)⟫ : ℂ) * Z (e j) (e i))
      = ∑ i : m, ∑ j : n, (⟪(x (e i) : E), (x j : E)⟫ : ℂ) * Z j (e i) :=
        Finset.sum_congr rfl fun i _ ↦
          e.sum_comp (fun j : n ↦ (⟪(x (e i) : E), (x j : E)⟫ : ℂ) * Z j (e i))
    _ = ∑ i : n, ∑ j : n, (⟪(x i : E), (x j : E)⟫ : ℂ) * Z j i :=
        e.sum_comp (fun i : n ↦ ∑ j : n, (⟪(x i : E), (x j : E)⟫ : ℂ) * Z j i)

/-- Reindexing along `e : m ≃ n` preserves `Siegel.IsSiegel`. -/
theorem isSiegel_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {Z : Matrix n n ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.IsSiegel (Z.submatrix e e) := by
  refine ⟨hZ.1.submatrix e, ?_⟩
  have hmap : (Z.submatrix e e).map Complex.im = (Z.map Complex.im).submatrix e e := rfl
  rw [hmap]
  exact hZ.2.submatrix e.injective

/-- Canonical equivalence `Fin 2 ≃ Fin 1 ⊕ Fin 1`. -/
def fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
  (finSumFinEquiv (m := 1) (n := 1)).symm

/-- Siegel `Φ` pinch limit on `siegelTheta L`: `Θ_L^{(n ⊕ 1)}(pinch Z t) → Θ_L^{(n)}(Z)`. -/
theorem tendsto_siegelTheta_pinch {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ Siegel.siegelTheta L (Siegel.pinch Z t).1)
      atTop (𝓝 (Siegel.siegelTheta L Z.1)) := by
  have hsplit : ∀ t : ℝ, Siegel.siegelTheta L (Siegel.pinch Z t).1 =
      Siegel.siegelTheta L Z.1 * Siegel.siegelTheta L (Siegel.itPt (max t 1)) := fun t ↦
    Siegel.siegelTheta_fromBlocks L Z.2.2
      (Siegel.isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))).2
  simp_rw [hsplit]
  simpa using (Siegel.tendsto_siegelTheta_itPt L).const_mul (Siegel.siegelTheta L Z.1)

/-- **Fourier uniqueness on `ℍ_n` at arbitrary level**: if a symmetric-supported series
`∑_M b(M) e^{πi ⟨M, Z⟩}` converges absolutely at `Z₀ = i · 1` and sums to `0` along the real
symmetric slice `Z₀ + cx (symOf x)`, then every coefficient `b(M)` vanishes. -/
theorem eq_zero_of_hasSum_fpair_zero {n : Type*} [Fintype n] [DecidableEq n]
    {b : Matrix n n ℤ → ℂ} (hb : ∀ M, ¬ M.IsSymm → b M = 0)
    (hs : Summable fun M ↦ ‖b M * cexp (π * I * Siegel.fpair M (I • (1 : Matrix n n ℂ)))‖)
    (h : ∀ x : n × n → ℝ,
      HasSum (fun M ↦ b M * cexp (π * I * Siegel.fpair M
        (I • (1 : Matrix n n ℂ) + Siegel.cx (Siegel.symOf x)))) 0)
    (M : Matrix n n ℤ) : b M = 0 := by
  let e : Matrix n n ℤ ≃ (n × n → ℤ) := (Equiv.curry n n ℤ).symm
  have he : ∀ (A : Matrix n n ℤ) (p : n × n), e A p = A p.1 p.2 := fun _ _ ↦ rfl
  let c : (n × n → ℤ) → ℂ :=
    fun m ↦ b (e.symm m) * cexp (π * I * Siegel.fpair (e.symm m) (I • (1 : Matrix n n ℂ)))
  have hc : Summable fun m ↦ ‖c m‖ :=
    (e.symm.summable_iff
      (f := fun A ↦ ‖b A * cexp (π * I * Siegel.fpair A (I • (1 : Matrix n n ℂ)))‖)).mpr hs
  have hx : ∀ x : n × n → ℝ,
      HasSum (fun m ↦ c m * cexp (2 * π * I * ∑ p, (m p : ℂ) * x p))
        ((fun _ : n × n → ℝ ↦ (0 : ℂ)) x) := by
    intro x
    rw [← e.hasSum_iff]
    refine (h x).congr_fun fun A ↦ ?_
    simp only [Function.comp_apply, c, Equiv.symm_apply_apply, he]
    by_cases hA : A.IsSymm
    · rw [Siegel.fpair_add, Siegel.fpair_cx_symOf hA, mul_add, Complex.exp_add, ← mul_assoc]
      congr 2
      ring
    · rw [hb A hA, zero_mul, zero_mul, zero_mul]
  have k1 := mFourierCoeff_torusLift_eq_of_hasSum
    (G := fun _ : n × n → ℝ ↦ (0 : ℂ)) (fun _ _ ↦ rfl) continuous_const hc hx (e M)
  have k2 := mFourierCoeff_torusLift_eq_of_hasSum
    (G := fun _ : n × n → ℝ ↦ (0 : ℂ)) (c := fun _ ↦ 0)
    (fun _ _ ↦ rfl) continuous_const (by simp) (fun _ ↦ by simp) (e M)
  have hcm : c (e M) = 0 := k1.symm.trans k2
  simp only [c, Equiv.symm_apply_apply] at hcm
  exact (mul_eq_zero.mp hcm).resolve_right (Complex.exp_ne_zero _)

/-- Duplicate-free list of integers in `[-(b : ℤ), b]`. -/
def listZ (b : ℕ) : List ℤ :=
  List.map (fun k : ℕ ↦ (k : ℤ) - b) (List.range (2 * b + 1))

private theorem nodup_listZ (b : ℕ) : (listZ b).Nodup :=
  List.Nodup.map (f := fun k : ℕ ↦ (k : ℤ) - b) (fun _ _ h ↦ by dsimp only at h; omega)
    List.nodup_range

private theorem mem_listZ (b : ℕ) (x : ℤ) : x ∈ listZ b ↔ -(b : ℤ) ≤ x ∧ x ≤ b := by
  simp only [listZ, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · intro hx
    have hnn : 0 ≤ x + (b : ℤ) := by omega
    refine ⟨(x + (b : ℤ)).toNat, ?_, ?_⟩
    · rw [List.mem_range]
      have hlt : (x + (b : ℤ)).toNat < 2 * b + 1 := by
        zify
        rw [Int.toNat_of_nonneg hnn]
        omega
      exact hlt
    · have heq := Int.toNat_of_nonneg hnn
      omega

/-- Bilinear pairing `uᵀ G v` on `4`-tuples `ℤ × ℤ × ℤ × ℤ`. -/
def bf4 (G : Matrix (Fin 4) (Fin 4) ℤ) (u v : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (G 0 0 * v.1 + G 0 1 * v.2.1 + G 0 2 * v.2.2.1 + G 0 3 * v.2.2.2) +
  u.2.1 * (G 1 0 * v.1 + G 1 1 * v.2.1 + G 1 2 * v.2.2.1 + G 1 3 * v.2.2.2) +
  u.2.2.1 * (G 2 0 * v.1 + G 2 1 * v.2.1 + G 2 2 * v.2.2.1 + G 2 3 * v.2.2.2) +
  u.2.2.2 * (G 3 0 * v.1 + G 3 1 * v.2.1 + G 3 2 * v.2.2.1 + G 3 3 * v.2.2.2)

/-- Duplicate-free list of integer `4`-tuples in `[-b0, b0] × ⋯ × [-b3, b3]` with `qf G = m`. -/
def shellList (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (m : ℤ) :
    List (ℤ × ℤ × ℤ × ℤ) :=
  (listZ b0 ×ˢ (listZ b1 ×ˢ (listZ b2 ×ˢ listZ b3))).filter
    fun u ↦ qf G u.1 u.2.1 u.2.2.1 u.2.2.2 == m

/-- Duplicate-free list of pairs `(u, v)` representing the symmetric `2 × 2` Gram matrix
`!![t00, t01; t01, t11]`. -/
def shellPairList (G : Matrix (Fin 4) (Fin 4) ℤ)
    (b0 b1 b2 b3 c0 c1 c2 c3 : ℕ) (t00 t01 t11 : ℤ) :
    List ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)) :=
  (shellList G b0 b1 b2 b3 t00 ×ˢ shellList G c0 c1 c2 c3 t11).filter
    fun uv ↦ bf4 G uv.1 uv.2 == t01

private theorem nodup_shellList (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (m : ℤ) :
    (shellList G b0 b1 b2 b3 m).Nodup :=
  (((nodup_listZ b0).product ((nodup_listZ b1).product
    ((nodup_listZ b2).product (nodup_listZ b3)))).filter _)

private theorem nodup_shellPairList (G : Matrix (Fin 4) (Fin 4) ℤ)
    (b0 b1 b2 b3 c0 c1 c2 c3 : ℕ) (t00 t01 t11 : ℤ) :
    (shellPairList G b0 b1 b2 b3 c0 c1 c2 c3 t00 t01 t11).Nodup :=
  ((nodup_shellList G b0 b1 b2 b3 t00).product (nodup_shellList G c0 c1 c2 c3 t11)).filter _

private def tupleToVec4 (u : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ :=
  ![u.1, u.2.1, u.2.2.1, u.2.2.2]

private def vec4ToTuple (x : Fin 4 → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x 0, x 1, x 2, x 3)

private theorem tupleToVec4_vec4ToTuple (x : Fin 4 → ℤ) : tupleToVec4 (vec4ToTuple x) = x := by
  ext i; fin_cases i <;> rfl

private theorem vec4ToTuple_tupleToVec4 (u : ℤ × ℤ × ℤ × ℤ) : vec4ToTuple (tupleToVec4 u) = u := by
  rcases u with ⟨a, b, c, d⟩; rfl

/-- **Factored genus-2 box shell theorem**: for any `PosDefEvenQuaternary G` with `G * A = diag(N)`
(`N > 0`), the genus-2 representation number at `!![t00, t01; t01, t11]` equals
`(shellPairList G b0 b1 b2 b3 c0 c1 c2 c3 t00 t01 t11).length`. -/
theorem repNumber_fin2_eq_shellPairList_length
    (G A : Matrix (Fin 4) (Fin 4) ℤ) [hG : PosDefEvenQuaternary G] {N : ℕ} (hN : 0 < N)
    (hGA : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (b0 b1 b2 b3 c0 c1 c2 c3 : ℕ) {t00 t01 t11 : ℤ}
    (hb0 : t00 * A 0 0 < (N : ℤ) * ((b0 : ℤ) + 1) ^ 2)
    (hb1 : t00 * A 1 1 < (N : ℤ) * ((b1 : ℤ) + 1) ^ 2)
    (hb2 : t00 * A 2 2 < (N : ℤ) * ((b2 : ℤ) + 1) ^ 2)
    (hb3 : t00 * A 3 3 < (N : ℤ) * ((b3 : ℤ) + 1) ^ 2)
    (hc0 : t11 * A 0 0 < (N : ℤ) * ((c0 : ℤ) + 1) ^ 2)
    (hc1 : t11 * A 1 1 < (N : ℤ) * ((c1 : ℤ) + 1) ^ 2)
    (hc2 : t11 * A 2 2 < (N : ℤ) * ((c2 : ℤ) + 1) ^ 2)
    (hc3 : t11 * A 3 3 < (N : ℤ) * ((c3 : ℤ) + 1) ^ 2) :
    Siegel.repNumber (evenQuaternaryLattice G)
      ((!![t00, t01; t01, t11] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) =
      (shellPairList G b0 b1 b2 b3 c0 c1 c2 c3 t00 t01 t11).length := by
  classical
  rw [repNumber_evenQuaternaryLattice G !![t00, t01; t01, t11]]
  set L := shellPairList G b0 b1 b2 b3 c0 c1 c2 c3 t00 t01 t11
  have hbox : ∀ (x : Fin 4 → ℤ) {m : ℤ} (i : Fin 4) (b : ℕ),
      dotProduct x (G.mulVec x) = m →
      m * A i i < (N : ℤ) * ((b : ℤ) + 1) ^ 2 → -(b : ℤ) ≤ x i ∧ x i ≤ b := by
    intro x m i b hxm hmb
    have hcs := coord_sq_le_of_mul_diag G A hN hGA x i
    rw [hxm] at hcs
    have hN1 : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have hlt : (x i) ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith
    have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
    rw [abs_lt] at habs
    omega
  have hsymm_dot : ∀ u v : Fin 4 → ℤ,
      dotProduct v (G.mulVec u) = dotProduct u (G.mulVec v) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hG.symm.apply i j]
    ring
  have hbf : ∀ u v : ℤ × ℤ × ℤ × ℤ,
      bf4 G u v = dotProduct (tupleToVec4 u) (G.mulVec (tupleToVec4 v)) := by
    intro u v
    simp [bf4, tupleToVec4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  let e : {X : Fin 2 → (Fin 4 → ℤ) //
      ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = !![t00, t01; t01, t11] i j} ≃
      L.toFinset :=
    { toFun := fun ⟨X, hX⟩ ↦
        ⟨(vec4ToTuple (X 0), vec4ToTuple (X 1)), by
          rw [List.mem_toFinset]
          have h00 : dotProduct (X 0) (G.mulVec (X 0)) = t00 := hX 0 0
          have h11 : dotProduct (X 1) (G.mulVec (X 1)) = t11 := hX 1 1
          have h01 : dotProduct (X 0) (G.mulVec (X 1)) = t01 := hX 0 1
          simp only [L, shellPairList, shellList, List.mem_filter, List.mem_product, mem_listZ,
            beq_iff_eq, vec4ToTuple]
          refine ⟨⟨⟨⟨hbox (X 0) 0 b0 h00 hb0, hbox (X 0) 1 b1 h00 hb1,
            hbox (X 0) 2 b2 h00 hb2, hbox (X 0) 3 b3 h00 hb3⟩, ?_⟩,
            ⟨⟨hbox (X 1) 0 c0 h11 hc0, hbox (X 1) 1 c1 h11 hc1,
              hbox (X 1) 2 c2 h11 hc2, hbox (X 1) 3 c3 h11 hc3⟩, ?_⟩⟩, ?_⟩
          · rwa [← dotProduct_mulVec_eq_qf]
          · rwa [← dotProduct_mulVec_eq_qf]
          · change bf4 G (vec4ToTuple (X 0)) (vec4ToTuple (X 1)) = t01
            rw [hbf, tupleToVec4_vec4ToTuple, tupleToVec4_vec4ToTuple, h01]⟩
      invFun := fun ⟨⟨u, v⟩, huv⟩ ↦
        ⟨![tupleToVec4 u, tupleToVec4 v], by
          rw [List.mem_toFinset] at huv
          simp only [L, shellPairList, shellList, List.mem_filter, List.mem_product,
            beq_iff_eq] at huv
          obtain ⟨⟨⟨-, h00⟩, ⟨-, h11⟩⟩, h01⟩ := huv
          have h00' : dotProduct (tupleToVec4 u) (G.mulVec (tupleToVec4 u)) = t00 := by
            rw [dotProduct_mulVec_eq_qf]; exact h00
          have h11' : dotProduct (tupleToVec4 v) (G.mulVec (tupleToVec4 v)) = t11 := by
            rw [dotProduct_mulVec_eq_qf]; exact h11
          rw [hbf] at h01
          intro i j
          fin_cases i <;> fin_cases j
          · exact h00'
          · exact h01
          · simpa [hsymm_dot] using h01
          · exact h11'⟩
      left_inv := fun ⟨X, _⟩ ↦ by
        ext i j
        fin_cases i <;> simp [tupleToVec4_vec4ToTuple]
      right_inv := fun ⟨⟨u, v⟩, _⟩ ↦ by
        ext <;> simp [vec4ToTuple_tupleToVec4] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_shellPairList G b0 b1 b2 b3 c0 c1 c2 c3 t00 t01 t11)]

end SiegelTowerHelpers

/-! ## Section 2: All-Genera Yoshida Lifts at Levels `11` and `32` & Genus-2 Birth -/

/-! ### 2A. Level `11` (`yoshidaCusp11`) -/

section Level11Yoshida

/-- Exact genus-1 shell vanishing for the level-`11` Yoshida cusp combination, for every `m : ℕ`
(derived from `brandtTheta11_mulVec_cusp` at `m ≥ 1` and `representationNumber 0 = 1`
at `m = 0`). -/
theorem rep_yoshida11_genus1_eq_zero (m : ℕ) :
    3 * (gram1.lattice.representationNumber (2 * m) : ℤ) -
      2 * (gram2.lattice.representationNumber (2 * m) : ℤ) -
      (gram12.lattice.representationNumber (2 * m) : ℤ) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [gram1.representationNumber_lattice_zero, gram2.representationNumber_lattice_zero,
      gram12.representationNumber_lattice_zero]
  · have hcusp := QuaternionBrandtSystem.brandtTheta11_mulVec_cusp m
    have h0 := congrArg (Int.cast : ℤ → ℚ) (congrFun hcusp 0)
    have h1 := congrArg (Int.cast : ℤ → ℚ) (congrFun hcusp 1)
    have hmap := QuaternionBrandtSystem.brandtTheta11_map_rat hm
    have hm00 := congrFun (congrFun hmap 0) 0
    have hm01 := congrFun (congrFun hmap 0) 1
    have hm10 := congrFun (congrFun hmap 1) 0
    have hm11 := congrFun (congrFun hmap 1) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_ofNat, Int.cast_neg] at h0 h1
    simp only [Matrix.map_apply, brandt11M, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm00 hm01 hm10 hm11
    rw [hm00, hm01] at h0
    rw [hm10, hm11] at h1
    have hrat : 3 * (gram1.lattice.representationNumber (2 * m) : ℚ) -
        2 * (gram2.lattice.representationNumber (2 * m) : ℚ) -
        (gram12.lattice.representationNumber (2 * m) : ℚ) = 0 := by
      linarith
    exact_mod_cast hrat

/-- Exact genus-1 modular-form vanishing `3 θ₁ - 2 θ₂ - θ₁₂ = 0` on `ℍ`. -/
theorem thetaForm_yoshida11_eq_zero (τ : ℍ) :
    3 * gram1.thetaForm τ - 2 * gram2.thetaForm τ - gram12.thetaForm τ = 0 := by
  have h := congrArg (fun f : ModularForm _ 2 ↦ f τ) theta_relation11
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  linear_combination h

/-- **All-genera level-`11` Saito–Kurokawa–Yoshida lift**:
`(1 / 12) * (3 Θ_{O₁} - 2 Θ_{O₂} - Θ_{I₁₂})`. -/
noncomputable def yoshidaCusp11 {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 12) *
    (3 * Siegel.siegelTheta quatLattice11_1 Z -
      2 * Siegel.siegelTheta quatLattice11_2 Z -
      Siegel.siegelTheta quatLattice11_12 Z)

/-- `yoshidaCusp11` vanishes identically in genus `0`. -/
theorem yoshidaCusp11_genus0 {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (Z : Matrix n n ℂ) :
    yoshidaCusp11 Z = 0 := by
  simp only [yoshidaCusp11, siegelTheta_of_isEmpty]
  norm_num

/-- `yoshidaCusp11` vanishes identically in genus `1`. -/
theorem yoshidaCusp11_genus1 (τ : ℍ) :
    yoshidaCusp11 (Siegel.DegreeOne.m1 (τ : ℂ)) = 0 := by
  rw [yoshidaCusp11, siegelTheta_quatLattice11_1_m1, siegelTheta_quatLattice11_2_m1,
    siegelTheta_quatLattice11_12_m1, thetaForm_yoshida11_eq_zero, mul_zero]

/-- Reindexing invariance of `yoshidaCusp11`. -/
theorem yoshidaCusp11_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (Z : Matrix n n ℂ) :
    yoshidaCusp11 (Z.submatrix e e) = yoshidaCusp11 Z := by
  simp only [yoshidaCusp11, siegelTheta_submatrix_equiv]

/-- Compatibility of `yoshidaCusp11` with Siegel's `Φ` operator from `n ⊕ Fin 1` to `n`. -/
theorem tendsto_yoshidaCusp11_pinch {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp11 (n := n ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 (yoshidaCusp11 (n := n) Z.1)) := by
  unfold yoshidaCusp11
  refine (((tendsto_siegelTheta_pinch quatLattice11_1 Z).const_mul 3).sub
    ((tendsto_siegelTheta_pinch quatLattice11_2 Z).const_mul 2) |>.sub
    (tendsto_siegelTheta_pinch quatLattice11_12 Z)).const_mul ((1 : ℂ) / 12)

/-- **Siegel `Φ`-vanishing in genus 2 (`yoshidaCusp11 ∈ ker Φ`)**. -/
theorem tendsto_yoshidaCusp11_pinch_zero (Z : Siegel.SiegelUpperHalfSpace (Fin 1)) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp11 (n := Fin 1 ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 0) := by
  have h1 : yoshidaCusp11 (n := Fin 1) Z.1 = 0 := by
    rw [← Siegel.DegreeOne.toSiegel_ofSiegel Z, Siegel.DegreeOne.toSiegel_val]
    exact yoshidaCusp11_genus1 (Siegel.DegreeOne.ofSiegel Z)
  simpa [h1] using tendsto_yoshidaCusp11_pinch Z

/-- Fourier coefficient of `yoshidaCusp11` at any integral matrix `T : Matrix n n ℤ`. -/
noncomputable def yoshidaCusp11Coeff {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) : ℂ :=
  ((1 : ℂ) / 12) *
    (3 * (Siegel.repNumber quatLattice11_1 (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      2 * (Siegel.repNumber quatLattice11_2 (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      (Siegel.repNumber quatLattice11_12 (T.map (Int.cast : ℤ → ℝ)) : ℂ))

/-- All-genera Fourier `HasSum` expansion of `yoshidaCusp11`. -/
theorem hasSum_yoshidaCusp11 {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    HasSum (fun T : Matrix n n ℤ ↦ yoshidaCusp11Coeff T * cexp (π * I * Siegel.fpair T Z))
      (yoshidaCusp11 Z) := by
  have h1 := hasSum_siegelTheta_evenQuaternaryLattice gram1.G hZ
  have h2 := hasSum_siegelTheta_evenQuaternaryLattice gram2.G hZ
  have h12 := hasSum_siegelTheta_evenQuaternaryLattice gram12.G hZ
  simp_rw [← repNumber_evenQuaternaryLattice] at h1 h2 h12
  refine (((h1.mul_left 3).sub (h2.mul_left 2)).sub h12 |>.mul_left ((1 : ℂ) / 12)).congr_fun
    fun T ↦ ?_
  simp only [yoshidaCusp11Coeff]
  ring

/-- The positive-definite `D = -3` (`det = 3`) genus-2 witness matrix `T = !![2, 1; 1, 2]`. -/
def matD3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

theorem repNumber_quatLattice11_matD3 :
    Siegel.repNumber quatLattice11_1 (matD3.map (Int.cast : ℤ → ℝ)) = 0 ∧
      Siegel.repNumber quatLattice11_2 (matD3.map (Int.cast : ℤ → ℝ)) = 12 ∧
      Siegel.repNumber quatLattice11_12 (matD3.map (Int.cast : ℤ → ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gram1.G gram1.A (by decide : 0 < 11)
      gram1.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gram2.G gram2.A (by decide : 0 < 11)
      gram2.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gram12.G gram12.A (by decide : 0 < 11)
      gram12.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel

/-- At `T = !![2, 1; 1, 2]` (`D = -3`), `yoshidaCusp11Coeff matD3 = -2 ≠ 0`. -/
theorem yoshidaCusp11Coeff_matD3 : yoshidaCusp11Coeff matD3 = -2 := by
  obtain ⟨h1, h2, h12⟩ := repNumber_quatLattice11_matD3
  rw [yoshidaCusp11Coeff, h1, h2, h12]
  norm_num

/-- **Exact genus of birth `= 2` at level `11`**: `yoshidaCusp11` is non-vanishing on `ℍ₂`
(while vanishing in genera `0` and `1` and lying in `ker Φ`). -/
theorem exists_yoshidaCusp11_genus2_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaCusp11 Z.1 ≠ 0 := by
  by_contra h
  push Not at h
  have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ M.IsSymm → yoshidaCusp11Coeff M = 0 := by
    intro M hM
    simp [yoshidaCusp11Coeff, Siegel.repNumber_eq_zero_of_not_isSymm hM]
  have hs : Summable fun M : Matrix (Fin 2) (Fin 2) ℤ ↦
      ‖yoshidaCusp11Coeff M *
        cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))‖ := by
    have hpos := (Siegel.isSiegel_basePoint (n := Fin 2)).2
    have s1 := (summable_norm_fourier_evenQuaternaryLattice gram1.G hpos).mul_left (3 : ℝ)
    have s2 := (summable_norm_fourier_evenQuaternaryLattice gram2.G hpos).mul_left (2 : ℝ)
    have s12 := summable_norm_fourier_evenQuaternaryLattice gram12.G hpos
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ((s1.add s2).add s12)
    simp only [yoshidaCusp11Coeff]
    set E := cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    set a1 := (Siegel.repNumber quatLattice11_1 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set a2 := (Siegel.repNumber quatLattice11_2 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set a12 := (Siegel.repNumber quatLattice11_12 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    have hsub : ((1 : ℂ) / 12) * (3 * a1 - 2 * a2 - a12) * E =
        ((1 : ℂ) / 12) * (3 * (a1 * E) - 2 * (a2 * E) - a12 * E) := by ring
    rw [hsub, norm_mul, show ‖(1 : ℂ) / 12‖ = 1 / 12 by norm_num]
    have hle1 := norm_sub_le (3 * (a1 * E) - 2 * (a2 * E)) (a12 * E)
    have hle2 := norm_sub_le (3 * (a1 * E)) (2 * (a2 * E))
    rw [norm_mul (3 : ℂ), norm_mul (2 : ℂ), show ‖(3 : ℂ)‖ = 3 by norm_num,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hle2
    linarith [norm_nonneg (a1 * E), norm_nonneg (a2 * E), norm_nonneg (a12 * E)]
  have hzero := eq_zero_of_hasSum_fpair_zero hb hs
    (fun x ↦ by
      have hW := Siegel.isSiegel_add_cx (Siegel.isSiegel_basePoint (n := Fin 2))
        (Siegel.symOf_isSymm x)
      have hsum := hasSum_yoshidaCusp11 hW.2
      rwa [h ⟨_, hW⟩] at hsum)
    matD3
  rw [yoshidaCusp11Coeff_matD3] at hzero
  norm_num at hzero

/-- Non-vanishing of `yoshidaCusp11` on `SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1)`. -/
theorem exists_yoshidaCusp11_fin1Sum_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1), yoshidaCusp11 Z.1 ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp11_genus2_ne_zero
  refine ⟨⟨Z.1.submatrix fin2EquivSum.symm fin2EquivSum.symm,
    isSiegel_submatrix_equiv fin2EquivSum.symm Z.2⟩, ?_⟩
  rwa [yoshidaCusp11_submatrix_equiv]

end Level11Yoshida

/-! ### 2B. Level `32` (`yoshidaCusp32`) -/

section Level32Yoshida

/-- Exact genus-1 shell vanishing for the level-`32` Yoshida cusp combination, for every `m : ℕ`. -/
theorem rep_yoshida32_genus1_eq_zero (m : ℕ) :
    (gramR1.lattice.representationNumber (2 * m) : ℤ) -
      3 * (gramR2.lattice.representationNumber (2 * m) : ℤ) +
      2 * (gramI12.lattice.representationNumber (2 * m) : ℤ) = 0 := by
  have h := representationNumber_relation32 m
  omega

/-- Exact genus-1 modular-form vanishing `θ_{R₁} - 3 θ_{R₂} + 2 θ_{I₁₂} = 0` on `ℍ`. -/
theorem thetaForm_yoshida32_eq_zero (τ : ℍ) :
    gramR1.thetaForm τ - 3 * gramR2.thetaForm τ + 2 * gramI12.thetaForm τ = 0 := by
  have h := congrArg (fun f : ModularForm _ 2 ↦ f τ) theta_relation32
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  linear_combination -h

/-- **All-genera level-`32` Saito–Kurokawa–Yoshida lift**:
`(1 / 6) * (Θ_{R₁} - 3 Θ_{R₂} + 2 Θ_{I₁₂})`. -/
noncomputable def yoshidaCusp32 {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 6) *
    (Siegel.siegelTheta quatLattice32_R1 Z -
      3 * Siegel.siegelTheta quatLattice32_R2 Z +
      2 * Siegel.siegelTheta quatLattice32_I12 Z)

/-- `yoshidaCusp32` vanishes identically in genus `0`. -/
theorem yoshidaCusp32_genus0 {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (Z : Matrix n n ℂ) :
    yoshidaCusp32 Z = 0 := by
  simp only [yoshidaCusp32, siegelTheta_of_isEmpty]
  norm_num

/-- `yoshidaCusp32` vanishes identically in genus `1`. -/
theorem yoshidaCusp32_genus1 (τ : ℍ) :
    yoshidaCusp32 (Siegel.DegreeOne.m1 (τ : ℂ)) = 0 := by
  rw [yoshidaCusp32, siegelTheta_quatLattice32_R1_m1, siegelTheta_quatLattice32_R2_m1,
    siegelTheta_quatLattice32_I12_m1, thetaForm_yoshida32_eq_zero, mul_zero]

/-- Reindexing invariance of `yoshidaCusp32`. -/
theorem yoshidaCusp32_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (Z : Matrix n n ℂ) :
    yoshidaCusp32 (Z.submatrix e e) = yoshidaCusp32 Z := by
  simp only [yoshidaCusp32, siegelTheta_submatrix_equiv]

/-- Compatibility of `yoshidaCusp32` with Siegel's `Φ` operator from `n ⊕ Fin 1` to `n`. -/
theorem tendsto_yoshidaCusp32_pinch {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp32 (n := n ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 (yoshidaCusp32 (n := n) Z.1)) := by
  unfold yoshidaCusp32
  refine (((tendsto_siegelTheta_pinch quatLattice32_R1 Z).sub
    ((tendsto_siegelTheta_pinch quatLattice32_R2 Z).const_mul 3)).add
    ((tendsto_siegelTheta_pinch quatLattice32_I12 Z).const_mul 2)).const_mul ((1 : ℂ) / 6)

/-- **Siegel `Φ`-vanishing in genus 2 (`yoshidaCusp32 ∈ ker Φ`)**. -/
theorem tendsto_yoshidaCusp32_pinch_zero (Z : Siegel.SiegelUpperHalfSpace (Fin 1)) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp32 (n := Fin 1 ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 0) := by
  have h1 : yoshidaCusp32 (n := Fin 1) Z.1 = 0 := by
    rw [← Siegel.DegreeOne.toSiegel_ofSiegel Z, Siegel.DegreeOne.toSiegel_val]
    exact yoshidaCusp32_genus1 (Siegel.DegreeOne.ofSiegel Z)
  simpa [h1] using tendsto_yoshidaCusp32_pinch Z

/-- Fourier coefficient of `yoshidaCusp32` at any integral matrix `T : Matrix n n ℤ`. -/
noncomputable def yoshidaCusp32Coeff {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) : ℂ :=
  ((1 : ℂ) / 6) *
    ((Siegel.repNumber quatLattice32_R1 (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      3 * (Siegel.repNumber quatLattice32_R2 (T.map (Int.cast : ℤ → ℝ)) : ℂ) +
      2 * (Siegel.repNumber quatLattice32_I12 (T.map (Int.cast : ℤ → ℝ)) : ℂ))

/-- All-genera Fourier `HasSum` expansion of `yoshidaCusp32`. -/
theorem hasSum_yoshidaCusp32 {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    HasSum (fun T : Matrix n n ℤ ↦ yoshidaCusp32Coeff T * cexp (π * I * Siegel.fpair T Z))
      (yoshidaCusp32 Z) := by
  have h1 := hasSum_siegelTheta_evenQuaternaryLattice gramR1.G hZ
  have h2 := hasSum_siegelTheta_evenQuaternaryLattice gramR2.G hZ
  have h12 := hasSum_siegelTheta_evenQuaternaryLattice gramI12.G hZ
  simp_rw [← repNumber_evenQuaternaryLattice] at h1 h2 h12
  refine (((h1.sub (h2.mul_left 3)).add (h12.mul_left 2)) |>.mul_left ((1 : ℂ) / 6)).congr_fun
    fun T ↦ ?_
  simp only [yoshidaCusp32Coeff]
  ring

theorem repNumber_quatLattice32_matD3 :
    Siegel.repNumber quatLattice32_R1 (matD3.map (Int.cast : ℤ → ℝ)) = 12 ∧
      Siegel.repNumber quatLattice32_R2 (matD3.map (Int.cast : ℤ → ℝ)) = 0 ∧
      Siegel.repNumber quatLattice32_I12 (matD3.map (Int.cast : ℤ → ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gramR1.G gramR1.A (by decide : 0 < 32)
      gramR1.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gramR2.G gramR2.A (by decide : 0 < 32)
      gramR2.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD3, repNumber_fin2_eq_shellPairList_length gramI12.G gramI12.A (by decide : 0 < 32)
      gramI12.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel

/-- At `T = !![2, 1; 1, 2]` (`D = -3`), `yoshidaCusp32Coeff matD3 = 2 ≠ 0`. -/
theorem yoshidaCusp32Coeff_matD3 : yoshidaCusp32Coeff matD3 = 2 := by
  obtain ⟨h1, h2, h12⟩ := repNumber_quatLattice32_matD3
  rw [yoshidaCusp32Coeff, h1, h2, h12]
  norm_num

/-- **Exact genus of birth `= 2` at level `32`**: `yoshidaCusp32` is non-vanishing on `ℍ₂`
(while vanishing in genera `0` and `1` and lying in `ker Φ`). -/
theorem exists_yoshidaCusp32_genus2_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaCusp32 Z.1 ≠ 0 := by
  by_contra h
  push Not at h
  have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ M.IsSymm → yoshidaCusp32Coeff M = 0 := by
    intro M hM
    simp [yoshidaCusp32Coeff, Siegel.repNumber_eq_zero_of_not_isSymm hM]
  have hs : Summable fun M : Matrix (Fin 2) (Fin 2) ℤ ↦
      ‖yoshidaCusp32Coeff M *
        cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))‖ := by
    have hpos := (Siegel.isSiegel_basePoint (n := Fin 2)).2
    have s1 := summable_norm_fourier_evenQuaternaryLattice gramR1.G hpos
    have s2 := (summable_norm_fourier_evenQuaternaryLattice gramR2.G hpos).mul_left (3 : ℝ)
    have s12 := (summable_norm_fourier_evenQuaternaryLattice gramI12.G hpos).mul_left (2 : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ((s1.add s2).add s12)
    simp only [yoshidaCusp32Coeff]
    set E := cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    set a1 := (Siegel.repNumber quatLattice32_R1 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set a2 := (Siegel.repNumber quatLattice32_R2 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set a12 := (Siegel.repNumber quatLattice32_I12 (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    have hsub : ((1 : ℂ) / 6) * (a1 - 3 * a2 + 2 * a12) * E =
        ((1 : ℂ) / 6) * ((a1 * E - 3 * (a2 * E)) + 2 * (a12 * E)) := by ring
    rw [hsub, norm_mul, show ‖(1 : ℂ) / 6‖ = 1 / 6 by norm_num]
    have hle1 := norm_add_le (a1 * E - 3 * (a2 * E)) (2 * (a12 * E))
    have hle2 := norm_sub_le (a1 * E) (3 * (a2 * E))
    rw [norm_mul (2 : ℂ), show ‖(2 : ℂ)‖ = 2 by norm_num] at hle1
    rw [norm_mul (3 : ℂ), show ‖(3 : ℂ)‖ = 3 by norm_num] at hle2
    linarith [norm_nonneg (a1 * E), norm_nonneg (a2 * E), norm_nonneg (a12 * E)]
  have hzero := eq_zero_of_hasSum_fpair_zero hb hs
    (fun x ↦ by
      have hW := Siegel.isSiegel_add_cx (Siegel.isSiegel_basePoint (n := Fin 2))
        (Siegel.symOf_isSymm x)
      have hsum := hasSum_yoshidaCusp32 hW.2
      rwa [h ⟨_, hW⟩] at hsum)
    matD3
  rw [yoshidaCusp32Coeff_matD3] at hzero
  norm_num at hzero

/-- Non-vanishing of `yoshidaCusp32` on `SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1)`. -/
theorem exists_yoshidaCusp32_fin1Sum_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1), yoshidaCusp32 Z.1 ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp32_genus2_ne_zero
  refine ⟨⟨Z.1.submatrix fin2EquivSum.symm fin2EquivSum.symm,
    isSiegel_submatrix_equiv fin2EquivSum.symm Z.2⟩, ?_⟩
  rwa [yoshidaCusp32_submatrix_equiv]

end Level32Yoshida

/-! ## Section 3: Level `37` — Full `3 × 3` Yoshida Bilinear Table & `37b1` vs `37a1` Dichotomy -/

section Level37Yoshida

/-- The `3 × 3` level-`37` bimodule lattice table `[[A, B, B], [B, C, D], [B, D, C]]` in `ℝ⁴`. -/
noncomputable def quatLattice37Mat : Fin 3 → Fin 3 → Submodule ℤ (EuclideanSpace ℝ (Fin 4))
  | 0, 0 => quatLattice37_A
  | 0, 1 | 0, 2 | 1, 0 | 2, 0 => quatLattice37_B
  | 1, 1 | 2, 2 => quatLattice37_C
  | 1, 2 | 2, 1 => quatLattice37_D

theorem quatLattice37Mat_symm (i j : Fin 3) : quatLattice37Mat i j = quatLattice37Mat j i := by
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable instance instDiscreteTopologyQuatLattice37Mat (i j : Fin 3) :
    DiscreteTopology (quatLattice37Mat i j) := by
  fin_cases i <;> fin_cases j
  · exact instDiscreteTopologyEvenQuaternaryLattice gramA.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramB.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramB.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramB.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramC.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramD.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramB.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramD.G
  · exact instDiscreteTopologyEvenQuaternaryLattice gramC.G

/-- **All-genera level-`37` Yoshida bilinear theta lift** `Θ_{u, v}^{(n)}(Z)` for Brandt weight
vectors `u, v : Fin 3 → ℚ`. -/
noncomputable def yoshidaLift37 {n : Type*} [Fintype n] [DecidableEq n]
    (u v : Fin 3 → ℚ) (Z : Matrix n n ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((u i * v j : ℚ) : ℂ) * Siegel.siegelTheta (quatLattice37Mat i j) Z

/-- Symmetry `yoshidaLift37 u v Z = yoshidaLift37 v u Z` in every genus `n`. -/
theorem yoshidaLift37_symm {n : Type*} [Fintype n] [DecidableEq n]
    (u v : Fin 3 → ℚ) (Z : Matrix n n ℂ) :
    yoshidaLift37 u v Z = yoshidaLift37 v u Z := by
  unfold yoshidaLift37
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quatLattice37Mat_symm j i, mul_comm (u j) (v i)]

/-- Reindexing invariance of `yoshidaLift37`. -/
theorem yoshidaLift37_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (u v : Fin 3 → ℚ) (Z : Matrix n n ℂ) :
    yoshidaLift37 u v (Z.submatrix e e) = yoshidaLift37 u v Z := by
  simp only [yoshidaLift37, siegelTheta_submatrix_equiv]

/-- Compatibility of `yoshidaLift37 u v` with Siegel's `Φ` operator from `n ⊕ Fin 1` to `n`. -/
theorem tendsto_yoshidaLift37_pinch {n : Type*} [Fintype n] [DecidableEq n]
    (u v : Fin 3 → ℚ) (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ yoshidaLift37 (n := n ⊕ Fin 1) u v (Siegel.pinch Z t).1)
      atTop (𝓝 (yoshidaLift37 (n := n) u v Z.1)) := by
  unfold yoshidaLift37
  have hterm : ∀ i j : Fin 3,
      Tendsto (fun t : ℝ ↦
        ((u i * v j : ℚ) : ℂ) *
          Siegel.siegelTheta (quatLattice37Mat i j) (Siegel.pinch Z t).1)
        atTop
        (𝓝 (((u i * v j : ℚ) : ℂ) * Siegel.siegelTheta (quatLattice37Mat i j) Z.1)) :=
    fun i j ↦ (tendsto_siegelTheta_pinch (quatLattice37Mat i j) Z).const_mul _
  simp only [Fin.sum_univ_three]
  exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
    (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
    (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))

/-- **Identical vanishing of the Saito–Kurokawa `(1, 37a1)` and `(37a1, 1)` Yoshida channels** in
every genus `n` (reflecting `R₂ ≅ R₃` and `L(37a1, 1) = 0`). -/
theorem yoshidaLift37_one_a_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    yoshidaLift37 ![1, 1, 1] ![0, 1, -1] Z = 0 ∧
      yoshidaLift37 ![0, 1, -1] ![1, 1, 1] Z = 0 := by
  constructor <;>
    (simp only [yoshidaLift37, Fin.sum_univ_three, quatLattice37Mat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons];
     push_cast; ring)

/-- **Identical vanishing of the off-diagonal `(37a1, 37b1)` and `(37b1, 37a1)` Yoshida channels**
in every genus `n`. -/
theorem yoshidaLift37_a_b_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    yoshidaLift37 ![0, 1, -1] ![2, -1, -1] Z = 0 ∧
      yoshidaLift37 ![2, -1, -1] ![0, 1, -1] Z = 0 := by
  constructor <;>
    (simp only [yoshidaLift37, Fin.sum_univ_three, quatLattice37Mat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons];
     push_cast; ring)

/-- **The level-`37` Saito–Kurokawa `(1, 37b1)` Yoshida lift `yoshidaCusp37b`**:
`(1 / 4) * yoshidaLift37 ![1, 1, 1] ![2, -1, -1] Z`. -/
noncomputable def yoshidaCusp37b {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 4) * yoshidaLift37 ![1, 1, 1] ![2, -1, -1] Z

/-- Explicit 4-theta formula: `yoshidaCusp37b Z = (1 / 2) * (Θ_A + Θ_B - Θ_C - Θ_D)`. -/
theorem yoshidaCusp37b_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    yoshidaCusp37b Z =
      ((1 : ℂ) / 2) *
        (Siegel.siegelTheta quatLattice37_A Z + Siegel.siegelTheta quatLattice37_B Z -
          Siegel.siegelTheta quatLattice37_C Z - Siegel.siegelTheta quatLattice37_D Z) := by
  simp only [yoshidaCusp37b, yoshidaLift37, Fin.sum_univ_three, quatLattice37Mat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  push_cast
  ring

theorem yoshidaLift37_b_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    ((1 : ℂ) / 4) * yoshidaLift37 ![2, -1, -1] ![1, 1, 1] Z = yoshidaCusp37b Z := by
  rw [yoshidaLift37_symm, yoshidaCusp37b]

/-- `yoshidaCusp37b` vanishes identically in genus `0`. -/
theorem yoshidaCusp37b_genus0 {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (Z : Matrix n n ℂ) :
    yoshidaCusp37b Z = 0 := by
  rw [yoshidaCusp37b_eq]
  simp only [siegelTheta_of_isEmpty]
  norm_num

/-- `yoshidaCusp37b` vanishes identically in genus `1` (by `TauTrack.LevelThirtySeven.thetaForm_add_eq`). -/
theorem yoshidaCusp37b_genus1 (τ : ℍ) :
    yoshidaCusp37b (Siegel.DegreeOne.m1 (τ : ℂ)) = 0 := by
  rw [yoshidaCusp37b_eq, siegelTheta_quatLattice37_A_m1, siegelTheta_quatLattice37_B_m1,
    siegelTheta_quatLattice37_C_m1, siegelTheta_quatLattice37_D_m1]
  have h := TauTrack.LevelThirtySeven.thetaForm_add_eq τ
  linear_combination ((1 : ℂ) / 2) * h

/-- Reindexing invariance of `yoshidaCusp37b`. -/
theorem yoshidaCusp37b_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (Z : Matrix n n ℂ) :
    yoshidaCusp37b (Z.submatrix e e) = yoshidaCusp37b Z := by
  simp only [yoshidaCusp37b, yoshidaLift37_submatrix_equiv]

/-- Compatibility of `yoshidaCusp37b` with Siegel's `Φ` operator from `n ⊕ Fin 1` to `n`. -/
theorem tendsto_yoshidaCusp37b_pinch {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp37b (n := n ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 (yoshidaCusp37b (n := n) Z.1)) :=
  (tendsto_yoshidaLift37_pinch ![1, 1, 1] ![2, -1, -1] Z).const_mul ((1 : ℂ) / 4)

/-- **Siegel `Φ`-vanishing in genus 2 (`yoshidaCusp37b ∈ ker Φ`)**. -/
theorem tendsto_yoshidaCusp37b_pinch_zero (Z : Siegel.SiegelUpperHalfSpace (Fin 1)) :
    Tendsto (fun t : ℝ ↦ yoshidaCusp37b (n := Fin 1 ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 0) := by
  have h1 : yoshidaCusp37b (n := Fin 1) Z.1 = 0 := by
    rw [← Siegel.DegreeOne.toSiegel_ofSiegel Z, Siegel.DegreeOne.toSiegel_val]
    exact yoshidaCusp37b_genus1 (Siegel.DegreeOne.ofSiegel Z)
  simpa [h1] using tendsto_yoshidaCusp37b_pinch Z

/-- Fourier coefficient of `yoshidaCusp37b` at any integral matrix `T : Matrix n n ℤ`. -/
noncomputable def yoshidaCusp37bCoeff {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) : ℂ :=
  ((1 : ℂ) / 2) *
    ((Siegel.repNumber quatLattice37_A (T.map (Int.cast : ℤ → ℝ)) : ℂ) +
      (Siegel.repNumber quatLattice37_B (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      (Siegel.repNumber quatLattice37_C (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      (Siegel.repNumber quatLattice37_D (T.map (Int.cast : ℤ → ℝ)) : ℂ))

/-- All-genera Fourier `HasSum` expansion of `yoshidaCusp37b`. -/
theorem hasSum_yoshidaCusp37b {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    HasSum (fun T : Matrix n n ℤ ↦ yoshidaCusp37bCoeff T * cexp (π * I * Siegel.fpair T Z))
      (yoshidaCusp37b Z) := by
  rw [yoshidaCusp37b_eq]
  have hA := hasSum_siegelTheta_evenQuaternaryLattice gramA.G hZ
  have hB := hasSum_siegelTheta_evenQuaternaryLattice gramB.G hZ
  have hC := hasSum_siegelTheta_evenQuaternaryLattice gramC.G hZ
  have hD := hasSum_siegelTheta_evenQuaternaryLattice gramD.G hZ
  simp_rw [← repNumber_evenQuaternaryLattice] at hA hB hC hD
  refine ((((hA.add hB).sub hC).sub hD).mul_left ((1 : ℂ) / 2)).congr_fun fun T ↦ ?_
  simp only [yoshidaCusp37bCoeff]
  ring

/-- The positive-definite `D = -8` (`det = 8`) genus-2 witness matrix `T = !![2, 0; 0, 4]`. -/
def matD8 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 4]

theorem repNumber_quatLattice37_matD8 :
    Siegel.repNumber quatLattice37_A (matD8.map (Int.cast : ℤ → ℝ)) = 4 ∧
      Siegel.repNumber quatLattice37_B (matD8.map (Int.cast : ℤ → ℝ)) = 0 ∧
      Siegel.repNumber quatLattice37_C (matD8.map (Int.cast : ℤ → ℝ)) = 0 ∧
      Siegel.repNumber quatLattice37_D (matD8.map (Int.cast : ℤ → ℝ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matD8, repNumber_fin2_eq_shellPairList_length gramA.G gramA.A (by decide : 0 < 37)
      gramA.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD8, repNumber_fin2_eq_shellPairList_length gramB.G gramB.A (by decide : 0 < 37)
      gramB.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD8, repNumber_fin2_eq_shellPairList_length gramC.G gramC.A (by decide : 0 < 37)
      gramC.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD8, repNumber_fin2_eq_shellPairList_length gramD.G gramD.A (by decide : 0 < 37)
      gramD.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel

/-- At `T = !![2, 0; 0, 4]` (`D = -8`), `yoshidaCusp37bCoeff matD8 = 2 ≠ 0`. -/
theorem yoshidaCusp37bCoeff_matD8 : yoshidaCusp37bCoeff matD8 = 2 := by
  obtain ⟨hA, hB, hC, hD⟩ := repNumber_quatLattice37_matD8
  rw [yoshidaCusp37bCoeff, hA, hB, hC, hD]
  norm_num

/-- **Exact genus of birth `= 2` for `yoshidaCusp37b` (`37b1` Saito–Kurokawa lift)**:
non-vanishing on `ℍ₂` while vanishing in genera `0` and `1` and lying in `ker Φ`. -/
theorem exists_yoshidaCusp37b_genus2_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaCusp37b Z.1 ≠ 0 := by
  by_contra h
  push Not at h
  have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ M.IsSymm → yoshidaCusp37bCoeff M = 0 := by
    intro M hM
    simp [yoshidaCusp37bCoeff, Siegel.repNumber_eq_zero_of_not_isSymm hM]
  have hs : Summable fun M : Matrix (Fin 2) (Fin 2) ℤ ↦
      ‖yoshidaCusp37bCoeff M *
        cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))‖ := by
    have hpos := (Siegel.isSiegel_basePoint (n := Fin 2)).2
    have sA := summable_norm_fourier_evenQuaternaryLattice gramA.G hpos
    have sB := summable_norm_fourier_evenQuaternaryLattice gramB.G hpos
    have sC := summable_norm_fourier_evenQuaternaryLattice gramC.G hpos
    have sD := summable_norm_fourier_evenQuaternaryLattice gramD.G hpos
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      (((sA.add sB).add sC).add sD)
    simp only [yoshidaCusp37bCoeff]
    set E := cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    set aA := (Siegel.repNumber quatLattice37_A (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set aB := (Siegel.repNumber quatLattice37_B (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set aC := (Siegel.repNumber quatLattice37_C (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set aD := (Siegel.repNumber quatLattice37_D (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    have hsub : ((1 : ℂ) / 2) * (aA + aB - aC - aD) * E =
        ((1 : ℂ) / 2) * (aA * E + aB * E - aC * E - aD * E) := by ring
    rw [hsub, norm_mul, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num]
    have hle1 := norm_sub_le (aA * E + aB * E - aC * E) (aD * E)
    have hle2 := norm_sub_le (aA * E + aB * E) (aC * E)
    have hle3 := norm_add_le (aA * E) (aB * E)
    linarith [norm_nonneg (aA * E), norm_nonneg (aB * E), norm_nonneg (aC * E),
      norm_nonneg (aD * E)]
  have hzero := eq_zero_of_hasSum_fpair_zero hb hs
    (fun x ↦ by
      have hW := Siegel.isSiegel_add_cx (Siegel.isSiegel_basePoint (n := Fin 2))
        (Siegel.symOf_isSymm x)
      have hsum := hasSum_yoshidaCusp37b hW.2
      rwa [h ⟨_, hW⟩] at hsum)
    matD8
  rw [yoshidaCusp37bCoeff_matD8] at hzero
  norm_num at hzero

/-- Non-vanishing of `yoshidaCusp37b` on `SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1)`. -/
theorem exists_yoshidaCusp37b_fin1Sum_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 1 ⊕ Fin 1), yoshidaCusp37b Z.1 ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp37b_genus2_ne_zero
  refine ⟨⟨Z.1.submatrix fin2EquivSum.symm fin2EquivSum.symm,
    isSiegel_submatrix_equiv fin2EquivSum.symm Z.2⟩, ?_⟩
  rwa [yoshidaCusp37b_submatrix_equiv]

/-! ### The diagonal `(37a1, 37a1)` Yoshida lift `yoshidaDiag37a` -/

/-- **The diagonal `(37a1, 37a1)` Yoshida lift `yoshidaDiag37a`**:
`(1 / 4) * yoshidaLift37 ![0, 1, -1] ![0, 1, -1] Z`. -/
noncomputable def yoshidaDiag37a {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 4) * yoshidaLift37 ![0, 1, -1] ![0, 1, -1] Z

/-- Explicit 2-theta formula: `yoshidaDiag37a Z = (1 / 2) * (Θ_C - Θ_D)`. -/
theorem yoshidaDiag37a_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    yoshidaDiag37a Z =
      ((1 : ℂ) / 2) *
        (Siegel.siegelTheta quatLattice37_C Z - Siegel.siegelTheta quatLattice37_D Z) := by
  simp only [yoshidaDiag37a, yoshidaLift37, Fin.sum_univ_three, quatLattice37Mat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  push_cast
  ring

/-- **Full `3 × 3` spectral decomposition of `yoshidaLift37 u v Z` in every genus `n`**:
only four spectral channels survive (`(1, 1)`, `(1, 37b1)` = `yoshidaCusp37b`,
`(37a1, 37a1)` = `yoshidaDiag37a`, and `(37b1, 37b1)`). -/
theorem yoshidaLift37_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (u v : Fin 3 → ℚ) (Z : Matrix n n ℂ) :
    yoshidaLift37 u v Z =
      (((u 0 + u 1 + u 2) * (v 0 + v 1 + v 2) / 9 : ℚ) : ℂ) *
        yoshidaLift37 ![1, 1, 1] ![1, 1, 1] Z +
      ((((u 0 + u 1 + u 2) * (2 * v 0 - v 1 - v 2) +
         (2 * u 0 - u 1 - u 2) * (v 0 + v 1 + v 2)) * 2 / 9 : ℚ) : ℂ) *
        yoshidaCusp37b Z +
      (((u 1 - u 2) * (v 1 - v 2) : ℚ) : ℂ) * yoshidaDiag37a Z +
      (((2 * u 0 - u 1 - u 2) * (2 * v 0 - v 1 - v 2) / 36 : ℚ) : ℂ) *
        yoshidaLift37 ![2, -1, -1] ![2, -1, -1] Z := by
  rw [yoshidaCusp37b_eq, yoshidaDiag37a_eq]
  simp only [yoshidaLift37, Fin.sum_univ_three, quatLattice37Mat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  ring

/-- `yoshidaDiag37a` vanishes in genus `0`. -/
theorem yoshidaDiag37a_genus0 {n : Type*} [Fintype n] [DecidableEq n] [IsEmpty n]
    (Z : Matrix n n ℂ) :
    yoshidaDiag37a Z = 0 := by
  rw [yoshidaDiag37a_eq]
  simp only [siegelTheta_of_isEmpty]
  norm_num

/-- **In genus `1`, `yoshidaDiag37a` equals the rank-1 newform `TauTrack.LevelThirtySeven.cusp37a` (`37a1`)!** -/
theorem yoshidaDiag37a_genus1 (τ : ℍ) :
    yoshidaDiag37a (Siegel.DegreeOne.m1 (τ : ℂ)) = TauTrack.LevelThirtySeven.cusp37a τ := by
  rw [yoshidaDiag37a_eq, siegelTheta_quatLattice37_C_m1, siegelTheta_quatLattice37_D_m1]
  rfl

/-- Compatibility of `yoshidaDiag37a` with Siegel's `Φ` operator from `n ⊕ Fin 1` to `n`. -/
theorem tendsto_yoshidaDiag37a_pinch {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ yoshidaDiag37a (n := n ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 (yoshidaDiag37a (n := n) Z.1)) :=
  (tendsto_yoshidaLift37_pinch ![0, 1, -1] ![0, 1, -1] Z).const_mul ((1 : ℂ) / 4)

/-- Under Siegel's `Φ`, the genus-2 form `yoshidaDiag37a` projects directly onto `cusp37a`. -/
theorem tendsto_yoshidaDiag37a_pinch_cusp37a (Z : Siegel.SiegelUpperHalfSpace (Fin 1)) :
    Tendsto (fun t : ℝ ↦ yoshidaDiag37a (n := Fin 1 ⊕ Fin 1) (Siegel.pinch Z t).1)
      atTop (𝓝 (TauTrack.LevelThirtySeven.cusp37a (Siegel.DegreeOne.ofSiegel Z))) := by
  have h1 : yoshidaDiag37a (n := Fin 1) Z.1 =
      TauTrack.LevelThirtySeven.cusp37a (Siegel.DegreeOne.ofSiegel Z) := by
    rw [← Siegel.DegreeOne.toSiegel_ofSiegel Z, Siegel.DegreeOne.toSiegel_val]
    exact yoshidaDiag37a_genus1 (Siegel.DegreeOne.ofSiegel Z)
  simpa [h1] using tendsto_yoshidaDiag37a_pinch Z

/-- Fourier coefficient of `yoshidaDiag37a` at any integral matrix `T : Matrix n n ℤ`. -/
noncomputable def yoshidaDiag37aCoeff {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) : ℂ :=
  ((1 : ℂ) / 2) *
    ((Siegel.repNumber quatLattice37_C (T.map (Int.cast : ℤ → ℝ)) : ℂ) -
      (Siegel.repNumber quatLattice37_D (T.map (Int.cast : ℤ → ℝ)) : ℂ))

/-- All-genera Fourier `HasSum` expansion of `yoshidaDiag37a`. -/
theorem hasSum_yoshidaDiag37a {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    HasSum (fun T : Matrix n n ℤ ↦ yoshidaDiag37aCoeff T * cexp (π * I * Siegel.fpair T Z))
      (yoshidaDiag37a Z) := by
  rw [yoshidaDiag37a_eq]
  have hC := hasSum_siegelTheta_evenQuaternaryLattice gramC.G hZ
  have hD := hasSum_siegelTheta_evenQuaternaryLattice gramD.G hZ
  simp_rw [← repNumber_evenQuaternaryLattice] at hC hD
  refine ((hC.sub hD).mul_left ((1 : ℂ) / 2)).congr_fun fun T ↦ ?_
  simp only [yoshidaDiag37aCoeff]
  ring

/-- Interior positive-definite (`det = 15 > 0`, `D = -15`) genus-2 witness matrix
`T = !![2, 1; 1, 8]` for `yoshidaDiag37a`. -/
def matD15 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 8]

theorem det_matD15_pos : 0 < matD15.det := by
  decide

theorem repNumber_quatLattice37_matD15 :
    Siegel.repNumber quatLattice37_C (matD15.map (Int.cast : ℤ → ℝ)) = 4 ∧
      Siegel.repNumber quatLattice37_D (matD15.map (Int.cast : ℤ → ℝ)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [matD15, repNumber_fin2_eq_shellPairList_length gramC.G gramC.A (by decide : 0 < 37)
      gramC.mul 1 1 1 1 2 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [matD15, repNumber_fin2_eq_shellPairList_length gramD.G gramD.A (by decide : 0 < 37)
      gramD.mul 1 1 1 1 1 1 1 1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel

/-- **Non-zero interior (`det T = 15 > 0`) genus-2 Fourier coefficient of `yoshidaDiag37a`**:
`yoshidaDiag37aCoeff matD15 = 2 ≠ 0`. -/
theorem yoshidaDiag37aCoeff_matD15 : yoshidaDiag37aCoeff matD15 = 2 := by
  obtain ⟨hC, hD⟩ := repNumber_quatLattice37_matD15
  rw [yoshidaDiag37aCoeff, hC, hD]
  norm_num

/-- `yoshidaDiag37a` is non-zero on `SiegelUpperHalfSpace (Fin 2)`. -/
theorem exists_yoshidaDiag37a_genus2_ne_zero :
    ∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaDiag37a Z.1 ≠ 0 := by
  by_contra h
  push Not at h
  have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ M.IsSymm → yoshidaDiag37aCoeff M = 0 := by
    intro M hM
    simp [yoshidaDiag37aCoeff, Siegel.repNumber_eq_zero_of_not_isSymm hM]
  have hs : Summable fun M : Matrix (Fin 2) (Fin 2) ℤ ↦
      ‖yoshidaDiag37aCoeff M *
        cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))‖ := by
    have hpos := (Siegel.isSiegel_basePoint (n := Fin 2)).2
    have sC := summable_norm_fourier_evenQuaternaryLattice gramC.G hpos
    have sD := summable_norm_fourier_evenQuaternaryLattice gramD.G hpos
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) (sC.add sD)
    simp only [yoshidaDiag37aCoeff]
    set E := cexp (π * I * Siegel.fpair M (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    set aC := (Siegel.repNumber quatLattice37_C (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    set aD := (Siegel.repNumber quatLattice37_D (M.map (Int.cast : ℤ → ℝ)) : ℂ)
    have hsub : ((1 : ℂ) / 2) * (aC - aD) * E = ((1 : ℂ) / 2) * (aC * E - aD * E) := by ring
    rw [hsub, norm_mul, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num]
    have hle := norm_sub_le (aC * E) (aD * E)
    linarith [norm_nonneg (aC * E), norm_nonneg (aD * E)]
  have hzero := eq_zero_of_hasSum_fpair_zero hb hs
    (fun x ↦ by
      have hW := Siegel.isSiegel_add_cx (Siegel.isSiegel_basePoint (n := Fin 2))
        (Siegel.symOf_isSymm x)
      have hsum := hasSum_yoshidaDiag37a hW.2
      rwa [h ⟨_, hW⟩] at hsum)
    matD15
  rw [yoshidaDiag37aCoeff_matD15] at hzero
  norm_num at hzero

/-! ### Contrast with the Trace-Zero Ternary Siegel Tower (`ternaryTheta37a_vanishes_allGenera`) -/

/-- **Norm-square formula**: `‖ternaryLatticeVec S (a, b, c)‖² = 2 · tf S a b c`. -/
theorem norm_sq_ternaryLatticeVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (v : ℤ × ℤ × ℤ) :
    ‖ternaryLatticeVec S v‖ ^ 2 = 2 * (tf S v.1 v.2.1 v.2.2 : ℝ) := by
  rw [norm_sq_ternaryLatticeVec_dotProduct]
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    tf, hs10, hs20, hs21]
  push_cast
  ring

instance instPosDefSA : PosDefTernary SA where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

instance instPosDefSC : PosDefTernary SC where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide


instance instPosDefGrossTernaryMat37 (i : Fin 3) : PosDefTernary (grossTernaryMat37 i) := by
  fin_cases i
  · exact instPosDefSA
  · exact instPosDefSC
  · exact instPosDefSC

/-- Unimodular integer coordinate equivalence `(Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ)` induced between the
conjugate trace-zero lattices `R₂⁰` (`grossTraceZero37 1`) and `R₃⁰` (`grossTraceZero37 2`) by
`grossTraceZero37ConjEquiv`. -/
noncomputable def grossTernary37ConjCoordEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (grossTraceZero37CoordEquiv 1).trans
    (grossTraceZero37ConjEquiv.trans (grossTraceZero37CoordEquiv 2).symm)

/-- In the conjugate bases `basisR2` and `basisR3 = j37Conj ∘ basisR2`,
`grossTernary37ConjCoordEquiv` has unimodular transition matrix `1` (`y ↦ y`). -/
theorem grossTernary37ConjCoordEquiv_apply (y : Fin 3 → ℤ) :
    grossTernary37ConjCoordEquiv y = y := by
  apply (grossTraceZero37CoordEquiv 2).injective
  simp only [grossTernary37ConjCoordEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_grossTraceZero37ConjEquiv]
  change j37Conj (((-traceShift37 1 y : ℤ) : B37) +
      (2 : ℤ) • ofCoord (basisO37 1) ![0, y 0, y 1, y 2]) =
    ((-traceShift37 2 y : ℤ) : B37) +
      (2 : ℤ) • ofCoord (basisO37 2) ![0, y 0, y 1, y 2]
  rw [map_add, map_intCast, map_zsmul]
  dsimp [traceShift37, basisO37]
  rw [ofCoord_R3]

/-- `grossTernary37ConjCoordEquiv` preserves Gross's ternary quadratic forms
`tf (grossTernaryMat37 1) → tf (grossTernaryMat37 2)` identically. -/
theorem tf_grossTernary37ConjCoordEquiv (y : Fin 3 → ℤ) :
    tf (grossTernaryMat37 2)
      (grossTernary37ConjCoordEquiv y 0)
      (grossTernary37ConjCoordEquiv y 1)
      (grossTernary37ConjCoordEquiv y 2) =
      tf (grossTernaryMat37 1) (y 0) (y 1) (y 2) := by
  have h1 := nrd_grossTraceZero37CoordEquiv 1 y
  have h2 := nrd_grossTraceZero37CoordEquiv 2 (grossTernary37ConjCoordEquiv y)
  have hconj := nrd_grossTraceZero37ConjEquiv (grossTraceZero37CoordEquiv 1 y)
  have happ : grossTraceZero37CoordEquiv 2 (grossTernary37ConjCoordEquiv y) =
      grossTraceZero37ConjEquiv (grossTraceZero37CoordEquiv 1 y) := by
    simp [grossTernary37ConjCoordEquiv]
  rw [happ, hconj, h1] at h2
  exact_mod_cast h2.symm

noncomputable def grossTernary37ConjLinearEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ternaryCholeskyBasis (grossTernaryMat37 1)).equiv
    (ternaryCholeskyBasis (grossTernaryMat37 2)) (Equiv.refl (Fin 3))

theorem grossTernary37ConjLinearEquiv_choleskyVec (i : Fin 3) :
    grossTernary37ConjLinearEquiv (ternaryCholeskyVec (grossTernaryMat37 1) i) =
      ternaryCholeskyVec (grossTernaryMat37 2)
        (Equiv.refl (Fin 3) i) := by
  have hb1 : ternaryCholeskyVec (grossTernaryMat37 1) i =
      ternaryCholeskyBasis (grossTernaryMat37 1) i := by
    simp [ternaryCholeskyBasis]
  have hb2 : ternaryCholeskyVec (grossTernaryMat37 2) (Equiv.refl (Fin 3) i) =
      ternaryCholeskyBasis (grossTernaryMat37 2) (Equiv.refl (Fin 3) i) := by
    simp [ternaryCholeskyBasis]
  rw [hb1, hb2, grossTernary37ConjLinearEquiv, Module.Basis.equiv_apply]

/-- **Ambient `ℝ³` linear isometry** carrying `evenTernaryLattice (grossTernaryMat37 1)` onto
`evenTernaryLattice (grossTernaryMat37 2)`, induced by the norm-preserving quaternion conjugation
`grossTraceZero37ConjEquiv`. -/
noncomputable def grossTernary37ConjIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  grossTernary37ConjLinearEquiv.isometryOfInner fun u v ↦ by
    let b1 := ternaryCholeskyBasis (grossTernaryMat37 1)
    rw [← b1.sum_repr u, ← b1.sum_repr v, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    have hb1i : b1 i = ternaryCholeskyVec (grossTernaryMat37 1) i := by
      simp [b1, ternaryCholeskyBasis]
    have hb1j : b1 j = ternaryCholeskyVec (grossTernaryMat37 1) j := by
      simp [b1, ternaryCholeskyBasis]
    rw [hb1i, hb1j, grossTernary37ConjLinearEquiv_choleskyVec,
      grossTernary37ConjLinearEquiv_choleskyVec, inner_ternaryCholeskyVec,
      inner_ternaryCholeskyVec]
    have hmat : grossTernaryMat37 2 i j = grossTernaryMat37 1 i j := by
      rfl
    simp [hmat]

/-- `grossTernary37ConjIsometry` maps `evenTernaryLattice (grossTernaryMat37 1)` onto
`evenTernaryLattice (grossTernaryMat37 2)`, realizing `grossTernary37ConjCoordEquiv` in `ℝ³`. -/
theorem map_grossTernary37ConjIsometry :
    (evenTernaryLattice (grossTernaryMat37 1)).map
      ((grossTernary37ConjIsometry.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).restrictScalars ℤ) =
      evenTernaryLattice (grossTernaryMat37 2) := by
  rw [evenTernaryLattice, evenTernaryLattice, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    exact (grossTernary37ConjLinearEquiv_choleskyVec i).symm
  · rintro ⟨i, rfl⟩
    refine ⟨ternaryCholeskyVec (grossTernaryMat37 1) i, ⟨i, rfl⟩, ?_⟩
    exact grossTernary37ConjLinearEquiv_choleskyVec i

/-- Intrinsic ambient pure-imaginary quaternion embedding `B₃₇⁰ → EuclideanSpace ℝ (Fin 3)` with
squared norm `2 * nrd z = 4 * imI² + 74 * imJ² + 148 * imK²`, together with the non-trivial
`O(3)` reflection `j37PureIsometry` (`(x₀, x₁, x₂) ↦ (-x₀, x₁, -x₂)`) swapping the genuinely
distinct embedded trace-zero lattices `R₂⁰ ≠ R₃⁰`. -/
noncomputable def b37PureEmbed : B37 →+ EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 ![2 * (z.imI : ℝ), √74 * (z.imJ : ℝ), √148 * (z.imK : ℝ)]
  map_zero' := by ext k; fin_cases k <;> simp
  map_add' x y := by ext k; fin_cases k <;> simp [mul_add]

/-- Intrinsic pure-imaginary Euclidean lattice `L₀(O₃₇ i) ⊂ B₃₇⁰ ⊗ ℝ = ℝ³` (`i = 0, 1, 2`). -/
noncomputable def grossPureTernaryLattice37 (i : Fin 3) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (b37PureEmbed '' (grossTraceZero37 i : Set B37))

/-- The non-trivial `O(3)` reflection `(x₀, x₁, x₂) ↦ (-x₀, x₁, -x₂)` induced by `j37Conj` on
`B₃₇⁰ ⊗ ℝ`. -/
noncomputable def j37PureIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![-v 0, v 1, -v 2]
     invFun := fun v ↦ WithLp.toLp 2 ![-v 0, v 1, -v 2]
     map_add' := fun u v ↦ by ext k; fin_cases k <;> simp [add_comm]
     map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp
     left_inv := fun v ↦ by ext k; fin_cases k <;> simp
     right_inv := fun v ↦ by ext k; fin_cases k <;> simp } :
       EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).isometryOfInner fun u v ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem j37PureIsometry_b37PureEmbed (z : B37) :
    j37PureIsometry (b37PureEmbed z) = b37PureEmbed (j37Conj z) := by
  ext k
  fin_cases k <;> simp [j37PureIsometry, b37PureEmbed, LinearEquiv.coe_isometryOfInner]

/-- `j37PureIsometry` swaps the distinct embedded trace-zero lattices `R₂⁰` and `R₃⁰` inside
`B₃₇⁰ ⊗ ℝ`. -/
theorem map_j37PureIsometry_grossPureTernaryLattice37 :
    (grossPureTernaryLattice37 1).map
      ((j37PureIsometry.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).restrictScalars ℤ) =
      grossPureTernaryLattice37 2 := by
  rw [grossPureTernaryLattice37, grossPureTernaryLattice37, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨j37Conj z, (grossTraceZero37ConjEquiv ⟨z, hz⟩).2, ?_⟩
    exact (j37PureIsometry_b37PureEmbed z).symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨b37PureEmbed (j37Conj w), ⟨j37Conj w, (grossTraceZero37ConjEquiv.symm ⟨w, hw⟩).2, rfl⟩,
      ?_⟩
    change j37PureIsometry (b37PureEmbed (j37Conj w)) = b37PureEmbed w
    rw [j37PureIsometry_b37PureEmbed, j37Conj_invol]

/-- **All-genera equality of the conjugate trace-zero ternary Siegel theta series** via
`Siegel.siegelTheta_map_isometry` (`grossTernary37ConjIsometry` and `j37PureIsometry`). -/
theorem siegelTheta_evenTernaryLattice_gross37_one_eq_two
    {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    Siegel.siegelTheta (evenTernaryLattice (grossTernaryMat37 1)) Z =
      Siegel.siegelTheta (evenTernaryLattice (grossTernaryMat37 2)) Z := by
  rw [← map_grossTernary37ConjIsometry]
  exact (Siegel.siegelTheta_map_isometry grossTernary37ConjIsometry
    (evenTernaryLattice (grossTernaryMat37 1)) Z).symm

theorem siegelTheta_grossPureTernaryLattice37_one_eq_two
    {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    Siegel.siegelTheta (grossPureTernaryLattice37 1) Z =
      Siegel.siegelTheta (grossPureTernaryLattice37 2) Z := by
  rw [← map_j37PureIsometry_grossPureTernaryLattice37]
  exact (Siegel.siegelTheta_map_isometry j37PureIsometry (grossPureTernaryLattice37 1) Z).symm

/-- **`37a1` is permanently invisible to the trace-zero ternary Siegel tower in EVERY genus `n`**:
weighting `siegelTheta (evenTernaryLattice (grossTernaryMat37 i)) Z` (and likewise
`grossPureTernaryLattice37 i`) by the `37a1` Brandt eigenvector `e_a = ![0, 1, -1]` yields `0`
identically across all genera. -/
theorem ternaryTheta37a_vanishes_allGenera {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    (∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) : ℂ) *
        Siegel.siegelTheta (evenTernaryLattice (grossTernaryMat37 i)) Z = 0) ∧
    (∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) : ℂ) *
        Siegel.siegelTheta (grossPureTernaryLattice37 i) Z = 0) := by
  constructor
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [siegelTheta_evenTernaryLattice_gross37_one_eq_two Z]
    push_cast
    ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [siegelTheta_grossPureTernaryLattice37_one_eq_two Z]
    push_cast
    ring

/-- **Level-`37` Genus-Tower Dichotomy Summary (`37b1` vs `37a1`, Ternary vs Quaternary)**:
1. `37b1` Saito–Kurokawa lift `yoshidaCusp37b` has exact genus of birth `= 2` in `ker Φ`;
2. `37a1` Saito–Kurokawa `(1, 37a1)` lift vanishes identically in every genus;
3. `37a1` trace-zero ternary Siegel theta combination vanishes identically in every genus;
4. `37a1` diagonal quaternary Yoshida lift `yoshidaDiag37a` equals `cusp37a` in genus 1 and has
   non-zero interior positive-definite (`det = 15 > 0`) Fourier support in genus 2. -/
theorem level37_yoshida_tower_dichotomy :
    (∀ τ : ℍ, yoshidaCusp37b (Siegel.DegreeOne.m1 (τ : ℂ)) = 0) ∧
    (∀ Z : Siegel.SiegelUpperHalfSpace (Fin 1),
      Tendsto (fun t : ℝ ↦ yoshidaCusp37b (n := Fin 1 ⊕ Fin 1) (Siegel.pinch Z t).1)
        atTop (𝓝 0)) ∧
    (∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaCusp37b Z.1 ≠ 0) ∧
    (∀ (Z : Matrix (Fin 2) (Fin 2) ℂ), yoshidaLift37 ![1, 1, 1] ![0, 1, -1] Z = 0) ∧
    (∀ (Z : Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin 3,
        ((![(0 : ℚ), 1, -1] i) : ℂ) *
          Siegel.siegelTheta (evenTernaryLattice (grossTernaryMat37 i)) Z = 0) ∧
    (∀ τ : ℍ, yoshidaDiag37a (Siegel.DegreeOne.m1 (τ : ℂ)) = TauTrack.LevelThirtySeven.cusp37a τ) ∧
    (0 < matD15.det ∧ yoshidaDiag37aCoeff matD15 = 2) ∧
    (∃ Z : Siegel.SiegelUpperHalfSpace (Fin 2), yoshidaDiag37a Z.1 ≠ 0) :=
  ⟨yoshidaCusp37b_genus1,
   tendsto_yoshidaCusp37b_pinch_zero,
   exists_yoshidaCusp37b_genus2_ne_zero,
   fun Z ↦ (yoshidaLift37_one_a_eq_zero Z).1,
   fun Z ↦ (ternaryTheta37a_vanishes_allGenera Z).1,
   yoshidaDiag37a_genus1,
   ⟨det_matD15_pos, yoshidaDiag37aCoeff_matD15⟩,
   exists_yoshidaDiag37a_genus2_ne_zero⟩

end Level37Yoshida

end TauTrack.GrossZagier.YoshidaGenusTwo
