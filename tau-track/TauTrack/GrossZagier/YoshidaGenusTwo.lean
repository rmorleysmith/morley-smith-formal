module

public import TauTrack.Siegel.ThetaCoeff
public import TauTrack.Siegel.ThetaInversionLattice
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

/-! ## Section 1: General Rank-4 Even Euclidean Lattice Engine -/

/-- Rational Cholesky positivity and evenness witness for a `4 × 4` integer Gram matrix `G`:
`G` is symmetric with even diagonal and has a rational triangular completion of squares
`G = Uᵀ · diag(d) · U` with `d_k > 0` and `U` unit upper-triangular. -/
class PosDefEvenQuaternary (G : Matrix (Fin 4) (Fin 4) ℤ) : Prop where
  symm : G.IsSymm
  even_diag : ∀ i : Fin 4, Even (G i i)
  exists_cholesky :
    ∃ (d : Fin 4 → ℚ) (U : Matrix (Fin 4) (Fin 4) ℚ),
      (∀ k : Fin 4, 0 < d k) ∧
      (∀ i : Fin 4, U i i = 1) ∧
      (∀ i j : Fin 4, j < i → U i j = 0) ∧
      G.map (Int.cast : ℤ → ℚ) = Uᵀ * Matrix.diagonal d * U

/-- Unit upper-triangular `4 × 4` rational matrix from its six above-diagonal entries. -/
def upperUnit4 (l01 l02 l03 l12 l13 l23 : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, l01, l02, l03; 0, 1, l12, l13; 0, 0, 1, l23; 0, 0, 0, 1]

/-- Constructor building `PosDefEvenQuaternary G` from rational square-completion parameters. -/
theorem PosDefEvenQuaternary.ofSquares {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hsymm : G.IsSymm) (heven : ∀ i : Fin 4, Even (G i i))
    {d0 d1 d2 d3 : ℚ} (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (l01 l02 l03 l12 l13 l23 : ℚ)
    (hG : G.map (Int.cast : ℤ → ℚ) =
      (upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
        upperUnit4 l01 l02 l03 l12 l13 l23) :
    PosDefEvenQuaternary G where
  symm := hsymm
  even_diag := heven
  exists_cholesky :=
    ⟨![d0, d1, d2, d3], upperUnit4 l01 l02 l03 l12 l13 l23,
      fun k ↦ by fin_cases k <;> assumption,
      fun i ↦ by fin_cases i <;> rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [upperUnit4] at hij ⊢,
      hG⟩

section QuaternaryEngine

noncomputable def choleskyD (G : Matrix (Fin 4) (Fin 4) ℤ)
    [h : PosDefEvenQuaternary G] : Fin 4 → ℚ :=
  h.exists_cholesky.choose

noncomputable def choleskyU (G : Matrix (Fin 4) (Fin 4) ℤ)
    [h : PosDefEvenQuaternary G] : Matrix (Fin 4) (Fin 4) ℚ :=
  h.exists_cholesky.choose_spec.choose

private theorem choleskyD_pos (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ k : Fin 4, 0 < choleskyD G k :=
  h.exists_cholesky.choose_spec.choose_spec.1

private theorem choleskyU_diag (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ i : Fin 4, choleskyU G i i = 1 :=
  h.exists_cholesky.choose_spec.choose_spec.2.1

private theorem choleskyU_lower (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ i j : Fin 4, j < i → choleskyU G i j = 0 :=
  h.exists_cholesky.choose_spec.choose_spec.2.2.1

private theorem cholesky_eq (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    G.map (Int.cast : ℤ → ℚ) = (choleskyU G)ᵀ * Matrix.diagonal (choleskyD G) * choleskyU G :=
  h.exists_cholesky.choose_spec.choose_spec.2.2.2

/-- The four Cholesky generators in `EuclideanSpace ℝ (Fin 4)` realizing Gram matrix `G`. -/
noncomputable def quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦ √(choleskyD G k : ℝ) * (choleskyU G k j : ℝ)

/-- Exact Euclidean inner product of the Cholesky generators:
`⟪quatCholeskyVec G i, quatCholeskyVec G j⟫ = G i j`. -/
theorem inner_quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (i j : Fin 4) :
    ⟪quatCholeskyVec G i, quatCholeskyVec G j⟫ = (G i j : ℝ) := by
  have hrat : (G i j : ℚ) = ∑ k : Fin 4, choleskyU G k i * choleskyD G k * choleskyU G k j := by
    have h := congrFun (congrFun (cholesky_eq G) i) j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using h
  have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
  rw [Rat.cast_intCast, Rat.cast_sum] at hcast
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quatCholeskyVec]
  rw [hcast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdk : (0 : ℝ) ≤ (choleskyD G k : ℝ) :=
    Rat.cast_nonneg.mpr (choleskyD_pos G k).le
  push_cast
  calc
    (√(choleskyD G k : ℝ) * (choleskyU G k j : ℝ)) *
        (√(choleskyD G k : ℝ) * (choleskyU G k i : ℝ)) =
      (√(choleskyD G k : ℝ) * √(choleskyD G k : ℝ)) *
        (choleskyU G k i : ℝ) * (choleskyU G k j : ℝ) := by ring
    _ = (choleskyU G k i : ℝ) * (choleskyD G k : ℝ) * (choleskyU G k j : ℝ) := by
      rw [Real.mul_self_sqrt hdk]; ring

/-- Real linear independence of the triangular Cholesky vectors `quatCholeskyVec G`. -/
theorem linearIndependent_quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    LinearIndependent ℝ (quatCholeskyVec G) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrow (k : Fin 4) : ∑ j : Fin 4, c j * (choleskyU G k j : ℝ) = 0 := by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k) hc
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      quatCholeskyVec] at hk
    have hpull :
        c 0 * (√(choleskyD G k : ℝ) * (choleskyU G k 0 : ℝ)) +
          c 1 * (√(choleskyD G k : ℝ) * (choleskyU G k 1 : ℝ)) +
          c 2 * (√(choleskyD G k : ℝ) * (choleskyU G k 2 : ℝ)) +
          c 3 * (√(choleskyD G k : ℝ) * (choleskyU G k 3 : ℝ)) =
        √(choleskyD G k : ℝ) * ∑ j : Fin 4, c j * (choleskyU G k j : ℝ) := by
      rw [Fin.sum_univ_four]; ring
    rw [hpull] at hk
    have hsqrt : √(choleskyD G k : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr (choleskyD_pos G k))
    exact (mul_eq_zero.mp hk).resolve_left hsqrt
  have hUdiag (i : Fin 4) : (choleskyU G i i : ℝ) = 1 := by
    rw [choleskyU_diag G i]; norm_num
  have hUlow (i j : Fin 4) (h : j < i) : (choleskyU G i j : ℝ) = 0 := by
    rw [choleskyU_lower G i j h]; norm_num
  have hc3 : c 3 = 0 := by
    have h3 := hrow 3
    rw [Fin.sum_univ_four, hUlow 3 0 (by decide), hUlow 3 1 (by decide),
      hUlow 3 2 (by decide), hUdiag 3] at h3
    linarith
  have hc2 : c 2 = 0 := by
    have h2 := hrow 2
    rw [Fin.sum_univ_four, hUlow 2 0 (by decide), hUlow 2 1 (by decide),
      hUdiag 2, hc3] at h2
    linarith
  have hc1 : c 1 = 0 := by
    have h1 := hrow 1
    rw [Fin.sum_univ_four, hUlow 1 0 (by decide), hUdiag 1, hc2, hc3] at h1
    linarith
  have hc0 : c 0 = 0 := by
    have h0 := hrow 0
    rw [Fin.sum_univ_four, hUdiag 0, hc1, hc2, hc3] at h0
    linarith
  intro i
  fin_cases i
  exacts [hc0, hc1, hc2, hc3]

/-- `quatCholeskyVec G` as an `ℝ`-basis of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quatCholeskyBasis (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_quatCholeskyVec G) (by simp)

/-- The rank-4 even Euclidean lattice `L(G) ⊂ ℝ⁴` spanned over `ℤ` by `quatCholeskyVec G`. -/
noncomputable def evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℤ (Set.range (quatCholeskyVec G))

/-- The ambient `ℤ`-linear coordinate map `(Fin 4 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quatLatticeLinearMap (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    (Fin 4 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4) where
  toFun x := ∑ j : Fin 4, x j • quatCholeskyVec G j
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' m x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem quatLatticeLinearMap_injective (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    Function.Injective (quatLatticeLinearMap G) := by
  intro x y hxy
  have hsub : ∑ j : Fin 4, ((x j - y j : ℤ) : ℝ) • quatCholeskyVec G j = 0 := by
    have h0 : quatLatticeLinearMap G (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    simpa only [quatLatticeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Int.cast_smul_eq_zsmul] using h0
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_quatCholeskyVec G)
    (fun j ↦ ((x j - y j : ℤ) : ℝ)) hsub
  ext j
  have hj : (x j - y j : ℤ) = 0 := by exact_mod_cast hlin j
  exact sub_eq_zero.mp hj

theorem range_quatLatticeLinearMap (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    LinearMap.range (quatLatticeLinearMap G) = evenQuaternaryLattice G := by
  ext v
  rw [LinearMap.mem_range, evenQuaternaryLattice, Submodule.mem_span_range_iff_exists_fun]
  rfl

/-- Coordinate `ℤ`-linear equivalence `(Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G`. -/
noncomputable def quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    (Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G :=
  (LinearEquiv.ofInjective (quatLatticeLinearMap G) (quatLatticeLinearMap_injective G)).trans
    (LinearEquiv.ofEq _ _ (range_quatLatticeLinearMap G))

@[simp]
theorem coe_quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (x : Fin 4 → ℤ) :
    (quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)) =
      ∑ j : Fin 4, x j • quatCholeskyVec G j :=
  rfl

/-- Bilinear inner product formula on `evenQuaternaryLattice G` in integer coordinates. -/
theorem inner_quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (x y : Fin 4 → ℤ) :
    ⟪(quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)),
      (quatCoordEquiv G y : EuclideanSpace ℝ (Fin 4))⟫ =
      ∑ i : Fin 4, ∑ j : Fin 4, (G i j : ℝ) * (x i : ℝ) * (y j : ℝ) := by
  have hz (m : ℤ) (v : EuclideanSpace ℝ (Fin 4)) : m • v = (m : ℝ) • v :=
    (Int.cast_smul_eq_zsmul ℝ m v).symm
  rw [coe_quatCoordEquiv, coe_quatCoordEquiv, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hz, hz, real_inner_smul_left, real_inner_smul_right, inner_quatCholeskyVec]
  ring

/-- Integer dot-product form of `inner_quatCoordEquiv`. -/
theorem inner_quatCoordEquiv_eq_dotProduct (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] (x y : Fin 4 → ℤ) :
    ⟪(quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)),
      (quatCoordEquiv G y : EuclideanSpace ℝ (Fin 4))⟫ =
      ((dotProduct x (G.mulVec y) : ℤ) : ℝ) := by
  rw [inner_quatCoordEquiv]
  simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `dotProduct x (G.mulVec x)` agrees with `TauTrack.LevelThirtySeven.qf G`. -/
theorem dotProduct_mulVec_eq_qf (G : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → ℤ) :
    dotProduct x (G.mulVec x) = qf G (x 0) (x 1) (x 2) (x 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, qf]
  ring

/-- **`evenQuaternaryLattice G` is an even `ℤ`-lattice (`‖v‖² ∈ 2ℤ`).** -/
theorem isEven_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [hG : PosDefEvenQuaternary G] :
    ZLattice.IsEven (evenQuaternaryLattice G) := by
  rw [ZLattice.isEven_iff]
  intro v hv
  set x : Fin 4 → ℤ := (quatCoordEquiv G).symm ⟨v, hv⟩
  have hvx : v = (quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)) := by
    have heq := congrArg Subtype.val ((quatCoordEquiv G).apply_symm_apply ⟨v, hv⟩).symm
    exact heq
  rw [hvx, ← real_inner_self_eq_norm_sq, inner_quatCoordEquiv_eq_dotProduct,
    dotProduct_mulVec_eq_qf]
  obtain ⟨r0, hr0⟩ := hG.even_diag 0
  obtain ⟨r1, hr1⟩ := hG.even_diag 1
  obtain ⟨r2, hr2⟩ := hG.even_diag 2
  obtain ⟨r3, hr3⟩ := hG.even_diag 3
  have hs10 : G 1 0 = G 0 1 := hG.symm.apply 0 1
  have hs20 : G 2 0 = G 0 2 := hG.symm.apply 0 2
  have hs30 : G 3 0 = G 0 3 := hG.symm.apply 0 3
  have hs21 : G 2 1 = G 1 2 := hG.symm.apply 1 2
  have hs31 : G 3 1 = G 1 3 := hG.symm.apply 1 3
  have hs32 : G 3 2 = G 2 3 := hG.symm.apply 2 3
  refine ⟨r0 * x 0 * x 0 + r1 * x 1 * x 1 + r2 * x 2 * x 2 + r3 * x 3 * x 3 +
    G 0 1 * x 0 * x 1 + G 0 2 * x 0 * x 2 + G 0 3 * x 0 * x 3 +
    G 1 2 * x 1 * x 2 + G 1 3 * x 1 * x 3 + G 2 3 * x 2 * x 3, ?_⟩
  simp only [qf, hr0, hr1, hr2, hr3, hs10, hs20, hs30, hs21, hs31, hs32]
  push_cast
  ring

noncomputable instance instDiscreteTopologyEvenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    DiscreteTopology (evenQuaternaryLattice G) :=
  (isEven_evenQuaternaryLattice G).discreteTopology

instance instIsZLatticeEvenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    IsZLattice ℝ (evenQuaternaryLattice G) where
  span_top := by
    rw [evenQuaternaryLattice, Submodule.span_span_of_tower]
    have hrange : Set.range (quatCholeskyVec G) = Set.range (quatCholeskyBasis G) := by
      simp [quatCholeskyBasis]
    rw [hrange]
    exact (quatCholeskyBasis G).span_eq

/-- **All-genera Gram matrix representation numbers**: for every finite index type `n` and integral
matrix `T : Matrix n n ℤ`, `repNumber (evenQuaternaryLattice G) T` counts `n`-tuples `X` in `ℤ⁴`
with `(X i)ᵀ G (X j) = T i j`. -/
theorem repNumber_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℤ) :
    Siegel.repNumber (evenQuaternaryLattice G) (T.map (Int.cast : ℤ → ℝ)) =
      Nat.card {X : n → (Fin 4 → ℤ) // ∀ i j : n, dotProduct (X i) (G.mulVec (X j)) = T i j} := by
  rw [Siegel.repNumber]
  let e : (n → (Fin 4 → ℤ)) ≃ (n → evenQuaternaryLattice G) :=
    Equiv.piCongrRight fun _ ↦ (quatCoordEquiv G).toEquiv
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm fun x ↦ ?_)
  constructor
  · intro hx i j
    have hij := congrFun (congrFun hx i) j
    rw [Siegel.gramL_apply, Matrix.map_apply] at hij
    have he : ∀ k : n, quatCoordEquiv G (e.symm x k) = x k :=
      fun k ↦ (quatCoordEquiv G).apply_symm_apply (x k)
    rw [← he i, ← he j, inner_quatCoordEquiv_eq_dotProduct] at hij
    exact Int.cast_injective hij
  · intro hX
    ext i j
    rw [Siegel.gramL_apply, Matrix.map_apply]
    have he : ∀ k : n, quatCoordEquiv G (e.symm x k) = x k :=
      fun k ↦ (quatCoordEquiv G).apply_symm_apply (x k)
    rw [← he i, ← he j, inner_quatCoordEquiv_eq_dotProduct, hX i j]

/-- **All-genera Fourier expansion of `siegelTheta (evenQuaternaryLattice G)`** whenever
`(Z.map Complex.im).PosDef`. -/
theorem hasSum_siegelTheta_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : (Z.map Complex.im).PosDef) :
    HasSum
      (fun T : Matrix n n ℤ ↦
        (Nat.card {X : n → (Fin 4 → ℤ) //
          ∀ i j : n, dotProduct (X i) (G.mulVec (X j)) = T i j} : ℂ) *
          cexp (π * I * Siegel.fpair T Z))
      (Siegel.siegelTheta (evenQuaternaryLattice G) Z) := by
  have h := Siegel.hasSum_repNumber (isEven_evenQuaternaryLattice G)
    (fun T : Matrix n n ℤ ↦ cexp (π * I * Siegel.fpair T Z))
    (fun x : n → evenQuaternaryLattice G ↦ Siegel.thetaTerm x Z)
    (fun x T hx ↦ Siegel.thetaTerm_eq_of_gramL hx Z)
    (Siegel.summable_thetaTerm (evenQuaternaryLattice G) hZ).hasSum
  rw [Siegel.siegelTheta]
  refine h.congr_fun fun T ↦ ?_
  rw [nsmul_eq_mul, repNumber_evenQuaternaryLattice G T]

/-- Absolute summability of the grouped Gram-matrix Fourier series of `evenQuaternaryLattice G`. -/
theorem summable_norm_fourier_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : (Z.map Complex.im).PosDef) :
    Summable fun T : Matrix n n ℤ ↦
      ‖(Siegel.repNumber (evenQuaternaryLattice G) (T.map (Int.cast : ℤ → ℝ)) : ℂ) *
        cexp (π * I * Siegel.fpair T Z)‖ := by
  have h := Siegel.hasSum_repNumber (isEven_evenQuaternaryLattice G)
    (fun T : Matrix n n ℤ ↦ ‖cexp (π * I * Siegel.fpair T Z)‖)
    (fun x : n → evenQuaternaryLattice G ↦ ‖Siegel.thetaTerm x Z‖)
    (fun x T hx ↦ by rw [Siegel.thetaTerm_eq_of_gramL hx])
    (Siegel.summable_norm_thetaTerm (evenQuaternaryLattice G) hZ).hasSum
  refine h.summable.congr fun T ↦ ?_
  rw [norm_mul, Complex.norm_natCast, nsmul_eq_mul]

/-- The covolume of `evenQuaternaryLattice G` is `√(det G)`. -/
theorem covolume_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    ZLattice.covolume (evenQuaternaryLattice G) = √(G.det : ℝ) := by
  let b : Module.Basis (Fin 4) ℤ (evenQuaternaryLattice G) :=
    (Pi.basisFun ℤ (Fin 4)).map (quatCoordEquiv G)
  have hsq : ZLattice.covolume (evenQuaternaryLattice G) ^ 2 = (G.det : ℝ) := by
    rw [ZLattice.covolume_sq_eq_det_gram (evenQuaternaryLattice G) b]
    have hgram : (Matrix.gram ℝ fun i : Fin 4 ↦ (b i : EuclideanSpace ℝ (Fin 4))) =
        G.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp only [Matrix.gram_apply, b, Module.Basis.map_apply, Matrix.map_apply,
        inner_quatCoordEquiv_eq_dotProduct]
      simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hgram]
    simpa using (RingHom.map_det (Int.castRingHom ℝ) G).symm
  have hnn : 0 ≤ ZLattice.covolume (evenQuaternaryLattice G) :=
    (ZLattice.covolume_pos (evenQuaternaryLattice G) MeasureTheory.volume).le
  rw [← hsq, Real.sqrt_sq hnn]

/-- **All-genera Fricke / Poisson inversion for `evenQuaternaryLattice G`** (rank `4 = 2 * 2`,
weight `k = 2`). -/
theorem siegelTheta_fricke_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : Siegel.IsSiegel Z) {N : ℝ} (hN : 0 < N) :
    Siegel.siegelTheta (evenQuaternaryLattice G) (-((N : ℂ) • Z)⁻¹) =
      ((ZLattice.covolume (evenQuaternaryLattice G) : ℂ) ^ Fintype.card n)⁻¹ *
        (-I) ^ (Fintype.card n * 2) * (N : ℂ) ^ (Fintype.card n * 2) * Z.det ^ 2 *
        Siegel.siegelTheta (ZLattice.dual (evenQuaternaryLattice G)) ((N : ℂ) • Z) :=
  Siegel.siegelTheta_fricke (evenQuaternaryLattice G)
    (k := 2) (by rw [finrank_euclideanSpace_fin]) hZ hN

/-- Bridge from `siegelTheta (evenQuaternaryLattice G) (DegreeOne.m1 τ)` to `ZLattice.thetaSeries`
of the rational `IntegralLattice` real model. -/
theorem siegelTheta_m1_eq_thetaSeries_realModel
    (G : Matrix (Fin 4) (Fin 4) ℤ) [hG : PosDefEvenQuaternary G]
    (hPos : (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm).IsPosDef) (τ : ℍ) :
    Siegel.siegelTheta (evenQuaternaryLattice G) (Siegel.DegreeOne.m1 (τ : ℂ)) =
      ZLattice.thetaSeries
        ((ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm).realModel hPos) τ := by
  let L₀ := ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm
  let e1 : (Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G := quatCoordEquiv G
  let e2 : (Fin 4 → ℤ) ≃ₗ[ℤ] L₀.realModel hPos :=
    (ofGramMatrixBasisFunEquiv G hG.symm).trans (L₀.realModelCarrierEquiv hPos)
  rw [Siegel.siegelTheta_m1, ZLattice.thetaSeries_apply, ZLattice.thetaSeries_apply,
    ← e1.toEquiv.tsum_eq, ← e2.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [LinearEquiv.coe_toEquiv]
  have h1 : ‖(e1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_quatCoordEquiv_eq_dotProduct]
  have h2 : ‖(e2 x : L₀.RealModelSpace hPos)‖ ^ 2 = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) := by
    dsimp only [e2, LinearEquiv.trans_apply]
    rw [L₀.coe_realModelCarrierEquiv, L₀.norm_sq_realModelMap, norm_apply,
      coe_ofGramMatrixBasisFunEquiv_apply, form_ofGramMatrix_basisFun_apply]
    simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [h1, h2]

end QuaternaryEngine

/-! ### Instantiations for All Ten Quaternary Lattices at Levels `11`, `32`, and `37` -/

instance instPosDefGram1 : PosDefEvenQuaternary gram1.G :=
  .ofSquares gram1.symm gram1.even
    (d0 := 2) (d1 := 2) (d2 := 11 / 2) (d3 := 11 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 (1 / 2) 0 0 (1 / 2) 0
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram1, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGram2 : PosDefEvenQuaternary gram2.G :=
  .ofSquares gram2.symm gram2.even
    (d0 := 2) (d1 := 3 / 2) (d2 := 22 / 3) (d3 := 11 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (-1 / 2) (-1 / 2) 0 (1 / 3) (2 / 3) (1 / 2)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram2, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGram12 : PosDefEvenQuaternary gram12.G :=
  .ofSquares gram12.symm gram12.even
    (d0 := 4) (d1 := 15 / 4) (d2 := 44 / 15) (d3 := 11 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 4) (1 / 2) 0 (2 / 15) (8 / 15) (1 / 4)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram12, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramR1 : PosDefEvenQuaternary gramR1.G :=
  .ofSquares gramR1.symm gramR1.even
    (d0 := 2) (d1 := 3 / 2) (d2 := 64 / 3) (d3 := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (-1 / 2) (1 / 2) (1 / 2) (-1 / 3) (-1 / 3) (-1 / 2)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramR1, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramR2 : PosDefEvenQuaternary gramR2.G :=
  .ofSquares gramR2.symm gramR2.even
    (d0 := 2) (d1 := 11 / 2) (d2 := 192 / 11) (d3 := 16 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (-1 / 2) (-1 / 2) 0 (1 / 11) (2 / 11) (1 / 6)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramR2, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramI12 : PosDefEvenQuaternary gramI12.G :=
  .ofSquares gramI12.symm gramI12.even
    (d0 := 6) (d1 := 9 / 2) (d2 := 64 / 9) (d3 := 16 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) 0 (-1 / 3) (-4 / 9) (2 / 9) (-1 / 2)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramI12, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramA : PosDefEvenQuaternary gramA.G :=
  .ofSquares gramA.symm gramA.even
    (d0 := 2) (d1 := 4) (d2 := 37 / 4) (d3 := 37 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 (1 / 2) (1 / 2) (-1 / 4) (-1 / 2) 0
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramA, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramB : PosDefEvenQuaternary gramB.G :=
  .ofSquares gramB.symm gramB.even
    (d0 := 4) (d1 := 23 / 4) (d2 := 148 / 23) (d3 := 37 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 4) (-1 / 4) (-1 / 4) (-11 / 23) (9 / 23) (3 / 4)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramB, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramC : PosDefEvenQuaternary gramC.G :=
  .ofSquares gramC.symm gramC.even
    (d0 := 2) (d1 := 15 / 2) (d2 := 148 / 15) (d3 := 37 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) 0 (1 / 2) (2 / 15) (7 / 15) (-1 / 4)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramC, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

instance instPosDefGramD : PosDefEvenQuaternary gramD.G :=
  .ofSquares gramD.symm gramD.even
    (d0 := 4) (d1 := 15 / 4) (d2 := 74 / 15) (d3 := 37 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (-1 / 4) (-1 / 4) 0 (7 / 15) (4 / 15) (-1 / 2)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gramD, upperUnit4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal])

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
  (siegelTheta_m1_eq_thetaSeries_realModel gram1.G gram1.isPosDef_lattice τ).trans
    (congrFun gram1.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice11_2_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice11_2 (Siegel.DegreeOne.m1 (τ : ℂ)) = gram2.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gram2.G gram2.isPosDef_lattice τ).trans
    (congrFun gram2.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice11_12_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice11_12 (Siegel.DegreeOne.m1 (τ : ℂ)) = gram12.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gram12.G gram12.isPosDef_lattice τ).trans
    (congrFun gram12.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice32_R1_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_R1 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramR1.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramR1.G gramR1.isPosDef_lattice τ).trans
    (congrFun gramR1.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice32_R2_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_R2 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramR2.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramR2.G gramR2.isPosDef_lattice τ).trans
    (congrFun gramR2.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice32_I12_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice32_I12 (Siegel.DegreeOne.m1 (τ : ℂ)) = gramI12.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramI12.G gramI12.isPosDef_lattice τ).trans
    (congrFun gramI12.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice37_A_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_A (Siegel.DegreeOne.m1 (τ : ℂ)) = gramA.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramA.G gramA.isPosDef_lattice τ).trans
    (congrFun gramA.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice37_B_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_B (Siegel.DegreeOne.m1 (τ : ℂ)) = gramB.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramB.G gramB.isPosDef_lattice τ).trans
    (congrFun gramB.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice37_C_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_C (Siegel.DegreeOne.m1 (τ : ℂ)) = gramC.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramC.G gramC.isPosDef_lattice τ).trans
    (congrFun gramC.coe_thetaForm τ).symm

theorem siegelTheta_quatLattice37_D_m1 (τ : ℍ) :
    Siegel.siegelTheta quatLattice37_D (Siegel.DegreeOne.m1 (τ : ℂ)) = gramD.thetaForm τ :=
  (siegelTheta_m1_eq_thetaSeries_realModel gramD.G gramD.isPosDef_lattice τ).trans
    (congrFun gramD.coe_thetaForm τ).symm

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

/-- Cauchy–Schwarz coordinate box bound for any `PosDefEvenQuaternary G` with integer scaled
inverse `G * A = diag(N)` (`N > 0`): `N * x_i² ≤ (xᵀ G x) * A_{ii}`. -/
theorem coord_sq_le_of_mul_diag (G A : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {N : ℕ} (hN : 0 < N) (hGA : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (x : Fin 4 → ℤ) (i : Fin 4) :
    (N : ℤ) * (x i) ^ 2 ≤ dotProduct x (G.mulVec x) * A i i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let u : EuclideanSpace ℝ (Fin 4) := quatCoordEquiv G x
  let w : EuclideanSpace ℝ (Fin 4) := quatCoordEquiv G (fun j ↦ A j i)
  have hrow : ∀ k : Fin 4, ∑ j : Fin 4, G k j * A j i = if k = i then (N : ℤ) else 0 := by
    intro k
    have hk := congrFun (congrFun hGA k) i
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hk
  have huw : ⟪u, w⟫ = (N : ℝ) * (x i : ℝ) := by
    rw [inner_quatCoordEquiv_eq_dotProduct]
    have hdot : dotProduct x (G.mulVec fun j ↦ A j i) = (N : ℤ) * x i := by
      simp only [dotProduct, Matrix.mulVec, hrow, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hdot]
    push_cast
    ring
  have hww : ⟪w, w⟫ = (A i i : ℝ) * (N : ℝ) := by
    rw [inner_quatCoordEquiv_eq_dotProduct]
    have hdot : dotProduct (fun j ↦ A j i) (G.mulVec fun j ↦ A j i) = A i i * (N : ℤ) := by
      simp only [dotProduct, Matrix.mulVec, hrow, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hdot]
    push_cast
    ring
  have huu : ⟪u, u⟫ = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) :=
    inner_quatCoordEquiv_eq_dotProduct G x x
  have hcs := real_inner_mul_inner_self_le u w
  rw [huw, huu, hww] at hcs
  have hreal : (N : ℝ) * (x i : ℝ) ^ 2 ≤ ((dotProduct x (G.mulVec x) : ℤ) : ℝ) * (A i i : ℝ) := by
    nlinarith
  exact_mod_cast hreal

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


/-- Sylvester positivity class for a symmetric `3 × 3` integer matrix `S` representing a
positive-definite ternary quadratic form `tf S` (whose even lattice has Gram matrix `2 • S`). -/
class PosDefTernary (S : Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  symm : S.IsSymm
  pos₁ : 0 < S 0 0
  pos₂ : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2
  pos₃ : 0 < S.det

/-- Explicit Cholesky basis vectors in `EuclideanSpace ℝ (Fin 3)` realizing the even Gram matrix
`2 • S` (`⟪b_i, b_j⟫ = 2 S_{ij}`). -/
noncomputable def ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![√(2 * (S 0 0 : ℝ)), 0, 0]
  | 1 => WithLp.toLp 2
      ![√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ),
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)), 0]
  | 2 => WithLp.toLp 2
      ![√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ),
        √2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)),
        √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))]

/-- **Gram matrix identity of the Cholesky embedding**:
`⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * S i j`. -/
theorem inner_ternaryCholeskyVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (i j : Fin 3) :
    ⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * (S i j : ℝ) := by
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₂_ne : (S 0 0 : ℝ) * (S 1 1 : ℝ) - (S 0 1 : ℝ) ^ 2 ≠ 0 := by
    exact_mod_cast hS.pos₂.ne'
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  have hsqrt₁ : √(S 0 0 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₁
  have hdet_eq : (S.det : ℝ) =
      (S 0 0 : ℝ) * ((S 1 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) ^ 2) -
        (S 0 1 : ℝ) * ((S 0 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) * (S 0 2 : ℝ)) +
        (S 0 2 : ℝ) * ((S 0 1 : ℝ) * (S 1 2 : ℝ) - (S 1 1 : ℝ) * (S 0 2 : ℝ)) := by
    rw [Matrix.det_fin_three, hs10, hs20, hs21]
    push_cast
    ring
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  fin_cases i <;> fin_cases j <;>
    simp only [ternaryCholeskyVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, Fin.zero_eta,
      Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  · exact Real.mul_self_sqrt (by positivity)
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs10, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) ^ 2 * hsq2
    rw [h1, Real.mul_self_sqrt (by positivity)]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · rw [hs20, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs21]
    have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 2 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 2 : ℝ) ^ 2 * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 /
          ((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (mul_pos hm₁ hm₂).le]
      congr 1
      linear_combination ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 * hsq2
    rw [h1, h2, Real.mul_self_sqrt (by positivity), hdet_eq]
    push_cast
    field_simp [hm₁.ne', hm₂_ne]
    ring

/-- The `ℤ`-linear combination `a • b₀ + b • b₁ + c • b₂` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryLatticeVec (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  v.1 • ternaryCholeskyVec S 0 + v.2.1 • ternaryCholeskyVec S 1 +
    v.2.2 • ternaryCholeskyVec S 2

/-- **Norm-square formula**: `‖ternaryLatticeVec S (a, b, c)‖² = 2 · tf S a b c`. -/
theorem norm_sq_ternaryLatticeVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (v : ℤ × ℤ × ℤ) :
    ‖ternaryLatticeVec S v‖ ^ 2 = 2 * (tf S v.1 v.2.1 v.2.2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  simp only [ternaryLatticeVec, hz, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_ternaryCholeskyVec]
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  simp only [tf, hs10, hs20, hs21]
  push_cast
  ring

/-- The even rank-3 Euclidean lattice `L(2S) ⊂ ℝ³` spanned over `ℤ` by `ternaryCholeskyVec S`. -/
noncomputable def evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range (ternaryCholeskyVec S))

theorem ternaryLatticeVec_mem (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    ternaryLatticeVec S v ∈ evenTernaryLattice S := by
  refine add_mem (add_mem ?_ ?_) ?_ <;>
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _

theorem mem_evenTernaryLattice_iff (S : Matrix (Fin 3) (Fin 3) ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ evenTernaryLattice S ↔ ∃ v : ℤ × ℤ × ℤ, ternaryLatticeVec S v = x := by
  rw [evenTernaryLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0, c 1, c 2), ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨![a, b, c], ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]

/-- **`evenTernaryLattice S` is an even `ℤ`-lattice (`‖x‖² ∈ 2ℤ`).** -/
theorem isEven_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    ZLattice.IsEven (evenTernaryLattice S) := by
  rw [ZLattice.isEven_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
  exact ⟨tf S v.1 v.2.1 v.2.2, norm_sq_ternaryLatticeVec v⟩

noncomputable instance instDiscreteTopologyEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] : DiscreteTopology (evenTernaryLattice S) :=
  (isEven_evenTernaryLattice S).discreteTopology

/-- Real linear independence of the triangular Cholesky vectors `ternaryCholeskyVec S`. -/
theorem linearIndependent_ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ)
    [hS : PosDefTernary S] :
    LinearIndependent ℝ (ternaryCholeskyVec S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hd₀ : √(2 * (S 0 0 : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₁ : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₂ : √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    ternaryCholeskyVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h0 h1 h2
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h2).resolve_right hd₂
  rw [hc2, zero_mul, add_zero] at h1 h0
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hd₁
  rw [hc1, zero_mul, add_zero] at h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hd₀
  intro i
  fin_cases i
  exacts [hc0, hc1, hc2]

/-- `ternaryCholeskyVec S` forms an `ℝ`-basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryCholeskyBasis (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ternaryCholeskyVec S) (by simp)

theorem ternaryLatticeVec_injective (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Function.Injective (ternaryLatticeVec S) := by
  intro v w h
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_ternaryCholeskyVec S)
    ![((v.1 - w.1 : ℤ) : ℝ), ((v.2.1 - w.2.1 : ℤ) : ℝ), ((v.2.2 - w.2.2 : ℤ) : ℝ)] <| by
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) (sub_eq_zero.mpr h)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ternaryLatticeVec, hz,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Int.cast_sub] at hj ⊢
      linarith
  have h0' : ((v.1 - w.1 : ℤ) : ℝ) = 0 := by simpa using hlin 0
  have h1' : ((v.2.1 - w.2.1 : ℤ) : ℝ) = 0 := by simpa using hlin 1
  have h2' : ((v.2.2 - w.2.2 : ℤ) : ℝ) = 0 := by simpa using hlin 2
  have h0 : v.1 = w.1 := sub_eq_zero.mp (by exact_mod_cast h0')
  have h1 : v.2.1 = w.2.1 := sub_eq_zero.mp (by exact_mod_cast h1')
  have h2 : v.2.2 = w.2.2 := sub_eq_zero.mp (by exact_mod_cast h2')
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `ℤ³ ≃ evenTernaryLattice S` via `ternaryLatticeVec S`. -/
noncomputable def ternaryLatticeEquiv (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    ℤ × ℤ × ℤ ≃ evenTernaryLattice S :=
  Equiv.ofBijective (fun v ↦ ⟨ternaryLatticeVec S v, ternaryLatticeVec_mem S v⟩)
    ⟨fun v w h ↦ ternaryLatticeVec_injective S (Subtype.ext_iff.mp h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
        exact ⟨v, rfl⟩⟩

/-- `evenTernaryLattice S` spans `EuclideanSpace ℝ (Fin 3)` over `ℝ`, hence is a full
`ℤ`-lattice. -/
instance instIsZLatticeEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    IsZLattice ℝ (evenTernaryLattice S) where
  span_top := by
    rw [evenTernaryLattice, Submodule.span_span_of_tower]
    have hrange : Set.range (ternaryCholeskyVec S) = Set.range (ternaryCholeskyBasis S) := by
      simp [ternaryCholeskyBasis]
    rw [hrange]
    exact (ternaryCholeskyBasis S).span_eq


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
