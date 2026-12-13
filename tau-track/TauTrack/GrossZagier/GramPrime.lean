module

public import TauTrack.LevelThirtySeven.Shells
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.Tactic

/-!
# Quaternary lattices of prime level `p` and their theta series on `Γ₀(p)`

S52's `Gram37` at an arbitrary prime `p`: the norm forms of maximal orders and ideals of the
quaternion algebra ramified at `p` and infinity are even positive definite quaternary forms of
determinant `p²` and level `p`.

* `GramPrime p`: a symmetric even integer matrix `G` of size 4 with `G·A = p` for an integral `A`
  with even diagonal, `det G = p²`, and `G` positive definite.
* `GramPrime.level_lattice`: the level is exactly `p`; `GramPrime.thetaForm : M₂(Γ₀(p))`, from
  TauCeti's `ZLattice.thetaFormGamma0` (trivial nebentypus, as `p²` is a square), with
  `qExpansion_thetaForm_coeff`: the `m`-th coefficient is `r(2m)`.
* `GramPrime.coord_sq_le`: `p·xᵢ² ≤ Q(x)·Aᵢᵢ` (Cauchy–Schwarz against a column of `G⁻¹`), and
  `GramPrime.representationNumber_eq_shellCount`: the representation number is S52's
  `shellCount` over a box with `n·Aᵢᵢ < p·(bᵢ + 1)²`.

The proofs are those of `LevelThirtySeven/Theta` and `LevelThirtySeven/Shells` with 37 replaced by `p`. Used at
`p = 11` (`GrossZagier/Brandt11`). No novelty is claimed.

S79 stage G0 (`GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossZagier

open TauCeti.IntegralLattice TauTrack.LevelThirtySeven

/-- An even positive definite quaternary form of determinant `p²` and level dividing `p`. -/
structure GramPrime (p : ℕ) where
  /-- The Gram matrix. -/
  G : Matrix (Fin 4) (Fin 4) ℤ
  /-- `p·G⁻¹`. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.IsSymm
  even : ∀ i, Even (G i i)
  evenA : ∀ i, Even (A i i)
  mul : G * A = Matrix.diagonal fun _ ↦ (p : ℤ)
  det : G.det = (p : ℤ) ^ 2
  pos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j

namespace GramPrime

variable {p : ℕ} (c : GramPrime p)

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

theorem determinant_lattice : c.lattice.determinant = (p : ℤ) ^ 2 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

instance [hp : Fact p.Prime] : c.lattice.IsNondegenerate :=
  ⟨(c.lattice.determinant_ne_zero_iff).mp (by
    rw [determinant_lattice]
    exact pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero))⟩

/-- The level divides `p`: `p·G⁻¹` is integral with even diagonal. -/
theorem level_lattice_dvd [hp : Fact p.Prime] : c.lattice.level ∣ p := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) p).mpr ?_
  · exact_mod_cast h
  refine ⟨c.A, c.evenA, ?_⟩
  have hG : c.lattice.gramMatrix (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) = c.G :=
    gramMatrix_ofGramMatrix _ _ _
  rw [hG]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hmul : c.G.map (Int.cast : ℤ → ℚ) * ((1 / (p : ℚ)) • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp [hp0]
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  simp [hp0]

/-- **The level is `p`.** It divides `p`, and it is not 1 because the lattice is not
unimodular. -/
theorem level_lattice [hp : Fact p.Prime] : c.lattice.level = p := by
  rcases (Nat.dvd_prime hp.out).mp c.level_lattice_dvd with h | h
  · exfalso
    have hu := (c.lattice.level_eq_one_iff.mp h).2
    have hc := (c.lattice.isUnimodular_iff_natCard_discriminantGroup_eq_one).mp hu
    rw [c.lattice.natCard_discriminantGroup, discriminant_def, determinant_lattice] at hc
    have h1 : 1 < p := hp.out.one_lt
    have : ((p : ℤ) ^ 2).natAbs = p ^ 2 := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [this] at hc
    nlinarith
  · exact h

theorem finrank_lattice : finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

/-- The signed discriminant of the real model is `p²`. -/
theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef_lattice) = (p : ℤ) ^ 2 := by
  rw [signedDiscr_realModel, finrank_lattice, determinant_lattice]
  norm_num

/-- The nebentypus is trivial: the discriminant `p²` is a square. -/
theorem nebentypus_realModel_lattice :
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice).nebentypus ℂ
      ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨p, by rw [signedDiscr_realModel_lattice]; ring⟩

/-- **The theta series of the lattice as a modular form of weight 2 on `Γ₀(p)`.** -/
noncomputable def thetaForm [Fact p.Prime] : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2 :=
  (ZLattice.thetaFormGamma0
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice)
    (k := 2) (by simp [finrank_carrier])
    c.nebentypus_realModel_lattice).mcast rfl
    (by rw [level_realModel, level_lattice])

theorem coe_thetaForm [hp : Fact p.Prime] :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  funext z
  unfold thetaForm
  exact (ModularForm.mcast_apply _ _ _ z).trans (congrFun (ZLattice.coe_thetaFormGamma0 _ _ _) z)

/-- **The coefficients are representation numbers**: the `m`-th coefficient is the number of
vectors with `Q = 2m`. -/
theorem qExpansion_thetaForm_coeff [Fact p.Prime] (m : ℕ) :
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
      have hp' := c.isPosDef_lattice
      rw [isPosDef_iff] at hp'
      have := hp' x hne'
      rw [norm_apply] at hx
      linarith
    · rintro rfl
      simp
  rw [h, Set.ncard_singleton]

/-! ## Shells -/

/-- `G·A = p`, entry by entry, over `ℚ`. -/
theorem row_mul (k i : Fin 4) :
    ∑ j, ((c.G k j : ℤ) : ℚ) * ((c.A j i : ℤ) : ℚ) = if k = i then (p : ℚ) else 0 := by
  have h := congrFun (congrFun c.mul k) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  exact h'

/-- The form in coordinates. -/
theorem form_lattice (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ _ _

/-- **The box.** `p·xᵢ² ≤ Q(x)·Aᵢᵢ`. -/
theorem coord_sq_le [hp : Fact p.Prime] (x : Fin 4 → ℚ) (i : Fin 4) :
    (p : ℚ) * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  set y : Fin 4 → ℚ := fun j ↦ ((c.A j i : ℤ) : ℚ) / p with hy
  have hGy : ∀ k, ∑ j, ((c.G k j : ℤ) : ℚ) * y j = if k = i then 1 else 0 := by
    intro k
    have h := c.row_mul k i
    simp only [hy, mul_div_assoc']
    rw [← Finset.sum_div, h]
    split_ifs <;> simp [hp0]
  have hxy : c.lattice.form x y = x i := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hyy : c.lattice.form y y = ((c.A i i : ℤ) : ℚ) / p := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hy]
  have hyx : c.lattice.form y x = x i := by
    rw [← hxy]
    exact c.lattice.isSymm.eq y x
  have hs : ∀ z, 0 ≤ c.lattice.form z z := by
    intro z
    have hp' := c.isPosDef_lattice
    rw [isPosDef_iff] at hp'
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp' z hz).le
  have hcs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le c.lattice.form hs x y
  rw [hxy, hyx, hyy] at hcs
  have e : c.lattice.form x x * (((c.A i i : ℤ) : ℚ) / p) * p =
      c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
    field_simp
  nlinarith

/-- Integer coordinates on the lattice. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  ofGramMatrixBasisFunEquiv c.G c.symm

theorem coe_coordEquiv (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply _ _ _

/-- The lattice point with integer coordinates `(a, b, c, d)`. -/
noncomputable def point (t : ℤ × ℤ × ℤ × ℤ) : c.lattice :=
  c.coordEquiv ![t.1, t.2.1, t.2.2.1, t.2.2.2]

theorem point_injective : Function.Injective c.point := by
  intro s t h
  have h' := c.coordEquiv.injective h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  have h3 := congrFun h' 3
  simp at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

/-- The norm of a lattice point is `qf` of its coordinates. -/
theorem norm_point (t : ℤ × ℤ × ℤ × ℤ) :
    c.lattice.norm (c.point t : Fin 4 → ℚ) = (qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 : ℤ) := by
  rw [norm_apply, point, coe_coordEquiv, form_lattice]
  simp [Fin.sum_univ_four, qf]
  ring

/-- **The representation number is a count over a box**, when the box is large enough. -/
theorem representationNumber_eq_shellCount [hp : Fact p.Prime] (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < p * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < p * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < p * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < p * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2 ×ˢ
      Finset.Icc (-(b3 : ℤ)) b3).filter fun t ↦ qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 = n with hF
  have hset : c.lattice.vectorsOfNorm (n : ℚ) = c.point '' (F : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      set v := c.coordEquiv.symm x with hv
      have hpt : c.point (v 0, v 1, v 2, v 3) = x := by
        rw [point]
        have e : ![v 0, v 1, v 2, v 3] = v := by
          ext i
          fin_cases i <;> rfl
        rw [e, hv, LinearEquiv.apply_symm_apply]
      have hq : qf c.G (v 0) (v 1) (v 2) (v 3) = n := by
        have h := c.norm_point (v 0, v 1, v 2, v 3)
        rw [hpt, hx] at h
        exact_mod_cast h.symm
      have hcoord : ∀ i, ((x : Fin 4 → ℚ) i) = (v i : ℚ) := by
        intro i
        rw [← hpt, point, coe_coordEquiv]
        fin_cases i <;> rfl
      have hbound : ∀ i (b : ℕ), (n : ℤ) * c.A i i < p * ((b : ℤ) + 1) ^ 2 →
          -(b : ℤ) ≤ v i ∧ v i ≤ b := by
        intro i b hb
        have h := c.coord_sq_le (x : Fin 4 → ℚ) i
        rw [← norm_apply, hx, hcoord i] at h
        have h' : (p : ℤ) * v i ^ 2 ≤ (n : ℤ) * c.A i i := by exact_mod_cast h
        have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        have hlt : v i ^ 2 < ((b : ℤ) + 1) ^ 2 := by
          by_contra hge
          have hge' := not_lt.mp hge
          nlinarith
        have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
        rw [abs_lt] at habs
        constructor <;> omega
      refine ⟨(v 0, v 1, v 2, v 3), ?_, hpt⟩
      rw [hF, Finset.mem_filter]
      refine ⟨?_, hq⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨hbound 0 b0 h0, hbound 1 b1 h1, hbound 2 b2 h2, hbound 3 b3 h3⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hF, Finset.mem_filter] at ht
      rw [c.norm_point t, ht.2]
      norm_cast
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.point_injective,
    Set.ncard_coe_finset, hF, Finset.card_filter, Finset.sum_product, shellCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [sumZ_eq]

end GramPrime

end TauTrack.GrossZagier
