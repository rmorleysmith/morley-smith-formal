module

public import TauTrack.Siegel.SiegelPhi
public import TauTrack.Siegel.SiegelPhiTower
import Mathlib.Tactic

/-!
# Bridging the two `SiegelPhi` stacks

The repository contains two realizations of Siegel's `Φ` operator:

* `SiegelModularForm.siegelPhi` (`TauTrack.Siegel.SiegelPhi`), which maps a degree-2 Siegel
  modular form `F : SiegelModularForm (Fin 2) k` to a level-1 modular form `ModularForm 𝒮ℒ k`
  via the constant Fourier–Jacobi coefficient `φ_0(τ, 0)`.
* `SiegelModularForm.phi` (`TauTrack.Siegel.SiegelPhiNForm`), which maps a Siegel modular form
  `F : SiegelModularForm (n ⊕ Fin 1) k` of any degree to `SiegelModularForm n k` via the limit
  `lim_{t → ∞} F(diag(Z, it))`, organized across all degrees by the `tower` family in
  `TauTrack.Siegel.SiegelPhiTower`.

This file bridges the two stacks:

* `fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1` and `towerEquivFin (m : ℕ) : tower m ≃ Fin m`:
  canonical index equivalences.
* `reindexSiegel`, `reindexSp`, `SiegelModularForm.reindex`: transport of the Siegel upper
  half-space, the symplectic group, and Siegel modular forms along any equivalence `e : m ≃ n`,
  with `SiegelModularForm.reindex_coeff` and naturality `SiegelModularForm.phi_reindex`.
* `siegelPhi_eq_phi`, `phi_eq_siegelPhi`, `siegelPhi_eq_phi_tower`: exact pointwise agreement
  between `SiegelModularForm.siegelPhi` and `SiegelModularForm.phi` via `fin2EquivSum` and
  `DegreeOne.toSiegel`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open scoped Real UpperHalfPlane

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-! ## Canonical index equivalences -/

/-- Canonical equivalence `Fin 2 ≃ Fin 1 ⊕ Fin 1`. -/
def fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
  (finSumFinEquiv (m := 1) (n := 1)).symm

@[simp] theorem fin2EquivSum_zero : fin2EquivSum 0 = Sum.inl 0 := by decide

@[simp] theorem fin2EquivSum_one : fin2EquivSum 1 = Sum.inr 0 := by decide

@[simp] theorem fin2EquivSum_symm_inl : fin2EquivSum.symm (Sum.inl 0) = 0 := by decide

@[simp] theorem fin2EquivSum_symm_inr : fin2EquivSum.symm (Sum.inr 0) = 1 := by decide

/-- Canonical equivalence `tower m ≃ Fin m` identifying the inductive degree tower with `Fin m`. -/
def towerEquivFin : (m : ℕ) → tower m ≃ Fin m
  | 0 => Equiv.refl (Fin 0)
  | m + 1 =>
    ((towerEquivFin m).sumCongr (Equiv.refl (Fin 1))).trans (finSumFinEquiv (m := m) (n := 1))

@[simp] theorem towerEquivFin_zero : towerEquivFin 0 = Equiv.refl (Fin 0) := rfl

theorem towerEquivFin_succ (m : ℕ) :
    towerEquivFin (m + 1) =
      ((towerEquivFin m).sumCongr (Equiv.refl (Fin 1))).trans (finSumFinEquiv (m := m) (n := 1)) :=
  rfl

theorem towerEquivFin_two :
    towerEquivFin 2 = ((towerEquivFin 1).sumCongr (Equiv.refl (Fin 1))).trans fin2EquivSum.symm :=
  rfl

/-! ## Reindexing along an index equivalence -/

section Reindex

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

private theorem posDef_submatrix_equiv (e : m ≃ n) {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    (Y.submatrix e e).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_submatrix]
    have hsym : Yᵀ = Y := by simpa [IsHermitian] using hY.isHermitian
    rw [hsym]
  · let y : n → ℝ := fun j => x (e.symm j)
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      ext i
      have := congrFun h0 (e i)
      simpa [y] using this
    have hpos := hY.dotProduct_mulVec_pos hy
    have heq : star x ⬝ᵥ (Y.submatrix e e *ᵥ x) = star y ⬝ᵥ (Y *ᵥ y) := by
      simp only [dotProduct, mulVec, submatrix_apply, star_trivial, y]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv e _ _ fun j => by simp
    rw [heq]
    exact hpos

private theorem posSemidef_submatrix_equiv (e : m ≃ n) {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    (Y.submatrix e e).PosSemidef :=
  hY.submatrix e

theorem isSiegel_submatrix (e : m ≃ n) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    IsSiegel (Z.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_submatrix, hZ.1.eq]
  · have hmap : (Z.submatrix e e).map Complex.im = (Z.map Complex.im).submatrix e e := rfl
    rw [hmap]
    exact posDef_submatrix_equiv e hZ.2

/-- Reindexing the Siegel upper half-space along an equivalence `e : m ≃ n`. -/
def reindexSiegel (e : m ≃ n) : SiegelUpperHalfSpace n ≃ SiegelUpperHalfSpace m where
  toFun Z := ⟨Z.1.submatrix e e, isSiegel_submatrix e Z.2⟩
  invFun W := ⟨W.1.submatrix e.symm e.symm, isSiegel_submatrix e.symm W.2⟩
  left_inv Z := Subtype.ext (by ext i j; simp)
  right_inv W := Subtype.ext (by ext i j; simp)

@[simp] theorem reindexSiegel_val (e : m ≃ n) (Z : SiegelUpperHalfSpace n) :
    (reindexSiegel e Z).1 = Z.1.submatrix e e := rfl

@[simp] theorem reindexSiegel_symm (e : m ≃ n) :
    (reindexSiegel e).symm = reindexSiegel e.symm := rfl

/-- The underlying matrix reindexing `Matrix (m ⊕ m) (m ⊕ m) R → Matrix (n ⊕ n) (n ⊕ n) R`. -/
def reindexSpMatrix (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  M.submatrix (e.symm.sumCongr e.symm) (e.symm.sumCongr e.symm)

theorem reindexSpMatrix_one (e : m ≃ n) {R : Type*} [Zero R] [One R] :
    reindexSpMatrix e (1 : Matrix (m ⊕ m) (m ⊕ m) R) = 1 := by
  ext (i | i) (j | j) <;> simp [reindexSpMatrix, Matrix.one_apply]

theorem reindexSpMatrix_mul (e : m ≃ n) {R : Type*} [NonUnitalNonAssocSemiring R]
    (M N : Matrix (m ⊕ m) (m ⊕ m) R) :
    reindexSpMatrix e (M * N) = reindexSpMatrix e M * reindexSpMatrix e N := by
  ext i j
  simp only [reindexSpMatrix, submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (e.sumCongr e) _ _ fun k => by simp

theorem reindexSpMatrix_transpose (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    reindexSpMatrix e Mᵀ = (reindexSpMatrix e M)ᵀ := by
  ext i j
  rfl

theorem reindexSpMatrix_J (e : m ≃ n) (R : Type*) [CommRing R] :
    reindexSpMatrix e (Matrix.J m R) = Matrix.J n R := by
  ext (i | i) (j | j) <;>
    simp [reindexSpMatrix, Matrix.J, Matrix.one_apply]

/-- Reindexing the symplectic group along an equivalence `e : m ≃ n`. -/
def reindexSp (e : m ≃ n) (R : Type*) [CommRing R] :
    symplecticGroup m R ≃* symplecticGroup n R where
  toFun M := ⟨reindexSpMatrix e M.1, by
    rw [SymplecticGroup.mem_iff]
    have h := SymplecticGroup.mem_iff.mp M.2
    have h' := congrArg (reindexSpMatrix e) h
    simpa only [reindexSpMatrix_mul, reindexSpMatrix_transpose, reindexSpMatrix_J] using h'⟩
  invFun N := ⟨reindexSpMatrix e.symm N.1, by
    rw [SymplecticGroup.mem_iff]
    have h := SymplecticGroup.mem_iff.mp N.2
    have h' := congrArg (reindexSpMatrix e.symm) h
    simpa only [reindexSpMatrix_mul, reindexSpMatrix_transpose, reindexSpMatrix_J] using h'⟩
  left_inv M := Subtype.ext (by ext (i | i) (j | j) <;> simp [reindexSpMatrix])
  right_inv N := Subtype.ext (by ext (i | i) (j | j) <;> simp [reindexSpMatrix])
  map_mul' M N := Subtype.ext (reindexSpMatrix_mul e M.1 N.1)

@[simp] theorem reindexSp_val (e : m ≃ n) (R : Type*) [CommRing R] (M : symplecticGroup m R) :
    (reindexSp e R M).1 = reindexSpMatrix e M.1 := rfl

theorem reindexSp_ofInt (e : m ≃ n) (γ : symplecticGroup m ℤ) :
    ofInt (reindexSp e ℤ γ) = reindexSp e ℝ (ofInt γ) := by
  apply Subtype.ext
  ext (i | i) (j | j) <;> rfl

theorem submatrix_mul_equiv (e : m ≃ n) {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix n n R) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ fun k => rfl).symm

theorem submatrix_num (e : m ≃ n) (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix n n ℂ) :
    (num (reindexSpMatrix e M) Z).submatrix e e = num M (Z.submatrix e e) := by
  have h11 : (cx (reindexSpMatrix e M).toBlocks₁₁).submatrix e e = cx M.toBlocks₁₁ := by
    ext i j; simp [cx, reindexSpMatrix, Matrix.toBlocks₁₁]
  have h12 : (cx (reindexSpMatrix e M).toBlocks₁₂).submatrix e e = cx M.toBlocks₁₂ := by
    ext i j; simp [cx, reindexSpMatrix, Matrix.toBlocks₁₂]
  have hadd : (cx (reindexSpMatrix e M).toBlocks₁₁ * Z + cx (reindexSpMatrix e M).toBlocks₁₂).submatrix e e =
      (cx (reindexSpMatrix e M).toBlocks₁₁ * Z).submatrix e e +
        (cx (reindexSpMatrix e M).toBlocks₁₂).submatrix e e := by
    ext i j; rfl
  rw [num, hadd, submatrix_mul_equiv, h11, h12, num]

theorem submatrix_den (e : m ≃ n) (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix n n ℂ) :
    (den (reindexSpMatrix e M) Z).submatrix e e = den M (Z.submatrix e e) := by
  have h21 : (cx (reindexSpMatrix e M).toBlocks₂₁).submatrix e e = cx M.toBlocks₂₁ := by
    ext i j; simp [cx, reindexSpMatrix, Matrix.toBlocks₂₁]
  have h22 : (cx (reindexSpMatrix e M).toBlocks₂₂).submatrix e e = cx M.toBlocks₂₂ := by
    ext i j; simp [cx, reindexSpMatrix, Matrix.toBlocks₂₂]
  have hadd : (cx (reindexSpMatrix e M).toBlocks₂₁ * Z + cx (reindexSpMatrix e M).toBlocks₂₂).submatrix e e =
      (cx (reindexSpMatrix e M).toBlocks₂₁ * Z).submatrix e e +
        (cx (reindexSpMatrix e M).toBlocks₂₂).submatrix e e := by
    ext i j; rfl
  rw [den, hadd, submatrix_mul_equiv, h21, h22, den]

theorem j_reindexSpMatrix (e : m ≃ n) (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix n n ℂ) :
    j (reindexSpMatrix e M) Z = j M (Z.submatrix e e) := by
  rw [j, j, ← submatrix_den e M Z]
  exact (Matrix.det_reindex_self e.symm (den (reindexSpMatrix e M) Z)).symm

theorem submatrix_act (e : m ≃ n) {M : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hM : M ∈ symplecticGroup m ℝ) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    (act (reindexSpMatrix e M) Z).submatrix e e = act M (Z.submatrix e e) := by
  have hD : IsUnit (den M (Z.submatrix e e)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_den hM (isSiegel_submatrix e hZ))
  have hD' : IsUnit (den (reindexSpMatrix e M) Z).det := by
    rwa [← j, j_reindexSpMatrix]
  have hinv : (den (reindexSpMatrix e M) Z)⁻¹.submatrix e e = (den M (Z.submatrix e e))⁻¹ := by
    symm
    apply inv_eq_right_inv
    rw [← submatrix_den e M Z, ← submatrix_mul_equiv, mul_nonsing_inv _ hD']
    ext i j
    simp [Matrix.one_apply]
  rw [act, submatrix_mul_equiv, submatrix_num, hinv, act]

theorem reindexSiegel_smul (e : m ≃ n) (M : symplecticGroup m ℝ) (Z : SiegelUpperHalfSpace n) :
    reindexSiegel e (reindexSp e ℝ M • Z) = M • reindexSiegel e Z :=
  Subtype.ext (submatrix_act e M.2 Z.2)

theorem fpair_submatrix_equiv (e : m ≃ n) (M : Matrix m m ℤ) (Z : Matrix n n ℂ) :
    fpair M (Z.submatrix e e) = fpair (M.submatrix e.symm e.symm) Z := by
  simp only [fpair, submatrix_apply]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp

/-- Transport a Siegel modular form along an index equivalence `e : m ≃ n`. -/
noncomputable def SiegelModularForm.reindex {k : ℤ} (e : m ≃ n) (F : SiegelModularForm n k) :
    SiegelModularForm m k where
  toFun W := F (reindexSiegel e.symm W)
  holo := by
    let L : (m → m → ℂ) → (n → n → ℂ) := fun X i j => X (e.symm i) (e.symm j)
    have hL : Differentiable ℂ L := by
      refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
      let hproj : (m → m → ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (e.symm j) : (m → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.proj (e.symm i) : (m → m → ℂ) →L[ℂ] (m → ℂ))
      have hproj_eq : (fun x : m → m → ℂ => L x i j) = hproj := by
        ext x
        rfl
      rw [hproj_eq]
      exact hproj.differentiable
    have hsym : ∀ X : m → m → ℂ,
        symPart (Matrix.of (L X)) = (symPart (Matrix.of X)).submatrix e.symm e.symm :=
      fun _ => rfl
    have hmaps : Set.MapsTo L (domain m) (domain n) := by
      intro X hX
      change IsSiegel (symPart (Matrix.of (L X)))
      rw [hsym]
      exact isSiegel_submatrix e.symm hX
    refine (F.holo.comp hL.differentiableOn hmaps).congr fun X hX => ?_
    simp only [Function.comp_apply]
    rw [extend_apply hX, extend_apply (hmaps hX)]
    rfl
  slash_eq γ := by
    funext W
    rw [slash_apply]
    have hsmul : reindexSiegel e.symm (ofInt γ • W) =
        ofInt (reindexSp e ℤ γ) • reindexSiegel e.symm W := by
      rw [reindexSp_ofInt]
      apply (reindexSiegel e).injective
      rw [reindexSiegel_smul]
      change reindexSiegel e (reindexSiegel e.symm (ofInt γ • W)) =
        ofInt γ • reindexSiegel e (reindexSiegel e.symm W)
      rw [← reindexSiegel_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hj : j (ofInt γ).1 W.1 = j (ofInt (reindexSp e ℤ γ)).1 (reindexSiegel e.symm W).1 := by
      rw [reindexSp_ofInt, reindexSp_val]
      have h := j_reindexSpMatrix e (ofInt γ).1 (reindexSiegel e.symm W).1
      simpa using h.symm
    change j (ofInt γ).1 W.1 ^ (-k) * F (reindexSiegel e.symm (ofInt γ • W)) =
      F (reindexSiegel e.symm W)
    rw [hsmul, hj]
    exact congrFun (F.slash_eq (reindexSp e ℤ γ)) (reindexSiegel e.symm W)
  bdd := by
    obtain ⟨c, B, hB⟩ := F.bdd
    refine ⟨c, B, fun W hW => hB (reindexSiegel e.symm W) ?_⟩
    have hsub : (reindexSiegel e.symm W).1.map Complex.im - c • (1 : Matrix n n ℝ) =
        (W.1.map Complex.im - c • (1 : Matrix m m ℝ)).submatrix e.symm e.symm := by
      ext i j
      simp [Matrix.one_apply]
    rw [hsub]
    exact posSemidef_submatrix_equiv e.symm hW

@[simp] theorem SiegelModularForm.reindex_apply {k : ℤ} (e : m ≃ n) (F : SiegelModularForm n k)
    (W : SiegelUpperHalfSpace m) :
    F.reindex e W = F (reindexSiegel e.symm W) := rfl

theorem SiegelModularForm.reindex_apply_reindexSiegel {k : ℤ} (e : m ≃ n)
    (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n) :
    F.reindex e (reindexSiegel e Z) = F Z := by
  rw [SiegelModularForm.reindex_apply, ← reindexSiegel_symm, Equiv.symm_apply_apply]

theorem SiegelModularForm.reindex_reindex {k : ℤ} (e₁ : m ≃ n) (e₂ : n ≃ p)
    (F : SiegelModularForm p k) :
    (F.reindex e₂).reindex e₁ = F.reindex (e₁.trans e₂) := by
  ext W
  rfl

theorem SiegelModularForm.reindex_symm_reindex {k : ℤ} (e : m ≃ n)
    (F : SiegelModularForm n k) :
    (F.reindex e).reindex e.symm = F := by
  ext Z
  rw [SiegelModularForm.reindex_apply, SiegelModularForm.reindex_apply]
  congr 1
  exact (reindexSiegel e).left_inv Z

/-- Fourier coefficients transform by submatrix reindexing. -/
theorem SiegelModularForm.reindex_coeff {k : ℤ} (e : m ≃ n) (F : SiegelModularForm n k)
    (M : Matrix m m ℤ) :
    (F.reindex e).coeff M = F.coeff (M.submatrix e.symm e.symm) := by
  have hZ : IsSiegel ((Complex.I : ℂ) • cx (1 : Matrix m m ℝ)) := isSiegel_I_smul_cx PosDef.one
  let subEq : Matrix m m ℤ ≃ Matrix n n ℤ :=
    { toFun := fun A => A.submatrix e.symm e.symm
      invFun := fun B => B.submatrix e e
      left_inv := fun A => by ext i j; simp
      right_inv := fun B => by ext i j; simp }
  have hZ' : IsSiegel (((Complex.I : ℂ) • cx (1 : Matrix m m ℝ)).submatrix e.symm e.symm) :=
    isSiegel_submatrix e.symm hZ
  have hpair : ∀ (A : Matrix m m ℤ) (W : Matrix m m ℂ),
      fpair A W = fpair (subEq A) (W.submatrix e.symm e.symm) := fun A W => by
    have h := fpair_submatrix_equiv e A (W.submatrix e.symm e.symm)
    simpa [subEq] using h
  refine (F.reindex e).coeff_eq_of_hasSum (b := fun A => F.coeff (subEq A))
    (fun A hA => F.coeff_eq_zero_of_not_isSymm fun h => hA (by
      rw [IsSymm]; ext i j
      have := congrFun (congrFun h (e i)) (e j)
      simpa [subEq] using this))
    hZ ?_ (fun x => ?_) M
  · have hs := (F.summable_norm_fourier hZ').comp_injective subEq.injective
    refine hs.congr fun A => ?_
    simp only [Function.comp_apply, hpair]
  · rw [slice_eq _ hZ x]
    have hW : IsSiegel (((Complex.I : ℂ) • cx (1 : Matrix m m ℝ)) + cx (symOf x)) :=
      isSiegel_add_cx hZ (symOf_isSymm x)
    have hF := F.hasSum_fourier (reindexSiegel e.symm ⟨_, hW⟩)
    have hF' := (subEq.hasSum_iff).mpr hF
    refine hF'.congr_fun fun A => ?_
    simp only [Function.comp_apply, hpair]
    rfl

/-- Naturality of `SiegelModularForm.phi` with respect to index reindexing. -/
theorem SiegelModularForm.phi_reindex {k : ℤ} (e : m ≃ n)
    (F : SiegelModularForm (n ⊕ Fin 1) k) :
    (F.reindex (e.sumCongr (Equiv.refl (Fin 1)))).phi = F.phi.reindex e := by
  ext W
  rw [SiegelModularForm.phi_apply, SiegelModularForm.reindex_apply, SiegelModularForm.phi_apply]
  let subEq : Matrix m m ℤ ≃ Matrix n n ℤ :=
    { toFun := fun A => A.submatrix e.symm e.symm
      invFun := fun B => B.submatrix e e
      left_inv := fun A => by ext i j; simp
      right_inv := fun B => by ext i j; simp }
  rw [← subEq.tsum_eq]
  refine tsum_congr fun M => ?_
  have hpad : (padZero M).submatrix (e.sumCongr (Equiv.refl (Fin 1))).symm
      (e.sumCongr (Equiv.refl (Fin 1))).symm = padZero (subEq M) := by
    ext (i | i) (j | j) <;> simp [padZero, subEq]
  rw [SiegelModularForm.reindex_coeff, hpad]
  have hpair := fpair_submatrix_equiv e M (W.1.submatrix e.symm e.symm)
  have hpair' : fpair M W.1 = fpair (subEq M) (W.1.submatrix e.symm e.symm) := by
    simpa [subEq] using hpair
  rw [hpair']
  rfl

end Reindex

/-! ## Agreement between `siegelPhi` and `phi` in degree two -/

section DegreeTwoAgreement

variable {k : ℤ}

private theorem padZero_m1_submatrix (n : ℤ) :
    (padZero (DegreeOne.m1 (2 * n))).submatrix fin2EquivSum fin2EquivSum = fjMatrix 0 n 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padZero, fjMatrix, DegreeOne.m1]

/-- **Exact agreement between `SiegelModularForm.siegelPhi` and `SiegelModularForm.phi`**:
for any degree-2 Siegel modular form `F`, the degree-2 operator `F.siegelPhi` (defined via
Fourier–Jacobi coefficients) agrees pointwise with the general operator `phi` (defined via
the boundary limit `lim_{t → ∞} F(diag(Z, it))`) after transporting along `fin2EquivSum` and
`DegreeOne.toSiegel`. -/
theorem siegelPhi_eq_phi (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    F.siegelPhi z = (F.reindex fin2EquivSum.symm).phi (DegreeOne.toSiegel z) := by
  set G : SiegelModularForm (Fin 1 ⊕ Fin 1) k := F.reindex fin2EquivSum.symm with hG
  have h1 := F.hasSum_siegelPhi z
  have hphi : HasSum (fun M : Matrix (Fin 1) (Fin 1) ℤ =>
      G.coeff (padZero M) * cexp (π * Complex.I * fpair M (DegreeOne.toSiegel z).1))
      (G.phi (DegreeOne.toSiegel z)) := by
    rw [G.phi_apply]
    exact (G.summable_norm_phiTerm (DegreeOne.toSiegel z)).of_norm.hasSum
  let ι : ℕ → Matrix (Fin 1) (Fin 1) ℤ := fun n => DegreeOne.m1 (2 * (n : ℤ))
  have hι : Function.Injective ι := fun a b hab => by
    have h0 := DegreeOne.m1_injective hab
    have h0' : (a : ℤ) = (b : ℤ) := mul_left_cancel₀ two_ne_zero h0
    exact_mod_cast h0'
  have hzero : ∀ M : Matrix (Fin 1) (Fin 1) ℤ, M ∉ Set.range ι →
      G.coeff (padZero M) * cexp (π * Complex.I * fpair M (DegreeOne.toSiegel z).1) = 0 := by
    intro M hM
    by_contra hne
    have hcoeff : G.coeff (padZero M) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have heven := G.even_of_coeff_ne_zero hcoeff (Sum.inl 0)
    have hnn : (0 : ℝ) ≤ ((padZero M) (Sum.inl 0) (Sum.inl 0) : ℝ) := by
      have := (G.posSemidef_of_coeff_ne_zero hcoeff).diag_nonneg (i := Sum.inl 0)
      simpa using this
    obtain ⟨m, hm⟩ := heven
    have hm_eq : M 0 0 = 2 * m := by
      have : (padZero M) (Sum.inl 0) (Sum.inl 0) = M 0 0 := rfl
      rw [this] at hm
      linarith
    have hm_nn : 0 ≤ m := by
      have hM00 : (0 : ℤ) ≤ M 0 0 := by
        have : (padZero M) (Sum.inl 0) (Sum.inl 0) = M 0 0 := rfl
        rw [this] at hnn
        exact_mod_cast hnn
      linarith
    apply hM
    refine ⟨m.toNat, ?_⟩
    rw [DegreeOne.eq_m1 M, hm_eq]
    simp only [ι, Int.toNat_of_nonneg hm_nn]
  have h2 := (hι.hasSum_iff hzero).mpr hphi
  have hfun : (fun n : ℕ => F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * (z : ℂ)))) =
      (fun M : Matrix (Fin 1) (Fin 1) ℤ =>
        G.coeff (padZero M) * cexp (π * Complex.I * fpair M (DegreeOne.toSiegel z).1)) ∘ ι := by
    funext n
    simp only [Function.comp_apply, ι]
    have hc : G.coeff (padZero (DegreeOne.m1 (2 * (n : ℤ)))) = F.coeff (fjMatrix 0 n 0) := by
      rw [hG, SiegelModularForm.reindex_coeff]
      simpa using congrArg F.coeff (padZero_m1_submatrix (n : ℤ))
    rw [hc]
    congr 2
    simp only [fpair, DegreeOne.toSiegel_val, DegreeOne.m1_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  rw [hfun] at h1
  exact h1.unique h2

/-- Reverse direction: for `G : SiegelModularForm (Fin 1 ⊕ Fin 1) k`, `G.phi` evaluated on `ℍ`
agrees with `(G.reindex fin2EquivSum).siegelPhi`. -/
theorem phi_eq_siegelPhi (G : SiegelModularForm (Fin 1 ⊕ Fin 1) k) (z : ℍ) :
    G.phi (DegreeOne.toSiegel z) = (G.reindex fin2EquivSum).siegelPhi z := by
  have h := siegelPhi_eq_phi (G.reindex fin2EquivSum) z
  rw [SiegelModularForm.reindex_symm_reindex] at h
  exact h.symm

/-- Agreement with the degree-2 stage of the inductive `tower` stack. -/
theorem siegelPhi_eq_phi_tower (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    F.siegelPhi z =
      ((F.reindex (towerEquivFin 2)).phi.reindex (towerEquivFin 1).symm) (DegreeOne.toSiegel z) := by
  have h1 : F.reindex (towerEquivFin 2) =
      (F.reindex fin2EquivSum.symm).reindex ((towerEquivFin 1).sumCongr (Equiv.refl (Fin 1))) := by
    rw [SiegelModularForm.reindex_reindex, towerEquivFin_two]
  rw [h1, SiegelModularForm.phi_reindex, SiegelModularForm.reindex_symm_reindex]
  exact siegelPhi_eq_phi F z

/-- The limit formula for `SiegelModularForm.siegelPhi`, inherited from `SiegelModularForm.tendsto_phi`. -/
theorem tendsto_siegelPhi (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    Tendsto (fun t : ℝ => F (reindexSiegel fin2EquivSum (pinch (DegreeOne.toSiegel z) t)))
      atTop (𝓝 (F.siegelPhi z)) := by
  rw [siegelPhi_eq_phi]
  simpa [SiegelModularForm.reindex_apply] using
    (F.reindex fin2EquivSum.symm).tendsto_phi (DegreeOne.toSiegel z)

end DegreeTwoAgreement

end TauTrack.Siegel
