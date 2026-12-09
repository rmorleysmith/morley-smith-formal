module

public import TauTrack.LatticeWalks.SiegelWalk
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# In characteristic 2 a Siegel residual can split with no symmetric splitting

Lattice walks (`docs/LATTICE-WALKS.md` §9), after `LatticeWalks/SiegelWalk.lean` and `LatticeWalks/CoisoWalk.lean`. The Siegel walk, and
the walk for any isotropic plane, continues along **symmetric** (coisotropic) stable complements.
When `2 ≠ 0` in `k`, averaging turns any stable complement into a symmetric one. This file shows
that in characteristic 2 this fails, so `isotropic_ribet_co` cannot conclude more than "no
coisotropic stable complement" from the walk.

The example is a representation of `GL₂(O)` on `O⁴`:
`σ(A) = (A, E₁₂·adj(A)ᵀ − A·E₁₂; 0, adj(A)ᵀ)`, the conjugate of `A ↦ diag(A, adj(A)ᵀ)` by the
unipotent `(1 E₁₂; 0 1)`.

* `exFun_mul`, `exFun_one`, `exRep`: it is multiplicative on all `2 × 2` matrices.
* `exFun_symplectic`: `σ(A)ᵀJσ(A) = det(A)·J`, a symplectic similitude with multiplier `det`. The
  corner works because `A·S = S·adj(A)ᵀ` for `S = (0 1; −1 0)` (`mul_sS`). The conjugating
  unipotent is not symplectic, since `E₁₂` is not symmetric.
* `exRep_resSplit`: `X = E₁₂` is a stable complement, in every characteristic.
* `exRep_not_symSplit`: if `2 = 0` in `k` there is **no symmetric** stable complement. The `(0,0)`
  entry of the equation at `s = (0 1; −1 0)` reads `−1 + 2z₀₁ = 0`.
* `exRep_symSplit`: if `2 ≠ 0`, `z = ½(E₁₂ + E₂₁)` is a symmetric stable complement for every `A`.
* `siegel_charTwo_padic`: the case `O = ℤ₂`.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.SiegelCharTwo

open TauTrack.LatticeWalks.SiegelWalk (ResSplit map_sylvester)

/-! ## Two `2 × 2` matrices -/

section Ring

variable {R : Type*} [CommRing R]

variable (R) in
/-- `E₁₂`. -/
def eE : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]

variable (R) in
/-- `S = E₁₂ − E₂₁ = (0 1; −1 0)`. -/
def sS : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

theorem eE_map {S : Type*} [CommRing S] (f : R →+* S) : (eE R).map f = eE S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eE]

theorem sS_map {S : Type*} [CommRing S] (f : R →+* S) : (sS R).map f = sS S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sS]

/-- **`A·S = S·adj(A)ᵀ`** for every `2 × 2` matrix `A`. -/
theorem mul_sS (A : Matrix (Fin 2) (Fin 2) R) : A * sS R = sS R * (adjugate A)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sS, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The corner `E₁₂·adj(A)ᵀ − A·E₁₂`. -/
def corner (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  eE R * (adjugate A)ᵀ - A * eE R

/-- **The example** `σ(A) = (A, E₁₂·adj(A)ᵀ − A·E₁₂; 0, adj(A)ᵀ)`. -/
def exFun (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  fromBlocks A (corner A) 0 (adjugate A)ᵀ

theorem exFun_one : exFun (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [exFun, corner, adjugate_one, fromBlocks_one]

theorem exFun_mul (A B : Matrix (Fin 2) (Fin 2) R) : exFun (A * B) = exFun A * exFun B := by
  rw [exFun, exFun, exFun, fromBlocks_multiply]
  simp only [corner, adjugate_mul_distrib, transpose_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- **`σ(A)` is a symplectic similitude with multiplier `det A`**: `σ(A)ᵀJσ(A) = det(A)·J`. -/
theorem exFun_symplectic (A : Matrix (Fin 2) (Fin 2) R) :
    (exFun A)ᵀ * J (Fin 2) R * exFun A = A.det • J (Fin 2) R := by
  have h1 : Aᵀ * (adjugate A)ᵀ = A.det • 1 := by
    rw [← transpose_mul, adjugate_mul, transpose_smul, transpose_one]
  have h2 : ((adjugate A)ᵀ)ᵀ * A = A.det • 1 := by rw [transpose_transpose, adjugate_mul]
  have hS : ((adjugate A)ᵀ)ᵀ * sS R * (adjugate A)ᵀ = A.det • sS R := by
    rw [Matrix.mul_assoc, ← mul_sS, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul]
  have hES : eE R - (eE R)ᵀ = sS R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eE, sS]
  rw [exFun, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, transpose_zero, smul_zero, smul_neg]
  rw [h1, h2]
  congr 1
  -- the corner: `adj(A)·B − Bᵀ·adj(A)ᵀ = adj(A)(E − Eᵀ)adj(A)ᵀ − det(A)(E − Eᵀ) = 0`
  have hc : (corner A)ᵀ * (adjugate A)ᵀ = ((adjugate A)ᵀ)ᵀ * corner A := by
    have key : ((adjugate A)ᵀ)ᵀ * corner A - (corner A)ᵀ * (adjugate A)ᵀ =
        ((adjugate A)ᵀ)ᵀ * (eE R - (eE R)ᵀ) * (adjugate A)ᵀ - A.det • (eE R - (eE R)ᵀ) := by
      simp only [corner, transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (adjugate A) A, adjugate_mul, h1]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_sub]
      abel
    rw [hES, hS, sub_self] at key
    exact (sub_eq_zero.mp key).symm
  rw [hc]
  abel

end Ring

/-! ## The representation of `GL₂(O)` and its reduction -/

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **The example as a representation of `GL₂(O)`.** -/
def exRep : GeneralLinearGroup (Fin 2) O →* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) O where
  toFun g := exFun (g : Matrix (Fin 2) (Fin 2) O)
  map_one' := by simp [exFun_one]
  map_mul' g h := by simp [exFun_mul]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem exRep_apply (g : GeneralLinearGroup (Fin 2) O) :
    exRep g = exFun (g : Matrix (Fin 2) (Fin 2) O) := rfl

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- `σ` lies in `GSp₄(O)` with multiplier `det`, and stabilises the Lagrangian `L = O²`. -/
theorem exRep_symplectic (g : GeneralLinearGroup (Fin 2) O) :
    (exRep g)ᵀ * J (Fin 2) O * exRep g =
      ((GeneralLinearGroup.det g : Oˣ) : O) • J (Fin 2) O ∧ (exRep g).toBlocks₂₁ = 0 := by
  refine ⟨?_, by simp [exRep_apply, exFun]⟩
  rw [exRep_apply, exFun_symplectic, GeneralLinearGroup.val_det_apply]

/-- **A symmetric stable complement** to the Lagrangian: a symmetric solution `z` of the splitting
equation. Along these the Siegel walk continues (`SiegelWalk.symplectic_step`). -/
def SymSplit {G : Type*} [Monoid G] {l : Type*} [Fintype l] [DecidableEq l]
    (σ : G → Matrix (l ⊕ l) (l ⊕ l) O) : Prop :=
  ∃ z : Matrix l l (ResidueField O), zᵀ = z ∧ ∀ g,
    (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) * z -
      z * (σ g).toBlocks₂₂.map (residue O) = 0

/-- **`σ` splits**, in every characteristic: `X = E₁₂` solves the splitting equation, already over
`O`. -/
theorem exRep_resSplit : ResSplit (exRep (O := O)) := by
  refine ⟨eE (ResidueField O), fun g => ?_⟩
  rw [← eE_map (residue O), ← map_sylvester]
  simp [exRep_apply, exFun, corner]

/-- **In characteristic 2, `σ` has no symmetric splitting.** At `s = (0 1; −1 0)` the `(0,0)` entry
of the splitting equation is `−1 + z₁₀ + z₀₁ = −1 + 2z₀₁`. -/
theorem exRep_not_symSplit (h2 : (2 : ResidueField O) = 0) : ¬ SymSplit (exRep (O := O)) := by
  rintro ⟨z, hzs, hz⟩
  let s : GeneralLinearGroup (Fin 2) O := ⟨sS O, -sS O, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sS, Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sS, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hs : ((s : GeneralLinearGroup (Fin 2) O) : Matrix (Fin 2) (Fin 2) O) = sS O := rfl
  have hadj : (adjugate (sS O))ᵀ = sS O := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sS, adjugate_fin_two, transpose_apply]
  have hcorner : corner (sS O) = !![-1, 0; 0, 1] := by
    rw [corner, hadj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eE, sS]
  have h := congrFun (congrFun (hz s) 0) 0
  have hsym : z 1 0 = z 0 1 := by
    simpa using congrFun (congrFun hzs 0) 1
  simp only [exRep_apply, hs, exFun, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₂, hadj, hcorner] at h
  simp [sS, Matrix.mul_apply, Fin.sum_univ_two] at h
  have h1 : (1 : ResidueField O) = 0 := by
    linear_combination -h + (z 0 1) * h2 + hsym
  exact one_ne_zero h1

/-- **When `2 ≠ 0`, `σ` has a symmetric splitting**, `z = ½(E₁₂ + E₂₁)`, for every `A`: then
`E₁₂ − z = ½S`, and `A·S = S·adj(A)ᵀ`. -/
theorem exRep_symSplit (h2 : (2 : ResidueField O) ≠ 0) : SymSplit (exRep (O := O)) := by
  set k := ResidueField O
  set z : Matrix (Fin 2) (Fin 2) k := (2 : k)⁻¹ • (eE k + (eE k)ᵀ) with hz
  have heT : (eE k)ᵀ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hez : eE k - z = (2 : k)⁻¹ • sS k := by
    rw [hz, heT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eE, sS]
    linear_combination -(mul_inv_cancel₀ h2)
  refine ⟨z, by rw [hz, transpose_smul, transpose_add, transpose_transpose, add_comm], fun g => ?_⟩
  set A := (g : Matrix (Fin 2) (Fin 2) O)
  have has : A.map (residue O) * sS k = sS k * ((adjugate A)ᵀ).map (residue O) := by
    have := congrArg (·.map (residue O)) (mul_sS A)
    simpa only [Matrix.map_mul, sS_map] using this
  simp only [exRep_apply, exFun, corner, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₂, Matrix.map_sub _ (map_sub _), Matrix.map_mul, eE_map]
  calc eE k * ((adjugate A)ᵀ).map (residue O) - A.map (residue O) * eE k +
        A.map (residue O) * z - z * ((adjugate A)ᵀ).map (residue O) =
      (eE k - z) * ((adjugate A)ᵀ).map (residue O) - A.map (residue O) * (eE k - z) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
    _ = (2 : k)⁻¹ • (sS k * ((adjugate A)ᵀ).map (residue O) - A.map (residue O) * sS k) := by
        rw [hez, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    _ = 0 := by rw [← has, sub_self, smul_zero]

/-! ## The `2`-adic case -/

/-- **Over `ℤ₂`**: `σ` is a representation of `GL₂(ℤ₂)` in `GSp₄(ℤ₂)` that splits modulo `2` but
has no symmetric splitting. -/
theorem siegel_charTwo_padic :
    ResSplit (exRep (O := ℤ_[2])) ∧ ¬ SymSplit (exRep (O := ℤ_[2])) := by
  refine ⟨exRep_resSplit, exRep_not_symSplit ?_⟩
  have h : ((2 : ℕ) : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := PadicInt.p_nonunit
  have h' := (residue_eq_zero_iff _).mpr h
  rw [map_natCast, Nat.cast_ofNat] at h'
  exact h'

end TauTrack.LatticeWalks.SiegelCharTwo
