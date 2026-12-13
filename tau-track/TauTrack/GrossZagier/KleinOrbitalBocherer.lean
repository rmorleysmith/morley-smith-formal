module

public import TauTrack.Siegel.KleinQuadric
public import TauTrack.Siegel.EvenQuatGram
public import TauTrack.GrossZagier.BochererBridge
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
import Mathlib.Tactic

/-!
# General Klein-Quadric Orbital Böcherer Cancellation

This module extracts the general level-independent theory behind universal all-`D` untwisted
orbital Böcherer cancellation for quaternary even positive-definite lattices:

1. **Gauss-Reduced Positive-Definite Even Binary Matrices (`reducedEvenForms D`)**:
   - `IsPosDefEvenMat2 D T`, `IsGaussReducedEvenMat2 D T`, and the kernel-computable finset
     `reducedEvenForms D` bridged to `TauCeti.reducedForms`.
   - `mem_reducedEvenForms_iff`, `exists_sl2_mem_reducedEvenForms`,
     `eq_of_mem_reducedEvenForms_of_sl2_conj`, and exact proper automorphism counts
     `autSL2Card T ∈ {2, 4, 6}`.

2. **Free `SL(2, ℤ)` Orbit-Sum Identity (`orbitalRepSum_eq_card_sl2Orbits`)**:
   - For any symmetric positive-definite even quaternary matrix `G` with integer scaled inverse
     `G * A = diag(N)` (`0 < N`) and any `D < 0`, the automorphism-weighted sum over
     `reducedEvenForms D` of `(quatRep2 G T : ℚ) / (autSL2Card T : ℚ)` equals
     `#(discrRep2Set G D / SL(2, ℤ))`.

3. **`SL(4, ℤ)` Plücker Normal Form & General Klein-Quadric Cancellation (`orbitalRepSum_eq_of_kleinIso`)**:
   - Reusing `TauTrack.Siegel.KleinQuadric` (`pf`, `wedge2`, `pluckerInt`, Cauchy–Binet
     `det_gramMat2_eq_wedge2`, `gcd6`, `actMat4`, `actPlucker4`), we prove the `SL(4, ℤ)`
     Euclidean normal form `exists_sl4_actPlucker4_eq_gcd6` on `{p ≠ 0 | pf p = 0}`, showing
     that `{X | pluckerInt X = p} / SL(2, ℤ)` depends only on `gcd6 p`.
   - **`orbitalRepSum_eq_of_kleinIso`** (and its `EvenQuatGram` corollary
     `orbitalRepSum_eq_of_kleinIso_gram`): for **any** two symmetric positive-definite even
     quaternary Gram matrices `G₁, G₂` admitting a bijection `κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)`
     preserving `pf`, `gcd6`, and intertwining `wedge2 G₂` with `wedge2 G₁`, their untwisted
     orbital representation sums agree for **every** negative discriminant `D < 0`:
     `∑ T ∈ reducedEvenForms D, quatRep2 G₁ T / #Aut(T) = ∑ T ∈ reducedEvenForms D, quatRep2 G₂ T / #Aut(T)`.
-/

@[expose] public section

open Matrix.SpecialLinearGroup TauCeti Finset MulAction
open scoped MatrixGroups BigOperators Matrix

namespace TauTrack.GrossZagier.KleinOrbitalBocherer

open TauTrack.Siegel
open TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier.BochererBridge

export TauTrack.Siegel.KleinQuadric
  (pluckerPair pluckerInt pf wedge2 gramMat2 det_gramMat2_eq_wedge2
   gcd6 dvd_gcd6_iff gcd6_dvd_entry gcd6_ne_zero_of_ne_zero gcd6_stdBasis0
   actMat4 actMat4_one actMat4_mul actPlucker4 actPlucker4_one actPlucker4_mul
   antisym_actPlucker4 pf_actPlucker4 gcd6_dvd_actPlucker4 gcd6_actPlucker4_sl4)

/-! ## Section 1: Gauss-Reduced Positive-Definite Even Binary Matrices (`reducedEvenForms D`) -/

/-- A `2 × 2` integer matrix `T` is a positive-definite even binary matrix of discriminant `D`
when `T` is symmetric with even diagonal, `0 < T 0 0`, and `(T 0 1)² - T 0 0 * T 1 1 = D`. -/
def IsPosDefEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  T 0 1 = T 1 0 ∧ Even (T 0 0) ∧ Even (T 1 1) ∧ 0 < T 0 0 ∧ (T 0 1) ^ 2 - T 0 0 * T 1 1 = D

/-- Gauss reduction conditions for a positive-definite even `2 × 2` integer matrix `T` of
discriminant `D`: `|2 * T 0 1| ≤ T 0 0 ≤ T 1 1`, with boundary normalization excluding
`2 * T 0 1 = -T 0 0` and requiring `0 ≤ T 0 1` whenever `T 0 0 = T 1 1`. -/
def IsGaussReducedEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsPosDefEvenMat2 D T ∧ |2 * T 0 1| ≤ T 0 0 ∧ T 0 0 ≤ T 1 1 ∧
    ((2 * T 0 1 = -T 0 0 → False) ∧ (T 0 0 = T 1 1 → 0 ≤ T 0 1))

/-- The even symmetric `2 × 2` Gram matrix `!![2a, b; b, 2c]` of `f = a x² + b x y + c y²`. -/
def matOfForm (f : BinaryQuadraticForm ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2 * f.a, f.b; f.b, 2 * f.c]

/-- `matOfForm` is injective on `BinaryQuadraticForm ℤ`. -/
theorem matOfForm_injective : Function.Injective matOfForm := by
  intro f g h
  have h00 : 2 * f.a = 2 * g.a := congrFun (congrFun h 0) 0
  have h01 : f.b = g.b := congrFun (congrFun h 0) 1
  have h11 : 2 * f.c = 2 * g.c := congrFun (congrFun h 1) 1
  ext <;> omega

/-- Inverse extraction `T ↦ ⟨T 0 0 / 2, T 0 1, T 1 1 / 2⟩` on even symmetric matrices. -/
def formOfMat (T : Matrix (Fin 2) (Fin 2) ℤ) : BinaryQuadraticForm ℤ :=
  ⟨T 0 0 / 2, T 0 1, T 1 1 / 2⟩

@[simp]
theorem formOfMat_matOfForm (f : BinaryQuadraticForm ℤ) : formOfMat (matOfForm f) = f := by
  ext <;> simp [formOfMat, matOfForm]

theorem matOfForm_formOfMat {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hsym : T 0 1 = T 1 0) (h00 : Even (T 0 0)) (h11 : Even (T 1 1)) :
    matOfForm (formOfMat T) = T := by
  obtain ⟨a, ha⟩ := h00
  obtain ⟨c, hc⟩ := h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matOfForm, formOfMat] <;> omega

/-- Matrix congruence `γᵀ * matOfForm f * γ` corresponds to `γ⁻¹ • f` on binary forms. -/
theorem sl2_conj_matOfForm (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * matOfForm f * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      matOfForm (γ⁻¹ • f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOfForm, Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring

theorem isPosDefEvenMat2_matOfForm_iff {D : ℤ} {f : BinaryQuadraticForm ℤ} :
    IsPosDefEvenMat2 D (matOfForm f) ↔ 0 < f.a ∧ f.discrim = D := by
  simp only [IsPosDefEvenMat2, matOfForm, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, BinaryQuadraticForm.discrim_def, discrim, true_and]
  refine ⟨fun ⟨_, _, ha, hd⟩ ↦ ⟨by omega, by linarith⟩, fun ⟨ha, hd⟩ ↦ ?_⟩
  exact ⟨even_two_mul f.a, even_two_mul f.c, by omega, by linarith⟩

theorem isGaussReducedEvenMat2_matOfForm_iff {D : ℤ} {f : BinaryQuadraticForm ℤ} :
    IsGaussReducedEvenMat2 D (matOfForm f) ↔
      0 < f.a ∧ f.discrim = D ∧ IsReducedForm f := by
  rw [IsGaussReducedEvenMat2, isPosDefEvenMat2_matOfForm_iff, isReducedForm_iff]
  have h00 : matOfForm f 0 0 = 2 * f.a := rfl
  have h01 : matOfForm f 0 1 = f.b := rfl
  have h11 : matOfForm f 1 1 = 2 * f.c := rfl
  rw [h00, h01, h11]
  have habs : |2 * f.b| = 2 * |f.b| := by
    rw [abs_mul, show |(2 : ℤ)| = 2 from rfl]
  rw [habs]
  constructor
  · rintro ⟨⟨ha, hd⟩, hba, hac, hneg, heq⟩
    refine ⟨ha, hd, by omega, by omega, fun h ↦ ?_⟩
    rcases h with h1 | h2
    · by_cases hb : 0 ≤ f.b
      · exact hb
      · rw [abs_of_neg (by omega)] at h1
        exact False.elim (hneg (by omega))
    · exact heq (by omega)
  · rintro ⟨ha, hd, hba, hac, hbd⟩
    refine ⟨⟨ha, hd⟩, by omega, by omega, fun hneg ↦ ?_,
      fun heq ↦ hbd (Or.inr (by omega))⟩
    have h1 : |f.b| = f.a := by
      rw [abs_of_neg (by omega)]
      omega
    have := hbd (Or.inl h1)
    omega

/-- Every positive-definite even `2 × 2` matrix of discriminant `D` satisfies `D < 0` once
`|2 * T 0 1| ≤ T 0 0 ≤ T 1 1` (in fact `D ≤ -3`). -/
theorem discr_neg_of_isGaussReducedEvenMat2 {D : ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsGaussReducedEvenMat2 D T) : D < 0 := by
  obtain ⟨⟨_, _, _, hpos, hd⟩, hba, hac, _⟩ := hT
  have hsq : (2 * T 0 1) ^ 2 ≤ (T 0 0) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos hpos])
  have hmul : (T 0 0) ^ 2 ≤ T 0 0 * T 1 1 := by nlinarith
  nlinarith

/-- The finite set of Gauss-reduced positive-definite even `2 × 2` integer matrices of
discriminant `D`, computed by mapping `TauCeti.reducedForms |D|` under `matOfForm`. -/
def reducedEvenForms (D : ℤ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  if D < 0 then
    (TauCeti.reducedForms D.natAbs).map ⟨matOfForm, matOfForm_injective⟩
  else ∅

/-- Exact membership characterization for `reducedEvenForms D`: `T ∈ reducedEvenForms D` if and
only if `IsGaussReducedEvenMat2 D T`. -/
theorem mem_reducedEvenForms_iff {D : ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ} :
    T ∈ reducedEvenForms D ↔ IsGaussReducedEvenMat2 D T := by
  unfold reducedEvenForms
  split_ifs with hD
  · have hn0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
    have hD_eq : -((D.natAbs : ℕ) : ℤ) = D := by omega
    rw [Finset.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      have ha : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hf
      obtain ⟨hd, hred⟩ := (TauCeti.mem_reducedForms hn0).mp hf
      rw [hD_eq] at hd
      exact isGaussReducedEvenMat2_matOfForm_iff.mpr ⟨ha, hd, hred⟩
    · intro hT
      have hsym : T 0 1 = T 1 0 := hT.1.1
      have h00 : Even (T 0 0) := hT.1.2.1
      have h11 : Even (T 1 1) := hT.1.2.2.1
      refine ⟨formOfMat T, ?_, matOfForm_formOfMat hsym h00 h11⟩
      rw [← matOfForm_formOfMat hsym h00 h11, isGaussReducedEvenMat2_matOfForm_iff] at hT
      rw [TauCeti.mem_reducedForms hn0, hD_eq]
      exact ⟨hT.2.1, hT.2.2⟩
  · simp only [Finset.notMem_empty, false_iff]
    exact fun hT ↦ hD (discr_neg_of_isGaussReducedEvenMat2 hT)

/-- **Gauss Reduction Existence**: every positive-definite even `2 × 2` integer matrix `T` of
negative discriminant `D < 0` is `SL(2, ℤ)`-conjugate to an element of `reducedEvenForms D`. -/
theorem exists_sl2_mem_reducedEvenForms {D : ℤ} (hD : D < 0) {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsPosDefEvenMat2 D T) :
    ∃ γ : SL(2, ℤ),
      ((γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ)) ∈
        reducedEvenForms D := by
  have hsym : T 0 1 = T 1 0 := hT.1
  have h00 : Even (T 0 0) := hT.2.1
  have h11 : Even (T 0 0) ∧ Even (T 1 1) := ⟨hT.2.1, hT.2.2.1⟩
  have hn0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
  have : NeZero D.natAbs := ⟨hn0⟩
  have hD_eq : -((D.natAbs : ℕ) : ℤ) = D := by omega
  set f := formOfMat T
  have hTf : T = matOfForm f := (matOfForm_formOfMat hsym h00 h11.2).symm
  rw [hTf, isPosDefEvenMat2_matOfForm_iff] at hT
  have hf_pos : f ∈ BinaryQuadraticForm.posDef D.natAbs :=
    BinaryQuadraticForm.mem_posDef.mpr ⟨hT.2.trans hD_eq.symm, hT.1⟩
  obtain ⟨δ, hδ⟩ := BinaryQuadraticForm.exists_smul_isReducedForm ⟨f, hf_pos⟩
  refine ⟨δ⁻¹, ?_⟩
  rw [hTf, sl2_conj_matOfForm, inv_inv, mem_reducedEvenForms_iff,
    isGaussReducedEvenMat2_matOfForm_iff]
  have hpos' := (δ • (⟨f, hf_pos⟩ : BinaryQuadraticForm.posDef D.natAbs)).2
  rw [BinaryQuadraticForm.mem_posDef] at hpos'
  exact ⟨hpos'.2, hpos'.1.trans hD_eq, hδ⟩

/-- **Gauss Reduction Uniqueness**: two matrices in `reducedEvenForms D` that are `SL(2, ℤ)`
conjugate are equal. -/
theorem eq_of_mem_reducedEvenForms_of_sl2_conj {D : ℤ} {T₁ T₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hT₁ : T₁ ∈ reducedEvenForms D) (hT₂ : T₂ ∈ reducedEvenForms D) (γ : SL(2, ℤ))
    (hconj :
      T₂ = (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T₁ * (γ : Matrix (Fin 2) (Fin 2) ℤ)) :
    T₁ = T₂ := by
  have hD : D < 0 := discr_neg_of_isGaussReducedEvenMat2 (mem_reducedEvenForms_iff.mp hT₁)
  have hn0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
  have : NeZero D.natAbs := ⟨hn0⟩
  unfold reducedEvenForms at hT₁ hT₂
  rw [ite_eq_left hD, Finset.mem_map] at hT₁ hT₂
  obtain ⟨f₁, hf₁, rfl⟩ := hT₁
  obtain ⟨f₂, hf₂, rfl⟩ := hT₂
  dsimp only [Function.Embedding.coeFn_mk] at hconj ⊢
  rw [sl2_conj_matOfForm] at hconj
  have hfeq : f₂ = γ⁻¹ • f₁ := matOfForm_injective hconj
  have hp₁ := BinaryQuadraticForm.mem_posDef_of_mem_reducedForms hf₁
  have hp₂ := BinaryQuadraticForm.mem_posDef_of_mem_reducedForms hf₂
  have hr₁ : IsReducedForm (⟨f₁, hp₁⟩ : BinaryQuadraticForm.posDef D.natAbs).val :=
    ((TauCeti.mem_reducedForms hn0).mp hf₁).2
  have hr₂ : IsReducedForm (⟨f₂, hp₂⟩ : BinaryQuadraticForm.posDef D.natAbs).val :=
    ((TauCeti.mem_reducedForms hn0).mp hf₂).2
  have horb : (Quotient.mk'' (⟨f₂, hp₂⟩ : BinaryQuadraticForm.posDef D.natAbs) :
      orbitRel.Quotient SL(2, ℤ) (BinaryQuadraticForm.posDef D.natAbs)) =
      Quotient.mk'' ⟨f₁, hp₁⟩ :=
    Quotient.sound' ⟨γ⁻¹, Subtype.ext hfeq.symm⟩
  have hinj := BinaryQuadraticForm.orbit_mk_injOn_isReducedForm hr₂ hr₁ horb
  exact congrArg matOfForm (congrArg Subtype.val hinj.symm)

/-- Proper `SL(2, ℤ)`-automorphism cardinality `#autSL2(T)`. -/
noncomputable def autSL2Card (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.card (autSL2 T)

/-- For `T = matOfForm f` (`f ∈ posDef n`), `autSL2 T` coincides with the `SL(2, ℤ)`-stabilizer
of `f`. -/
theorem autSL2_matOfForm_eq_stabilizer {n : ℕ} [NeZero n]
    (f : BinaryQuadraticForm.posDef n) :
    autSL2 (matOfForm f.val) =
      (MulAction.stabilizer SL(2, ℤ) f : Set SL(2, ℤ)) := by
  ext γ
  simp only [autSL2, Set.mem_ofPred_eq, sl2_conj_matOfForm, matOfForm_injective.eq_iff,
    SetLike.mem_coe]
  rw [← inv_mem_iff (G := SL(2, ℤ)), MulAction.mem_stabilizer_iff]
  exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

/-- Every positive-definite even `2 × 2` matrix `T` of negative discriminant `D < 0` has finite
proper automorphism group `autSL2 T` of positive cardinality (`autSL2Card T ∈ {2, 4, 6}`). -/
theorem autSL2Card_eq_stabilizer {D : ℤ} (hD : D < 0) {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsPosDefEvenMat2 D T) :
    ∃ (n : ℕ) (_ : NeZero n) (f : BinaryQuadraticForm.posDef n),
      T = matOfForm f.val ∧
        autSL2 T = (MulAction.stabilizer SL(2, ℤ) f : Set SL(2, ℤ)) ∧
        0 < autSL2Card T := by
  have hsym : T 0 1 = T 1 0 := hT.1
  have h00 : Even (T 0 0) := hT.2.1
  have h11 : Even (T 1 1) := hT.2.2.1
  have hn0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
  let inst : NeZero D.natAbs := ⟨hn0⟩
  have hD_eq : -((D.natAbs : ℕ) : ℤ) = D := by omega
  set f₀ := formOfMat T
  have hTf : T = matOfForm f₀ := (matOfForm_formOfMat hsym h00 h11).symm
  rw [hTf, isPosDefEvenMat2_matOfForm_iff] at hT
  let f : BinaryQuadraticForm.posDef D.natAbs :=
    ⟨f₀, BinaryQuadraticForm.mem_posDef.mpr ⟨hT.2.trans hD_eq.symm, hT.1⟩⟩
  have haut : autSL2 T = (MulAction.stabilizer SL(2, ℤ) f : Set SL(2, ℤ)) := by
    rw [hTf]
    exact autSL2_matOfForm_eq_stabilizer f
  have hcard :
      autSL2Card T =
        Nat.card (MulAction.stabilizer SL(2, ℤ) (BinaryQuadraticForm.root f)) := by
    rw [autSL2Card, haut, BinaryQuadraticForm.stabilizer_root]
    rfl
  have hpos : 0 < autSL2Card T := by
    rw [hcard, TauCeti.ModularGroup.card_stabilizer_eq_two_mul_card_stabilizer_psl]
    have hp := TauCeti.ModularGroup.ellipticOrder_pos (Quotient.mk'' (BinaryQuadraticForm.root f))
    rw [TauCeti.ModularGroup.ellipticOrder_mk] at hp
    omega
  exact ⟨D.natAbs, inst, f, hTf, haut, hpos⟩

theorem autSL2Card_pos_of_isPosDefEvenMat2 {D : ℤ} (hD : D < 0) {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsPosDefEvenMat2 D T) : 0 < autSL2Card T :=
  (autSL2Card_eq_stabilizer hD hT).choose_spec.choose_spec.choose_spec.2.2

theorem finite_autSL2_of_isPosDefEvenMat2 {D : ℤ} (hD : D < 0) {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : IsPosDefEvenMat2 D T) : (autSL2 T).Finite :=
  Nat.finite_of_card_ne_zero (autSL2Card_pos_of_isPosDefEvenMat2 hD hT).ne'

theorem autSL2Card_pos_of_mem_reducedEvenForms {D : ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : T ∈ reducedEvenForms D) : 0 < autSL2Card T := by
  have hred := mem_reducedEvenForms_iff.mp hT
  exact autSL2Card_pos_of_isPosDefEvenMat2 (discr_neg_of_isGaussReducedEvenMat2 hred) hred.1

/-- Explicit evaluation of `autSL2Card T` on any Gauss-reduced matrix `T ∈ reducedEvenForms D`:
`4` when `T 0 1 = 0 ∧ T 0 0 = T 1 1`, `6` when `T 0 0 = 2 * T 0 1 ∧ T 0 0 = T 1 1`, and `2`
otherwise. -/
theorem autSL2Card_of_mem_reducedEvenForms {D : ℤ} {T : Matrix (Fin 2) (Fin 2) ℤ}
    (hT : T ∈ reducedEvenForms D) :
    autSL2Card T =
      if T 0 1 = 0 ∧ T 0 0 = T 1 1 then 4
      else if T 0 0 = 2 * T 0 1 ∧ T 0 0 = T 1 1 then 6
      else 2 := by
  have hred := mem_reducedEvenForms_iff.mp hT
  have hD := discr_neg_of_isGaussReducedEvenMat2 hred
  have hn0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD.ne
  have : NeZero D.natAbs := ⟨hn0⟩
  unfold reducedEvenForms at hT
  rw [ite_eq_left hD, Finset.mem_map] at hT
  obtain ⟨f, hf, hTf⟩ := hT
  have hTf' : T = matOfForm f := hTf.symm
  subst hTf'
  have hp := BinaryQuadraticForm.mem_posDef_of_mem_reducedForms hf
  have hrf : IsReducedForm (⟨f, hp⟩ : BinaryQuadraticForm.posDef D.natAbs).val :=
    ((TauCeti.mem_reducedForms hn0).mp hf).2
  have hw := BinaryQuadraticForm.reducedFormWeight_eq_two_div_card_stabilizer ⟨f, hp⟩ hrf
  have hcard :
      autSL2Card (matOfForm f) =
        Nat.card
          (MulAction.stabilizer SL(2, ℤ) (⟨f, hp⟩ : BinaryQuadraticForm.posDef D.natAbs)) := by
    rw [autSL2Card, autSL2_matOfForm_eq_stabilizer ⟨f, hp⟩]
    rfl
  have hcpos : 0 < autSL2Card (matOfForm f) :=
    autSL2Card_pos_of_isPosDefEvenMat2 hD hred.1
  rw [← hcard] at hw
  have hcne : (autSL2Card (matOfForm f) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
  dsimp only [TauCeti.reducedFormWeight] at hw
  split_ifs with h1 h2
  · have h1f : f.b = 0 ∧ f.a = f.c := ⟨h1.1, by
      have ha : 2 * f.a = 2 * f.c := h1.2
      omega⟩
    rw [ite_eq_left h1f] at hw
    have hq : (autSL2Card (matOfForm f) : ℚ) = 4 := by
      rw [eq_div_iff hcne] at hw
      linarith
    exact_mod_cast hq
  · have h1f : ¬(f.b = 0 ∧ f.a = f.c) := fun ⟨hb, hac⟩ ↦ h1 ⟨hb, by
      show 2 * f.a = 2 * f.c
      omega⟩
    have h2f : f.a = f.b ∧ f.b = f.c := by
      have hab : 2 * f.a = 2 * f.b := h2.1
      have hac : 2 * f.a = 2 * f.c := h2.2
      omega
    rw [ite_eq_right h1f, ite_eq_left h2f] at hw
    have hq : (autSL2Card (matOfForm f) : ℚ) = 6 := by
      rw [eq_div_iff hcne] at hw
      linarith
    exact_mod_cast hq
  · have h1f : ¬(f.b = 0 ∧ f.a = f.c) := fun ⟨hb, hac⟩ ↦ h1 ⟨hb, by
      show 2 * f.a = 2 * f.c
      omega⟩
    have h2f : ¬(f.a = f.b ∧ f.b = f.c) := fun ⟨hab, hbc⟩ ↦ h2 ⟨by
      show 2 * f.a = 2 * f.b
      omega, by
      show 2 * f.a = 2 * f.c
      omega⟩
    rw [ite_eq_right h1f, ite_eq_right h2f] at hw
    have hq : (autSL2Card (matOfForm f) : ℚ) = 2 := by
      rw [eq_div_iff hcne] at hw
      linarith
    exact_mod_cast hq

/-! ## Section 2: Free `SL(2, ℤ)` Orbit-Sum Identity -/

theorem mem_quatRep2Set_iff_gramMat2 {G : Matrix (Fin 4) (Fin 4) ℤ}
    {T : Matrix (Fin 2) (Fin 2) ℤ} {X : Fin 2 → Fin 4 → ℤ} :
    X ∈ quatRep2Set G T ↔ gramMat2 G X = T := by
  simp only [quatRep2Set, Set.mem_ofPred_eq, gramMat2, ← Matrix.ext_iff, Matrix.of_apply]

theorem gramMat2_actMat2 (G : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) :
    gramMat2 G (actMat2 U X) = Uᵀ * gramMat2 G X * U :=
  mem_quatRep2Set_iff_gramMat2.mp
    (mem_quatRep2Set_actMat2 U (mem_quatRep2Set_iff_gramMat2.mpr rfl))

/-- The discriminant-`D` representation shell `{X ∈ (ℤ⁴)² | det(gramMat2 G X) = -D}`. -/
def discrRep2Set (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) : Set (Fin 2 → Fin 4 → ℤ) :=
  {X | (gramMat2 G X).det = -D}

theorem even_dotProduct_mulVec {G : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    (heven : ∀ k : Fin 4, Even (G k k)) (x : Fin 4 → ℤ) :
    Even (dotProduct x (G.mulVec x)) := by
  rw [← qf_eq_dotProduct_mulVec]
  obtain ⟨r0, hr0⟩ := heven 0
  obtain ⟨r1, hr1⟩ := heven 1
  obtain ⟨r2, hr2⟩ := heven 2
  obtain ⟨r3, hr3⟩ := heven 3
  have h10 : G 1 0 = G 0 1 := hsymm.apply 0 1
  have h20 : G 2 0 = G 0 2 := hsymm.apply 0 2
  have h30 : G 3 0 = G 0 3 := hsymm.apply 0 3
  have h21 : G 2 1 = G 1 2 := hsymm.apply 1 2
  have h31 : G 3 1 = G 1 3 := hsymm.apply 1 3
  have h32 : G 3 2 = G 2 3 := hsymm.apply 2 3
  refine ⟨r0 * x 0 * x 0 + r1 * x 1 * x 1 + r2 * x 2 * x 2 + r3 * x 3 * x 3 +
    G 0 1 * x 0 * x 1 + G 0 2 * x 0 * x 2 + G 0 3 * x 0 * x 3 +
    G 1 2 * x 1 * x 2 + G 1 3 * x 1 * x 3 + G 2 3 * x 2 * x 3, ?_⟩
  simp only [qf, hr0, hr1, hr2, hr3, h10, h20, h30, h21, h31, h32]
  ring

theorem nonneg_dotProduct_mulVec {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    (x : Fin 4 → ℤ) :
    0 ≤ dotProduct x (G.mulVec x) := by
  by_cases hx : x = 0
  · simp [hx, dotProduct, Matrix.mulVec]
  · have hxq : (fun i : Fin 4 ↦ (x i : ℚ)) ≠ 0 := by
      intro h0
      apply hx
      ext i
      have hi : (x i : ℚ) = 0 := congrFun h0 i
      exact_mod_cast hi
    have hp := (hpos _ hxq).le
    have hcast : ((dotProduct x (G.mulVec x) : ℤ) : ℚ) =
        ∑ i, (x i : ℚ) * ∑ j, ((G i j : ℤ) : ℚ) * (x j : ℚ) := by
      simp [dotProduct, Matrix.mulVec]
    rw [← hcast] at hp
    exact_mod_cast hp

/-- For `D < 0` and symmetric positive-definite even `G`, `X ∈ discrRep2Set G D` if and only if
`gramMat2 G X` is a positive-definite even binary matrix of discriminant `D`. -/
theorem mem_discrRep2Set_iff_isPosDefEvenMat2 {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hsymm : G.IsSymm) (heven : ∀ k : Fin 4, Even (G k k))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    {D : ℤ} (hD : D < 0) {X : Fin 2 → Fin 4 → ℤ} :
    X ∈ discrRep2Set G D ↔ IsPosDefEvenMat2 D (gramMat2 G X) := by
  simp only [discrRep2Set, Set.mem_ofPred_eq, IsPosDefEvenMat2, Matrix.det_fin_two]
  constructor
  · intro hdet
    have h01 : (gramMat2 G X) 0 1 = (gramMat2 G X) 1 0 :=
      dotProduct_mulVec_comm hsymm (X 0) (X 1)
    have he0 : Even ((gramMat2 G X) 0 0) := even_dotProduct_mulVec hsymm heven (X 0)
    have he1 : Even ((gramMat2 G X) 1 1) := even_dotProduct_mulVec hsymm heven (X 1)
    have hnn0 : 0 ≤ (gramMat2 G X) 0 0 := nonneg_dotProduct_mulVec hpos (X 0)
    have hnn1 : 0 ≤ (gramMat2 G X) 1 1 := nonneg_dotProduct_mulVec hpos (X 1)
    have hdisc : ((gramMat2 G X) 0 1) ^ 2 - (gramMat2 G X) 0 0 * (gramMat2 G X) 1 1 = D := by
      rw [← h01] at hdet
      linarith
    have hp0 : 0 < (gramMat2 G X) 0 0 := by
      nlinarith [sq_nonneg ((gramMat2 G X) 0 1)]
    exact ⟨h01, he0, he1, hp0, hdisc⟩
  · rintro ⟨h01, _, _, _, hdisc⟩
    rw [← h01]
    linarith

theorem mem_discrRep2Set_actMat2_sl2 {G : Matrix (Fin 4) (Fin 4) ℤ} {D : ℤ}
    (γ : SL(2, ℤ)) {X : Fin 2 → Fin 4 → ℤ} (hX : X ∈ discrRep2Set G D) :
    actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X ∈ discrRep2Set G D := by
  simp only [discrRep2Set, Set.mem_ofPred_eq] at hX ⊢
  rw [gramMat2_actMat2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, γ.prop, one_mul,
    mul_one, hX]

/-- Right-action `SL(2, ℤ)`-orbit equivalence relation on `discrRep2Set G D`. -/
def sl2OrbitSetoid (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) : Setoid (discrRep2Set G D) where
  r X Y := ∃ γ : SL(2, ℤ), actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X.1 = Y.1
  iseqv :=
    { refl := fun X ↦ ⟨1, actMat2_one X.1⟩
      symm := fun {_ _} ⟨γ, hγ⟩ ↦
        ⟨γ⁻¹, by
          rw [← hγ, ← actMat2_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, actMat2_one]⟩
      trans := fun {_ _ _} ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦
        ⟨γ₁ * γ₂, by
          rw [Matrix.SpecialLinearGroup.coe_mul, actMat2_mul, h₁, h₂]⟩ }

private theorem natCard_eq_sum_fibers {α : Type*} {β : Type*} [Fintype β] (f : α → β)
    [∀ b : β, Finite {a : α // f a = b}] :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  have : Finite α := Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)
  cases nonempty_fintype α
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]

private theorem card_eq_card_quotient_mul_of_free {H : Type*} [Group H] [Finite H]
    {α : Type*} [Finite α] [MulAction H α]
    (hfree : ∀ (g : H) (x : α), g • x = x → g = 1) :
    Nat.card α = Nat.card (orbitRel.Quotient H α) * Nat.card H := by
  classical
  have : Finite (orbitRel.Quotient H α) :=
    Finite.of_surjective _ Quotient.mk''_surjective
  cases nonempty_fintype (orbitRel.Quotient H α)
  rw [natCard_eq_sum_fibers (Quotient.mk'' : α → orbitRel.Quotient H α)]
  have hfib :
      ∀ q : orbitRel.Quotient H α,
        Nat.card {x : α // (Quotient.mk'' x : orbitRel.Quotient H α) = q} = Nat.card H := by
    intro q
    induction q using Quotient.inductionOn' with
    | h x₀ =>
      refine (Nat.card_congr
        (Equiv.ofBijective
          (fun g : H ↦ (⟨g • x₀, Quotient.sound' ⟨g, rfl⟩⟩ :
            {x : α // (Quotient.mk'' x : orbitRel.Quotient H α) = Quotient.mk'' x₀}))
          ⟨fun g₁ g₂ hg ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩)).symm
      · have hsmul : g₁ • x₀ = g₂ • x₀ := congrArg Subtype.val hg
        have h1 : (g₂⁻¹ * g₁) • x₀ = x₀ := by rw [mul_smul, hsmul, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree (g₂⁻¹ * g₁) x₀ h1)).symm
      · obtain ⟨g, rfl⟩ : ∃ g : H, g • x₀ = x := Quotient.exact' hx
        exact ⟨g, rfl⟩
  simp [hfib, Nat.card_eq_fintype_card]

/-- **Free `SL(2, ℤ)` Orbit-Sum Identity**: for every symmetric positive-definite quaternary
matrix `G` with even diagonal and integer scaled inverse `G * A = diag(N)` (`0 < N`), and every
negative discriminant `D < 0`, the weighted sum of `quatRep2 G T / autSL2Card T` over
`reducedEvenForms D` equals `#(discrRep2Set G D / SL(2, ℤ))`. -/
theorem orbitalRepSum_eq_card_sl2Orbits {G A : Matrix (Fin 4) (Fin 4) ℤ} (hsymm : G.IsSymm)
    (heven : ∀ k : Fin 4, Even (G k k)) {N : ℕ} (hN : 0 < N)
    (hmul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (hpos : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G i j : ℤ) : ℚ) * v j)
    {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 G T : ℚ) / (autSL2Card T : ℚ) =
      (Nat.card (Quotient (sl2OrbitSetoid G D)) : ℚ) := by
  classical
  have hA : ∀ k : Fin 4, 0 ≤ A k k :=
    fun k ↦ (diag_adj_pos_of_mul_diagonal hN hmul hpos k).le
  have hex_red : ∀ X : discrRep2Set G D,
      ∃ T : reducedEvenForms D,
        ∃ γ : SL(2, ℤ),
          (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * gramMat2 G X.1 *
              (γ : Matrix (Fin 2) (Fin 2) ℤ) =
            T.1 := by
    intro X
    have hpd := (mem_discrRep2Set_iff_isPosDefEvenMat2 hsymm heven hpos hD).mp X.2
    obtain ⟨γ, hγ⟩ := exists_sl2_mem_reducedEvenForms hD hpd
    exact ⟨⟨_, hγ⟩, γ, rfl⟩
  let redOfX : discrRep2Set G D → reducedEvenForms D := fun X ↦ (hex_red X).choose
  have hredOfX_spec : ∀ X : discrRep2Set G D,
      ∃ γ : SL(2, ℤ),
        (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * gramMat2 G X.1 *
            (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (redOfX X).1 :=
    fun X ↦ (hex_red X).choose_spec
  have hredOfX_eq : ∀ (X : discrRep2Set G D) (T : reducedEvenForms D) (γ : SL(2, ℤ)),
      (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * gramMat2 G X.1 *
          (γ : Matrix (Fin 2) (Fin 2) ℤ) = T.1 →
      redOfX X = T := by
    intro X T γ hγ
    obtain ⟨γ₀, hγ₀⟩ := hredOfX_spec X
    apply Subtype.ext
    refine eq_of_mem_reducedEvenForms_of_sl2_conj (redOfX X).2 T.2 (γ₀⁻¹ * γ) ?_
    set M : Matrix (Fin 2) (Fin 2) ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ)
    set M₀ : Matrix (Fin 2) (Fin 2) ℤ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)
    set M₀i : Matrix (Fin 2) (Fin 2) ℤ := ((γ₀⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    have hinv : M₀ * M₀i = 1 := by
      dsimp only [M₀, M₀i]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    have hinvT : M₀iᵀ * M₀ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    rw [← hγ, ← hγ₀, Matrix.SpecialLinearGroup.coe_mul]
    change Mᵀ * gramMat2 G X.1 * M = (M₀i * M)ᵀ * (M₀ᵀ * gramMat2 G X.1 * M₀) * (M₀i * M)
    rw [Matrix.transpose_mul]
    calc Mᵀ * gramMat2 G X.1 * M
        = Mᵀ * ((M₀iᵀ * M₀ᵀ) * gramMat2 G X.1 * (M₀ * M₀i)) * M := by
            rw [hinv, hinvT, Matrix.one_mul, Matrix.mul_one]
      _ = Mᵀ * M₀iᵀ * (M₀ᵀ * gramMat2 G X.1 * M₀) * (M₀i * M) := by
            simp only [Matrix.mul_assoc]
  let orbitRed : Quotient (sl2OrbitSetoid G D) → reducedEvenForms D :=
    Quotient.lift redOfX fun X Y ⟨γ, hγ⟩ ↦ by
      obtain ⟨γY, hγY⟩ := hredOfX_spec Y
      refine hredOfX_eq X (redOfX Y) (γ * γY) ?_
      rw [← hγY, ← hγ, gramMat2_actMat2, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  have hfib_card : ∀ T : reducedEvenForms D,
      Finite {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} ∧
        quatRep2 G T.1 =
          Nat.card {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} * autSL2Card T.1 := by
    intro T
    have hTred := mem_reducedEvenForms_iff.mp T.2
    have hTdet : 0 < T.1.det := by
      have h1 := hTred.1.1
      have h2 := hTred.1.2.2.2.2
      rw [Matrix.det_fin_two, ← h1]
      linarith
    have hXfin : Finite (quatRep2Set G T.1) :=
      finite_quatRep2Set hsymm hN hmul hA hpos T.1
    let H := autSL2Subgroup T.1
    have hHfin : Finite H := finite_autSL2_of_isPosDefEvenMat2 hD hTred.1
    let instAct : MulAction H (quatRep2Set G T.1) :=
      { smul := fun g X ↦
          ⟨actMat2 (g⁻¹ : H).1.1 X.1, by
            have hg : (g⁻¹ : H).1.1ᵀ * T.1 * (g⁻¹ : H).1.1 = T.1 := (g⁻¹ : H).2
            have hmem := mem_quatRep2Set_actMat2 (g⁻¹ : H).1.1 X.2
            rwa [hg] at hmem⟩
        one_smul := fun X ↦ Subtype.ext (by
          show actMat2 (1⁻¹ : H).1.1 X.1 = X.1
          have h1 : (1⁻¹ : H).1.1 = 1 := by simp
          rw [h1]
          exact actMat2_one X.1)
        mul_smul := fun g₁ g₂ X ↦ Subtype.ext (by
          show actMat2 ((g₁ * g₂)⁻¹ : H).1.1 X.1 =
            actMat2 (g₁⁻¹ : H).1.1 (actMat2 (g₂⁻¹ : H).1.1 X.1)
          have hinv : ((g₁ * g₂)⁻¹ : H).1.1 = (g₂⁻¹ : H).1.1 * (g₁⁻¹ : H).1.1 := by
            rw [mul_inv_rev]
            rfl
          rw [hinv, actMat2_mul]) }
    have hfree : ∀ (g : H) (X : quatRep2Set G T.1), g • X = X → g = 1 := by
      intro g X hgX
      have hfix : actMat2 (g⁻¹ : H).1.1 X.1 = X.1 := congrArg Subtype.val hgX
      have hginv1 : (g⁻¹ : H).1 = 1 := sl2_free_on_posDet hTdet X.2 (g⁻¹ : H).1 hfix
      exact inv_eq_one.mp (Subtype.ext hginv1)
    have hXdiscr : ∀ X : quatRep2Set G T.1, X.1 ∈ discrRep2Set G D := fun X ↦ by
      rw [mem_discrRep2Set_iff_isPosDefEvenMat2 hsymm heven hpos hD,
        mem_quatRep2Set_iff_gramMat2.mp X.2]
      exact hTred.1
    let toFib : quatRep2Set G T.1 → {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} :=
      fun X ↦ ⟨Quotient.mk (sl2OrbitSetoid G D) ⟨X.1, hXdiscr X⟩, by
        show redOfX ⟨X.1, hXdiscr X⟩ = T
        refine hredOfX_eq ⟨X.1, hXdiscr X⟩ T 1 ?_
        simp [mem_quatRep2Set_iff_gramMat2.mp X.2]⟩
    let desc : orbitRel.Quotient H (quatRep2Set G T.1) →
        {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} :=
      fun q ↦ Quotient.liftOn' q toFib fun X Y ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        apply Quotient.sound
        exact (sl2OrbitSetoid G D).symm ⟨(g⁻¹ : H).1, congrArg Subtype.val hg⟩
    have hdesc_bij : Function.Bijective desc := by
      refine ⟨?_, ?_⟩
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn' with
        | h X =>
          induction q₂ using Quotient.inductionOn' with
          | h Y =>
            obtain ⟨γ, hγ⟩ :
                ∃ γ : SL(2, ℤ), actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X.1 = Y.1 :=
              Quotient.exact (congrArg Subtype.val hq)
            have hγH : γ ∈ autSL2 T.1 := by
              show (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T.1 *
                  (γ : Matrix (Fin 2) (Fin 2) ℤ) = T.1
              calc (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ)
                  = (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * gramMat2 G X.1 *
                      (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
                        rw [mem_quatRep2Set_iff_gramMat2.mp X.2]
                _ = gramMat2 G (actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X.1) :=
                      (gramMat2_actMat2 G _ X.1).symm
                _ = gramMat2 G Y.1 := by rw [hγ]
                _ = T.1 := mem_quatRep2Set_iff_gramMat2.mp Y.2
            let g : H := ⟨γ, hγH⟩
            refine Quotient.sound' ⟨g, Subtype.ext ?_⟩
            show actMat2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) Y.1 = X.1
            rw [← hγ, ← actMat2_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, actMat2_one]
      · rintro ⟨q, hq⟩
        induction q using Quotient.inductionOn with
        | h Z =>
          change redOfX Z = T at hq
          obtain ⟨γ, hγ⟩ := hredOfX_spec Z
          rw [hq] at hγ
          let X : quatRep2Set G T.1 :=
            ⟨actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) Z.1,
              mem_quatRep2Set_iff_gramMat2.mpr ((gramMat2_actMat2 G _ Z.1).trans hγ)⟩
          refine ⟨Quotient.mk'' X, ?_⟩
          apply Subtype.ext
          apply Quotient.sound
          exact (sl2OrbitSetoid G D).symm ⟨γ, rfl⟩
    let eFib := Equiv.ofBijective desc hdesc_bij
    have : Finite (orbitRel.Quotient H (quatRep2Set G T.1)) :=
      @Finite.of_surjective _ _ hXfin _ Quotient.mk''_surjective
    have hfinFib : Finite {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} :=
      Finite.of_equiv _ eFib
    have hmul_card := @card_eq_card_quotient_mul_of_free H _ hHfin (quatRep2Set G T.1) hXfin
      instAct hfree
    rw [Nat.card_coe_set_eq, ← quatRep2, Nat.card_congr eFib] at hmul_card
    exact ⟨hfinFib, hmul_card⟩
  have hfib_fin : ∀ T : reducedEvenForms D,
      Finite {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} :=
    fun T ↦ (hfib_card T).1
  have htot : Nat.card (Quotient (sl2OrbitSetoid G D)) =
      ∑ T : reducedEvenForms D,
        Nat.card {q : Quotient (sl2OrbitSetoid G D) // orbitRed q = T} :=
    @natCard_eq_sum_fibers _ _ _ orbitRed hfib_fin
  rw [htot, Nat.cast_sum, ← Finset.sum_coe_sort (reducedEvenForms D)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hcne : (autSL2Card T.1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (autSL2Card_pos_of_mem_reducedEvenForms T.2).ne'
  rw [(hfib_card T).2, Nat.cast_mul, mul_div_cancel_right₀ _ hcne]

/-! ## Section 3: `SL(4, ℤ)` Klein-Quadric Normal Form & General Orbital Cancellation -/

/-- Right `2 × 2` matrix multiplication scales `pluckerInt X` by `det U`. -/
theorem pluckerInt_actMat2 (U : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat2 U X) = U.det • pluckerInt X := by
  ext k
  fin_cases k <;>
    simp [pluckerInt, pluckerVec, actMat2, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

/-- **`SL(2, ℤ)` invariance of `pluckerInt`**. -/
theorem pluckerInt_actMat2_sl2 (γ : SL(2, ℤ)) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X) = pluckerInt X := by
  rw [pluckerInt_actMat2, γ.prop, one_smul]

/-- Left `2 × 2` (`actMat2`) and right `4 × 4` (`actMat4`) actions commute. -/
theorem actMat2_actMat4_comm (U : Matrix (Fin 2) (Fin 2) ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) :
    actMat2 U (actMat4 M X) = actMat4 M (actMat2 U X) := by
  ext j s
  simp only [actMat2, actMat4, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pluckerInt_actMat4 (M : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat4 M X) = actPlucker4 M (pluckerInt X) :=
  pluckerVec_actMat4 M X

private def moveTo0 : Fin 6 → SL(4, ℤ)
  | 0 => 1
  | 1 => ⟨!![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0], by decide⟩
  | 2 => ⟨!![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0], by decide⟩
  | 3 => ⟨!![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1], by decide⟩
  | 4 => ⟨!![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0], by decide⟩
  | 5 => ⟨!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], by decide⟩

private theorem actPlucker4_moveTo0_zero (k : Fin 6) (p : Fin 6 → ℤ) :
    actPlucker4 (moveTo0 k : Matrix (Fin 4) (Fin 4) ℤ) p 0 = p k := by
  fin_cases k <;>
    simp [moveTo0, actPlucker4, KleinQuadric.act, coords, antisym, Matrix.mul_apply,
      Fin.sum_univ_four]

private def flipSign0 : SL(4, ℤ) :=
  ⟨!![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], by decide⟩

private theorem actPlucker4_flipSign0_zero (p : Fin 6 → ℤ) :
    actPlucker4 (flipSign0 : Matrix (Fin 4) (Fin 4) ℤ) p 0 = -p 0 := by
  simp [flipSign0, actPlucker4, KleinQuadric.act, coords, antisym, Matrix.mul_apply,
    Fin.sum_univ_four]

private def upperElim4 (c1 c2 c3 c4 : ℤ) : SL(4, ℤ) :=
  ⟨!![1, 0, c3, c4; 0, 1, c1, c2; 0, 0, 1, 0; 0, 0, 0, 1], by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.submatrix_apply, Fin.succAbove]⟩

private theorem actPlucker4_upperElim4_entries (c1 c2 c3 c4 : ℤ) (q : Fin 6 → ℤ) :
    let r := actPlucker4 (upperElim4 c1 c2 c3 c4 : Matrix (Fin 4) (Fin 4) ℤ) q
    r 0 = q 0 ∧ r 1 = q 1 + c1 * q 0 ∧ r 2 = q 2 + c2 * q 0 ∧
      r 3 = q 3 - c3 * q 0 ∧ r 4 = q 4 - c4 * q 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [upperElim4, actPlucker4, KleinQuadric.act, coords, antisym, Matrix.mul_apply,
      Fin.sum_univ_four]
  all_goals
    simp [upperElim4, actPlucker4, KleinQuadric.act, coords, antisym, Matrix.mul_apply,
      Fin.sum_univ_four]
    ring

private theorem exists_sl4_actPlucker4_eq_gcd6_aux :
    ∀ (n : ℕ) (p : Fin 6 → ℤ),
      pf p = 0 → (∃ k : Fin 6, p k ≠ 0 ∧ (p k).natAbs = n) →
      ∃ g : SL(4, ℤ),
        actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p = ![(gcd6 p : ℤ), 0, 0, 0, 0, 0] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hpf ⟨k, hpk0, hpkn⟩
    have hn_pos : 0 < n := by omega
    let sgn : SL(4, ℤ) := if 0 < p k then 1 else flipSign0
    let g₀ : SL(4, ℤ) := moveTo0 k * sgn
    set q := actPlucker4 (g₀ : Matrix (Fin 4) (Fin 4) ℤ) p
    have hq0 : q 0 = (n : ℤ) := by
      dsimp only [q, g₀, sgn]
      rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul]
      split_ifs with hpos
      · rw [Matrix.SpecialLinearGroup.coe_one, actPlucker4_one, actPlucker4_moveTo0_zero]
        omega
      · rw [actPlucker4_flipSign0_zero, actPlucker4_moveTo0_zero]
        omega
    let g₁ : SL(4, ℤ) := upperElim4 (-(q 1 / q 0)) (-(q 2 / q 0)) (q 3 / q 0) (q 4 / q 0)
    set r := actPlucker4 (g₁ : Matrix (Fin 4) (Fin 4) ℤ) q
    obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ :=
      actPlucker4_upperElim4_entries (-(q 1 / q 0)) (-(q 2 / q 0)) (q 3 / q 0) (q 4 / q 0) q
    change r 0 = q 0 at hr0
    have hr1_mod : r 1 = q 1 % q 0 := by
      change r 1 = _ at hr1; rw [hr1, Int.emod_def]; ring
    have hr2_mod : r 2 = q 2 % q 0 := by
      change r 2 = _ at hr2; rw [hr2, Int.emod_def]; ring
    have hr3_mod : r 3 = q 3 % q 0 := by
      change r 3 = _ at hr3; rw [hr3, Int.emod_def]; ring
    have hr4_mod : r 4 = q 4 % q 0 := by
      change r 4 = _ at hr4; rw [hr4, Int.emod_def]; ring
    have hr_comp : r = actPlucker4 ((g₀ * g₁ : SL(4, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ) p := by
      rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul]
    have hpf_r : pf r = 0 := by
      rw [hr_comp, pf_actPlucker4, (g₀ * g₁).prop, one_mul, hpf]
    have hgcd_r : gcd6 r = gcd6 p := by
      rw [hr_comp, gcd6_actPlucker4_sl4]
    have hq0_pos : 0 < q 0 := by rw [hq0]; exact_mod_cast hn_pos
    have hmod_lt : ∀ i : Fin 6, r i = q i % q 0 → r i ≠ 0 → (r i).natAbs < n := by
      intro i hri hne
      have hnn : 0 ≤ r i := hri ▸ Int.emod_nonneg (q i) hq0_pos.ne'
      have hlt : r i < (n : ℤ) := hq0 ▸ hri ▸ Int.emod_lt_of_pos (q i) hq0_pos
      omega
    by_cases h1 : r 1 ≠ 0
    · obtain ⟨g₂, hg₂⟩ := ih (r 1).natAbs (hmod_lt 1 hr1_mod h1) r hpf_r ⟨1, h1, rfl⟩
      refine ⟨g₀ * g₁ * g₂, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul, ← hr_comp, hg₂, hgcd_r]
    · by_cases h2 : r 2 ≠ 0
      · obtain ⟨g₂, hg₂⟩ := ih (r 2).natAbs (hmod_lt 2 hr2_mod h2) r hpf_r ⟨2, h2, rfl⟩
        refine ⟨g₀ * g₁ * g₂, ?_⟩
        rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul, ← hr_comp, hg₂, hgcd_r]
      · by_cases h3 : r 3 ≠ 0
        · have hlt3 := hmod_lt 3 hr3_mod h3
          obtain ⟨g₂, hg₂⟩ := ih (r 3).natAbs hlt3 r hpf_r ⟨3, h3, rfl⟩
          refine ⟨g₀ * g₁ * g₂, ?_⟩
          rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul, ← hr_comp, hg₂, hgcd_r]
        · by_cases h4 : r 4 ≠ 0
          · have hlt4 := hmod_lt 4 hr4_mod h4
            obtain ⟨g₂, hg₂⟩ := ih (r 4).natAbs hlt4 r hpf_r ⟨4, h4, rfl⟩
            refine ⟨g₀ * g₁ * g₂, ?_⟩
            rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul, ← hr_comp, hg₂, hgcd_r]
          · push Not at h1 h2 h3 h4
            have hr5 : r 5 = 0 := by
              rw [pf, hr0, hq0, h1, h2, h3, h4] at hpf_r
              have hn0 : (n : ℤ) ≠ 0 := by omega
              exact (mul_eq_zero.mp (by linarith : (n : ℤ) * r 5 = 0)).resolve_left hn0
            have hr_eq : r = ![(n : ℤ), 0, 0, 0, 0, 0] := by
              ext i
              fin_cases i
              · exact hr0.trans hq0
              · exact h1
              · exact h2
              · exact h3
              · exact h4
              · exact hr5
            have hn_gcd : n = gcd6 p := by
              rw [← hgcd_r, hr_eq, gcd6_stdBasis0]
            refine ⟨g₀ * g₁, ?_⟩
            rw [← hr_comp, hr_eq, hn_gcd]

/-- **`SL(4, ℤ)` Euclidean Normal Form on the Klein Quadric**: every nonzero `p : Fin 6 → ℤ`
with `pf p = 0` is `SL(4, ℤ)`-equivalent to `![↑(gcd6 p), 0, 0, 0, 0, 0]`. -/
theorem exists_sl4_actPlucker4_eq_gcd6 {p : Fin 6 → ℤ} (hp0 : p ≠ 0) (hpf : pf p = 0) :
    ∃ g : SL(4, ℤ),
      actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p = ![(gcd6 p : ℤ), 0, 0, 0, 0, 0] := by
  have hex : ∃ k : Fin 6, p k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (funext hall)
  obtain ⟨k, hk⟩ := hex
  exact exists_sl4_actPlucker4_eq_gcd6_aux (p k).natAbs p hpf ⟨k, hk, rfl⟩

/-- Any two nonzero Klein-quadric vectors `p₁, p₂ ∈ ℤ⁶` with `gcd6 p₁ = gcd6 p₂` lie in the
same `SL(4, ℤ)` orbit. -/
theorem exists_sl4_actPlucker4_eq_of_gcd6_eq {p₁ p₂ : Fin 6 → ℤ} (hp₁ : p₁ ≠ 0)
    (hpf₁ : pf p₁ = 0) (hpf₂ : pf p₂ = 0) (hgcd : gcd6 p₁ = gcd6 p₂) :
    ∃ g : SL(4, ℤ), actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p₁ = p₂ := by
  have hp₂ : p₂ ≠ 0 := by
    intro h0
    have hne := gcd6_ne_zero_of_ne_zero hp₁
    rw [hgcd, h0] at hne
    exact hne (by decide)
  obtain ⟨g₁, hg₁⟩ := exists_sl4_actPlucker4_eq_gcd6 hp₁ hpf₁
  obtain ⟨g₂, hg₂⟩ := exists_sl4_actPlucker4_eq_gcd6 hp₂ hpf₂
  refine ⟨g₁ * g₂⁻¹, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, actPlucker4_mul, hg₁, hgcd, ← hg₂,
    ← actPlucker4_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, actPlucker4_one]

/-- `SL(2, ℤ)`-orbit equivalence relation on the Plücker fiber `{X | pluckerInt X = p}`. -/
def pluckerFiberSetoid (p : Fin 6 → ℤ) :
    Setoid {X : Fin 2 → Fin 4 → ℤ // pluckerInt X = p} where
  r X Y := ∃ γ : SL(2, ℤ), actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X.1 = Y.1
  iseqv :=
    { refl := fun X ↦ ⟨1, actMat2_one X.1⟩
      symm := fun {_ _} ⟨γ, hγ⟩ ↦
        ⟨γ⁻¹, by
          rw [← hγ, ← actMat2_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, actMat2_one]⟩
      trans := fun {_ _ _} ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦
        ⟨γ₁ * γ₂, by
          rw [Matrix.SpecialLinearGroup.coe_mul, actMat2_mul, h₁, h₂]⟩ }

/-- Explicit `SL(2, ℤ)`-orbit fiber bijection induced by `g ∈ SL(4, ℤ)` mapping `p₁` to `p₂`. -/
def pluckerFiberQuotEquivOfSL4 {p₁ p₂ : Fin 6 → ℤ} (g : SL(4, ℤ))
    (hg : actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p₁ = p₂) :
    Quotient (pluckerFiberSetoid p₁) ≃ Quotient (pluckerFiberSetoid p₂) := by
  have hginv : actPlucker4 ((g⁻¹ : SL(4, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ) p₂ = p₁ := by
    rw [← hg, ← actPlucker4_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, actPlucker4_one]
  refine
    { toFun := Quotient.lift
        (fun X ↦ Quotient.mk (pluckerFiberSetoid p₂)
          ⟨actMat4 (g : Matrix (Fin 4) (Fin 4) ℤ) X.1, by
            rw [pluckerInt_actMat4, X.2, hg]⟩)
        (fun X Y ⟨γ, hγ⟩ ↦ Quotient.sound ⟨γ, by
          dsimp only
          rw [actMat2_actMat4_comm, hγ]⟩)
      invFun := Quotient.lift
        (fun Y ↦ Quotient.mk (pluckerFiberSetoid p₁)
          ⟨actMat4 ((g⁻¹ : SL(4, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ) Y.1, by
            rw [pluckerInt_actMat4, Y.2, hginv]⟩)
        (fun X Y ⟨γ, hγ⟩ ↦ Quotient.sound ⟨γ, by
          dsimp only
          rw [actMat2_actMat4_comm, hγ]⟩)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h X =>
          apply Quotient.sound
          refine ⟨1, ?_⟩
          dsimp only
          rw [Matrix.SpecialLinearGroup.coe_one, actMat2_one, ← actMat4_mul,
            ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, actMat4_one]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h Y =>
          apply Quotient.sound
          refine ⟨1, ?_⟩
          dsimp only
          rw [Matrix.SpecialLinearGroup.coe_one, actMat2_one, ← actMat4_mul,
            ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, actMat4_one] }

/-- **Invariance of the `SL(2, ℤ)`-orbit Plücker fiber**: for any nonzero `p₁, p₂ ∈ ℤ⁶` on
the Klein quadric with `gcd6 p₁ = gcd6 p₂`, the `SL(2, ℤ)`-orbit fibers are in bijection. -/
noncomputable def pluckerFiberQuotEquiv_of_gcd6_eq {p₁ p₂ : Fin 6 → ℤ} (hp₁ : p₁ ≠ 0)
    (hpf₁ : pf p₁ = 0) (hpf₂ : pf p₂ = 0) (hgcd : gcd6 p₁ = gcd6 p₂) :
    Quotient (pluckerFiberSetoid p₁) ≃ Quotient (pluckerFiberSetoid p₂) :=
  pluckerFiberQuotEquivOfSL4
    (exists_sl4_actPlucker4_eq_of_gcd6_eq hp₁ hpf₁ hpf₂ hgcd).choose
    (exists_sl4_actPlucker4_eq_of_gcd6_eq hp₁ hpf₁ hpf₂ hgcd).choose_spec

/-- The discriminant-`D` shell `{p ∈ ℤ⁶ | pf p = 0 ∧ ⟨p, Λ² G · p⟩ = -D}` on the
Klein quadric. -/
def kleinShell (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) : Set (Fin 6 → ℤ) :=
  {p | pf p = 0 ∧ dotProduct p ((wedge2 G).mulVec p) = -D}

theorem ne_zero_of_mem_kleinShell {G : Matrix (Fin 4) (Fin 4) ℤ} {D : ℤ} (hD : D < 0)
    {p : Fin 6 → ℤ} (hp : p ∈ kleinShell G D) : p ≠ 0 := by
  rintro rfl
  have h2 := hp.2
  simp [dotProduct] at h2
  omega

/-- Well-defined Plücker projection `Quotient (sl2OrbitSetoid G D) → kleinShell G D`. -/
def orbitPlucker (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) :
    Quotient (sl2OrbitSetoid G D) → kleinShell G D :=
  Quotient.lift
    (fun X ↦
      ⟨pluckerInt X.1, pf_pluckerVec X.1,
        (det_gramMat2_eq_wedge2 G X.1).symm.trans X.2⟩)
    (fun X Y ⟨γ, hγ⟩ ↦ Subtype.ext (by
      dsimp only
      rw [← hγ, pluckerInt_actMat2_sl2]))

/-- For every `p : kleinShell G D`, the fiber of `orbitPlucker G D` over `p` is naturally
equivalent to `Quotient (pluckerFiberSetoid p.1)`. -/
noncomputable def orbitPluckerFiberEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ)
    (p : kleinShell G D) :
    Quotient (pluckerFiberSetoid p.1) ≃
      {q : Quotient (sl2OrbitSetoid G D) // orbitPlucker G D q = p} := by
  let f : Quotient (pluckerFiberSetoid p.1) →
      {q : Quotient (sl2OrbitSetoid G D) // orbitPlucker G D q = p} :=
    Quotient.lift
      (fun X ↦
        ⟨Quotient.mk (sl2OrbitSetoid G D)
          ⟨X.1, by
            show (gramMat2 G X.1).det = -D
            rw [det_gramMat2_eq_wedge2, show pluckerVec X.1 = p.1 from X.2]
            exact p.2.2⟩,
          Subtype.ext X.2⟩)
      (fun _ _ ⟨γ, hγ⟩ ↦ Subtype.ext (Quotient.sound ⟨γ, hγ⟩))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h X =>
      induction q₂ using Quotient.inductionOn with
      | h Y =>
        have hmk :
            Quotient.mk (sl2OrbitSetoid G D)
              ⟨X.1, by
                show (gramMat2 G X.1).det = -D
                rw [det_gramMat2_eq_wedge2, show pluckerVec X.1 = p.1 from X.2]
                exact p.2.2⟩ =
            Quotient.mk (sl2OrbitSetoid G D)
              ⟨Y.1, by
                show (gramMat2 G Y.1).det = -D
                rw [det_gramMat2_eq_wedge2, show pluckerVec Y.1 = p.1 from Y.2]
                exact p.2.2⟩ :=
          congrArg Subtype.val hq
        have hrel :
            ∃ γ : SL(2, ℤ), actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X.1 = Y.1 :=
          Quotient.exact hmk
        exact Quotient.sound hrel
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h Z =>
      have hZp : pluckerInt Z.1 = p.1 := congrArg Subtype.val hq
      refine ⟨Quotient.mk (pluckerFiberSetoid p.1) ⟨Z.1, hZp⟩, ?_⟩
      apply Subtype.ext
      rfl

/-- Fiber decomposition of `Quotient (sl2OrbitSetoid G D)` over `kleinShell G D`. -/
noncomputable def sl2OrbitSigmaEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) :
    Quotient (sl2OrbitSetoid G D) ≃
      Σ p : kleinShell G D, Quotient (pluckerFiberSetoid p.1) :=
  (Equiv.sigmaFiberEquiv (orbitPlucker G D)).symm.trans
    (Equiv.sigmaCongrRight fun p ↦ (orbitPluckerFiberEquiv G D p).symm)

/-- Restriction of any Klein-quadric `Λ²`-isometry `κ` to a bijection between shells
`kleinShell G₁ D ≃ kleinShell G₂ D`. -/
def kleinShellEquiv_of_kleinIso {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (hpf : ∀ p, pf (κ p) = pf p)
    (hwedge : ∀ p, dotProduct (κ p) ((wedge2 G₂).mulVec (κ p)) =
      dotProduct p ((wedge2 G₁).mulVec p))
    (D : ℤ) :
    kleinShell G₁ D ≃ kleinShell G₂ D where
  toFun p :=
    ⟨κ p.1, (hpf p.1).trans p.2.1, (hwedge p.1).trans p.2.2⟩
  invFun q :=
    ⟨κ.symm q.1, by
      have h1 := hpf (κ.symm q.1)
      rw [κ.apply_symm_apply] at h1
      exact h1.symm.trans q.2.1, by
      have h2 := hwedge (κ.symm q.1)
      rw [κ.apply_symm_apply] at h2
      exact h2.symm.trans q.2.2⟩
  left_inv p := Subtype.ext (κ.symm_apply_apply p.1)
  right_inv q := Subtype.ext (κ.apply_symm_apply q.1)

/-- Explicit bijection between `SL(2, ℤ)`-orbit quotients induced by any Klein-quadric
`Λ²`-isometry `κ` preserving `pf`, `gcd6`, and intertwining `wedge2 G₂` with `wedge2 G₁`. -/
noncomputable def sl2OrbitQuotEquiv_of_kleinIso {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (hpf : ∀ p, pf (κ p) = pf p)
    (hgcd : ∀ p, gcd6 (κ p) = gcd6 p)
    (hwedge : ∀ p, dotProduct (κ p) ((wedge2 G₂).mulVec (κ p)) =
      dotProduct p ((wedge2 G₁).mulVec p))
    {D : ℤ} (hD : D < 0) :
    Quotient (sl2OrbitSetoid G₁ D) ≃ Quotient (sl2OrbitSetoid G₂ D) :=
  (sl2OrbitSigmaEquiv G₁ D).trans <|
    (Equiv.sigmaCongr (kleinShellEquiv_of_kleinIso κ hpf hwedge D) fun p ↦
      pluckerFiberQuotEquiv_of_gcd6_eq (ne_zero_of_mem_kleinShell hD p.2)
        p.2.1 ((hpf p.1).trans p.2.1) (hgcd p.1).symm).trans
      (sl2OrbitSigmaEquiv G₂ D).symm

/-- Equal `SL(2, ℤ)`-orbit counts for any two quaternary Gram matrices linked by a Klein-quadric
`Λ²`-isometry `κ`. -/
theorem card_sl2Orbits_eq_of_kleinIso {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (hpf : ∀ p, pf (κ p) = pf p)
    (hgcd : ∀ p, gcd6 (κ p) = gcd6 p)
    (hwedge : ∀ p, dotProduct (κ p) ((wedge2 G₂).mulVec (κ p)) =
      dotProduct p ((wedge2 G₁).mulVec p))
    {D : ℤ} (hD : D < 0) :
    Nat.card (Quotient (sl2OrbitSetoid G₁ D)) =
      Nat.card (Quotient (sl2OrbitSetoid G₂ D)) :=
  Nat.card_congr (sl2OrbitQuotEquiv_of_kleinIso κ hpf hgcd hwedge hD)

/-- **General Klein-Quadric Orbital Böcherer Cancellation Theorem**:
for any two symmetric positive-definite even quaternary Gram matrices `G₁, G₂` (with integer
scaled inverses `G₁ * A₁ = diag(N₁)`, `G₂ * A₂ = diag(N₂)`, `0 < N₁, N₂`) admitting a bijection
`κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)` preserving `pf`, `gcd6`, and intertwining `wedge2 G₂` with
`wedge2 G₁`, the untwisted orbital representation sums over `reducedEvenForms D` are equal for
every negative discriminant `D < 0`. -/
theorem orbitalRepSum_eq_of_kleinIso
    {G₁ A₁ G₂ A₂ : Matrix (Fin 4) (Fin 4) ℤ} {N₁ N₂ : ℕ}
    (hsymm₁ : G₁.IsSymm) (heven₁ : ∀ k : Fin 4, Even (G₁ k k)) (hN₁ : 0 < N₁)
    (hmul₁ : G₁ * A₁ = Matrix.diagonal fun _ ↦ (N₁ : ℤ))
    (hpos₁ : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G₁ i j : ℤ) : ℚ) * v j)
    (hsymm₂ : G₂.IsSymm) (heven₂ : ∀ k : Fin 4, Even (G₂ k k)) (hN₂ : 0 < N₂)
    (hmul₂ : G₂ * A₂ = Matrix.diagonal fun _ ↦ (N₂ : ℤ))
    (hpos₂ : ∀ v : Fin 4 → ℚ, v ≠ 0 → 0 < ∑ i, v i * ∑ j, ((G₂ i j : ℤ) : ℚ) * v j)
    (κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (hpf : ∀ p, pf (κ p) = pf p)
    (hgcd : ∀ p, gcd6 (κ p) = gcd6 p)
    (hwedge : ∀ p, dotProduct (κ p) ((wedge2 G₂).mulVec (κ p)) =
      dotProduct p ((wedge2 G₁).mulVec p))
    {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 G₁ T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 G₂ T : ℚ) / (autSL2Card T : ℚ) := by
  rw [orbitalRepSum_eq_card_sl2Orbits hsymm₁ heven₁ hN₁ hmul₁ hpos₁ hD,
    orbitalRepSum_eq_card_sl2Orbits hsymm₂ heven₂ hN₂ hmul₂ hpos₂ hD,
    card_sl2Orbits_eq_of_kleinIso κ hpf hgcd hwedge hD]

/-- `EvenQuatGram` specialization of `orbitalRepSum_eq_of_kleinIso`. -/
theorem orbitalRepSum_eq_of_kleinIso_gram
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (g₁ : EvenQuatGram N₁) (g₂ : EvenQuatGram N₂)
    (κ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (hpf : ∀ p, pf (κ p) = pf p)
    (hgcd : ∀ p, gcd6 (κ p) = gcd6 p)
    (hwedge : ∀ p, dotProduct (κ p) ((wedge2 g₂.G).mulVec (κ p)) =
      dotProduct p ((wedge2 g₁.G).mulVec p))
    {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 g₁.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 g₂.G T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalRepSum_eq_of_kleinIso g₁.symm g₁.even hN₁ g₁.mul g₁.pos
    g₂.symm g₂.even hN₂ g₂.mul g₂.pos κ hpf hgcd hwedge hD

end TauTrack.GrossZagier.KleinOrbitalBocherer
