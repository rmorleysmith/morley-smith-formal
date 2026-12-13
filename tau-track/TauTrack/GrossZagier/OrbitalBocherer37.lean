module

public import TauTrack.GrossZagier.BochererBridge
public import TauTrack.GrossZagier.YoshidaGenusTwo
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
public import Mathlib.Tactic

/-!
# Universal All-`D` Orbital Böcherer Vanishing for `37a1`, Heegner `L`-Values, & Dichotomy

This module upgrades `BochererBridge.lean`'s concrete `D = -15, -23` genus-2 orbital Böcherer
sums for the rank-1 level-`37` newform `37a1` (`yoshidaCoeff37a` / `yoshidaDiag37a`) to **all
negative discriminants `D < 0`**, deduces class-number-one `R₂`-embedding vanishing
`embC D = 0` across all nine Heegner discriminants, establishes unconditional non-vanishing
`L(cusp37b ⊗ χ_D, 1) ≠ 0` across all inert Heegner discriminants at level `37`, and packages
the rank-1 orbital Böcherer dichotomy:

1. **Gauss-Reduced Positive-Definite Even Binary Matrices (`reducedEvenForms D`)**:
   - `IsPosDefEvenMat2 D T`, `IsGaussReducedEvenMat2 D T`, and the kernel-computable finset
     `reducedEvenForms D` bridged to `TauCeti.reducedForms`.
   - `mem_reducedEvenForms_iff`, `exists_sl2_mem_reducedEvenForms`,
     `eq_of_mem_reducedEvenForms_of_sl2_conj`, and exact proper automorphism counts
     `autSL2Card T ∈ {2, 4, 6}`.

2. **Free `SL(2, ℤ)` Orbit-Sum Identity (`orbitalRepSum_eq_card_sl2Orbits`)**:
   - For any symmetric positive-definite even quaternary matrix `G` with integer scaled inverse
     `G * A = diag(N)` (`0 < N`) and any `D < 0`, the weighted sum over `reducedEvenForms D`
     of `(quatRep2 G T : ℚ) / (autSL2Card T : ℚ)` equals `#(discrRep2Set G D / SL(2, ℤ))`.

3. **Klein Quadric / `Λ²` Signed-Permutation Isometry & Universal All-`D` Vanishing**:
   - Plücker coordinates `pluckerInt`, `SL(2, ℤ)` invariance, Pfaffian `pfInt`, Cauchy–Binet
     `(gramMat2 G X).det = dotProduct (pluckerInt X) ((wedge2Gram G).mulVec (pluckerInt X))`,
     and `SL(4, ℤ)` Euclidean normal form `![↑(gcd6 p), 0, 0, 0, 0, 0]` on
     `{p ≠ 0 | pfInt p = 0}` proving that `{X | pluckerInt X = p} / SL(2, ℤ)` depends only on
     `gcd6 p`.
   - Explicit Klein signed-permutation isometry `kleinIso37 : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)`
     preserving `pfInt`, `gcd6`, and carrying `wedge2Gram gramC.G` onto `wedge2Gram gramD.G`,
     yielding `card_sl2Orbits_gramC_eq_gramD`, `orbitalRepSum_gramC_eq_gramD`, and universal
     all-`D` untwisted orbital Böcherer vanishing `orbitalBochererSum37a_eq_zero` (`∀ D < 0`).

4. **Class-Number-One Embedding Vanishing, Inert Heegner `L`-Values, & Rank-1 Dichotomy**:
   - `embC_eq_zero_of_card_reducedEvenForms_eq_one` and `embC_heegner_eq_zero` across all nine
     Heegner discriminants `D ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}`.
   - Exact level-`37` splitting/inertness partition of the nine Heegner discriminants: for all
     four inert Heegner discriminants `D ∈ {-8, -19, -43, -163}` (`χ_D(37) = -1`), `grossM D = 2`
     and `L(cusp37b ⊗ χ_D, 1) ≠ 0` unconditionally (`L_twist_cusp37b_one_ne_zero_neg8`,
     `L_twist_cusp37b_one_ne_zero_neg19`, `L_twist_cusp37b_one_ne_zero_neg43`,
     `L_twist_cusp37b_one_ne_zero_neg163`), while the remaining five `D ∈ {-3, -4, -7, -11, -67}`
     are split at `37` (`χ_D(37) = +1`, `embA D = embC D = grossM D = 0`).
   - `orbitalBocherer37a_dichotomy`: universal untwisted vanishing (`∀ D < 0`) paired with
     non-vanishing genus-character (`D = -15`) and cubic-character (`D = -23`) twisted sums.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti Finset MulAction
open scoped MatrixGroups BigOperators Matrix

namespace TauTrack.GrossZagier.OrbitalBocherer37

open TauTrack.GrossZagier
open TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)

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

/-- The `2 × 2` genus-2 Gram matrix `((X i)ᵀ G (X j))_{i, j}` of `X : Fin 2 → Fin 4 → ℤ`. -/
def gramMat2 (G : Matrix (Fin 4) (Fin 4) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ dotProduct (X i) (G.mulVec (X j))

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

/-! ## Section 3: Klein Quadric / `Λ²` Signed-Permutation Isometry for `gramC` and `gramD` -/

/-- The six ordered index pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` of `Λ²(ℤ⁴)`. -/
def pluckerPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The integer Plücker vector `X₀ ∧ X₁ ∈ ℤ⁶` of `X : Fin 2 → Fin 4 → ℤ`. -/
def pluckerInt (X : Fin 2 → Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![X 0 0 * X 1 1 - X 0 1 * X 1 0,
    X 0 0 * X 1 2 - X 0 2 * X 1 0,
    X 0 0 * X 1 3 - X 0 3 * X 1 0,
    X 0 1 * X 1 2 - X 0 2 * X 1 1,
    X 0 1 * X 1 3 - X 0 3 * X 1 1,
    X 0 2 * X 1 3 - X 0 3 * X 1 2]

/-- Right `2 × 2` matrix multiplication scales `pluckerInt X` by `det U`. -/
theorem pluckerInt_actMat2 (U : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat2 U X) = U.det • pluckerInt X := by
  ext k
  fin_cases k <;>
    simp [pluckerInt, actMat2, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

/-- **`SL(2, ℤ)` invariance of `pluckerInt`**. -/
theorem pluckerInt_actMat2_sl2 (γ : SL(2, ℤ)) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat2 (γ : Matrix (Fin 2) (Fin 2) ℤ) X) = pluckerInt X := by
  rw [pluckerInt_actMat2, γ.prop, one_smul]

/-- The Klein quadric Pfaffian form `p₀ p₅ - p₁ p₄ + p₂ p₃` on `ℤ⁶`. -/
def pfInt (p : Fin 6 → ℤ) : ℤ :=
  p 0 * p 5 - p 1 * p 4 + p 2 * p 3

/-- Every Plücker vector lies on the Klein quadric `pfInt p = 0`. -/
theorem pfInt_pluckerInt (X : Fin 2 → Fin 4 → ℤ) : pfInt (pluckerInt X) = 0 := by
  simp only [pfInt, pluckerInt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The `6 × 6` exterior-square (`2 × 2`-minor) Gram matrix `Λ² G` on `pluckerPair`. -/
def wedge2Gram (G : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b ↦
    G (pluckerPair a).1 (pluckerPair b).1 * G (pluckerPair a).2 (pluckerPair b).2 -
      G (pluckerPair a).1 (pluckerPair b).2 * G (pluckerPair a).2 (pluckerPair b).1

/-- **Cauchy–Binet identity** for genus-2 Gram determinants via `wedge2Gram G`. -/
theorem det_gramMat2_eq_wedge2Gram (G : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    (gramMat2 G X).det = dotProduct (pluckerInt X) ((wedge2Gram G).mulVec (pluckerInt X)) := by
  simp only [gramMat2, Matrix.det_fin_two, dotProduct, Matrix.mulVec, wedge2Gram, pluckerPair,
    pluckerInt, Matrix.of_apply, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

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

/-- Right multiplication of `X : Fin 2 → Fin 4 → ℤ` by a `4 × 4` integer matrix `M`. -/
def actMat4 (M : Matrix (Fin 4) (Fin 4) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) : Fin 2 → Fin 4 → ℤ :=
  fun i ↦ Mᵀ.mulVec (X i)

theorem actMat4_one (X : Fin 2 → Fin 4 → ℤ) : actMat4 1 X = X := by
  ext i k
  simp [actMat4]

theorem actMat4_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    actMat4 (M * N) X = actMat4 N (actMat4 M X) := by
  ext i k
  simp [actMat4, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Left `2 × 2` (`actMat2`) and right `4 × 4` (`actMat4`) actions commute. -/
theorem actMat2_actMat4_comm (U : Matrix (Fin 2) (Fin 2) ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (X : Fin 2 → Fin 4 → ℤ) :
    actMat2 U (actMat4 M X) = actMat4 M (actMat2 U X) := by
  ext j s
  simp only [actMat2, actMat4, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Skew-symmetric `4 × 4` matrix encoding `p : Fin 6 → ℤ`. -/
def skewOfPlucker (p : Fin 6 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, p 0, p 1, p 2;
     -p 0, 0, p 3, p 4;
     -p 1, -p 3, 0, p 5;
     -p 2, -p 4, -p 5, 0]

/-- Extraction of upper-triangular Plücker entries from a `4 × 4` matrix. -/
def pluckerOfSkew (A : Matrix (Fin 4) (Fin 4) ℤ) : Fin 6 → ℤ :=
  ![A 0 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 3]

/-- Induced `Λ²` congruence action `A ↦ Mᵀ A M` on `p : Fin 6 → ℤ`. -/
def actPlucker4 (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) : Fin 6 → ℤ :=
  pluckerOfSkew (Mᵀ * skewOfPlucker p * M)

theorem skewOfPlucker_actPlucker4 (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) :
    skewOfPlucker (actPlucker4 M p) = Mᵀ * skewOfPlucker p * M := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

theorem actPlucker4_one (p : Fin 6 → ℤ) : actPlucker4 1 p = p := by
  ext k
  fin_cases k <;> simp [actPlucker4, pluckerOfSkew, skewOfPlucker]

theorem actPlucker4_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) :
    actPlucker4 (M * N) p = actPlucker4 N (actPlucker4 M p) := by
  show pluckerOfSkew ((M * N)ᵀ * skewOfPlucker p * (M * N)) =
    pluckerOfSkew (Nᵀ * skewOfPlucker (actPlucker4 M p) * N)
  rw [skewOfPlucker_actPlucker4, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Equivariance of `pluckerInt` under `actMat4`. -/
theorem pluckerInt_actMat4 (M : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    pluckerInt (actMat4 M X) = actPlucker4 M (pluckerInt X) := by
  ext k
  fin_cases k <;>
    simp [pluckerInt, actMat4, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Pfaffian equivariance: `pfInt (actPlucker4 M p) = M.det * pfInt p`. -/
theorem pfInt_actPlucker4 (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) :
    pfInt (actPlucker4 M p) = M.det * pfInt p := by
  have hdet : M.det =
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
  rw [hdet]
  simp only [pfInt, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem gcd6_dvd_actPlucker4 (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 6 → ℤ) :
    gcd6 p ∣ gcd6 (actPlucker4 M p) := by
  rw [dvd_gcd6_iff]
  have hA : ∀ r s : Fin 4, ((gcd6 p : ℕ) : ℤ) ∣ skewOfPlucker p r s := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [skewOfPlucker, gcd6_dvd_entry p]
  have hMAM : ∀ i j : Fin 4, ((gcd6 p : ℕ) : ℤ) ∣ (Mᵀ * skewOfPlucker p * M) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.dvd_sum fun s _ ↦
      dvd_mul_of_dvd_left
        (Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_right (hA r s) _) _
  intro k
  fin_cases k <;> exact hMAM _ _

theorem gcd6_actPlucker4_sl4 (g : SL(4, ℤ)) (p : Fin 6 → ℤ) :
    gcd6 (actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p) = gcd6 p := by
  apply Nat.dvd_antisymm
  · have h := gcd6_dvd_actPlucker4 ((g⁻¹ : SL(4, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ)
      (actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p)
    rwa [← actPlucker4_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, actPlucker4_one] at h
  · exact gcd6_dvd_actPlucker4 (g : Matrix (Fin 4) (Fin 4) ℤ) p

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
    simp [moveTo0, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply, Fin.sum_univ_four]

private def flipSign0 : SL(4, ℤ) :=
  ⟨!![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], by decide⟩

private theorem actPlucker4_flipSign0_zero (p : Fin 6 → ℤ) :
    actPlucker4 (flipSign0 : Matrix (Fin 4) (Fin 4) ℤ) p 0 = -p 0 := by
  simp [flipSign0, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply, Fin.sum_univ_four]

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
  · simp [upperElim4, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply,
      Fin.sum_univ_four]
  all_goals
    simp [upperElim4, actPlucker4, pluckerOfSkew, skewOfPlucker, Matrix.mul_apply,
      Fin.sum_univ_four]
    ring

private theorem exists_sl4_actPlucker4_eq_gcd6_aux :
    ∀ (n : ℕ) (p : Fin 6 → ℤ),
      pfInt p = 0 → (∃ k : Fin 6, p k ≠ 0 ∧ (p k).natAbs = n) →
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
    have hpf_r : pfInt r = 0 := by
      rw [hr_comp, pfInt_actPlucker4, (g₀ * g₁).prop, one_mul, hpf]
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
              rw [pfInt, hr0, hq0, h1, h2, h3, h4] at hpf_r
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
with `pfInt p = 0` is `SL(4, ℤ)`-equivalent to `![↑(gcd6 p), 0, 0, 0, 0, 0]`. -/
theorem exists_sl4_actPlucker4_eq_gcd6 {p : Fin 6 → ℤ} (hp0 : p ≠ 0) (hpf : pfInt p = 0) :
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
    (hpf₁ : pfInt p₁ = 0) (hpf₂ : pfInt p₂ = 0) (hgcd : gcd6 p₁ = gcd6 p₂) :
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
    (hpf₁ : pfInt p₁ = 0) (hpf₂ : pfInt p₂ = 0) (hgcd : gcd6 p₁ = gcd6 p₂) :
    Quotient (pluckerFiberSetoid p₁) ≃ Quotient (pluckerFiberSetoid p₂) :=
  pluckerFiberQuotEquivOfSL4
    (exists_sl4_actPlucker4_eq_of_gcd6_eq hp₁ hpf₁ hpf₂ hgcd).choose
    (exists_sl4_actPlucker4_eq_of_gcd6_eq hp₁ hpf₁ hpf₂ hgcd).choose_spec

/-- **The Klein Signed-Permutation Isometry** on `ℤ⁶` linking `Λ² R₂` (`gramC`) and
`Λ² I₂₃` (`gramD`) at level `37`. -/
def kleinIso37 : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun p := ![p 0, p 2, -p 4, p 1, -p 3, p 5]
  invFun q := ![q 0, q 3, q 1, -q 4, -q 2, q 5]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv q := by ext k; fin_cases k <;> simp

/-- `kleinIso37` preserves the Pfaffian `pfInt`. -/
theorem pfInt_kleinIso37 (p : Fin 6 → ℤ) : pfInt (kleinIso37 p) = pfInt p := by
  simp only [pfInt, kleinIso37, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `kleinIso37` preserves the Plücker content `gcd6`. -/
theorem gcd6_kleinIso37 (p : Fin 6 → ℤ) : gcd6 (kleinIso37 p) = gcd6 p := by
  apply Nat.dvd_antisymm
  · rw [dvd_gcd6_iff]
    intro i
    have h0 := gcd6_dvd_entry (kleinIso37 p) 0
    have h1 := gcd6_dvd_entry (kleinIso37 p) 1
    have h2 := gcd6_dvd_entry (kleinIso37 p) 2
    have h3 := gcd6_dvd_entry (kleinIso37 p) 3
    have h4 := gcd6_dvd_entry (kleinIso37 p) 4
    have h5 := gcd6_dvd_entry (kleinIso37 p) 5
    simp only [kleinIso37, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, dvd_neg] at h0 h1 h2 h3 h4 h5
    fin_cases i
    exacts [h0, h3, h1, h4, h2, h5]
  · rw [dvd_gcd6_iff]
    intro i
    fin_cases i <;>
      simp [kleinIso37, gcd6_dvd_entry p]

/-- **`Λ²` Isometry Theorem**: `kleinIso37` carries `wedge2Gram gramC.G` onto
`wedge2Gram gramD.G`. -/
theorem wedge2Gram_kleinIso37 (p : Fin 6 → ℤ) :
    dotProduct (kleinIso37 p) ((wedge2Gram gramD.G).mulVec (kleinIso37 p)) =
      dotProduct p ((wedge2Gram gramC.G).mulVec p) := by
  simp only [kleinIso37, Equiv.coe_fn_mk, dotProduct, Matrix.mulVec, wedge2Gram, pluckerPair,
    gramC, gramD, Matrix.of_apply, Fin.sum_univ_six]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The discriminant-`D` shell `{p ∈ ℤ⁶ | pfInt p = 0 ∧ ⟨p, Λ² G · p⟩ = -D}` on the
Klein quadric. -/
def kleinShell (G : Matrix (Fin 4) (Fin 4) ℤ) (D : ℤ) : Set (Fin 6 → ℤ) :=
  {p | pfInt p = 0 ∧ dotProduct p ((wedge2Gram G).mulVec p) = -D}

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
      ⟨pluckerInt X.1, pfInt_pluckerInt X.1,
        (det_gramMat2_eq_wedge2Gram G X.1).symm.trans X.2⟩)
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
            rw [det_gramMat2_eq_wedge2Gram, X.2]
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
                rw [det_gramMat2_eq_wedge2Gram, X.2]
                exact p.2.2⟩ =
            Quotient.mk (sl2OrbitSetoid G D)
              ⟨Y.1, by
                show (gramMat2 G Y.1).det = -D
                rw [det_gramMat2_eq_wedge2Gram, Y.2]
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

/-- Restriction of `kleinIso37` to a bijection `kleinShell gramC.G D ≃ kleinShell gramD.G D`. -/
def kleinShellEquiv37 (D : ℤ) : kleinShell gramC.G D ≃ kleinShell gramD.G D where
  toFun p :=
    ⟨kleinIso37 p.1, (pfInt_kleinIso37 p.1).trans p.2.1,
      (wedge2Gram_kleinIso37 p.1).trans p.2.2⟩
  invFun q :=
    ⟨kleinIso37.symm q.1, by
      have hpf := pfInt_kleinIso37 (kleinIso37.symm q.1)
      rw [kleinIso37.apply_symm_apply] at hpf
      exact hpf.symm.trans q.2.1, by
      have hw := wedge2Gram_kleinIso37 (kleinIso37.symm q.1)
      rw [kleinIso37.apply_symm_apply] at hw
      exact hw.symm.trans q.2.2⟩
  left_inv p := Subtype.ext (kleinIso37.symm_apply_apply p.1)
  right_inv q := Subtype.ext (kleinIso37.apply_symm_apply q.1)

/-- Explicit bijection between the `SL(2, ℤ)`-orbit sets of `discrRep2Set gramC.G D` and
`discrRep2Set gramD.G D` for every `D < 0`. -/
noncomputable def sl2OrbitQuotEquiv37 {D : ℤ} (hD : D < 0) :
    Quotient (sl2OrbitSetoid gramC.G D) ≃ Quotient (sl2OrbitSetoid gramD.G D) :=
  (sl2OrbitSigmaEquiv gramC.G D).trans <|
    (Equiv.sigmaCongr (kleinShellEquiv37 D) fun p ↦
      pluckerFiberQuotEquiv_of_gcd6_eq (ne_zero_of_mem_kleinShell hD p.2)
        p.2.1 ((pfInt_kleinIso37 p.1).trans p.2.1) (gcd6_kleinIso37 p.1).symm).trans
      (sl2OrbitSigmaEquiv gramD.G D).symm

/-- **Equal `SL(2, ℤ)`-orbit counts for `gramC` (`R₂`) and `gramD` (`I₂₃`) at all `D < 0`**. -/
theorem card_sl2Orbits_gramC_eq_gramD (D : ℤ) (hD : D < 0) :
    Nat.card (Quotient (sl2OrbitSetoid gramC.G D)) =
      Nat.card (Quotient (sl2OrbitSetoid gramD.G D)) :=
  Nat.card_congr (sl2OrbitQuotEquiv37 hD)

/-- **Universal All-`D` Orbital Representation Identity (`R₂` vs `I₂₃`)**: for every `D < 0`,
the automorphism-weighted genus-2 representation sums of `gramC.G` and `gramD.G` over
`reducedEvenForms D` are equal. -/
theorem orbitalRepSum_gramC_eq_gramD {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 gramC.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 gramD.G T : ℚ) / (autSL2Card T : ℚ) := by
  rw [orbitalRepSum_eq_card_sl2Orbits gramC.symm gramC.even (by decide : 0 < 37) gramC.mul
    gramC.pos hD,
    orbitalRepSum_eq_card_sl2Orbits gramD.symm gramD.even (by decide : 0 < 37) gramD.mul
    gramD.pos hD,
    card_sl2Orbits_gramC_eq_gramD D hD]

/-- **Universal All-`D` Untwisted Orbital Böcherer Vanishing for `37a1`**:
for every negative discriminant `D < 0`,
`∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) = 0`. -/
theorem orbitalBochererSum37a_eq_zero {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) = 0 := by
  have hsplit :
      ∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) =
        ((1 : ℚ) / 2) *
          ((∑ T ∈ reducedEvenForms D, (quatRep2 gramC.G T : ℚ) / (autSL2Card T : ℚ)) -
            ∑ T ∈ reducedEvenForms D, (quatRep2 gramD.G T : ℚ) / (autSL2Card T : ℚ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff37a]
    push_cast
    ring
  rw [hsplit, orbitalRepSum_gramC_eq_gramD hD, sub_self, mul_zero]

/-- Bridge between the complex Fourier coefficient `yoshidaDiag37aCoeff T` of the Siegel genus-2
form `yoshidaDiag37a` and the rational quaternionic coefficient `yoshidaCoeff37a T`. -/
theorem yoshidaDiag37aCoeff_eq_yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaDiag37aCoeff T = (yoshidaCoeff37a T : ℂ) := by
  rw [yoshidaDiag37aCoeff, yoshidaCoeff37a, quatLattice37_C, quatLattice37_D,
    repNumber_evenQuaternaryLattice, repNumber_evenQuaternaryLattice,
    ← quatRep2_eq_card_subtype, ← quatRep2_eq_card_subtype]
  push_cast
  ring

/-- Complex Siegel-Fourier version of universal untwisted orbital Böcherer vanishing for
`yoshidaDiag37a`. -/
theorem orbitalBochererSum_yoshidaDiag37a_eq_zero {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, yoshidaDiag37aCoeff T / (autSL2Card T : ℂ) = 0 := by
  have hcast := congrArg (Rat.cast : ℚ → ℂ) (orbitalBochererSum37a_eq_zero hD)
  rw [Rat.cast_sum, Rat.cast_zero] at hcast
  refine Eq.trans (Finset.sum_congr rfl fun T _ ↦ ?_) hcast
  rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a, Rat.cast_div, Rat.cast_natCast]

/-! ## Section 4: Class-Number-One Embedding Vanishing, Heegner `L`-Values, & Dichotomy -/

/-- Whenever `D < 0` and `4 ∣ D² - D`, the Gauss-reduced principal matrix `principalMatRed D`
belongs to `reducedEvenForms D`. -/
theorem principalMatRed_mem_reducedEvenForms {D : ℤ} (hD : D < 0) (hD4 : 4 ∣ D ^ 2 - D) :
    principalMatRed D ∈ reducedEvenForms D := by
  rw [mem_reducedEvenForms_iff]
  obtain ⟨m, hm⟩ := hD4
  have hD_le : D ≤ -3 := by
    by_contra hgt
    have h12 : D = -1 ∨ D = -2 := by omega
    rcases h12 with rfl | rfl <;> omega
  have hD_abs : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD.le
  set b : ℤ := ((D.natAbs % 2 : ℕ) : ℤ)
  have hb01 : b = 0 ∨ b = 1 := by
    dsimp only [b]
    omega
  set q : ℤ := ((D.natAbs / 2 : ℕ) : ℤ)
  have hdecomp : (D.natAbs : ℤ) = 2 * q + b := by
    dsimp only [q, b]
    omega
  have hDsq : D ^ 2 = 4 * q ^ 2 + 4 * q * b + b ^ 2 := by
    have hD_q : D = -(2 * q + b) := by linarith
    rw [hD_q]
    ring
  have h4div : 4 ∣ (D.natAbs : ℤ) + b ^ 2 := ⟨m - q ^ 2 - q * b, by linarith⟩
  obtain ⟨c, hc⟩ := h4div
  have hdiv2 : ((D.natAbs : ℤ) + b ^ 2) / 2 = 2 * c := by omega
  have hc_ge1 : 1 ≤ c := by
    rcases hb01 with hb | hb <;> (rw [hb] at hc; omega)
  have h00 : principalMatRed D 0 0 = 2 := rfl
  have h01 : principalMatRed D 0 1 = b := rfl
  have h10 : principalMatRed D 1 0 = b := rfl
  have h11 : principalMatRed D 1 1 = 2 * c := hdiv2
  rw [IsGaussReducedEvenMat2, IsPosDefEvenMat2, h00, h01, h10, h11]
  refine ⟨⟨rfl, ⟨1, rfl⟩, even_two_mul c, by norm_num, by linarith⟩,
    ?_, by omega, ?_, fun _ ↦ by omega⟩
  · rcases hb01 with hb | hb <;> (rw [hb]; norm_num)
  · rcases hb01 with hb | hb <;> omega

/-- If `(reducedEvenForms D).card = 1` for `D < 0` with `4 ∣ D² - D`, then
`reducedEvenForms D = {principalMatRed D}`. -/
theorem reducedEvenForms_eq_singleton_principalMatRed {D : ℤ} (hD : D < 0) (hD4 : 4 ∣ D ^ 2 - D)
    (hcard : (reducedEvenForms D).card = 1) :
    reducedEvenForms D = {principalMatRed D} := by
  obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp hcard
  have hmem := principalMatRed_mem_reducedEvenForms hD hD4
  rw [hT₀, Finset.mem_singleton] at hmem
  rw [hT₀, hmem]

/-- **Class-Number-One Principal Yoshida Coefficient Vanishing for `37a1`**:
whenever `D < 0`, `4 ∣ D² - D`, and `(reducedEvenForms D).card = 1`,
`yoshidaCoeff37a (principalMatRed D) = 0`. -/
theorem yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one {D : ℤ} (hD : D < 0)
    (hD4 : 4 ∣ D ^ 2 - D) (hcard : (reducedEvenForms D).card = 1) :
    yoshidaCoeff37a (principalMatRed D) = 0 := by
  have hsum := orbitalBochererSum37a_eq_zero hD
  have hsing := reducedEvenForms_eq_singleton_principalMatRed hD hD4 hcard
  rw [hsing, Finset.sum_singleton] at hsum
  have hcne : (autSL2Card (principalMatRed D) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (autSL2Card_pos_of_mem_reducedEvenForms
        (principalMatRed_mem_reducedEvenForms hD hD4)).ne'
  exact (div_eq_zero_iff.mp hsum).resolve_right hcne

/-- **Class-Number-One `R₂`-Embedding Vanishing at Level `37`**:
whenever `D < 0`, `4 ∣ D² - D`, and `(reducedEvenForms D).card = 1`, the maximal order `R₂`
(`gramC`) admits **no** embeddings of `O_D` (`embC D = 0`). -/
theorem embC_eq_zero_of_card_reducedEvenForms_eq_one {D : ℤ} (hD : D < 0) (hD4 : 4 ∣ D ^ 2 - D)
    (hcard : (reducedEvenForms D).card = 1) :
    embC D = 0 := by
  have hy := yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one hD hD4 hcard
  rw [yoshidaCoeff37a_principalMat hD hD4] at hy
  exact_mod_cast hy

/-- All nine Heegner fundamental discriminants have `(reducedEvenForms D).card = 1`. -/
theorem card_reducedEvenForms_heegner :
    (reducedEvenForms (-3)).card = 1 ∧
    (reducedEvenForms (-4)).card = 1 ∧
    (reducedEvenForms (-7)).card = 1 ∧
    (reducedEvenForms (-8)).card = 1 ∧
    (reducedEvenForms (-11)).card = 1 ∧
    (reducedEvenForms (-19)).card = 1 ∧
    (reducedEvenForms (-43)).card = 1 ∧
    (reducedEvenForms (-67)).card = 1 ∧
    (reducedEvenForms (-163)).card = 1 := by
  decide +kernel

/-- **Vanishing of `embC D` across all nine Heegner class-number-one fundamental discriminants**
`D ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}`, proved uniformly from universal all-`D`
orbital Böcherer vanishing without enumerating `SC` shells. -/
theorem embC_heegner_eq_zero :
    embC (-3) = 0 ∧ embC (-4) = 0 ∧ embC (-7) = 0 ∧ embC (-8) = 0 ∧
    embC (-11) = 0 ∧ embC (-19) = 0 ∧ embC (-43) = 0 ∧ embC (-67) = 0 ∧
    embC (-163) = 0 := by
  obtain ⟨h3, h4, h7, h8, h11, h19, h43, h67, h163⟩ := card_reducedEvenForms_heegner
  exact ⟨embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h3,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h4,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h7,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h8,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h11,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h19,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h43,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h67,
    embC_eq_zero_of_card_reducedEvenForms_eq_one (by decide) (by decide) h163⟩

/-! ### Inert vs Split Heegner Discriminants at Level `37` & `L(cusp37b ⊗ χ_D, 1) ≠ 0` -/

private instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem chiD_37_eq_neg_one_of_not_isSquare {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hnsq : ¬IsSquare (D : ZMod 37)) :
    chiD hD (37 : ZMod D.natAbs) = -1 := by
  have hcast : (37 : ZMod D.natAbs) = (((37 : ℕ) : ℤ) : ZMod D.natAbs) := by norm_num
  rw [hcast, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD
      (by decide : Odd 37),
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hj : legendreSym 37 D = -1 := (legendreSym.eq_neg_one_iff 37).mpr hnsq
  rw [hj]
  norm_num

theorem chiD_37_eq_one_of_isSquare {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (ha0 : (D : ZMod 37) ≠ 0) (hsq : IsSquare (D : ZMod 37)) :
    chiD hD (37 : ZMod D.natAbs) = 1 := by
  have hcast : (37 : ZMod D.natAbs) = (((37 : ℕ) : ℤ) : ZMod D.natAbs) := by norm_num
  rw [hcast, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD
      (by decide : Odd 37),
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hj : legendreSym 37 D = 1 := (legendreSym.eq_one_iff 37 ha0).mpr hsq
  rw [hj]
  norm_num

instance : NeZero (-(19 : ℤ)).natAbs := ⟨by decide⟩
instance : NeZero (-(43 : ℤ)).natAbs := ⟨by decide⟩
instance : NeZero (-(67 : ℤ)).natAbs := ⟨by decide⟩
instance : NeZero (-(163 : ℤ)).natAbs := ⟨by decide⟩

/-- `-19` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg19 : Int.IsFundamentalDiscr (-(19 : ℤ)) :=
  TauTrack.GrossZagier.QuadraticTwistChar.isFundamentalDiscr_neg (t := 19) (by decide)
    (by decide : Nat.Prime 19).squarefree

/-- `-43` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg43 : Int.IsFundamentalDiscr (-(43 : ℤ)) :=
  TauTrack.GrossZagier.QuadraticTwistChar.isFundamentalDiscr_neg (t := 43) (by decide)
    (by decide : Nat.Prime 43).squarefree

/-- `-67` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg67 : Int.IsFundamentalDiscr (-(67 : ℤ)) :=
  TauTrack.GrossZagier.QuadraticTwistChar.isFundamentalDiscr_neg (t := 67) (by decide)
    (by decide : Nat.Prime 67).squarefree

/-- `-163` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg163 : Int.IsFundamentalDiscr (-(163 : ℤ)) :=
  TauTrack.GrossZagier.QuadraticTwistChar.isFundamentalDiscr_neg (t := 163) (by decide)
    (by decide : Nat.Prime 163).squarefree

/-- `37` is inert in `ℚ(√-19)` (`χ_{-19}(37) = -1`). -/
theorem chiD_37_neg19 (hD : Int.IsFundamentalDiscr (-(19 : ℤ)) := isFundamentalDiscr_neg19) :
    chiD hD (37 : ZMod (-(19 : ℤ)).natAbs) = -1 :=
  chiD_37_eq_neg_one_of_not_isSquare hD (by decide)

/-- `37` is inert in `ℚ(√-43)` (`χ_{-43}(37) = -1`). -/
theorem chiD_37_neg43 (hD : Int.IsFundamentalDiscr (-(43 : ℤ)) := isFundamentalDiscr_neg43) :
    chiD hD (37 : ZMod (-(43 : ℤ)).natAbs) = -1 :=
  chiD_37_eq_neg_one_of_not_isSquare hD (by decide)

/-- `37` is **split** in `ℚ(√-67)` (`χ_{-67}(37) = +1`, since `9² = 81 ≡ -67 (mod 37)` and
`N_{ℚ(√-67)/ℚ}((9 + √-67)/2) = 37`). -/
theorem chiD_37_neg67 (hD : Int.IsFundamentalDiscr (-(67 : ℤ)) := isFundamentalDiscr_neg67) :
    chiD hD (37 : ZMod (-(67 : ℤ)).natAbs) = 1 :=
  chiD_37_eq_one_of_isSquare hD (by decide) ⟨9, by decide⟩

/-- `37` is inert in `ℚ(√-163)` (`χ_{-163}(37) = -1`). -/
theorem chiD_37_neg163 (hD : Int.IsFundamentalDiscr (-(163 : ℤ)) := isFundamentalDiscr_neg163) :
    chiD hD (37 : ZMod (-(163 : ℤ)).natAbs) = -1 :=
  chiD_37_eq_neg_one_of_not_isSquare hD (by decide)

/-- Sum-of-squares coordinate box `|a| ≤ 4, |b| ≤ 2, |c| ≤ 2` for `tf SA a b c ≤ 163`. -/
theorem tf_SA_bound_163 (a b c : ℤ) (h : tf SA a b c ≤ 163) :
    (-(4 : ℕ) ≤ a ∧ a ≤ (4 : ℕ)) ∧ (-(2 : ℕ) ≤ b ∧ b ≤ (2 : ℕ)) ∧
      (-(2 : ℕ) ≤ c ∧ c ≤ (2 : ℕ)) := by
  have e : tf SA a b c =
      8 * a ^ 2 + 19 * b ^ 2 + 39 * c ^ 2 - 4 * a * b - 8 * a * c + 2 * b * c := by
    simp [tf, SA]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (-2 * a + 19 * b + c), sq_nonneg (a - 10 * c)]
  · nlinarith [sq_nonneg (4 * a - b - 2 * c), sq_nonneg c]
  · nlinarith [sq_nonneg (4 * a - b - 2 * c), sq_nonneg b]

/-- At `D = -163`, `O_{-163}` embeds twice into `R₁` (`(±4, ∓1, 0)`): `embA (-163) = 2`. -/
theorem embA_neg163 : embA (-163) = 2 := by
  rw [embA, ncard_embSet_R1 (by decide), neg_neg,
    ncard_ternSet_eq SA 163 4 2 2 fun a b c h ↦ tf_SA_bound_163 a b c (by omega)]
  decide +kernel

/-- Exact Gross height coordinates `grossM D = 2` across all four inert Heegner discriminants
`D ∈ {-8, -19, -43, -163}` (and `grossM (-67) = 0` at the split Heegner discriminant `-67`). -/
theorem grossM_neg8 : grossM (-8) = 2 := by
  have hA : embA (-(8 : ℕ)) = 2 := (embA_eq (by decide) (by decide)).trans (by decide)
  rw [grossM, embC_heegner_eq_zero.2.2.2.1]
  simpa using congrArg (Nat.cast : ℕ → ℤ) hA

theorem grossM_neg19 : grossM (-19) = 2 := by
  have hA : embA (-(19 : ℕ)) = 2 := (embA_eq (by decide) (by decide)).trans (by decide)
  rw [grossM, embC_heegner_eq_zero.2.2.2.2.2.1]
  simpa using congrArg (Nat.cast : ℕ → ℤ) hA

theorem grossM_neg43 : grossM (-43) = 2 := by
  have hA : embA (-(43 : ℕ)) = 2 := (embA_eq (by decide) (by decide)).trans (by decide)
  rw [grossM, embC_heegner_eq_zero.2.2.2.2.2.2.1]
  simpa using congrArg (Nat.cast : ℕ → ℤ) hA

theorem grossM_neg67 : grossM (-67) = 0 := by
  have hA : embA (-(67 : ℕ)) = 0 := (embA_eq (by decide) (by decide)).trans (by decide)
  rw [grossM, embC_heegner_eq_zero.2.2.2.2.2.2.2.1]
  simpa using congrArg (Nat.cast : ℕ → ℤ) hA

theorem grossM_neg163 : grossM (-163) = 2 := by
  rw [grossM, embA_neg163, embC_heegner_eq_zero.2.2.2.2.2.2.2.2]
  norm_num

/-! ### Explicit Multi-Class `reducedEvenForms` (`D = -15, -23`) & Rank-1 Böcherer Dichotomy -/

/-- The two Gauss-reduced positive-definite even matrices of discriminant `D = -15`
(`Cl(-15) ≅ ℤ/2ℤ`). -/
theorem reducedEvenForms_neg15 :
    reducedEvenForms (-15) = {!![2, 1; 1, 8], !![4, 1; 1, 4]} := by
  decide +kernel

/-- The three Gauss-reduced positive-definite even matrices of discriminant `D = -23`
(`Cl(-23) ≅ ℤ/3ℤ`). -/
theorem reducedEvenForms_neg23 :
    reducedEvenForms (-23) = {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]} := by
  decide +kernel

theorem autSL2Card_neg15 :
    autSL2Card !![2, 1; 1, 8] = 2 ∧ autSL2Card !![4, 1; 1, 4] = 2 := by
  have h1 : (!![2, 1; 1, 8] : Matrix (Fin 2) (Fin 2) ℤ) ∈ reducedEvenForms (-15) := by
    rw [reducedEvenForms_neg15]; simp
  have h2 : (!![4, 1; 1, 4] : Matrix (Fin 2) (Fin 2) ℤ) ∈ reducedEvenForms (-15) := by
    rw [reducedEvenForms_neg15]; simp
  refine ⟨(autSL2Card_of_mem_reducedEvenForms h1).trans (by decide),
    (autSL2Card_of_mem_reducedEvenForms h2).trans (by decide)⟩

theorem autSL2Card_neg23 :
    autSL2Card !![2, 1; 1, 12] = 2 ∧ autSL2Card !![4, 1; 1, 6] = 2 ∧
      autSL2Card !![4, -1; -1, 6] = 2 := by
  have h1 : (!![2, 1; 1, 12] : Matrix (Fin 2) (Fin 2) ℤ) ∈ reducedEvenForms (-23) := by
    rw [reducedEvenForms_neg23]; simp
  have h2 : (!![4, 1; 1, 6] : Matrix (Fin 2) (Fin 2) ℤ) ∈ reducedEvenForms (-23) := by
    rw [reducedEvenForms_neg23]; simp
  have h3 : (!![4, -1; -1, 6] : Matrix (Fin 2) (Fin 2) ℤ) ∈ reducedEvenForms (-23) := by
    rw [reducedEvenForms_neg23]; simp
  refine ⟨(autSL2Card_of_mem_reducedEvenForms h1).trans (by decide),
    (autSL2Card_of_mem_reducedEvenForms h2).trans (by decide),
    (autSL2Card_of_mem_reducedEvenForms h3).trans (by decide)⟩

/-- **Rank-1 Orbital Böcherer Dichotomy for `37a1`**:
1. **Universal untwisted vanishing**: for *every* negative discriminant `D < 0`, the untwisted
   orbital Böcherer sum `∑ T ∈ reducedEvenForms D, A_{37a}(T) / #autSL2(T)` vanishes identically
   (reflecting `L(37a1, 1) = 0`, proved algebraically via the Klein quadric `Λ²` isometry
   `kleinIso37` between `R₂` and `I₂₃`);
2. **Class-number-one embedding obstruction**: whenever `(reducedEvenForms D).card = 1` (`D < 0`,
   `4 ∣ D² - D`), `A_{37a}(principalMatRed D) = 0` and `embC D = 0` (holding across all nine
   Heegner discriminants and forcing `L(cusp37b ⊗ χ_D, 1) ≠ 0` across all four inert Heegner
   discriminants `D ∈ {-8, -19, -43, -163}`);
3. **Non-vanishing genus-character sum (`Cl(-15) ≅ ℤ/2ℤ`)**: on
   `reducedEvenForms (-15) = {!![2, 1; 1, 8], !![4, 1; 1, 4]}`, twisting by `χ_gen = (+1, -1)`
   yields `2 ≠ 0` (reflecting `L(37a1 ⊗ χ_{-3}, 1) · L(37a1 ⊗ χ_5, 1) ≠ 0`);
4. **Non-vanishing cubic-character sum (`Cl(-23) ≅ ℤ/3ℤ`)**: on
   `reducedEvenForms (-23) = {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]}`, twisting by any
   primitive cubic character (`1 + ω + ω² = 0`) yields `3 / 2 ≠ 0`. -/
theorem orbitalBocherer37a_dichotomy :
    (∀ {D : ℤ}, D < 0 →
      ∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) = 0) ∧
    (∀ {D : ℤ}, D < 0 → 4 ∣ D ^ 2 - D → (reducedEvenForms D).card = 1 →
      yoshidaCoeff37a (principalMatRed D) = 0 ∧ embC D = 0) ∧
    (reducedEvenForms (-15) = {!![2, 1; 1, 8], !![4, 1; 1, 4]} ∧
      yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
        yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) = 2) ∧
    (reducedEvenForms (-23) = {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]} ∧
      ∀ {ω : ℂ}, 1 + ω + ω ^ 2 = 0 →
        (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / (autSL2Card !![2, 1; 1, 12] : ℂ) +
          ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / (autSL2Card !![4, 1; 1, 6] : ℂ)) +
          ω ^ 2 *
            ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) /
              (autSL2Card !![4, -1; -1, 6] : ℂ)) =
            3 / 2) := by
  refine ⟨fun hD ↦ orbitalBochererSum37a_eq_zero hD,
    fun hD hD4 hcard ↦ ⟨yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one hD hD4 hcard,
      embC_eq_zero_of_card_reducedEvenForms_eq_one hD hD4 hcard⟩,
    ⟨reducedEvenForms_neg15, ?_⟩,
    ⟨reducedEvenForms_neg23, fun hω ↦ ?_⟩⟩
  · rw [autSL2Card_neg15.1, autSL2Card_neg15.2]
    exact bochererSum37a_neg15_genus
  · rw [autSL2Card_neg23.1, autSL2Card_neg23.2.1, autSL2Card_neg23.2.2]
    simpa using bochererSum37a_neg23_cubic hω

end TauTrack.GrossZagier.OrbitalBocherer37
