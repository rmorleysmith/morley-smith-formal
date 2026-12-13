module

public import TauTrack.GrossZagier.RankinSelbergOne
public import TauTrack.GrossZagier.GrossGenus
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Factorization
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic

/-!
# Local `SL(2, ZMod q)` character sums and CRT factorization for Gross Prop. 8.3

This file proves the purely finite, character-sum core of Gross (1987), Proposition 8.3:
for any level `N ≥ 1`, any negative fundamental discriminant `D < 0` with `gcd(N, |D|) = 1`,
and any `n₁, n₂ ≥ 1` with `n₁ + N n₂ = m |D|`, the average over `A ∈ SL(2, ZMod |D|)` of the
`q^{1/|D|}`-Fourier products of `(Θ_K ∣ A)` and `(Θ_K ∣ conj_N(A))` factors via CRT over the prime
discriminants `D_p ∣ D` and evaluates at every prime discriminant (both odd `p*` and
`D₀ ∈ {-4, -8, +8}`) to the exact genus-weighted divisor sum `grossTraceInterior`.
-/

@[expose] public section

open Complex Finset
open scoped BigOperators Matrix

namespace TauTrack.GrossZagier.GrossTraceLocal

open TauTrack.GrossZagier.QuadraticTwistChar (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (rK)
open TauTrack.GrossZagier.QuadraticTwistChar (gaussSum_chiD)
open TauCeti.Multiquadratic

/-! ## Section 1: Local definitions on `SL(2, ZMod q)` -/

section LocalDefs

/-- The upper-triangular subgroup `B₀(q) = {A ∈ SL(2, ZMod q) | A 1 0 = 0}`. -/
def borelSL2 (q : ℕ) [NeZero q] : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) where
  carrier := {A | A 1 0 = 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at hA hB ⊢
    rw [hA, hB, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  inv_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.SL2_inv_expl] at hA ⊢
    simp [hA]

theorem mem_borelSL2_iff {q : ℕ} [NeZero q] (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    A ∈ borelSL2 q ↔ A 1 0 = 0 := Iff.rfl

/-- Bijection between `borelSL2 q` and `(ZMod q)ˣ × ZMod q`. -/
def borelSL2Equiv (q : ℕ) [NeZero q] : borelSL2 q ≃ (ZMod q)ˣ × ZMod q where
  toFun A :=
    let u : (ZMod q)ˣ :=
      { val := A.1 1 1
        inv := A.1 0 0
        val_inv := by
          have hdet := A.1.det_coe
          rw [Matrix.det_fin_two] at hdet
          have h10 : A.1 1 0 = 0 := A.2
          rw [h10, mul_zero, sub_zero] at hdet
          rw [mul_comm, hdet]
        inv_val := by
          have hdet := A.1.det_coe
          rw [Matrix.det_fin_two] at hdet
          have h10 : A.1 1 0 = 0 := A.2
          rw [h10, mul_zero, sub_zero] at hdet
          exact hdet }
    (u, A.1 0 1)
  invFun p :=
    ⟨⟨!![((p.1⁻¹ : (ZMod q)ˣ) : ZMod q), p.2; 0, (p.1 : ZMod q)], by
        rw [Matrix.det_fin_two_of]; simp [Units.inv_mul]⟩,
      rfl⟩
  left_inv A := by
    ext i j
    have h10 : A.1 1 0 = 0 := A.2
    have hdet := A.1.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    fin_cases i <;> fin_cases j <;> simp [h10]
  right_inv p := by
    ext <;> simp

theorem card_borelSL2 (q : ℕ) [NeZero q] :
    Nat.card (borelSL2 q) = q * Nat.totient q := by
  rw [Nat.card_congr (borelSL2Equiv q), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card, mul_comm]

lemma natCast_mul_inv_zmod {N q : ℕ} (hNq : Nat.Coprime N q) :
    (N : ZMod q) * (N : ZMod q)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime N q).mpr hNq)

lemma inv_mul_natCast_zmod {N q : ℕ} (hNq : Nat.Coprime N q) :
    (N : ZMod q)⁻¹ * (N : ZMod q) = 1 := by
  rw [mul_comm, natCast_mul_inv_zmod hNq]

/-- Conjugation by `diag(1, N)` on `SL(2, ZMod q)`:
`!![a, b; c, d] ↦ !![a, N * b; N⁻¹ * c, d]`.
When `A = (γ⁻¹ : SL(2, ZMod q))` for `γ ∈ Γ₀(N)`, this equals `((γ^{(N)})⁻¹ : SL(2, ZMod q))`. -/
def conjN (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  ⟨!![A 0 0, (N : ZMod q) * A 0 1; (N : ZMod q)⁻¹ * A 1 0, A 1 1], by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc A 0 0 * A 1 1 - (N : ZMod q) * A 0 1 * ((N : ZMod q)⁻¹ * A 1 0)
        = A 0 0 * A 1 1 - ((N : ZMod q) * (N : ZMod q)⁻¹) * (A 0 1 * A 1 0) := by ring
      _ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rw [natCast_mul_inv_zmod hNq, one_mul]
      _ = 1 := hdet⟩

@[simp]
theorem conjN_apply_00 (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    conjN N hNq A 0 0 = A 0 0 := rfl

@[simp]
theorem conjN_apply_01 (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    conjN N hNq A 0 1 = (N : ZMod q) * A 0 1 := rfl

@[simp]
theorem conjN_apply_10 (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    conjN N hNq A 1 0 = (N : ZMod q)⁻¹ * A 1 0 := rfl

@[simp]
theorem conjN_apply_11 (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    conjN N hNq A 1 1 = A 1 1 := rfl

/-- `conjN N hNq` as a group automorphism of `SL(2, ZMod q)`. -/
def conjNMulEquiv (N : ℕ) {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod q) where
  toFun := conjN N hNq
  invFun A :=
    ⟨!![A 0 0, (N : ZMod q)⁻¹ * A 0 1; (N : ZMod q) * A 1 0, A 1 1], by
      have hdet := A.det_coe
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc A 0 0 * A 1 1 - (N : ZMod q)⁻¹ * A 0 1 * ((N : ZMod q) * A 1 0)
          = A 0 0 * A 1 1 - ((N : ZMod q)⁻¹ * (N : ZMod q)) * (A 0 1 * A 1 0) := by ring
        _ = 1 := by rw [inv_mul_natCast_zmod hNq, one_mul]; exact hdet⟩
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjN, ← mul_assoc, inv_mul_natCast_zmod hNq, natCast_mul_inv_zmod hNq]
  right_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjN, ← mul_assoc, inv_mul_natCast_zmod hNq, natCast_mul_inv_zmod hNq]
  map_mul' A B := by
    ext i j
    have h1 := natCast_mul_inv_zmod hNq
    have h2 := inv_mul_natCast_zmod hNq
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [conjN, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(A 0 1 * B 1 0) * h1
    · ring
    · ring
    · linear_combination -(A 1 0 * B 0 1) * h2

/-- The weight `W₀(a₀, a₁) = [a₀ = 0] · χ(a₁)` of `Θ_K` on `Fin 2 → ZMod q`. -/
def charWeightOne (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a : Fin 2 → ZMod q) : ℂ :=
  if a 0 = 0 then χ (a 1) else 0

/-- The local exponential/character sum appearing in the `e(z/q)^{rk}`-term of `Θ_K ∣[1] γ`
with `A = (γ⁻¹ : SL(2, ZMod q))`:
`F_A(r, k) = ∑_{j : ZMod q} W₀(![r, j] *ᵥ A) * stdAddChar (k * j)`. -/
noncomputable def localF (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) (r k : ℕ) : ℂ :=
  ∑ j : ZMod q,
    charWeightOne q χ (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) *
      ZMod.stdAddChar ((k : ZMod q) * j)

/-- The normalized average over `SL(2, ZMod q)` of `F_A(r₁, k₁) * F_{conj_N A}(r₂, k₂)`. -/
noncomputable def localTraceSum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hNq : Nat.Coprime N q) (r₁ k₁ r₂ k₂ : ℕ) : ℂ :=
  ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
    ∑ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q),
      localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂

end LocalDefs

/-! ## Section 2: Unit scaling invariance and CRT factorization -/

section CRT

private lemma vecMul_fin2_apply {q : ℕ} (r j : ZMod q) (M : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    ![r, j] ᵥ* M = ![r * M 0 0 + j * M 1 0, r * M 0 1 + j * M 1 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private def conjUnit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod q) :=
  ⟨!![A 0 0, ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * A 0 1; (u : ZMod q) * A 1 0, A 1 1], by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc A 0 0 * A 1 1 - ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * A 0 1 * ((u : ZMod q) * A 1 0)
        = A 0 0 * A 1 1 - (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) * (A 0 1 * A 1 0) := by ring
      _ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rw [Units.inv_mul, one_mul]
      _ = 1 := hdet⟩

private def conjUnitEquiv {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ≃
      Matrix.SpecialLinearGroup (Fin 2) (ZMod q) where
  toFun := conjUnit u
  invFun := conjUnit u⁻¹
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjUnit, ← mul_assoc]
  right_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjUnit, ← mul_assoc]

/-- Replacing `A` by `conjUnit u A` scales `localF q χ A r ((u : ZMod q).val * k)` by `χ(u⁻¹)`. -/
private lemma localF_conjUnit (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) (u : (ZMod q)ˣ) (r k : ℕ) :
    localF q χ (conjUnit u A) r ((u : ZMod q).val * k) =
      χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * localF q χ A r k := by
  simp only [localF, Finset.mul_sum]
  rw [← Equiv.sum_comp (MulAction.toPerm (u⁻¹ : (ZMod q)ˣ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
  have hv0 : (![(r : ZMod q), ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * j] ᵥ*
      ((conjUnit u A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
        Matrix (Fin 2) (Fin 2) (ZMod q))) 0 =
      (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 := by
    simp [conjUnit, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [show ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * j * ((u : ZMod q) * A 1 0) =
        (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q)) * (j * A 1 0) by ring,
      Units.inv_mul, one_mul]
  have hv1 : (![(r : ZMod q), ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * j] ᵥ*
      ((conjUnit u A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)) :
        Matrix (Fin 2) (Fin 2) (ZMod q))) 1 =
      ((u⁻¹ : (ZMod q)ˣ) : ZMod q) *
        (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 1 := by
    simp [conjUnit, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hchar : (((u : ZMod q).val * k : ℕ) : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * j) =
      (k : ZMod q) * j := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (u : ZMod q) * (k : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * j)
        = ((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((k : ZMod q) * j) := by ring
      _ = (k : ZMod q) * j := by rw [Units.mul_inv, one_mul]
  simp only [charWeightOne]
  rw [hv0, hv1, hchar]
  split_ifs
  · rw [map_mul]; ring
  · ring

theorem localTraceSum_scale_k (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hquad : χ.IsQuadratic) (N : ℕ) (hNq : Nat.Coprime N q)
    (u : (ZMod q)ˣ) (r₁ k₁ r₂ k₂ : ℕ) :
    localTraceSum q χ N hNq r₁ ((u : ZMod q).val * k₁) r₂ ((u : ZMod q).val * k₂) =
      localTraceSum q χ N hNq r₁ k₁ r₂ k₂ := by
  have hcomm : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q),
      conjN N hNq (conjUnit u A) = conjUnit u (conjN N hNq A) := by
    intro A
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjN, conjUnit] <;> ring
  simp only [localTraceSum]
  apply congrArg (fun s ↦ ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ * s)
  rw [← Equiv.sum_comp (conjUnitEquiv u)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  change localF q χ (conjUnit u A) r₁ ((u : ZMod q).val * k₁) *
      localF q χ (conjN N hNq (conjUnit u A)) r₂ ((u : ZMod q).val * k₂) = _
  set B := conjN N hNq A
  rw [hcomm A, localF_conjUnit q A u r₁ k₁, localF_conjUnit q B u r₂ k₂]
  have hsq : χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 :=
    TauTrack.GrossZagier.QuadraticTwistChar.apply_mul_self_of_isQuadratic hquad u⁻¹
  calc (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * localF q χ A r₁ k₁) *
        (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * localF q χ B r₂ k₂)
      = (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          (localF q χ A r₁ k₁ * localF q χ B r₂ k₂) := by ring
    _ = localF q χ A r₁ k₁ * localF q χ B r₂ k₂ := by rw [hsq, one_mul]

lemma chineseRemainder_fst {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (x : ZMod (q₁ * q₂)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x := by
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast]

lemma chineseRemainder_snd {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (x : ZMod (q₁ * q₂)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x := by
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast]

private lemma changeLevel_mul_changeLevel_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (x : ZMod (q₁ * q₂)) :
    χ₁.changeLevel (dvd_mul_right q₁ q₂) x * χ₂.changeLevel (dvd_mul_left q₂ q₁) x =
      χ₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) *
        χ₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_right q₁ q₂),
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_left q₂ q₁),
      ← ZMod.castHom_apply, ← ZMod.castHom_apply]
  · rw [MulChar.map_nonunit _ hx, zero_mul]
    have hpair : ¬ IsUnit (ZMod.chineseRemainder hcop x) := by
      rintro ⟨v, hv⟩
      exact hx ⟨Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom v, by
        simpa [← hv] using (ZMod.chineseRemainder hcop).symm_apply_apply x⟩
    rw [Prod.isUnit_iff, not_and_or, chineseRemainder_fst hcop, chineseRemainder_snd hcop] at hpair
    rcases hpair with h1 | h2
    · rw [MulChar.map_nonunit _ h1, zero_mul]
    · rw [MulChar.map_nonunit _ h2, mul_zero]

/-- CRT isomorphism `SL(2, ZMod (q₁ * q₂)) ≃* SL(2, ZMod q₁) × SL(2, ZMod q₂)`. -/
def sl2ZModMulEquiv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : Nat.Coprime q₁ q₂) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod (q₁ * q₂)) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod q₁) ×
        Matrix.SpecialLinearGroup (Fin 2) (ZMod q₂) where
  toFun A :=
    (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) A,
     Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) A)
  invFun p :=
    let e := (ZMod.chineseRemainder h).symm
    ⟨Matrix.of fun i j ↦ e (p.1 i j, p.2 i j), by
      have h1 := p.1.det_coe
      have h2 := p.2.det_coe
      rw [Matrix.det_fin_two] at h1 h2 ⊢
      have hmap : ∀ (a b c d : ZMod q₁ × ZMod q₂),
          e a * e d - e b * e c = e (a * d - b * c) := by
        intro a b c d; rw [← e.map_mul, ← e.map_mul, ← e.map_sub]
      simp only [Matrix.of_apply]
      rw [hmap]
      have hdet : (p.1 0 0, p.2 0 0) * (p.1 1 1, p.2 1 1) -
          (p.1 0 1, p.2 0 1) * (p.1 1 0, p.2 1 0) = (1, 1) := by
        ext <;> simp [h1, h2]
      rw [hdet, show (1, 1) = (1 : ZMod q₁ × ZMod q₂) from rfl, e.map_one]⟩
  left_inv A := by
    ext i j
    have hpair : (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (A i j),
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (A i j)) =
        ZMod.chineseRemainder h (A i j) := by
      ext
      · exact (chineseRemainder_fst h _).symm
      · exact (chineseRemainder_snd h _).symm
    change (ZMod.chineseRemainder h).symm (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (A i j),
      ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (A i j)) = A i j
    rw [hpair, RingEquiv.symm_apply_apply]
  right_inv p := by
    ext i j
    · change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
        ((ZMod.chineseRemainder h).symm (p.1 i j, p.2 i j)) = p.1 i j
      rw [← chineseRemainder_fst h]
      exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (p.1 i j, p.2 i j))
    · change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
        ((ZMod.chineseRemainder h).symm (p.1 i j, p.2 i j)) = p.2 i j
      rw [← chineseRemainder_snd h]
      exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (p.1 i j, p.2 i j))
  map_mul' A B := by simp

private lemma gaussSum_changeLevel_mul_sq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁.IsQuadratic) (hχ₂ : χ₂.IsQuadratic) :
    gaussSum (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        ZMod.stdAddChar ^ 2 =
      gaussSum χ₁ ZMod.stdAddChar ^ 2 * gaussSum χ₂ ZMod.stdAddChar ^ 2 := by
  let χ := χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁)
  let cast₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
  let cast₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  have hu₂ : (u₂ : ZMod q₁) = (q₂ : ZMod q₁) := ZMod.coe_unitOfCoprime q₂ hcop.symm
  have hu₁ : (u₁ : ZMod q₂) = (q₁ : ZMod q₂) := ZMod.coe_unitOfCoprime q₁ hcop
  let f : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
    (Equiv.prodCongr (MulAction.toPerm u₂) (MulAction.toPerm u₁)).trans
      (ZMod.chineseRemainder hcop).symm.toEquiv
  have hf_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (f p) = (q₂ : ZMod q₁) * p.1 := fun p ↦ by
    rw [← chineseRemainder_fst hcop]
    dsimp [f]
    rw [RingEquiv.apply_symm_apply]
    simp [MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, hu₂]
  have hf_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (f p) = (q₁ : ZMod q₂) * p.2 := fun p ↦ by
    rw [← chineseRemainder_snd hcop]
    dsimp [f]
    rw [RingEquiv.apply_symm_apply]
    simp [MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, hu₁]
  have hf_eq : ∀ p : ZMod q₁ × ZMod q₂,
      f p = (q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂)) +
        (q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂)) := fun p ↦ by
    apply (ZMod.chineseRemainder hcop).injective
    ext
    · rw [chineseRemainder_fst hcop, chineseRemainder_fst hcop, hf_fst]
      simp [map_add, map_mul]
    · rw [chineseRemainder_snd hcop, chineseRemainder_snd hcop, hf_snd]
      simp [map_add, map_mul]
  have heq : gaussSum χ ZMod.stdAddChar =
      χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂) *
        (gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar) := by
    rw [gaussSum, ← Equiv.sum_comp f, Fintype.sum_prod_type]
    have hsum : ∀ (x₁ : ZMod q₁) (x₂ : ZMod q₂),
        χ (f (x₁, x₂)) * ZMod.stdAddChar (f (x₁, x₂)) =
          (χ₁ (q₂ : ZMod q₁) * χ₂ (q₁ : ZMod q₂)) *
            ((χ₁ x₁ * ZMod.stdAddChar x₁) * (χ₂ x₂ * ZMod.stdAddChar x₂)) := by
      intro x₁ x₂
      have hχv : χ (f (x₁, x₂)) = χ₁ ((q₂ : ZMod q₁) * x₁) * χ₂ ((q₁ : ZMod q₂) * x₂) := by
        simp only [χ, MulChar.mul_apply, changeLevel_mul_changeLevel_apply hcop]
        change χ₁ (cast₁ (f (x₁, x₂))) * χ₂ (cast₂ (f (x₁, x₂))) = _
        rw [hf_fst, hf_snd]
      have hadd : ZMod.stdAddChar (f (x₁, x₂)) =
          ZMod.stdAddChar x₁ * ZMod.stdAddChar x₂ := by
        rw [hf_eq, AddChar.map_add_eq_mul]
        have ha1 : ZMod.stdAddChar ((q₂ : ZMod (q₁ * q₂)) * (x₁.val : ZMod (q₁ * q₂))) =
            ZMod.stdAddChar x₁ := by
          have h := ZMod.stdAddChar_intCast_natCast_mul (m := q₁) (n := q₂) rfl (x₁.val : ℤ)
          push_cast at h
          rw [ZMod.natCast_zmod_val] at h
          exact h
        have ha2 : ZMod.stdAddChar ((q₁ : ZMod (q₁ * q₂)) * (x₂.val : ZMod (q₁ * q₂))) =
            ZMod.stdAddChar x₂ := by
          have h := ZMod.stdAddChar_intCast_natCast_mul (m := q₂) (n := q₁) (mul_comm q₁ q₂)
            (x₂.val : ℤ)
          push_cast at h
          rw [ZMod.natCast_zmod_val] at h
          exact h
        rw [ha1, ha2]
      rw [hχv, hadd, map_mul, map_mul]
      ring
    simp only [hsum, ← Finset.mul_sum, Finset.sum_mul_sum, gaussSum]
  rw [heq, mul_pow, mul_pow]
  have h1 : χ₁ (q₂ : ZMod q₁) ^ 2 = 1 := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
    rw [← hu, sq]
    exact TauTrack.GrossZagier.QuadraticTwistChar.apply_mul_self_of_isQuadratic hχ₁ u
  have h2 : χ₂ (q₁ : ZMod q₂) ^ 2 = 1 := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
    rw [← hu, sq]
    exact TauTrack.GrossZagier.QuadraticTwistChar.apply_mul_self_of_isQuadratic hχ₂ u
  rw [h1, h2, one_mul, one_mul]
  ring

/-- CRT factorization of `localF` under `sl2ZModMulEquiv`. -/
private lemma localF_sl2ZModMulEquiv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (q₁ * q₂))) (r k : ℕ) :
    localF (q₁ * q₂) (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        A r k =
      localF q₁ χ₁ (sl2ZModMulEquiv hcop A).1 r ((q₂ : ZMod q₁)⁻¹.val * k) *
        localF q₂ χ₂ (sl2ZModMulEquiv hcop A).2 r ((q₁ : ZMod q₂)⁻¹.val * k) := by
  let cast₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
  let cast₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  have hu₂ : (u₂ : ZMod q₁) = (q₂ : ZMod q₁) := ZMod.coe_unitOfCoprime q₂ hcop.symm
  have hu₁ : (u₁ : ZMod q₂) = (q₁ : ZMod q₂) := ZMod.coe_unitOfCoprime q₁ hcop
  let f : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) := (ZMod.chineseRemainder hcop).symm.toEquiv
  have hf_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (f p) = p.1 := fun p ↦ by
    rw [← chineseRemainder_fst hcop]
    exact congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply p)
  have hf_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (f p) = p.2 := fun p ↦ by
    rw [← chineseRemainder_snd hcop]
    exact congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply p)
  let g : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
    (Equiv.prodCongr (MulAction.toPerm u₂) (MulAction.toPerm u₁)).trans f
  have hg_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (g p) = (q₂ : ZMod q₁) * p.1 := fun p ↦ by
    simp [g, hf_fst, hu₂, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
  have hg_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (g p) = (q₁ : ZMod q₂) * p.2 := fun p ↦ by
    simp [g, hf_snd, hu₁, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
  have hg_eq : ∀ p : ZMod q₁ × ZMod q₂,
      g p = (q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂)) +
        (q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂)) := fun p ↦ by
    apply (ZMod.chineseRemainder hcop).injective
    ext
    · rw [chineseRemainder_fst hcop, chineseRemainder_fst hcop, hg_fst]
      simp [map_add, map_mul]
    · rw [chineseRemainder_snd hcop, chineseRemainder_snd hcop, hg_snd]
      simp [map_add, map_mul]
  let e := Equiv.prodCongr (MulAction.toPerm (u₂⁻¹ : (ZMod q₁)ˣ) : Equiv.Perm (ZMod q₁))
    (MulAction.toPerm (u₁⁻¹ : (ZMod q₂)ˣ) : Equiv.Perm (ZMod q₂))
  let h : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) := e.trans g
  have hh_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (h p) = p.1 := fun p ↦ by
    dsimp [h, e]
    rw [hg_fst, Equiv.prodCongr_apply, Prod.map_fst, MulAction.toPerm_apply, Units.smul_def,
      smul_eq_mul, ← hu₂, ← mul_assoc, Units.mul_inv, one_mul]
  have hh_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (h p) = p.2 := fun p ↦ by
    dsimp [h, e]
    rw [hg_snd, Equiv.prodCongr_apply, Prod.map_snd, MulAction.toPerm_apply, Units.smul_def,
      smul_eq_mul, ← hu₁, ← mul_assoc, Units.mul_inv, one_mul]
  simp only [localF]
  rw [← Equiv.sum_comp h, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hadd : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) * h (j₁, j₂)) =
      ZMod.stdAddChar (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) * j₁) *
        ZMod.stdAddChar (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) * j₂) := by
    have hge := hg_eq (e (j₁, j₂))
    change h (j₁, j₂) = _ at hge
    rw [hge, mul_add, AddChar.map_add_eq_mul]
    have ha1 : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) *
        ((q₂ : ZMod (q₁ * q₂)) * ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂)))) =
        ZMod.stdAddChar (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) * j₁) := by
      have hz := ZMod.stdAddChar_intCast_natCast_mul (m := q₁) (n := q₂) rfl
        ((k : ℤ) * (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val)
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      rw [show (k : ZMod (q₁ * q₂)) * ((q₂ : ZMod (q₁ * q₂)) *
          ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂))) =
          (q₂ : ZMod (q₁ * q₂)) * ((k : ZMod (q₁ * q₂)) *
            ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂))) by ring, hz]
      congr 1; ring
    have ha2 : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) *
        ((q₁ : ZMod (q₁ * q₂)) * ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂)))) =
        ZMod.stdAddChar (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) * j₂) := by
      have hz := ZMod.stdAddChar_intCast_natCast_mul (m := q₂) (n := q₁) (mul_comm q₁ q₂)
        ((k : ℤ) * (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val)
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      rw [show (k : ZMod (q₁ * q₂)) * ((q₁ : ZMod (q₁ * q₂)) *
          ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂))) =
          (q₁ : ZMod (q₁ * q₂)) * ((k : ZMod (q₁ * q₂)) *
            ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂))) by ring, hz]
      congr 1; ring
    have he1 : (e (j₁, j₂)).1 = ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁ := by
      simp [e, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
    have he2 : (e (j₁, j₂)).2 = ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂ := by
      simp [e, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
    rw [he1, he2, ha1, ha2]
  have hu₂_inv : ((q₂ : ZMod q₁)⁻¹.val : ZMod q₁) = ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
    rw [ZMod.natCast_zmod_val]
    have hmul : (q₂ : ZMod q₁) * ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) = 1 := by
      rw [← hu₂, Units.mul_inv]
    exact (((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod hcop.symm).symm)).symm
  have hu₁_inv : ((q₁ : ZMod q₂)⁻¹.val : ZMod q₂) = ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
    rw [ZMod.natCast_zmod_val]
    have hmul : (q₁ : ZMod q₂) * ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) = 1 := by
      rw [← hu₁, Units.mul_inv]
    exact (((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod hcop).symm)).symm
  have hc0 : (![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0 = 0 ↔
      (![(r : ZMod q₁), j₁] ᵥ* ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 = 0 ∧
      (![(r : ZMod q₂), j₂] ᵥ* ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 = 0 := by
    rw [← (ZMod.chineseRemainder hcop).injective.eq_iff, map_zero]
    have h01 : cast₁ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
        (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0) =
        (![(r : ZMod q₁), j₁] ᵥ*
          ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 := by
      simp only [vecMul_fin2_apply, Matrix.cons_val_zero, map_add, map_mul, map_natCast, hh_fst]
      rfl
    have h02 : cast₂ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
        (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0) =
        (![(r : ZMod q₂), j₂] ᵥ*
          ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 := by
      simp only [vecMul_fin2_apply, Matrix.cons_val_zero, map_add, map_mul, map_natCast, hh_snd]
      rfl
    rw [Prod.ext_iff, chineseRemainder_fst hcop, chineseRemainder_snd hcop]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨h01.symm.trans a, h02.symm.trans b⟩,
      fun ⟨a, b⟩ ↦ ⟨h01.trans a, h02.trans b⟩⟩
  have h11 : cast₁ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 1) =
      (![(r : ZMod q₁), j₁] ᵥ*
        ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 1 := by
    simp only [vecMul_fin2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, map_natCast, hh_fst]
    rfl
  have h12 : cast₂ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 1) =
      (![(r : ZMod q₂), j₂] ᵥ*
        ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 1 := by
    simp only [vecMul_fin2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, map_natCast, hh_snd]
    rfl
  simp only [charWeightOne]
  by_cases h1 : (![(r : ZMod q₁), j₁] ᵥ*
      ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 = 0 <;>
  by_cases h2 : (![(r : ZMod q₂), j₂] ᵥ*
      ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 = 0
  · simp only [h1, h2, hc0, and_self, ↓reduceIte, MulChar.mul_apply,
      changeLevel_mul_changeLevel_apply hcop]
    change χ₁ (cast₁ _) * χ₂ (cast₂ _) * _ = _
    rw [h11, h12, hadd]
    rw [show (((q₂ : ZMod q₁)⁻¹.val * k : ℕ) : ZMod q₁) =
        ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) by push_cast; rw [hu₂_inv]]
    rw [show (((q₁ : ZMod q₂)⁻¹.val * k : ℕ) : ZMod q₂) =
        ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) by push_cast; rw [hu₁_inv]]
    ring
  · simp [h1, h2, hc0]
  · simp [h1, h2, hc0]
  · simp [h1, h2, hc0]

theorem localTraceSum_mul {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁.IsQuadratic) (hχ₂ : χ₂.IsQuadratic)
    {N : ℕ} (hN : Nat.Coprime N (q₁ * q₂)) (r₁ k₁ r₂ k₂ : ℕ) :
    localTraceSum (q₁ * q₂)
        (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        N hN r₁ k₁ r₂ k₂ =
      localTraceSum q₁ χ₁ N (Nat.Coprime.coprime_dvd_right (dvd_mul_right q₁ q₂) hN)
          r₁ k₁ r₂ k₂ *
        localTraceSum q₂ χ₂ N (Nat.Coprime.coprime_dvd_right (dvd_mul_left q₂ q₁) hN)
          r₁ k₁ r₂ k₂ := by
  have hN₁ : Nat.Coprime N q₁ := Nat.Coprime.coprime_dvd_right (dvd_mul_right q₁ q₂) hN
  have hN₂ : Nat.Coprime N q₂ := Nat.Coprime.coprime_dvd_right (dvd_mul_left q₂ q₁) hN
  have hconj : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (q₁ * q₂)),
      sl2ZModMulEquiv hcop (conjN N hN A) =
        (conjN N hN₁ (sl2ZModMulEquiv hcop A).1, conjN N hN₂ (sl2ZModMulEquiv hcop A).2) := by
    intro A
    have hinv₁ : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (N : ZMod (q₁ * q₂))⁻¹ =
        (N : ZMod q₁)⁻¹ := by
      have hmul : (N : ZMod q₁) *
          ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (N : ZMod (q₁ * q₂))⁻¹ = 1 := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) N, ← map_mul,
          natCast_mul_inv_zmod hN, map_one]
      exact ((ZMod.isUnit_iff_coprime N q₁).mpr hN₁).mul_left_cancel
        (hmul.trans (natCast_mul_inv_zmod hN₁).symm)
    have hinv₂ : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (N : ZMod (q₁ * q₂))⁻¹ =
        (N : ZMod q₂)⁻¹ := by
      have hmul : (N : ZMod q₂) *
          ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (N : ZMod (q₁ * q₂))⁻¹ = 1 := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) N, ← map_mul,
          natCast_mul_inv_zmod hN, map_one]
      exact ((ZMod.isUnit_iff_coprime N q₂).mpr hN₂).mul_left_cancel
        (hmul.trans (natCast_mul_inv_zmod hN₂).symm)
    ext i j
    · change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) ((conjN N hN A) i j) =
        (conjN N hN₁ (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁))
          A)) i j
      fin_cases i <;> fin_cases j <;>
        simp [conjN, map_mul, hinv₁]
    · change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) ((conjN N hN A) i j) =
        (conjN N hN₂ (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂))
          A)) i j
      fin_cases i <;> fin_cases j <;>
        simp [conjN, map_mul, hinv₂]
  have hsum : ∑ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (q₁ * q₂)),
      localF (q₁ * q₂) (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        A r₁ k₁ *
      localF (q₁ * q₂) (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        (conjN N hN A) r₂ k₂ =
      (∑ A₁ : Matrix.SpecialLinearGroup (Fin 2) (ZMod q₁),
        localF q₁ χ₁ A₁ r₁ ((q₂ : ZMod q₁)⁻¹.val * k₁) *
          localF q₁ χ₁ (conjN N hN₁ A₁) r₂ ((q₂ : ZMod q₁)⁻¹.val * k₂)) *
      (∑ A₂ : Matrix.SpecialLinearGroup (Fin 2) (ZMod q₂),
        localF q₂ χ₂ A₂ r₁ ((q₁ : ZMod q₂)⁻¹.val * k₁) *
          localF q₂ χ₂ (conjN N hN₂ A₂) r₂ ((q₁ : ZMod q₂)⁻¹.val * k₂)) := by
    rw [← Equiv.sum_comp (sl2ZModMulEquiv hcop).symm.toEquiv, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun A₂ _ ↦ ?_
    let A := (sl2ZModMulEquiv hcop).symm (A₁, A₂)
    have hA : sl2ZModMulEquiv hcop A = (A₁, A₂) :=
      (sl2ZModMulEquiv hcop).apply_symm_apply (A₁, A₂)
    have hA1 : (sl2ZModMulEquiv hcop A).1 = A₁ := congrArg Prod.fst hA
    have hA2 : (sl2ZModMulEquiv hcop A).2 = A₂ := congrArg Prod.snd hA
    have hAc := hconj A
    have hAc1 : (sl2ZModMulEquiv hcop (conjN N hN A)).1 = conjN N hN₁ A₁ := by
      rw [hAc, hA1]
    have hAc2 : (sl2ZModMulEquiv hcop (conjN N hN A)).2 = conjN N hN₂ A₂ := by
      rw [hAc, hA2]
    change localF (q₁ * q₂) _ A r₁ k₁ * localF (q₁ * q₂) _ (conjN N hN A) r₂ k₂ = _
    rw [localF_sl2ZModMulEquiv hcop A r₁ k₁, localF_sl2ZModMulEquiv hcop (conjN N hN A) r₂ k₂,
      hA1, hA2, hAc1, hAc2]
    ring
  have htot : Nat.totient (q₁ * q₂) = Nat.totient q₁ * Nat.totient q₂ :=
    Nat.totient_mul hcop
  have hsc₁ := localTraceSum_scale_k q₁ hχ₁ N hN₁ (ZMod.unitOfCoprime q₂ hcop.symm)⁻¹ r₁ k₁ r₂ k₂
  have hsc₂ := localTraceSum_scale_k q₂ hχ₂ N hN₂ (ZMod.unitOfCoprime q₁ hcop)⁻¹ r₁ k₁ r₂ k₂
  have hu₂v : (((ZMod.unitOfCoprime q₂ hcop.symm)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) = (q₂ : ZMod q₁)⁻¹ := by
    have hmul : (q₂ : ZMod q₁) *
        (((ZMod.unitOfCoprime q₂ hcop.symm)⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) = 1 := by
      rw [← ZMod.coe_unitOfCoprime q₂ hcop.symm, Units.mul_inv]
    exact ((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod hcop.symm).symm)
  have hu₁v : (((ZMod.unitOfCoprime q₁ hcop)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) = (q₁ : ZMod q₂)⁻¹ := by
    have hmul : (q₁ : ZMod q₂) *
        (((ZMod.unitOfCoprime q₁ hcop)⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) = 1 := by
      rw [← ZMod.coe_unitOfCoprime q₁ hcop, Units.mul_inv]
    exact ((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod hcop).symm)
  rw [hu₂v] at hsc₁
  rw [hu₁v] at hsc₂
  rw [← hsc₁, ← hsc₂]
  simp only [localTraceSum, hsum, htot, gaussSum_changeLevel_mul_sq hcop hχ₁ hχ₂]
  push_cast
  ring

end CRT

/-! ## Section 3: Unified prime-power evaluation and global CRT assembly -/

section PrimePower

private lemma chi_neg_one_mul_self {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ (-1) * χ (-1) = 1 :=
  χ.apply_neg_one_mul_self

private lemma chi_isQuadratic_unit_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hquad : χ.IsQuadratic) (u : (ZMod q)ˣ) : χ (u : ZMod q) * χ (u : ZMod q) = 1 :=
  TauTrack.GrossZagier.QuadraticTwistChar.apply_mul_self_of_isQuadratic hquad u

private lemma chi_sum_mulShift {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) (M : ZMod q) :
    ∑ j : ZMod q, χ j * ZMod.stdAddChar (M * j) = χ M * gaussSum χ ZMod.stdAddChar := by
  have h := DirichletCharacter.IsPrimitive.gaussSum_inv_mul_apply_eq_sum_units
    hprim ZMod.stdAddChar M
  rw [hquad.inv] at h
  rw [TauTrack.GrossZagier.QuadraticTwistChar.sum_mulChar_eq_sum_units]
  have hsum : ∑ u : (ZMod q)ˣ, χ (u : ZMod q) * ZMod.stdAddChar (M * (u : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * M) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_comm M (u : ZMod q)]
  rw [hsum, ← h, mul_comm]

/-- Layer `g = 1` (`IsUnit (A 1 0)`) of `SL(2, ZMod q)`:
`(c, a, d) ↦ !![a, (a * d - 1) * c⁻¹; c, d]`. -/
private noncomputable def sl2Unit10Equiv (q : ℕ) [NeZero q] :
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // IsUnit (A 1 0)} ≃
      (ZMod q)ˣ × ZMod q × ZMod q where
  toFun A := (A.2.unit, A.1 0 0, A.1 1 1)
  invFun p :=
    ⟨⟨!![p.2.1, (p.2.1 * p.2.2 - 1) * ((p.1⁻¹ : (ZMod q)ˣ) : ZMod q);
        (p.1 : ZMod q), p.2.2], by
      rw [Matrix.det_fin_two_of]
      calc p.2.1 * p.2.2 - (p.2.1 * p.2.2 - 1) * ((p.1⁻¹ : (ZMod q)ˣ) : ZMod q) * (p.1 : ZMod q)
          = p.2.1 * p.2.2 - (p.2.1 * p.2.2 - 1) *
              (((p.1⁻¹ : (ZMod q)ˣ) : ZMod q) * (p.1 : ZMod q)) := by ring
        _ = p.2.1 * p.2.2 - (p.2.1 * p.2.2 - 1) * 1 := by rw [Units.inv_mul]
        _ = 1 := by ring⟩,
      by simp [Units.isUnit]⟩
  left_inv A := by
    ext i j
    have hdet := A.1.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hc : (A.2.unit : ZMod q) = A.1 1 0 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, Matrix.cons_val_zero]
    have hbc : A.1 0 1 * A.1 1 0 = A.1 0 0 * A.1 1 1 - 1 := by linear_combination -hdet
    calc (A.1 0 0 * A.1 1 1 - 1) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
        = (A.1 0 1 * A.1 1 0) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hbc]
      _ = A.1 0 1 * ((A.2.unit : ZMod q) * ((A.2.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
          rw [hc]; ring
      _ = A.1 0 1 := by rw [Units.mul_inv, mul_one]
  right_inv p := by
    ext <;> simp

/-- Explicit evaluation of `localF` on a matrix in `sl2Unit10Equiv`. -/
private lemma localF_sl2Unit10 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : (ZMod q)ˣ) (a d : ZMod q) (r k : ℕ) :
    localF q χ ((sl2Unit10Equiv q).symm (c, a, d)).1 r k =
      χ (-(r : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        ZMod.stdAddChar (-((r * k : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  let j₀ : ZMod q := -(r : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)
  simp only [localF]
  rw [Finset.sum_eq_single j₀]
  · have h0 : (![(r : ZMod q), j₀] ᵥ*
        (((sl2Unit10Equiv q).symm (c, a, d)).1 : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 = 0 := by
      simp only [vecMul_fin2_apply, sl2Unit10Equiv, Equiv.coe_fn_symm_mk,
        Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, j₀]
      calc (r : ZMod q) * a + -(r : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)
          = (r : ZMod q) * a - (r : ZMod q) * a *
              (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (c : ZMod q)) := by ring
        _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]
    have h1 : (![(r : ZMod q), j₀] ᵥ*
        (((sl2Unit10Equiv q).symm (c, a, d)).1 : Matrix (Fin 2) (Fin 2) (ZMod q))) 1 =
        -(r : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      simp only [vecMul_fin2_apply, sl2Unit10Equiv, Equiv.coe_fn_symm_mk,
        Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, j₀]
      ring
    simp only [charWeightOne, h0, ↓reduceIte, h1]
    congr 2
    push_cast
    simp only [j₀]
    ring
  · intro j _ hj
    have hne : (![(r : ZMod q), j] ᵥ*
        (((sl2Unit10Equiv q).symm (c, a, d)).1 : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 ≠ 0 := by
      simp only [vecMul_fin2_apply, sl2Unit10Equiv, Equiv.coe_fn_symm_mk,
        Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro hz
      apply hj
      have hmul := congrArg (fun x ↦ x * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) hz
      simp only [zero_mul, add_mul, mul_assoc, Units.mul_inv, mul_one] at hmul
      linear_combination hmul
    simp [charWeightOne, hne]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- Sum of `localF * localF (conjN)` over the unit-`(1,0)` layer of `SL(2, ZMod q)`. -/
private lemma sum_layer_g_eq_one (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (N : ℕ) (hNq : Nat.Coprime N q) (r₁ k₁ r₂ k₂ : ℕ)
    (hcong : q ∣ r₁ * k₁ + N * (r₂ * k₂)) :
    ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
      ∑ A : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // IsUnit (A 1 0)},
        localF q χ A.1 r₁ k₁ * localF q χ (conjN N hNq A.1) r₂ k₂ =
      χ (-(N : ZMod q)) * χ r₁ * χ r₂ := by
  let uN : (ZMod q)ˣ := ZMod.unitOfCoprime N hNq
  have huN : (uN : ZMod q) = (N : ZMod q) := ZMod.coe_unitOfCoprime N hNq
  have hinvN : (N : ZMod q)⁻¹ = ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have h1 : (N : ZMod q) * ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← huN, Units.mul_inv]
    exact ((ZMod.isUnit_iff_coprime N q).mpr hNq).mul_left_cancel
      ((natCast_mul_inv_zmod hNq).trans h1.symm)
  have hterm : ∀ (c : (ZMod q)ˣ) (a d : ZMod q),
      localF q χ ((sl2Unit10Equiv q).symm (c, a, d)).1 r₁ k₁ *
        localF q χ (conjN N hNq ((sl2Unit10Equiv q).symm (c, a, d)).1) r₂ k₂ =
        χ (N : ZMod q) * χ r₁ * χ r₂ := by
    intro c a d
    have hconj : conjN N hNq ((sl2Unit10Equiv q).symm (c, a, d)).1 =
        ((sl2Unit10Equiv q).symm (uN⁻¹ * c, a, d)).1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [conjN, sl2Unit10Equiv, mul_inv_rev, Units.val_mul, huN, hinvN]
      ring
    rw [localF_sl2Unit10, hconj, localF_sl2Unit10]
    have hexp : -((r₁ * k₁ : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) +
        -((r₂ * k₂ : ℕ) : ZMod q) * a * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q) = 0 := by
      have hcongZ : ((r₁ * k₁ + N * (r₂ * k₂) : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr hcong
      push_cast at hcongZ
      rw [mul_inv_rev, Units.val_mul, inv_inv, huN]
      calc -((r₁ * k₁ : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) +
            -((r₂ * k₂ : ℕ) : ZMod q) * a * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (N : ZMod q))
          = -(((r₁ : ZMod q) * (k₁ : ZMod q) + (N : ZMod q) * ((r₂ : ZMod q) * (k₂ : ZMod q))) *
              a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) := by push_cast; ring
        _ = 0 := by rw [hcongZ, zero_mul, zero_mul, neg_zero]
    have hadd : ZMod.stdAddChar (-((r₁ * k₁ : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
        ZMod.stdAddChar (-((r₂ * k₂ : ℕ) : ZMod q) * a * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q)) = 1 := by
      rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_zero_eq_one]
    calc χ (-(r₁ : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          ZMod.stdAddChar (-((r₁ * k₁ : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          (χ (-(r₂ : ZMod q) * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            ZMod.stdAddChar (-((r₂ * k₂ : ℕ) : ZMod q) * a * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q)))
        = (χ (-(r₁ : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            χ (-(r₂ : ZMod q) * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q))) *
            (ZMod.stdAddChar (-((r₁ * k₁ : ℕ) : ZMod q) * a * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
              ZMod.stdAddChar (-((r₂ * k₂ : ℕ) : ZMod q) * a *
                (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q))) := by ring
      _ = χ (-(r₁ : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            χ (-(r₂ : ZMod q) * (((uN⁻¹ * c)⁻¹ : (ZMod q)ˣ) : ZMod q)) := by rw [hadd, mul_one]
      _ = (χ (-1) * χ (-1)) * (χ ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * χ ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            χ (N : ZMod q) * χ r₁ * χ r₂ := by
          rw [mul_inv_rev, Units.val_mul, inv_inv, huN]
          rw [show -(r₁ : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) =
              (-1) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * r₁ by ring]
          rw [show -(r₂ : ZMod q) * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (N : ZMod q)) =
              (-1) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) * (N : ZMod q) * r₂ by ring]
          simp only [map_mul]
          ring
      _ = χ (N : ZMod q) * χ r₁ * χ r₂ := by
          rw [chi_neg_one_mul_self, chi_isQuadratic_unit_sq hquad c⁻¹, one_mul, one_mul]
  rw [← Equiv.sum_comp (sl2Unit10Equiv q).symm]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    ZMod.card_units_eq_totient, nsmul_eq_mul, Nat.cast_mul]
  have hgauss : gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (q : ℂ) := by
    simpa [ZMod.card] using DirichletCharacter.gaussSum_sq_of_isPrimitive_of_isQuadratic
      hprim hquad (ZMod.isPrimitive_stdAddChar q)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hphi0 : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hchi_neg : χ (-1) ≠ 0 := by
    intro h0
    have := chi_neg_one_mul_self χ
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rw [hgauss]
  have hinv_neg : (χ (-1))⁻¹ = χ (-1) := by
    apply mul_left_cancel₀ hchi_neg
    rw [mul_inv_cancel₀ hchi_neg, chi_neg_one_mul_self]
  calc ((q * Nat.totient q : ℂ) * (χ (-1) * (q : ℂ)))⁻¹ *
        ((Nat.totient q : ℂ) * ((q : ℂ) * (q : ℂ)) * (χ (N : ZMod q) * χ r₁ * χ r₂))
      = ((χ (-1))⁻¹ * χ (N : ZMod q)) * χ r₁ * χ r₂ *
          (((q : ℂ) * (Nat.totient q : ℂ) * (q : ℂ))⁻¹ *
            ((q : ℂ) * (Nat.totient q : ℂ) * (q : ℂ))) := by ring
    _ = (χ (-1) * χ (N : ZMod q)) * χ r₁ * χ r₂ * 1 := by
          rw [hinv_neg, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hq0 hphi0) hq0)]
    _ = χ (-(N : ZMod q)) * χ r₁ * χ r₂ := by
          rw [mul_one, show -(N : ZMod q) = (-1) * (N : ZMod q) by ring, map_mul]

private lemma isUnit_of_not_prime_dvd_val {p m q : ℕ} (hp : p.Prime) (_hm : 1 ≤ m)
    (hq : q = p ^ m) [NeZero q] {x : ZMod q} (hx : ¬ p ∣ x.val) : IsUnit x := by
  subst hq
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hx).symm.pow_right m

private lemma prime_dvd_val_of_not_isUnit {p m q : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hq : q = p ^ m) [NeZero q] {x : ZMod q} (hx : ¬ IsUnit x) : p ∣ x.val := by
  by_contra h
  exact hx (isUnit_of_not_prime_dvd_val hp hm hq h)

private lemma isUnit_00_of_gcd_gt_one {p m g : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hg : g ∣ p ^ m) (hg1 : 1 < g)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ m)))
    (hAc : Nat.gcd (A 1 0).val (p ^ m) = g) : IsUnit (A 0 0) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hpg : p ∣ g := by
    obtain ⟨q0, hq0, hq0p⟩ := Nat.exists_prime_and_dvd hg1.ne'
    have hq0_dvd : q0 ∣ p ^ m := hq0p.trans hg
    have hq0_eq : q0 = p := (Nat.prime_dvd_prime_iff_eq hq0 hp).mp (hq0.dvd_of_dvd_pow hq0_dvd)
    exact hq0_eq ▸ hq0p
  have hpc : p ∣ (A 1 0).val := hpg.trans (hAc ▸ Nat.gcd_dvd_left _ _)
  by_contra h00
  have hp00 : p ∣ (A 0 0).val := prime_dvd_val_of_not_isUnit hp hm rfl h00
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)) hdet
  have hz00 : ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) (A 0 0) = 0 := by
    rw [← ZMod.natCast_zmod_val (A 0 0), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hp00
  have hz10 : ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) (A 1 0) = 0 := by
    rw [← ZMod.natCast_zmod_val (A 1 0), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hpc
  rw [map_sub, map_mul, map_mul, hz00, hz10, zero_mul, mul_zero, sub_self, map_one] at hcast
  have : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one hcast

private lemma gcd_unit_mul_val {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (c : ZMod q) :
    Nat.gcd ((a : ZMod q) * c).val q = Nat.gcd c.val q := by
  have hdvd : ∀ (u : (ZMod q)ˣ) (x : ZMod q),
      Nat.gcd x.val q ∣ Nat.gcd ((u : ZMod q) * x).val q := by
    intro u x
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hx0 : ZMod.castHom (Nat.gcd_dvd_right x.val q) (ZMod (Nat.gcd x.val q)) x = 0 := by
      have hx0' : ZMod.castHom (Nat.gcd_dvd_right x.val q) (ZMod (Nat.gcd x.val q))
          (x.val : ZMod q) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact Nat.gcd_dvd_left x.val q
      rwa [ZMod.natCast_zmod_val] at hx0'
    have hux0 : ZMod.castHom (Nat.gcd_dvd_right x.val q) (ZMod (Nat.gcd x.val q))
        ((u : ZMod q) * x) = 0 := by
      rw [map_mul, hx0, mul_zero]
    rw [← ZMod.natCast_zmod_val ((u : ZMod q) * x), map_natCast, ZMod.natCast_eq_zero_iff] at hux0
    exact hux0
  refine Nat.dvd_antisymm ?_ (hdvd a c)
  have h2 := hdvd a⁻¹ ((a : ZMod q) * c)
  rwa [show ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ((a : ZMod q) * c) = c by
    calc ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ((a : ZMod q) * c)
        = (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (a : ZMod q)) * c := by ring
      _ = c := by rw [Units.inv_mul, one_mul]] at h2

/-- Layer `1 < g ∣ p ^ m` of `SL(2, ZMod (p ^ m))`:
`(a, b, c) ↦ !![a, b; c, a⁻¹ * (1 + b * c)]`. -/
private noncomputable def sl2GcdCEquiv {p m g : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hg : g ∣ p ^ m) (hg1 : 1 < g) :
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ m)) // Nat.gcd (A 1 0).val (p ^ m) = g} ≃
      (ZMod (p ^ m))ˣ × ZMod (p ^ m) × {c : ZMod (p ^ m) // Nat.gcd c.val (p ^ m) = g} where
  toFun A :=
    ( (isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit,
      A.1 0 1,
      ⟨A.1 1 0, A.2⟩ )
  invFun p_ :=
    ⟨⟨!![(p_.1 : ZMod (p ^ m)), p_.2.1;
        p_.2.2.1, ((p_.1⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (1 + p_.2.1 * p_.2.2.1)], by
      rw [Matrix.det_fin_two_of]
      calc (p_.1 : ZMod (p ^ m)) *
              (((p_.1⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (1 + p_.2.1 * p_.2.2.1)) -
            p_.2.1 * p_.2.2.1
          = ((p_.1 : ZMod (p ^ m)) * ((p_.1⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) *
              (1 + p_.2.1 * p_.2.2.1) - p_.2.1 * p_.2.2.1 := by ring
        _ = 1 := by rw [Units.mul_inv, one_mul]; ring⟩,
      p_.2.2.2⟩
  left_inv A := by
    ext i j
    have hdet := A.1.det_coe
    rw [Matrix.det_fin_two] at hdet
    have ha : ((isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit : ZMod (p ^ m)) = A.1 0 0 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, Matrix.cons_val_zero]
    have had : A.1 0 0 * A.1 1 1 = 1 + A.1 0 1 * A.1 1 0 := by linear_combination hdet
    rw [← had]
    conv_lhs => rhs; rw [← ha]
    calc (((isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit⁻¹ : (ZMod (p ^ m))ˣ) :
            ZMod (p ^ m)) *
          ((isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit * A.1 1 1)
        = ((((isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit⁻¹ : (ZMod (p ^ m))ˣ) :
              ZMod (p ^ m)) *
            (isUnit_00_of_gcd_gt_one hp hm hg hg1 A.1 A.2).unit) * A.1 1 1 := by ring
      _ = A.1 1 1 := by rw [Units.inv_mul, one_mul]
  right_inv p_ := by
    ext <;> simp

private lemma localF_sl2GcdC {p m g : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hg : g ∣ p ^ m) (hg1 : 1 < g) [NeZero (p ^ m)] (χ : DirichletCharacter ℂ (p ^ m))
    (a : (ZMod (p ^ m))ˣ) (b : ZMod (p ^ m))
    (c : {c : ZMod (p ^ m) // Nat.gcd c.val (p ^ m) = g}) (r k : ℕ) :
    localF (p ^ m) χ ((sl2GcdCEquiv hp hm hg hg1).symm (a, b, c)).1 r k =
      χ ((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
        ∑ j : ZMod (p ^ m),
          (if (r : ZMod (p ^ m)) * (a : ZMod (p ^ m)) + j * c.1 = 0 then
            χ j * ZMod.stdAddChar ((k : ZMod (p ^ m)) * j) else 0) := by
  simp only [localF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : (![(r : ZMod (p ^ m)), j] ᵥ*
      (((sl2GcdCEquiv hp hm hg hg1).symm (a, b, c)).1 :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))) 0 =
      (r : ZMod (p ^ m)) * (a : ZMod (p ^ m)) + j * c.1 := by
    simp [sl2GcdCEquiv]
  have h1 : (![(r : ZMod (p ^ m)), j] ᵥ*
      (((sl2GcdCEquiv hp hm hg hg1).symm (a, b, c)).1 :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))) 1 =
      (r : ZMod (p ^ m)) * b +
        j * (((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (1 + b * c.1)) := by
    simp [sl2GcdCEquiv]
  simp only [charWeightOne, h0, h1]
  split_ifs with hcond
  · have hval : (r : ZMod (p ^ m)) * b +
        j * (((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (1 + b * c.1)) =
        ((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * j := by
      calc (r : ZMod (p ^ m)) * b +
            j * (((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (1 + b * c.1))
          = ((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
              (j + b * ((r : ZMod (p ^ m)) * (a : ZMod (p ^ m)) + j * c.1)) := by
              have haa : (a : ZMod (p ^ m)) * ((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1 :=
                Units.mul_inv a
              linear_combination -(r : ZMod (p ^ m)) * b * haa
        _ = ((a⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * j := by rw [hcond, mul_zero, add_zero]
    rw [hval, map_mul]
    ring
  · ring

private lemma sum_layer_g_gt_one {p m q g : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hq : q = p ^ m)
    [NeZero q] (hg : g ∣ q) (hg1 : 1 < g) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (N : ℕ) (hNq : Nat.Coprime N q) (r₁ k₁ r₂ k₂ : ℕ)
    (hcong : q ∣ r₁ * k₁ + N * (r₂ * k₂)) :
    ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
      ∑ A : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // Nat.gcd (A 1 0).val q = g},
        localF q χ A.1 r₁ k₁ * localF q χ (conjN N hNq A.1) r₂ k₂ =
      if Nat.gcd r₁ q = g ∧ Nat.gcd r₂ q = g then χ k₁ * χ k₂ else 0 := by
  let _ : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let E : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // Nat.gcd (A 1 0).val q = g} ≃
      (ZMod q)ˣ × ZMod q × {c : ZMod q // Nat.gcd c.val q = g} :=
    hq ▸ sl2GcdCEquiv hp hm (hq ▸ hg) hg1
  have F : ∀ (a : (ZMod q)ˣ) (b : ZMod q) (c : {c : ZMod q // Nat.gcd c.val q = g}) (r k : ℕ),
      localF q χ (E.symm (a, b, c)).1 r k =
        χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) *
          ∑ j : ZMod q,
            (if (r : ZMod q) * (a : ZMod q) + j * c.1 = 0 then
              χ j * ZMod.stdAddChar ((k : ZMod q) * j) else 0) := by
    subst hq
    intro a b c r k
    exact localF_sl2GcdC hp hm hg hg1 χ a b c r k
  let uN : (ZMod q)ˣ := ZMod.unitOfCoprime N hNq
  have huN : (uN : ZMod q) = (N : ZMod q) := ZMod.coe_unitOfCoprime N hNq
  have hinvN : (N : ZMod q)⁻¹ = ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have h1 : (N : ZMod q) * ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← huN, Units.mul_inv]
    exact ((ZMod.isUnit_iff_coprime N q).mpr hNq).mul_left_cancel
      ((natCast_mul_inv_zmod hNq).trans h1.symm)
  have hpg_dvd : p ∣ g := by
    obtain ⟨q0, hq0, hq0p⟩ := Nat.exists_prime_and_dvd hg1.ne'
    have hq0_eq : q0 = p :=
      (Nat.prime_dvd_prime_iff_eq hq0 hp).mp (hq0.dvd_of_dvd_pow (hq0p.trans (hq ▸ hg)))
    exact hq0_eq ▸ hq0p
  -- Step 1: Rewrite using `sl2GcdCEquiv` and pull out `(a, b)` after reindexing `c ↦ a * c`
  let inner : {c : ZMod q // Nat.gcd c.val q = g} → ℂ := fun c ↦
    (∑ j₁ : ZMod q, if (r₁ : ZMod q) + j₁ * c.1 = 0 then
        χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁) else 0) *
      (∑ j₂ : ZMod q, if (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * c.1) = 0 then
        χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂) else 0)
  have hfactor :
      ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
        ∑ A : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // Nat.gcd (A 1 0).val q = g},
          localF q χ A.1 r₁ k₁ * localF q χ (conjN N hNq A.1) r₂ k₂ =
        (gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ * ∑ c, inner c := by
    rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
    have hstep : ∀ (a : (ZMod q)ˣ) (b : ZMod q),
        ∑ c : {c : ZMod q // Nat.gcd c.val q = g},
          localF q χ (E.symm (a, b, c)).1 r₁ k₁ *
            localF q χ (conjN N hNq (E.symm (a, b, c)).1) r₂ k₂ =
          ∑ c, inner c := by
      intro a b
      let mulA : {c : ZMod q // Nat.gcd c.val q = g} ≃
          {c : ZMod q // Nat.gcd c.val q = g} :=
        { toFun := fun c ↦ ⟨(a : ZMod q) * c.1, (gcd_unit_mul_val a c.1).trans c.2⟩
          invFun := fun c ↦ ⟨((a⁻¹ : (ZMod q)ˣ) : ZMod q) * c.1,
            (gcd_unit_mul_val a⁻¹ c.1).trans c.2⟩
          left_inv := fun c ↦ Subtype.ext (by
            calc ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ((a : ZMod q) * c.1)
                = (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (a : ZMod q)) * c.1 := by ring
              _ = c.1 := by rw [Units.inv_mul, one_mul])
          right_inv := fun c ↦ Subtype.ext (by
            calc (a : ZMod q) * (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * c.1)
                = ((a : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) * c.1 := by ring
              _ = c.1 := by rw [Units.mul_inv, one_mul]) }
      rw [← Equiv.sum_comp mulA]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hconj : conjN N hNq (E.symm (a, b, mulA c)).1 =
          (E.symm (a, (N : ZMod q) * b,
            ⟨(N : ZMod q)⁻¹ * (mulA c).1, by
              rw [hinvN, gcd_unit_mul_val uN⁻¹ (mulA c).1]
              exact (mulA c).2⟩)).1 := by
        subst hq
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E, conjN, sl2GcdCEquiv]
        linear_combination -(b * (mulA c).1) * natCast_mul_inv_zmod hNq
      rw [F, hconj, F]
      have hprod_a : χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) *
          χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 :=
        chi_isQuadratic_unit_sq hquad a⁻¹
      have hcond1 : ∀ j₁ : ZMod q,
          ((r₁ : ZMod q) * (a : ZMod q) + j₁ * (mulA c).1 = 0) ↔
            ((r₁ : ZMod q) + j₁ * c.1 = 0) := fun j₁ ↦ by
        have heq : (r₁ : ZMod q) * (a : ZMod q) + j₁ * (mulA c).1 =
            (a : ZMod q) * ((r₁ : ZMod q) + j₁ * c.1) := by
          simp only [mulA, Equiv.coe_fn_mk]; ring
        rw [heq]
        constructor
        · intro hz
          have := congrArg (fun x ↦ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * x) hz
          simpa [← mul_assoc, Units.inv_mul] using this
        · intro hz; simp [hz]
      have hcond2 : ∀ j₂ : ZMod q,
          ((r₂ : ZMod q) * (a : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (mulA c).1) = 0) ↔
            ((r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * c.1) = 0) := fun j₂ ↦ by
        have heq : (r₂ : ZMod q) * (a : ZMod q) +
              j₂ * ((N : ZMod q)⁻¹ * (mulA c).1) =
            (a : ZMod q) * ((r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * c.1)) := by
          simp only [mulA, Equiv.coe_fn_mk]; ring
        rw [heq]
        constructor
        · intro hz
          have := congrArg (fun x ↦ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * x) hz
          simpa [← mul_assoc, Units.inv_mul] using this
        · intro hz; simp [hz]
      simp_rw [hcond1, hcond2]
      calc χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (∑ j₁, if (r₁ : ZMod q) + j₁ * c.1 = 0 then
              χ j₁ * ZMod.stdAddChar (↑k₁ * j₁) else 0) *
            (χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) *
              (∑ j₂, if (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * c.1) = 0 then
                χ j₂ * ZMod.stdAddChar (↑k₂ * j₂) else 0))
          = (χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) *
              χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) * inner c := by
              simp only [inner]; ring
        _ = inner c := by rw [hprod_a, one_mul]
    have hsum_ab :
        ∑ x : (ZMod q)ˣ, ∑ y : ZMod q,
            ∑ c : {c : ZMod q // Nat.gcd c.val q = g},
          localF q χ (E.symm (x, y, c)).1 r₁ k₁ *
            localF q χ (conjN N hNq (E.symm (x, y, c)).1) r₂ k₂ =
          ((Nat.totient q : ℂ) * (q : ℂ)) * ∑ c, inner c := by
      simp_rw [hstep, Finset.sum_const, Finset.card_univ, ZMod.card,
        ZMod.card_units_eq_totient, nsmul_eq_mul]
      ring
    simp_rw [Fintype.sum_prod_type]
    rw [hsum_ab]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hphi0 : (Nat.totient q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    calc ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
          ((Nat.totient q : ℂ) * (q : ℂ) * ∑ c, inner c)
        = (gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
            (((q : ℂ) * (Nat.totient q : ℂ))⁻¹ *
              ((q : ℂ) * (Nat.totient q : ℂ))) *
            ∑ c, inner c := by ring
      _ = (gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ * ∑ c, inner c := by
            rw [inv_mul_cancel₀ (mul_ne_zero hq0 hphi0), mul_one]
  rw [hfactor]
  -- Helper: if `Nat.gcd r q ≠ g` and `Nat.gcd d.val q = g`, the `j`-sum vanishes
  have hvanish : ∀ (r k : ℕ) (d : ZMod q), Nat.gcd d.val q = g → Nat.gcd r q ≠ g →
      ∑ j : ZMod q, (if (r : ZMod q) + j * d = 0 then
        χ j * ZMod.stdAddChar ((k : ZMod q) * j) else 0) = 0 := by
    intro r k d hd hrg
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hcond
    · by_cases hgr : g ∣ r
      · have hgt : g < Nat.gcd r q :=
          lt_of_le_of_ne (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right r (NeZero.pos q))
            (Nat.dvd_gcd hgr hg)) hrg.symm
        have hG_dvd : Nat.gcd r q ∣ p ^ m := hq ▸ Nat.gcd_dvd_right r q
        obtain ⟨i, hi, hGi⟩ := (Nat.dvd_prime_pow hp).mp hG_dvd
        obtain ⟨j0, hj0, hgj0⟩ := (Nat.dvd_prime_pow hp).mp (hq ▸ hg)
        have hjlt : j0 < i := by
          by_contra hle
          have hle' : i ≤ j0 := le_of_not_gt hle
          have hGdvdg : Nat.gcd r q ∣ g := by
            rw [hGi, hgj0]; exact Nat.pow_dvd_pow p hle'
          exact absurd (Nat.dvd_antisymm hGdvdg (Nat.dvd_gcd hgr hg)) hrg
        have hpg_G : p * g ∣ Nat.gcd r q := by
          rw [hGi, hgj0, ← pow_succ']
          exact Nat.pow_dvd_pow p hjlt
        have hpg_q : p * g ∣ q := hpg_G.trans (Nat.gcd_dvd_right r q)
        have hpg_r : p * g ∣ r := hpg_G.trans (Nat.gcd_dvd_left r q)
        have hc := congrArg (ZMod.castHom hpg_q (ZMod (p * g))) hcond
        have hr0 : ZMod.castHom hpg_q (ZMod (p * g)) (r : ZMod q) = 0 := by
          rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hpg_r
        rw [map_add, map_mul, hr0, zero_add, map_zero, ← ZMod.natCast_zmod_val j,
          ← ZMod.natCast_zmod_val d, map_natCast, map_natCast, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at hc
        have hd_dvd : g ∣ d.val := by simpa only [hd] using Nat.gcd_dvd_left d.val q
        obtain ⟨d₀, hd₀⟩ := hd_dvd
        have hq_dvd : g ∣ q := by simpa only [hd] using Nat.gcd_dvd_right d.val q
        obtain ⟨q₀, hq₀⟩ := hq_dvd
        have hcop_dq : Nat.Coprime d₀ q₀ := by
          have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
          have hgcd : Nat.gcd (g * d₀) (g * q₀) = g := by rw [← hd₀, ← hq₀, hd]
          rw [Nat.gcd_mul_left] at hgcd
          exact Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mul_eq_left hg0.ne').mp hgcd)
        have hp_q₀ : p ∣ q₀ := by
          have h1 : g * p ∣ g * q₀ := by rw [← hq₀, mul_comm g p]; exact hpg_q
          exact (Nat.mul_dvd_mul_iff_left (lt_trans Nat.zero_lt_one hg1)).mp h1
        have hnp_d₀ : ¬ p ∣ d₀ := fun hpd ↦
          hp.not_dvd_one (by rw [← hcop_dq]; exact Nat.dvd_gcd hpd hp_q₀)
        have hp_jd₀ : p ∣ j.val * d₀ := by
          have h1 : g * p ∣ g * (j.val * d₀) := by
            calc g * p = p * g := mul_comm g p
              _ ∣ j.val * d.val := hc
              _ = g * (j.val * d₀) := by rw [hd₀]; ring
          exact (Nat.mul_dvd_mul_iff_left (lt_trans Nat.zero_lt_one hg1)).mp h1
        have hp_j : p ∣ j.val := (hp.dvd_mul.mp hp_jd₀).resolve_right hnp_d₀
        have hj_nu : ¬ IsUnit j := by
          intro hju
          rw [← ZMod.natCast_zmod_val j, ZMod.isUnit_iff_coprime] at hju
          have hpq : p ∣ q := hpg_dvd.trans hg
          exact hp.not_dvd_one (by rw [← hju]; exact Nat.dvd_gcd hp_j hpq)
        simp [MulChar.map_nonunit χ hj_nu]
      · exfalso
        apply hgr
        have hc := congrArg (ZMod.castHom hg (ZMod g)) hcond
        have hd0 : ZMod.castHom hg (ZMod g) d = 0 := by
          rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff]
          exact hd ▸ Nat.gcd_dvd_left _ _
        rw [map_add, map_mul, map_natCast, hd0, mul_zero, add_zero, map_zero,
          ZMod.natCast_eq_zero_iff] at hc
        exact hc
    · rfl
  have htau0 : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim (ZMod.isPrimitive_stdAddChar q)
  have htau2 : gaussSum χ ZMod.stdAddChar ^ 2 ≠ 0 := pow_ne_zero 2 htau0
  split_ifs with hboth
  · rcases hboth with ⟨hr1g, hr2g⟩
    by_cases hgq : g = q
    · have huniq : ∀ c : {c : ZMod q // Nat.gcd c.val q = g}, c = ⟨0, by simp [hgq]⟩ := by
        intro ⟨c, hc⟩
        apply Subtype.ext
        have hc_dvd : q ∣ c.val := by simpa only [hgq, hc] using Nat.gcd_dvd_left c.val q
        have hlt : c.val < q := ZMod.val_lt c
        have h0 : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hc_dvd hlt
        dsimp only
        rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero]
      have hsum_c : ∑ c : {c : ZMod q // Nat.gcd c.val q = g}, inner c =
          inner ⟨0, by simp [hgq]⟩ := by
        rw [Finset.sum_eq_single ⟨0, by simp [hgq]⟩]
        · intro c _ hc; exact absurd (huniq c) hc
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hr1_0 : (r₁ : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff r₁ q).mpr (by rw [← hgq, ← hr1g]; exact Nat.gcd_dvd_left _ _)
      have hr2_0 : (r₂ : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff r₂ q).mpr (by rw [← hgq, ← hr2g]; exact Nat.gcd_dvd_left _ _)
      have hinner0 : inner ⟨0, by simp [hgq]⟩ =
          (χ k₁ * gaussSum χ ZMod.stdAddChar) * (χ k₂ * gaussSum χ ZMod.stdAddChar) := by
        simp only [inner, mul_zero, add_zero, hr1_0, hr2_0]
        simp only [ite_true]
        rw [chi_sum_mulShift hprim hquad k₁, chi_sum_mulShift hprim hquad k₂]
      rw [hsum_c, hinner0]
      calc (gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
            ((χ k₁ * gaussSum χ ZMod.stdAddChar) * (χ k₂ * gaussSum χ ZMod.stdAddChar))
          = (χ k₁ * χ k₂) * ((gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2) := by
              ring
        _ = χ k₁ * χ k₂ := by rw [inv_mul_cancel₀ htau2, mul_one]
    · have hg_lt : g < q := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) hg) hgq
      let q' := q / g
      have hgq' : g * q' = q := Nat.mul_div_cancel' hg
      have hq'1 : 1 < q' := by
        have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
        nlinarith
      let : NeZero q' := ⟨by omega⟩
      have hp_q' : p ∣ q' := by
        obtain ⟨i, hi, hqi⟩ := (Nat.dvd_prime_pow hp).mp (hq ▸ dvd_refl q)
        obtain ⟨j0, hj0, hgj0⟩ := (Nat.dvd_prime_pow hp).mp (hq ▸ hg)
        have hjlt : j0 < i := by
          by_contra hle
          have hle' : i ≤ j0 := le_of_not_gt hle
          have hqg : q ≤ g := by rw [hq, hqi, hgj0]; exact Nat.pow_le_pow_right hp.pos hle'
          omega
        have : p ^ (j0 + 1) ∣ q := by rw [hq, hqi]; exact Nat.pow_dvd_pow p hjlt
        rw [pow_succ, ← hgj0, ← hgq'] at this
        have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
        exact (Nat.mul_dvd_mul_iff_left hg0).mp (by simpa [mul_comm] using this)
      obtain ⟨r₁₀, hr₁₀_eq⟩ := hr1g ▸ Nat.gcd_dvd_left r₁ q
      obtain ⟨r₂₀, hr₂₀_eq⟩ := hr2g ▸ Nat.gcd_dvd_left r₂ q
      have hr₁₀_cop : Nat.Coprime r₁₀ q' := by
        have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
        have h1 : Nat.gcd (g * r₁₀) (g * q') = g := by rw [← hr₁₀_eq, hgq', hr1g]
        rw [Nat.gcd_mul_left] at h1
        exact Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mul_eq_left hg0.ne').mp h1)
      have hr₂₀_cop : Nat.Coprime r₂₀ q' := by
        have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
        have h1 : Nat.gcd (g * r₂₀) (g * q') = g := by rw [← hr₂₀_eq, hgq', hr2g]
        rw [Nat.gcd_mul_left] at h1
        exact Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mul_eq_left hg0.ne').mp h1)
      let cEquiv : {c : ZMod q // Nat.gcd c.val q = g} ≃ (ZMod q')ˣ :=
        { toFun := fun c ↦
            have hcop_c : Nat.Coprime (c.1.val / g) q' := by
              have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
              have hc_dvd : g ∣ c.1.val := by simpa only [c.2] using Nat.gcd_dvd_left c.1.val q
              have h1 : Nat.gcd (g * (c.1.val / g)) (g * q') = g := by
                rw [Nat.mul_div_cancel' hc_dvd, hgq', c.2]
              rw [Nat.gcd_mul_left] at h1
              exact Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mul_eq_left hg0.ne').mp h1)
            ZMod.unitOfCoprime (c.1.val / g) hcop_c
          invFun := fun u ↦
            ⟨((g * (u : ZMod q').val : ℕ) : ZMod q), by
              have hlt : g * (u : ZMod q').val < q := by
                rw [← hgq']
                exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (lt_trans Nat.zero_lt_one hg1)
              rw [ZMod.val_natCast_of_lt hlt, ← hgq', Nat.gcd_mul_left]
              have hcop_u : Nat.Coprime (u : ZMod q').val q' := by
                rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
                exact Units.isUnit u
              rw [Nat.coprime_iff_gcd_eq_one.mp hcop_u, mul_one]⟩
          left_inv := fun c ↦ Subtype.ext (by
            have hc_dvd : g ∣ c.1.val := by simpa only [c.2] using Nat.gcd_dvd_left c.1.val q
            have hlt : c.1.val / g < q' := by
              rw [Nat.div_lt_iff_lt_mul (lt_trans Nat.zero_lt_one hg1), mul_comm, hgq']
              exact ZMod.val_lt c.1
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt,
              Nat.mul_div_cancel' hc_dvd, ZMod.natCast_zmod_val])
          right_inv := fun u ↦ Units.ext (by
            have hg0 : 0 < g := lt_trans Nat.zero_lt_one hg1
            have hlt : g * (u : ZMod q').val < q := by
              rw [← hgq']
              exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hg0
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt,
              Nat.mul_div_cancel_left _ hg0, ZMod.natCast_zmod_val]) }
      -- Rewrite `∑ c, inner c` via `cEquiv.symm` and swap sums over `u` and `(j₁, j₂)`
      have hswap : ∑ c : {c : ZMod q // Nat.gcd c.val q = g}, inner c =
          ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
            (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
              (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
                ∑ u : (ZMod q')ˣ,
                  if (r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 = 0 ∧
                      (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u).1) = 0 then
                    (1 : ℂ) else 0 := by
        rw [← Equiv.sum_comp cEquiv.symm]
        simp only [inner]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        trans ∑ u : (ZMod q')ˣ,
            (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
              (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
                if (r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 = 0 ∧
                    (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u).1) = 0 then
                  (1 : ℂ) else 0
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases h1 : (r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 = 0 <;>
            by_cases h2 : (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u).1) = 0 <;>
            simp [h1, h2]
        · rw [← Finset.mul_sum]
      -- For units `j₁, j₂`, the inner `u`-sum is `[N * r₂₀ * j₁ - r₁₀ * j₂ ≡ 0 (mod q')]`
      have hcast_q' : ∀ (x : ℕ), ((g * x : ℕ) : ZMod q) = 0 ↔ (x : ZMod q') = 0 := fun x ↦ by
        rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, ← hgq']
        exact Nat.mul_dvd_mul_iff_left (lt_trans Nat.zero_lt_one hg1)
      have hu_sum : ∀ j₁ j₂ : ZMod q,
          (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
            (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
              ∑ u : (ZMod q')ˣ,
                (if (r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 = 0 ∧
                    (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u).1) = 0 then
                  (1 : ℂ) else 0) =
            (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
              (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
                (if ((N * r₂₀ : ZMod q') * (j₁.val : ZMod q') -
                      (r₁₀ : ZMod q') * (j₂.val : ZMod q') = 0) then (1 : ℂ) else 0) := by
        intro j₁ j₂
        by_cases hj₁ : IsUnit j₁
        · by_cases hj₂ : IsUnit j₂
          · congr 1
            have hj₁_cop : Nat.Coprime j₁.val q' := by
              have h1 : Nat.Coprime j₁.val q := by
                rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hj₁
              exact h1.coprime_dvd_right (hgq' ▸ dvd_mul_left q' g)
            let uj₁ : (ZMod q')ˣ := ZMod.unitOfCoprime j₁.val hj₁_cop
            let ur₁ : (ZMod q')ˣ := ZMod.unitOfCoprime r₁₀ hr₁₀_cop
            let u₀ : (ZMod q')ˣ := -ur₁ * uj₁⁻¹
            have hcond1 : ∀ u : (ZMod q')ˣ,
                ((r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 = 0) ↔ u = u₀ := by
              intro u
              have hval_eq : (r₁ : ZMod q) + j₁ * (cEquiv.symm u).1 =
                  ((g * (r₁₀ + j₁.val * (u : ZMod q').val) : ℕ) : ZMod q) := by
                simp only [cEquiv, Equiv.coe_fn_symm_mk]
                rw [hr₁₀_eq]
                conv_lhs => rw [← ZMod.natCast_zmod_val j₁]
                push_cast
                ring
              rw [hval_eq, hcast_q']
              push_cast
              rw [ZMod.natCast_zmod_val (u : ZMod q'), ← ZMod.coe_unitOfCoprime j₁.val hj₁_cop,
                ← ZMod.coe_unitOfCoprime r₁₀ hr₁₀_cop]
              constructor
              · intro hz
                apply Units.ext
                have h1 : (uj₁ : ZMod q') * (u : ZMod q') = -(ur₁ : ZMod q') := by
                  linear_combination hz
                calc (u : ZMod q')
                    = ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q') * ((uj₁ : ZMod q') * (u : ZMod q')) := by
                        rw [← mul_assoc, Units.inv_mul, one_mul]
                  _ = ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q') * (-(ur₁ : ZMod q')) := by rw [h1]
                  _ = (u₀ : ZMod q') := by simp [u₀, Units.val_mul]; ring
              · intro hu
                rw [hu]
                simp only [u₀, Units.val_mul, Units.val_neg]
                calc (ur₁ : ZMod q') + (uj₁ : ZMod q') * (-(ur₁ : ZMod q') * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q'))
                    = (ur₁ : ZMod q') - (ur₁ : ZMod q') *
                        ((uj₁ : ZMod q') * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q')) := by ring
                  _ = 0 := by rw [Units.mul_inv, mul_one, sub_self]
            have hcond2 : ((r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u₀).1) = 0) ↔
                ((N * r₂₀ : ZMod q') * (j₁.val : ZMod q') -
                  (r₁₀ : ZMod q') * (j₂.val : ZMod q') = 0) := by
              have hN_mul : (r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u₀).1) = 0 ↔
                  (N : ZMod q) * (r₂ : ZMod q) + j₂ * (cEquiv.symm u₀).1 = 0 := by
                have hcalc : (N : ZMod q) * ((r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u₀).1)) =
                    (N : ZMod q) * (r₂ : ZMod q) + j₂ * (cEquiv.symm u₀).1 := by
                  calc (N : ZMod q) * ((r₂ : ZMod q) + j₂ * ((N : ZMod q)⁻¹ * (cEquiv.symm u₀).1))
                      = (N : ZMod q) * (r₂ : ZMod q) +
                          ((N : ZMod q) * (N : ZMod q)⁻¹) * (j₂ * (cEquiv.symm u₀).1) := by ring
                    _ = (N : ZMod q) * (r₂ : ZMod q) + j₂ * (cEquiv.symm u₀).1 := by
                        rw [natCast_mul_inv_zmod hNq, one_mul]
                constructor
                · intro hz; rw [← hcalc, hz, mul_zero]
                · intro hz
                  have := congrArg (fun x ↦ (N : ZMod q)⁻¹ * x) hz
                  rw [← hcalc] at this
                  simpa [← mul_assoc, inv_mul_natCast_zmod hNq] using this
              rw [hN_mul]
              have hval2 : (N : ZMod q) * (r₂ : ZMod q) + j₂ * (cEquiv.symm u₀).1 =
                  ((g * (N * r₂₀ + j₂.val * (u₀ : ZMod q').val) : ℕ) : ZMod q) := by
                simp only [cEquiv, Equiv.coe_fn_symm_mk]
                rw [hr₂₀_eq]
                conv_lhs => rw [← ZMod.natCast_zmod_val j₂]
                push_cast
                ring
              rw [hval2, hcast_q']
              push_cast
              have hu₀_eq : (u₀ : ZMod q') = -(r₁₀ : ZMod q') * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q') := by
                simp [u₀, ur₁, Units.val_mul, Units.val_neg]
              have hmulj : ((N : ZMod q') * (r₂₀ : ZMod q') +
                  (j₂.val : ZMod q') * (-(r₁₀ : ZMod q') * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q'))) *
                  (j₁.val : ZMod q') =
                  (N * r₂₀ : ZMod q') * (j₁.val : ZMod q') -
                    (r₁₀ : ZMod q') * (j₂.val : ZMod q') := by
                rw [← ZMod.coe_unitOfCoprime j₁.val hj₁_cop]
                calc ((N : ZMod q') * (r₂₀ : ZMod q') +
                      (j₂.val : ZMod q') * (-(r₁₀ : ZMod q') * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q'))) *
                      (uj₁ : ZMod q')
                    = (N : ZMod q') * (r₂₀ : ZMod q') * (uj₁ : ZMod q') -
                        (r₁₀ : ZMod q') * (j₂.val : ZMod q') *
                          (((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q') * (uj₁ : ZMod q')) := by ring
                  _ = _ := by rw [Units.inv_mul, mul_one]
              constructor
              · intro hz
                rw [ZMod.natCast_zmod_val (u₀ : ZMod q'), hu₀_eq] at hz
                rw [← hmulj, hz, zero_mul]
              · intro hz
                rw [← hmulj] at hz
                have hz' := congrArg (fun x ↦ x * ((uj₁⁻¹ : (ZMod q')ˣ) : ZMod q')) hz
                rw [mul_assoc, ← ZMod.coe_unitOfCoprime j₁.val hj₁_cop, Units.mul_inv, mul_one,
                  zero_mul] at hz'
                rwa [ZMod.natCast_zmod_val (u₀ : ZMod q'), hu₀_eq]
            rw [Finset.sum_eq_single u₀]
            · simp [hcond1 u₀, hcond2]
            · intro u _ hu
              simp [hcond1 u, hu]
            · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
          · rw [MulChar.map_nonunit χ hj₂, zero_mul, mul_zero, zero_mul, zero_mul]
        · simp [MulChar.map_nonunit χ hj₁]
      -- Expand `1_{x = 0}` on `ZMod q'` via `∑ m : ZMod q', stdAddChar (m * x)`
      have hq'0 : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q')
      have h_ind : ∀ x : ZMod q',
          (if x = 0 then (1 : ℂ) else 0) =
            (q' : ℂ)⁻¹ * ∑ m : ZMod q', ZMod.stdAddChar (m * x) := by
        intro x
        have hsum : ∑ m : ZMod q', ZMod.stdAddChar (m * x) =
            if x = 0 then (q' : ℂ) else 0 := by
          simpa only [mul_comm _ x, AddChar.mulShift_apply, ZMod.card,
            apply_ite Nat.cast, Nat.cast_zero] using
            AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q')
        rw [hsum]
        split_ifs
        · rw [inv_mul_cancel₀ hq'0]
        · rw [mul_zero]
      -- Lift `stdAddChar_{q'} (m * x)` to `stdAddChar_q (g * m.val * ...)`
      have h_lift : ∀ (m : ZMod q') (j₁ j₂ : ZMod q),
          ZMod.stdAddChar (m * ((N * r₂₀ : ZMod q') * (j₁.val : ZMod q') -
              (r₁₀ : ZMod q') * (j₂.val : ZMod q'))) =
            ZMod.stdAddChar (((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁) *
              ZMod.stdAddChar (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂) := by
        intro m j₁ j₂
        have hz := ZMod.stdAddChar_intCast_natCast_mul (m := q') (n := g) (mul_comm q' g ▸ hgq'.symm)
          ((m.val : ℤ) * ((N * r₂₀ : ℤ) * j₁.val - (r₁₀ : ℤ) * j₂.val))
        have hzL : (((m.val : ℤ) * ((N * r₂₀ : ℤ) * j₁.val - (r₁₀ : ℤ) * j₂.val) : ℤ) : ZMod q') =
            m * ((N * r₂₀ : ZMod q') * (j₁.val : ZMod q') - (r₁₀ : ZMod q') * (j₂.val : ZMod q')) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hzR : (((g : ℤ) * ((m.val : ℤ) * ((N * r₂₀ : ℤ) * j₁.val - (r₁₀ : ℤ) * j₂.val)) : ℤ) : ZMod q) =
            ((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁ +
              (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂) := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rw [← hzL, ← hz, hzR, AddChar.map_add_eq_mul]
      -- Swap `∑ m` outside `∑ j₁, ∑ j₂` and apply `chi_sum_mulShift`
      have h_outer : ∑ c : {c : ZMod q // Nat.gcd c.val q = g}, inner c =
          (q' : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2 *
            ∑ m : ZMod q',
              χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) *
                χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by
        rw [hswap]
        simp_rw [hu_sum, h_ind, h_lift]
        have hstep1 : ∀ j₁ j₂ : ZMod q,
            (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
              (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
                ((q' : ℂ)⁻¹ * ∑ m : ZMod q',
                  ZMod.stdAddChar (((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁) *
                    ZMod.stdAddChar (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂)) =
              (q' : ℂ)⁻¹ * ∑ m : ZMod q',
                (χ j₁ * ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁)) *
                  (χ j₂ * ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂)) := by
          intro j₁ j₂
          rw [← mul_assoc, mul_comm (_ * _) (q' : ℂ)⁻¹, mul_assoc]
          refine congrArg ((q' : ℂ)⁻¹ * ·) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have e1 : ZMod.stdAddChar ((k₁ : ZMod q) * j₁) *
              ZMod.stdAddChar (((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁) =
              ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
          have e2 : ZMod.stdAddChar ((k₂ : ZMod q) * j₂) *
              ZMod.stdAddChar (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂) =
              ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          calc (χ j₁ * ZMod.stdAddChar ((k₁ : ZMod q) * j₁)) *
                (χ j₂ * ZMod.stdAddChar ((k₂ : ZMod q) * j₂)) *
                  (ZMod.stdAddChar (((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁) *
                    ZMod.stdAddChar (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂))
              = (χ j₁ * (ZMod.stdAddChar ((k₁ : ZMod q) * j₁) *
                    ZMod.stdAddChar (((g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁))) *
                  (χ j₂ * (ZMod.stdAddChar ((k₂ : ZMod q) * j₂) *
                    ZMod.stdAddChar (-((g * m.val * r₁₀ : ℕ) : ZMod q) * j₂))) := by ring
            _ = _ := by rw [e1, e2]
        simp_rw [hstep1, ← Finset.mul_sum]
        rw [mul_assoc]
        congr 1
        have hswap_m :
            ∑ j₁ : ZMod q, ∑ j₂ : ZMod q, ∑ m : ZMod q',
              (χ j₁ * ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁)) *
                (χ j₂ * ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂)) =
            ∑ m : ZMod q',
              (∑ j₁ : ZMod q, χ j₁ * ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁)) *
                (∑ j₂ : ZMod q, χ j₂ * ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂)) := by
          trans ∑ j₁ : ZMod q, ∑ m : ZMod q', ∑ j₂ : ZMod q,
              (χ j₁ * ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁)) *
                (χ j₂ * ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂))
          · exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul_sum]
        rw [hswap_m]
        have hgauss_m : ∀ m : ZMod q',
            (∑ j₁ : ZMod q, χ j₁ * ZMod.stdAddChar (((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) * j₁)) *
              (∑ j₂ : ZMod q, χ j₂ * ZMod.stdAddChar (((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) * j₂)) =
            gaussSum χ ZMod.stdAddChar ^ 2 *
              (χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) *
                χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q))) := by
          intro m
          rw [chi_sum_mulShift hprim hquad _, chi_sum_mulShift hprim hquad _]
          ring
        simp_rw [hgauss_m, ← Finset.mul_sum]
      -- Show every `m`-summand equals `χ k₁ * χ k₂`
      have hm_eq : ∀ m : ZMod q',
          χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) *
            χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) =
            χ k₁ * χ k₂ := by
        intro m
        by_cases hk1 : IsUnit (k₁ : ZMod q)
        · by_cases hk2 : IsUnit (k₂ : ZMod q)
          · have hrel : (k₂ : ZMod q) * ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) =
                (k₁ : ZMod q) * ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by
              have hcongZ : ((r₁ * k₁ + N * (r₂ * k₂) : ℕ) : ZMod q) = 0 :=
                (ZMod.natCast_eq_zero_iff _ q).mpr hcong
              rw [hr₁₀_eq, hr₂₀_eq] at hcongZ
              push_cast at hcongZ ⊢
              linear_combination (m.val : ZMod q) * hcongZ
            have hrel_chi := congrArg χ hrel
            rw [map_mul, map_mul] at hrel_chi
            -- Multiply by `χ k₁ * χ k₂` (each squares to `1`)
            have hk1_sq := chi_isQuadratic_unit_sq hquad hk1.unit
            have hk2_sq := chi_isQuadratic_unit_sq hquad hk2.unit
            calc χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) *
                  χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q))
                = (χ (k₂ : ZMod q) * χ (k₂ : ZMod q)) *
                    (χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) *
                      χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q))) := by
                    rw [show χ (k₂ : ZMod q) = χ (hk2.unit : ZMod q) from rfl, hk2_sq, one_mul]
              _ = χ (k₂ : ZMod q) *
                    (χ (k₂ : ZMod q) * χ ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q)) *
                    χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by ring
              _ = χ (k₂ : ZMod q) *
                    (χ (k₁ : ZMod q) * χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q))) *
                    χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by rw [hrel_chi]
              _ = χ k₁ * χ k₂ *
                    (χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) *
                      χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q))) := by ring
              _ = χ k₁ * χ k₂ := by
                    have hk2m : IsUnit ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by
                      apply isUnit_of_not_prime_dvd_val hp hm hq
                      intro hdvd
                      have hcast := congrArg (ZMod.castHom (hpg_dvd.trans hg) (ZMod p))
                        (show ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) =
                          ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) from rfl)
                      have hk2p : p ∣ (k₂ : ZMod q).val := by
                        have hsub : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                            ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) = 0 := by
                          rw [← ZMod.natCast_zmod_val ((k₂ : ZMod q) - _), map_natCast,
                            ZMod.natCast_eq_zero_iff]
                          exact hdvd
                        have hg0 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                            ((g * m.val * r₁₀ : ℕ) : ZMod q) = 0 := by
                          rw [map_natCast, ZMod.natCast_eq_zero_iff]
                          exact hpg_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl g) _) _)
                        rw [map_sub, hg0, sub_zero, ← ZMod.natCast_zmod_val (k₂ : ZMod q),
                          map_natCast, ZMod.natCast_eq_zero_iff] at hsub
                        exact hsub
                      have hk2_cop : Nat.Coprime (k₂ : ZMod q).val q := by
                        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hk2
                      exact hp.not_dvd_one (by rw [← hk2_cop]; exact Nat.dvd_gcd hk2p (hpg_dvd.trans hg))
                    rw [show χ ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) =
                        χ (hk2m.unit : ZMod q) from rfl,
                      chi_isQuadratic_unit_sq hquad hk2m.unit, mul_one]
          · have hk2p : p ∣ (k₂ : ZMod q).val := prime_dvd_val_of_not_isUnit hp hm hq hk2
            have hk2m_nu : ¬ IsUnit ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) := by
              intro hu
              have hcop2 : Nat.Coprime ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)).val q := by
                rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
              have hsub0 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                  ((k₂ : ZMod q) - ((g * m.val * r₁₀ : ℕ) : ZMod q)) = 0 := by
                have hk20 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p) (k₂ : ZMod q) = 0 := by
                  rw [← ZMod.natCast_zmod_val (k₂ : ZMod q), map_natCast, ZMod.natCast_eq_zero_iff]
                  exact hk2p
                have hg0 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                    ((g * m.val * r₁₀ : ℕ) : ZMod q) = 0 := by
                  rw [map_natCast, ZMod.natCast_eq_zero_iff]
                  exact hpg_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl g) _) _)
                rw [map_sub, hk20, hg0, sub_zero]
              rw [← ZMod.natCast_zmod_val ((k₂ : ZMod q) - _), map_natCast,
                ZMod.natCast_eq_zero_iff] at hsub0
              exact hp.not_dvd_one (by rw [← hcop2]; exact Nat.dvd_gcd hsub0 (hpg_dvd.trans hg))
            rw [MulChar.map_nonunit χ hk2, MulChar.map_nonunit χ hk2m_nu, mul_zero, mul_zero]
        · have hk1p : p ∣ (k₁ : ZMod q).val := prime_dvd_val_of_not_isUnit hp hm hq hk1
          have hk1m_nu : ¬ IsUnit ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) := by
            intro hu
            have hcop1 : Nat.Coprime ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q).val q := by
              rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
            have hadd0 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q) = 0 := by
              have hk10 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p) (k₁ : ZMod q) = 0 := by
                rw [← ZMod.natCast_zmod_val (k₁ : ZMod q), map_natCast, ZMod.natCast_eq_zero_iff]
                exact hk1p
              have hg0 : ZMod.castHom (hpg_dvd.trans hg) (ZMod p)
                  ((g * m.val * N * r₂₀ : ℕ) : ZMod q) = 0 := by
                rw [map_natCast, ZMod.natCast_eq_zero_iff]
                exact hpg_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_left (dvd_refl g) _) _) _)
              rw [Nat.cast_add, map_add, hk10, hg0, add_zero]
            rw [← ZMod.natCast_zmod_val ((k₁ + g * m.val * N * r₂₀ : ℕ) : ZMod q), map_natCast,
              ZMod.natCast_eq_zero_iff] at hadd0
            exact hp.not_dvd_one (by rw [← hcop1]; exact Nat.dvd_gcd hadd0 (hpg_dvd.trans hg))
          rw [MulChar.map_nonunit χ hk1, MulChar.map_nonunit χ hk1m_nu, zero_mul, zero_mul]
      rw [h_outer]
      simp_rw [hm_eq]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      calc (gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
            ((q' : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2 * ((q' : ℂ) * (χ k₁ * χ k₂)))
          = ((gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ * gaussSum χ ZMod.stdAddChar ^ 2) *
              ((q' : ℂ)⁻¹ * (q' : ℂ)) * (χ k₁ * χ k₂) := by ring
        _ = χ k₁ * χ k₂ := by rw [inv_mul_cancel₀ htau2, inv_mul_cancel₀ hq'0, one_mul, one_mul]
  · rw [not_and_or] at hboth
    have hzero : ∑ c, inner c = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [inner]
      rcases hboth with hr1 | hr2
      · rw [hvanish r₁ k₁ c.1 c.2 hr1, zero_mul]
      · have hcN : Nat.gcd ((N : ZMod q)⁻¹ * c.1).val q = g := by
          rw [hinvN, gcd_unit_mul_val uN⁻¹ c.1]; exact c.2
        rw [hvanish r₂ k₂ ((N : ZMod q)⁻¹ * c.1) hcN hr2, mul_zero]
    rw [hzero, mul_zero]

end PrimePower

/-! ## Section 3C: Global CRT factorization & Gross's interior trace identity -/

section GlobalTrace

open TauTrack.GrossZagier.QuadraticTwistChar TauTrack.GrossZagier.GrossGenus TauCeti.Multiquadratic

/-- Pointwise prime-power identity for `localTraceSum`: summing `g = gcd(c, q)` over all
divisors `g ∣ q` (`g = 1` from `sum_layer_g_eq_one` and `g > 1` from `sum_layer_g_gt_one`)
yields `χ k₁ * χ k₂ + if p ∣ r₁ * k₁ then χ (-N) * χ r₁ * χ r₂ else 0`. -/
theorem localTraceSum_primePow {p m q : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hq : q = p ^ m)
    [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (N : ℕ) (hNq : Nat.Coprime N q) (r₁ k₁ r₂ k₂ : ℕ)
    (hcong : q ∣ r₁ * k₁ + N * (r₂ * k₂)) :
    localTraceSum q χ N hNq r₁ k₁ r₂ k₂ =
      χ k₁ * χ k₂ + if p ∣ r₁ * k₁ then χ (-(N : ZMod q)) * χ r₁ * χ r₂ else 0 := by
  have hpart :
      ∑ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q),
          localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
        ∑ g ∈ q.divisors,
          ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne q⟩) _
  have h1mem : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr (NeZero.ne q)
  have h1_eq :
      Finset.univ.filter
          (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = 1) =
        Finset.univ.filter
          (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← ZMod.natCast_zmod_val (A 1 0), ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  have hsplit :
      ∑ g ∈ q.divisors,
          ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
        (∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0)),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂) +
          ∑ g ∈ q.divisors.erase 1,
            ∑ A ∈ Finset.univ.filter
              (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g),
              localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ := by
    rw [← Finset.add_sum_erase q.divisors _ h1mem, h1_eq]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hphi0 : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have htau0 : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim (ZMod.isPrimitive_stdAddChar q)
  have htau2 : gaussSum χ ZMod.stdAddChar ^ 2 ≠ 0 := pow_ne_zero 2 htau0
  have hc_ne : (q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq0 hphi0) htau2
  rw [localTraceSum, hpart, hsplit, mul_add]
  have hlayer1 :
      ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
        ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0)),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
        χ (-(N : ZMod q)) * χ r₁ * χ r₂ := by
    have hsub :
        ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0)),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
          ∑ A : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // IsUnit (A 1 0)},
            localF q χ A.1 r₁ k₁ * localF q χ (conjN N hNq A.1) r₂ k₂ :=
      Finset.sum_subtype
        (p := fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0))
        (Finset.univ.filter
          (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ IsUnit (A 1 0)))
        (fun _ ↦ by simp)
        (fun A ↦ localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂)
    rw [hsub]
    exact sum_layer_g_eq_one q hprim hquad N hNq r₁ k₁ r₂ k₂ hcong
  have hlayerg : ∀ g ∈ q.divisors.erase 1,
      ((q * Nat.totient q : ℂ) * gaussSum χ ZMod.stdAddChar ^ 2)⁻¹ *
        ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
        if Nat.gcd r₁ q = g ∧ Nat.gcd r₂ q = g then χ k₁ * χ k₂ else 0 := by
    intro g hg_mem
    have hg_ne : g ≠ 1 := (Finset.mem_erase.mp hg_mem).1
    have hg_dvd : g ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg_mem).2
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (NeZero.pos q)
    have hg1 : 1 < g := lt_of_le_of_ne hg0 hg_ne.symm
    have hsub :
        ∑ A ∈ Finset.univ.filter
            (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g),
            localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂ =
          ∑ A : {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) // Nat.gcd (A 1 0).val q = g},
            localF q χ A.1 r₁ k₁ * localF q χ (conjN N hNq A.1) r₂ k₂ :=
      Finset.sum_subtype
        (p := fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g)
        (Finset.univ.filter
          (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q) ↦ Nat.gcd (A 1 0).val q = g))
        (fun _ ↦ by simp)
        (fun A ↦ localF q χ A r₁ k₁ * localF q χ (conjN N hNq A) r₂ k₂)
    rw [hsub]
    exact sum_layer_g_gt_one hp hm hq hg_dvd hg1 hprim hquad N hNq r₁ k₁ r₂ k₂ hcong
  rw [hlayer1, Finset.mul_sum, Finset.sum_congr rfl hlayerg]
  have hp_dvd_q : p ∣ q := hq ▸ dvd_pow_self p (by omega : m ≠ 0)
  by_cases hprk : p ∣ r₁ * k₁
  · simp only [hprk, ↓reduceIte]
    by_cases hpr1 : p ∣ r₁
    · have hr1_nu : ¬ IsUnit (r₁ : ZMod q) := by
        intro hu
        rw [ZMod.isUnit_iff_coprime] at hu
        exact hp.not_dvd_one (hu ▸ Nat.dvd_gcd hpr1 hp_dvd_q)
      rw [MulChar.map_nonunit χ hr1_nu, mul_zero, zero_mul, zero_add]
      set g₀ := Nat.gcd r₁ q
      have hg₀_dvd : g₀ ∣ q := Nat.gcd_dvd_right r₁ q
      have hpg₀ : p ∣ g₀ := Nat.dvd_gcd hpr1 hp_dvd_q
      have hg₀1 : g₀ ≠ 1 := fun h1 ↦ hp.not_dvd_one (h1 ▸ hpg₀)
      have hg₀_mem : g₀ ∈ q.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hg₀1, Nat.mem_divisors.mpr ⟨hg₀_dvd, NeZero.ne q⟩⟩
      rw [Finset.sum_eq_single g₀]
      · simp only [true_and]
        split_ifs with hr2
        · ring
        · by_contra hne
          have hk1u : IsUnit (k₁ : ZMod q) := by
            by_contra hnu; exact hne (by simp [MulChar.map_nonunit χ hnu])
          have hk2u : IsUnit (k₂ : ZMod q) := by
            by_contra hnu; exact hne (by simp [MulChar.map_nonunit χ hnu])
          rw [ZMod.isUnit_iff_coprime] at hk1u hk2u
          have hgcd1 : Nat.gcd (r₁ * k₁) q = g₀ := by
            rw [Nat.Coprime.gcd_mul_right_cancel r₁ hk1u]
          have hgcd2 : Nat.gcd (N * (r₂ * k₂)) q = Nat.gcd r₂ q := by
            rw [Nat.Coprime.gcd_mul_left_cancel _ hNq,
              Nat.Coprime.gcd_mul_right_cancel r₂ hk2u]
          have hdvd12 : g₀ ∣ Nat.gcd r₂ q := by
            rw [← hgcd2]
            refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have h1 : g₀ ∣ r₁ * k₁ := hg₀_dvd.trans (dvd_refl q) |> fun _ ↦
              (Nat.gcd_dvd_left r₁ q).trans (dvd_mul_right r₁ k₁)
            have h2 : g₀ ∣ r₁ * k₁ + N * (r₂ * k₂) := hg₀_dvd.trans hcong
            exact (Nat.dvd_add_right h1).mp h2
          have hdvd21 : Nat.gcd r₂ q ∣ g₀ := by
            rw [← hgcd1]
            refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have h1 : Nat.gcd r₂ q ∣ N * (r₂ * k₂) :=
              (Nat.gcd_dvd_left r₂ q).trans
                (dvd_trans (dvd_mul_right r₂ k₂) (dvd_mul_left _ N))
            have h2 : Nat.gcd r₂ q ∣ r₁ * k₁ + N * (r₂ * k₂) :=
              (Nat.gcd_dvd_right r₂ q).trans hcong
            exact (Nat.dvd_add_left h1).mp h2
          exact hr2 (Nat.dvd_antisymm hdvd21 hdvd12)
      · intro g _ hgne
        simp [hgne.symm]
      · intro hmem; exact absurd hg₀_mem hmem
    · have hpk1 : p ∣ k₁ := (hp.dvd_mul.mp hprk).resolve_left hpr1
      have hk1_nu : ¬ IsUnit (k₁ : ZMod q) := by
        intro hu
        rw [ZMod.isUnit_iff_coprime] at hu
        exact hp.not_dvd_one (hu ▸ Nat.dvd_gcd hpk1 hp_dvd_q)
      rw [MulChar.map_nonunit χ hk1_nu, zero_mul]
      simp
  · simp only [hprk, ↓reduceIte, add_zero]
    have hpr1 : ¬ p ∣ r₁ := fun h ↦ hprk (dvd_mul_of_dvd_left h k₁)
    have hpk1 : ¬ p ∣ k₁ := fun h ↦ hprk (dvd_mul_of_dvd_right h r₁)
    have hr1_cop : Nat.Coprime r₁ q := by
      rw [hq]; exact (hp.coprime_iff_not_dvd.mpr hpr1).symm.pow_right m
    have hk1_cop : Nat.Coprime k₁ q := by
      rw [hq]; exact (hp.coprime_iff_not_dvd.mpr hpk1).symm.pow_right m
    have hk1_u : IsUnit (k₁ : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hk1_cop
    have hpk2 : ¬ p ∣ k₂ := by
      intro hpk2
      have h1 : p ∣ N * (r₂ * k₂) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpk2 r₂) N
      have h2 : p ∣ r₁ * k₁ + N * (r₂ * k₂) := hp_dvd_q.trans hcong
      exact hprk ((Nat.dvd_add_left h1).mp h2)
    have hk2_cop : Nat.Coprime k₂ q := by
      rw [hq]; exact (hp.coprime_iff_not_dvd.mpr hpk2).symm.pow_right m
    have hk2_u : IsUnit (k₂ : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hk2_cop
    have hgcd_r1 : Nat.gcd r₁ q = 1 := Nat.coprime_iff_gcd_eq_one.mp hr1_cop
    have hzero : ∑ g ∈ q.divisors.erase 1,
        (if Nat.gcd r₁ q = g ∧ Nat.gcd r₂ q = g then χ k₁ * χ k₂ else 0) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
      simp [hgcd_r1, hg1.symm]
    rw [hzero, add_zero]
    have hcongZ : (r₁ : ZMod q) * (k₁ : ZMod q) = -(N : ZMod q) * (r₂ : ZMod q) * (k₂ : ZMod q) := by
      have h0 : ((r₁ * k₁ + N * (r₂ * k₂) : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr hcong
      push_cast at h0
      linear_combination h0
    have hchi_eq := congrArg χ hcongZ
    rw [map_mul, map_mul, map_mul] at hchi_eq
    have hk1_sq := chi_isQuadratic_unit_sq hquad hk1_u.unit
    have hk2_sq := chi_isQuadratic_unit_sq hquad hk2_u.unit
    have hr1_u : IsUnit (r₁ : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hr1_cop
    have hr1_sq := chi_isQuadratic_unit_sq hquad hr1_u.unit
    have hk2_sq := chi_isQuadratic_unit_sq hquad hk2_u.unit
    calc χ (-(N : ZMod q)) * χ r₁ * χ r₂
        = χ (-(N : ZMod q)) * χ r₁ * χ r₂ * (χ k₂ * χ k₂) := by
            rw [show χ k₂ = χ (hk2_u.unit : ZMod q) from rfl, hk2_sq, mul_one]
      _ = χ r₁ * (χ (-(N : ZMod q)) * χ r₂ * χ k₂) * χ k₂ := by ring
      _ = χ r₁ * (χ r₁ * χ k₁) * χ k₂ := by rw [← hchi_eq]
      _ = (χ r₁ * χ r₁) * (χ k₁ * χ k₂) := by ring
      _ = χ k₁ * χ k₂ := by
            rw [show χ r₁ = χ (hr1_u.unit : ZMod q) from rfl, hr1_sq, one_mul]

/-- The underlying prime of a prime discriminant `P` (`2` for `-4, ±8`; `P.natAbs` for odd `P`). -/
def primeOfPrimeDiscr (P : ℤ) : ℕ :=
  if 2 ∣ P then 2 else P.natAbs

theorem primeOfPrimeDiscr_prime {P : ℤ} (hP : IsPrimeDiscriminant P) :
    (primeOfPrimeDiscr P).Prime := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · have h2 : (2 : ℤ) ∣ P := by
      rw [evenPrimeDiscriminant_eq_four_mul_radicand hev]
      exact dvd_mul_of_dvd_left (by norm_num) _
    simp [primeOfPrimeDiscr, h2, Nat.prime_two]
  · have h2p : ¬ (2 : ℤ) ∣ oddPrimeDiscriminant p := by
      intro h2
      have h2' : 2 ∣ (oddPrimeDiscriminant p).natAbs := Int.natCast_dvd.mp h2
      rw [oddPrimeDiscriminant_natAbs] at h2'
      exact hodd.not_two_dvd_nat h2'
    simpa [primeOfPrimeDiscr, h2p, oddPrimeDiscriminant_natAbs] using hp

theorem exists_pow_eq_natAbs_of_isPrimeDiscriminant {P : ℤ} (hP : IsPrimeDiscriminant P) :
    ∃ m : ℕ, 1 ≤ m ∧ P.natAbs = primeOfPrimeDiscr P ^ m := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · have h2 : (2 : ℤ) ∣ P := by
      rw [evenPrimeDiscriminant_eq_four_mul_radicand hev]
      exact dvd_mul_of_dvd_left (by norm_num) _
    simp only [primeOfPrimeDiscr, h2, ↓reduceIte]
    rcases isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
  · have h2p : ¬ (2 : ℤ) ∣ oddPrimeDiscriminant p := by
      intro h2
      have h2' : 2 ∣ (oddPrimeDiscriminant p).natAbs := Int.natCast_dvd.mp h2
      rw [oddPrimeDiscriminant_natAbs] at h2'
      exact hodd.not_two_dvd_nat h2'
    simp only [primeOfPrimeDiscr, h2p, ↓reduceIte, oddPrimeDiscriminant_natAbs]
    exact ⟨1, le_rfl, (pow_one p).symm⟩

open Classical in
/-- Non-dependent wrapper for `localTraceSum` at a prime discriminant `P`. -/
noncomputable def localTracePrime (P : ℤ) (N r₁ k₁ r₂ k₂ : ℕ) : ℂ :=
  if hP : IsPrimeDiscriminant P then
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP.isFundamentalDiscr
    if hNP : Nat.Coprime N P.natAbs then
      localTraceSum P.natAbs (chiD hP.isFundamentalDiscr) N hNP r₁ k₁ r₂ k₂
    else 0
  else 1

open Classical in
/-- Non-dependent wrapper for `chiD` at a prime discriminant `P`. -/
noncomputable def chiPrime (P : ℤ) (n : ℤ) : ℂ :=
  if hP : IsPrimeDiscriminant P then
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP.isFundamentalDiscr
    chiD hP.isFundamentalDiscr n
  else 1

private lemma localTraceSum_congr_q {q₁ q₂ : ℕ} (hq : q₁ = q₂) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ : ∀ n : ℤ, χ₁ n = χ₂ n) (N : ℕ) (hN₁ : Nat.Coprime N q₁) (hN₂ : Nat.Coprime N q₂)
    (r₁ k₁ r₂ k₂ : ℕ) :
    localTraceSum q₁ χ₁ N hN₁ r₁ k₁ r₂ k₂ = localTraceSum q₂ χ₂ N hN₂ r₁ k₁ r₂ k₂ := by
  subst hq
  have hχeq : χ₁ = χ₂ := MulChar.ext' fun x ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; exact hχ n
  subst hχeq; rfl

private lemma localTraceSum_one (χ : DirichletCharacter ℂ 1)
    (N : ℕ) (hN : Nat.Coprime N 1) (r₁ k₁ r₂ k₂ : ℕ) :
    localTraceSum 1 χ N hN r₁ k₁ r₂ k₂ = 1 := by
  have h1 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 1), A = 1 := fun A ↦ by
    ext i j; exact Subsingleton.elim _ _
  have hz1 : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
  have hchi0 : χ (0 : ZMod 1) = 1 := by rw [hz1, map_one]
  have htau1 : gaussSum χ ZMod.stdAddChar = 1 := by
    simp only [gaussSum]
    rw [Finset.sum_eq_single 0]
    · simp [hchi0]
    · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  simp only [localTraceSum, Nat.cast_one, Nat.totient_one, mul_one, htau1, one_pow, inv_one,
    one_mul]
  rw [Finset.sum_eq_single 1]
  · simp only [localF]
    rw [Finset.sum_eq_single (0 : ZMod 1)]
    · have h0 : ∀ x : ZMod 1, x = 0 := fun x ↦ Subsingleton.elim x 0
      simp [charWeightOne, h0, hchi0]
    · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · intro A _ hA; exact absurd (h1 A) hA
  · intro hmem; exact absurd (Finset.mem_univ 1) hmem

/-- Multiplicativity of `localTraceSum` over `primeDiscrsOf hD_fund` (CRT). -/
theorem localTraceSum_eq_prod_primeDiscrsOf {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (N : ℕ) (hND : Nat.Coprime N D.natAbs)
    (r₁ k₁ r₂ k₂ : ℕ) :
    localTraceSum D.natAbs (chiD hD_fund) N hND r₁ k₁ r₂ k₂ =
      ∏ P ∈ primeDiscrsOf hD_fund, localTracePrime P N r₁ k₁ r₂ k₂ := by
  have hspec := (primeDiscrsOf_spec hD_fund).1
  have hprod := primeDiscrsOf_prod hD_fund
  have haux : ∀ S : Finset ℤ, (hSsub : S ⊆ primeDiscrsOf hD_fund) →
      ∀ (hDS : Int.IsFundamentalDiscr (∏ P ∈ S, P))
        [NeZero (∏ P ∈ S, P).natAbs]
        (hNS : Nat.Coprime N (∏ P ∈ S, P).natAbs),
        localTraceSum (∏ P ∈ S, P).natAbs (chiD hDS) N hNS r₁ k₁ r₂ k₂ =
          ∏ P ∈ S, localTracePrime P N r₁ k₁ r₂ k₂ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hSsub hDS _ hNS
      simp only [Finset.prod_empty, Int.natAbs_one]
      exact localTraceSum_one (chiD hDS) N hNS r₁ k₁ r₂ k₂
    | insert P S hPS ih =>
      intro hSsub hDS _ hNS
      have hSsub' : S ⊆ primeDiscrsOf hD_fund := fun Q hQ ↦ hSsub (Finset.mem_insert_of_mem hQ)
      have hP_mem : P ∈ primeDiscrsOf hD_fund := hSsub (Finset.mem_insert_self P S)
      have hP_pd : IsPrimeDiscriminant P := hspec P hP_mem
      have hP_fd : Int.IsFundamentalDiscr P := hP_pd.isFundamentalDiscr
      have hS_fd : Int.IsFundamentalDiscr (∏ Q ∈ S, Q) := isFundamentalDiscr_prod_subset hD_fund hSsub'
      have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fd
      have : NeZero (∏ Q ∈ S, Q).natAbs := neZero_natAbs_of_isFundamentalDiscr hS_fd
      have hcop_PS : Nat.Coprime P.natAbs (∏ Q ∈ S, Q).natAbs := by
        rw [Int.natAbs_prod]
        exact Nat.Coprime.prod_right fun Q hQ ↦
          Int.isCoprime_iff_nat_coprime.mp
            (isCoprime_of_mem_primeDiscrsOf hD_fund hP_mem (hSsub' hQ) (fun heq ↦ hPS (heq ▸ hQ)))
      have hNP : Nat.Coprime N P.natAbs := by
        refine hNS.coprime_dvd_right ?_
        rw [Finset.prod_insert hPS, Int.natAbs_mul]
        exact dvd_mul_right _ _
      have hNS' : Nat.Coprime N (∏ Q ∈ S, Q).natAbs := by
        refine hNS.coprime_dvd_right ?_
        rw [Finset.prod_insert hPS, Int.natAbs_mul]
        exact dvd_mul_left _ _
      have hprod_eq : (∏ Q ∈ insert P S, Q).natAbs = P.natAbs * (∏ Q ∈ S, Q).natAbs := by
        rw [Finset.prod_insert hPS, Int.natAbs_mul]
      have hprim1 : (chiD hP_fd).IsPrimitive := isPrimitive_fundamentalDiscriminantCharCast hP_fd
      have hprim2 : (chiD hS_fd).IsPrimitive := isPrimitive_fundamentalDiscriminantCharCast hS_fd
      have hquad1 : (chiD hP_fd).IsQuadratic := fundamentalDiscriminantCharCast_isQuadratic hP_fd
      have hquad2 : (chiD hS_fd).IsQuadratic := fundamentalDiscriminantCharCast_isQuadratic hS_fd
      have : NeZero (P.natAbs * (∏ Q ∈ S, Q).natAbs) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
      have hN_mul : Nat.Coprime N (P.natAbs * (∏ Q ∈ S, Q).natAbs) := hprod_eq ▸ hNS
      have hcongr := localTraceSum_congr_q hprod_eq (chiD hDS)
        ((chiD hP_fd).changeLevel (dvd_mul_right _ _) * (chiD hS_fd).changeLevel (dvd_mul_left _ _))
        (fun n ↦ by
          rw [MulChar.mul_apply, changeLevel_mul_changeLevel_apply hcop_PS]
          have hc1 : ZMod.castHom (dvd_mul_right P.natAbs (∏ Q ∈ S, Q).natAbs) (ZMod P.natAbs)
              (n : ZMod (P.natAbs * (∏ Q ∈ S, Q).natAbs)) = (n : ZMod P.natAbs) :=
            map_intCast _ n
          have hc2 : ZMod.castHom (dvd_mul_left (∏ Q ∈ S, Q).natAbs P.natAbs)
              (ZMod (∏ Q ∈ S, Q).natAbs)
              (n : ZMod (P.natAbs * (∏ Q ∈ S, Q).natAbs)) = (n : ZMod (∏ Q ∈ S, Q).natAbs) :=
            map_intCast _ n
          rw [hc1, hc2]
          simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast]
          rw [Finset.prod_insert hPS, TauCeti.kroneckerSym_mul_left hP_fd.ne_zero hS_fd.ne_zero]
          push_cast; rfl)
        N hNS hN_mul r₁ k₁ r₂ k₂
      rw [hcongr, localTraceSum_mul hcop_PS hquad1 hquad2 hN_mul r₁ k₁ r₂ k₂,
        ih hSsub' hS_fd hNS', Finset.prod_insert hPS]
      congr 1
      simp only [localTracePrime, dite_eq_left hP_pd, dite_eq_left hNP]
  have hprod_fd : Int.IsFundamentalDiscr (∏ P ∈ primeDiscrsOf hD_fund, P) := by
    rw [hprod]; exact hD_fund
  have : NeZero (∏ P ∈ primeDiscrsOf hD_fund, P).natAbs :=
    neZero_natAbs_of_isFundamentalDiscr hprod_fd
  have hND' : Nat.Coprime N (∏ P ∈ primeDiscrsOf hD_fund, P).natAbs := by
    rw [hprod]; exact hND
  have h1 := haux (primeDiscrsOf hD_fund) Subset.rfl hprod_fd hND'
  have hcongr0 := localTraceSum_congr_q (by rw [hprod]) (chiD hD_fund) (chiD hprod_fd)
    (fun n ↦ by
      simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast]
      rw [hprod])
    N hND hND' r₁ k₁ r₂ k₂
  exact hcongr0.trans h1

private lemma chiPrime_prod_eq {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) (n : ℤ) :
    let D₁ := ∏ P ∈ S, P
    letI : NeZero D₁.natAbs :=
      neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
    ∏ P ∈ S, chiPrime P n = chiD (isFundamentalDiscr_prod_subset hD_fund hS) n := by
  dsimp only
  rw [chiD, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_apply_int (isFundamentalDiscr_prod_subset hD_fund hS)
      (fun P hP ↦ (primeDiscrsOf_spec hD_fund).1 P (hS hP)) rfl n]
  rw [genusCharFun_def]
  push_cast
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have hP_pd := (primeDiscrsOf_spec hD_fund).1 P (hS hP)
  have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_pd.isFundamentalDiscr
  simp only [chiPrime, dite_eq_left hP_pd, chiD, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_intCast, primeDiscriminantCharFun_eq_kroneckerSym hP_pd]

/-- **Gross interior trace identity (Prop. 8.3, local-to-genus bridge)**:
For `n₁, n₂ ≥ 1` with `n₁ + N * n₂ = m * |D|` and `Nat.Coprime N |D|`, summing
`localTraceSum |D| χ_D N hND r₁ (n₁/r₁) r₂ (n₂/r₂)` over `r₁ ∣ n₁, r₂ ∣ n₂` equals the
genus-sum over `S ⊆ primeDiscrsOf(D)` with `∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁`. -/
theorem sum_divisors_localTraceSum_eq_grossTraceInterior (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    {m n₁ n₂ : ℕ} (_hn₁ : 0 < n₁) (_hn₂ : 0 < n₂) (hsum : n₁ + N * n₂ = m * D.natAbs) :
    ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
      localTraceSum D.natAbs (chiD hD_fund) N hND r₁ (n₁ / r₁) r₂ (n₂ / r₂) =
      ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
          (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
        if hS : S ⊆ primeDiscrsOf hD_fund then
          let D₁ := ∏ P ∈ S, P
          let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
          letI : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
          letI : NeZero D₂.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr
              (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
          chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
              (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
              (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
        else 0 := by
  have hspec := (primeDiscrsOf_spec hD_fund).1
  have hprod := primeDiscrsOf_prod hD_fund
  have hpt : ∀ r₁ ∈ n₁.divisors, ∀ r₂ ∈ n₂.divisors,
      localTraceSum D.natAbs (chiD hD_fund) N hND r₁ (n₁ / r₁) r₂ (n₂ / r₂) =
        ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
            (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
          (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
            (∏ Q ∈ primeDiscrsOf hD_fund \ S,
              (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))) := by
    intro r₁ hr₁ r₂ hr₂
    rw [localTraceSum_eq_prod_primeDiscrsOf hD_fund N hND r₁ (n₁ / r₁) r₂ (n₂ / r₂)]
    have hrk : r₁ * (n₁ / r₁) = n₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr₁)
    have hrk2 : r₂ * (n₂ / r₂) = n₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr₂)
    have hterm : ∀ P ∈ primeDiscrsOf hD_fund,
        localTracePrime P N r₁ (n₁ / r₁) r₂ (n₂ / r₂) =
          chiPrime P ((n₁ / r₁ : ℕ) : ℤ) * chiPrime P ((n₂ / r₂ : ℕ) : ℤ) +
            if primeOfPrimeDiscr P ∣ n₁ then
              chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂
            else 0 := by
      intro P hP
      have hP_pd : IsPrimeDiscriminant P := hspec P hP
      have hP_fd := hP_pd.isFundamentalDiscr
      have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fd
      have hNP : Nat.Coprime N P.natAbs := by
        refine hND.coprime_dvd_right ?_
        rw [← hprod, Int.natAbs_prod]
        exact Finset.dvd_prod_of_mem _ hP
      obtain ⟨mP, hmP, hPm⟩ := exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have hpP : (primeOfPrimeDiscr P).Prime := primeOfPrimeDiscr_prime hP_pd
      have hcongP : P.natAbs ∣ r₁ * (n₁ / r₁) + N * (r₂ * (n₂ / r₂)) := by
        rw [hrk, hrk2, hsum]
        refine dvd_mul_of_dvd_right ?_ m
        rw [← hprod, Int.natAbs_prod]
        exact Finset.dvd_prod_of_mem _ hP
      have hl := localTraceSum_primePow hpP hmP hPm (chiD hP_fd)
        (isPrimitive_fundamentalDiscriminantCharCast hP_fd)
        (fundamentalDiscriminantCharCast_isQuadratic hP_fd)
        N hNP r₁ (n₁ / r₁) r₂ (n₂ / r₂) hcongP
      simp only [localTracePrime, chiPrime, dite_eq_left hP_pd, dite_eq_left hNP]
      rw [hl, hrk]
      simp only [Int.cast_natCast, Int.cast_neg]
    rw [Finset.prod_congr rfl hterm, Finset.prod_add]
    have hbij :
        ∑ t ∈ (primeDiscrsOf hD_fund).powerset,
            (∏ i ∈ t, chiPrime i ((n₁ / r₁ : ℕ) : ℤ) * chiPrime i ((n₂ / r₂ : ℕ) : ℤ)) *
              ∏ i ∈ primeDiscrsOf hD_fund \ t,
                (if primeOfPrimeDiscr i ∣ n₁ then
                  chiPrime i (-↑N) * chiPrime i ↑r₁ * chiPrime i ↑r₂ else 0) =
          ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
            (∏ P ∈ S, if primeOfPrimeDiscr P ∣ n₁ then
                chiPrime P (-↑N) * chiPrime P ↑r₁ * chiPrime P ↑r₂ else 0) *
              ∏ Q ∈ primeDiscrsOf hD_fund \ S,
                chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun t _ ↦ primeDiscrsOf hD_fund \ t) ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := Finset.mem_powerset.mp ht₁
        have ht₂' := Finset.mem_powerset.mp ht₂
        have h1 := congrArg (primeDiscrsOf hD_fund \ ·) heq
        simpa only [Finset.sdiff_sdiff_eq_self ht₁', Finset.sdiff_sdiff_eq_self ht₂'] using h1
      · intro S hS
        have hS' := Finset.mem_powerset.mp hS
        exact ⟨primeDiscrsOf hD_fund \ S, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self hS'⟩
      · intro t ht
        have ht' := Finset.mem_powerset.mp ht
        rw [Finset.sdiff_sdiff_eq_self ht', mul_comm]
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hdiv
    · congr 1
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      simp [hdiv P hP]
    · push Not at hdiv
      obtain ⟨P, hPS, hPndvd⟩ := hdiv
      have h0 : ∏ P ∈ S, (if primeOfPrimeDiscr P ∣ n₁ then
          chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂ else 0) = 0 :=
        Finset.prod_eq_zero hPS (by simp [hPndvd])
      rw [h0, zero_mul]
  calc ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
        localTraceSum D.natAbs (chiD hD_fund) N hND r₁ (n₁ / r₁) r₂ (n₂ / r₂)
      = ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
          ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
              (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
            (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
              (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))) := by
          refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
          exact hpt r₁ hr₁ r₂ hr₂
    _ = ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
            (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
          ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
            (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
              (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))) := by
          trans ∑ r₁ ∈ n₁.divisors,
              ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
                  (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
                ∑ r₂ ∈ n₂.divisors,
                  (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                    (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                      (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ)))
          · exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          exact Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSsub : S ⊆ primeDiscrsOf hD_fund :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          rw [dite_eq_left hSsub]
          set D₁ := ∏ P ∈ S, P
          set D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
          have : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hSsub)
          have : NeZero D₂.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr
              (isFundamentalDiscr_prod_subset hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
          have hfactor : ∀ r₁ r₂ : ℕ,
              (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                  (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))) =
              chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) (-N : ℤ) *
                ((chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) r₁ *
                  chiD (isFundamentalDiscr_prod_subset hD_fund
                    (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
                    ((n₁ / r₁ : ℕ) : ℤ)) *
                 (chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) r₂ *
                  chiD (isFundamentalDiscr_prod_subset hD_fund
                    (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
                    ((n₂ / r₂ : ℕ) : ℤ))) := by
            intro r₁ r₂
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            rw [chiPrime_prod_eq hD_fund hSsub (-N : ℤ),
              chiPrime_prod_eq hD_fund hSsub r₁,
              chiPrime_prod_eq hD_fund hSsub r₂,
              chiPrime_prod_eq hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _) ((n₁ / r₁ : ℕ) : ℤ),
              chiPrime_prod_eq hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _) ((n₂ / r₂ : ℕ) : ℤ)]
            simp only [Int.cast_natCast, Int.cast_neg]
            ring
          rw [Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hfactor r₁ r₂]
          rw [Finset.sum_congr rfl fun r₁ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
            ← Finset.sum_mul_sum]
          simp only [rGenus, mul_assoc, Int.cast_natCast, Int.cast_neg]

/-- The interior genus-sum contribution to the `q^m`-coefficient of
`tr_{N|D|→N}(Θ_K · V_N Θ_K)` for `m ≥ 1`. -/
noncomputable def grossTraceInterior (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (m : ℕ) : ℂ :=
  ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ N ∣ m * D.natAbs - n₁),
    let n₂ := (m * D.natAbs - n₁) / N
    ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
        (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
      if hS : S ⊆ primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
      else 0

/-- The constant term `c₀(Θ_K) = -B_{1, χ_D} / 2` (`= h(K) / w(K)` for `D < 0`). -/
noncomputable def thetaKConstTerm {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) : ℂ :=
  -((chiD hD_fund).generalizedBernoulli 1) / 2

theorem rK_mul_natAbs {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {m : ℕ} (hm : 0 < m) :
    RankinSelbergOne.rK hD_fund (m * D.natAbs) = RankinSelbergOne.rK hD_fund m := by
  simp only [RankinSelbergOne.rK]
  refine (Finset.sum_subset (Nat.divisors_subset_of_dvd (Nat.mul_ne_zero hm.ne' (NeZero.ne _))
    (dvd_mul_right m D.natAbs)) ?_).symm
  intro d hd hd_not
  rw [Nat.mem_divisors] at hd hd_not
  by_contra hne
  have hcop : Nat.Coprime d D.natAbs := by
    rw [← ZMod.isUnit_iff_coprime]
    by_contra hnu
    exact hne (MulChar.map_nonunit (chiD hD_fund) hnu)
  exact hd_not ⟨hcop.dvd_of_dvd_mul_right hd.1, hm.ne'⟩

/-- The complete Gross Prop. 8.3 `q^m`-coefficient of `tr_{N|D|→N}(Θ_K · V_N Θ_K)`. -/
noncomputable def grossTraceRHS (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (m : ℕ) : ℂ :=
  if m = 0 then 2 * thetaKConstTerm hD_fund ^ 2
  else
    2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m +
      (if N ∣ m then
        2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / N)
      else 0) +
      grossTraceInterior N hD_fund m

end GlobalTrace

end TauTrack.GrossZagier.GrossTraceLocal
