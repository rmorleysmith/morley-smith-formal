module

public import TauTrack.GaloisSelmer.DeligneBridge
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The ζ(−3) loop (S74 §3l)

For `5.4.a.a` mod 13 and `11.4.a.a` mod 61 (weight `k = 4`, `ψ = ω^{1−k} = ω⁻³`), the Selmer orders
proved in S74 are read off from the value `ζ(1 − k) = ζ(−3) = 1/120` (Mathlib's
`riemannZeta_neg_three`), in the shape of Mazur–Wiles and Bloch–Kato:

* **primitive**: the Selmer group with zero local conditions at every place of `S` (at `q` this is
  the unramified condition, since `H¹_ur(ℚ_q, κ(ω⁻³)) = 0`) has `ℓ ^ v_ℓ(ζ(−3)) = 1` element. This
  is Herbrand's theorem, through the Stickelberger scalar of `ω⁻³` and the index bound, relaxing
  at an auxiliary place `2 ∉ S` where `H¹(ℚ₂, κ(ω⁻³)) = 0`;
* **relaxed at `q`**: the Selmer group strict at `ℓ` and free at `q` has
  `ℓ ^ v_ℓ((q⁴ − 1) ζ(−3))` elements, `13` and `61`. The factor `q⁴ − 1 = q^k − 1` is the size, up
  to units, of `H⁰(ℚ_q, κ(ω^k))`, which local duality adds when the condition at `q` is dropped;
  `5⁴ ≡ 1 (mod 13)` and `11⁴ ≡ 1 (mod 61)` are Billerey–Menares' condition `q^k ≡ 1 (mod ℓ)`
  for the Eisenstein congruence at level `q`, and `v₁₃(5⁴ − 1) = v₆₁(11⁴ − 1) = 1`.

The ζ-value enters as a hypothesis `(r : ℂ) = riemannZeta (-3)` on a rational `r`, which forces
`r = 1/120`.

## Main results

* `eq_inv_of_cast_eq_riemannZeta_neg_three`: a rational equal to `ζ(−3)` is `1/120`.
* `natCard_selmerH1_bot_five_four_nine_eq_zeta`,
  `natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta`: the primitive Selmer groups.
* `natCard_selmerH1_strict_five_four_nine_eq_zeta`,
  `natCard_selmerH1_strict_eleven_four_fiftySeven_eq_zeta`: the Selmer groups relaxed at `q`.
* `charLocalRes_ne_zero_of_mem_strict_five_four_nine`,
  `charLocalRes_ne_zero_of_mem_strict_eleven_four_fiftySeven`: every nonzero class of the strict
  Selmer line is locally nonzero, so ramified, at `q`.
* `zetaLoop_five_four_nine`, `zetaLoop_eleven_four_fiftySeven`: both halves together.
* `NewformRep.ribet_class_ramified_five_four_nine`,
  `NewformRep.ribet_class_ramified_eleven_four_fiftySeven`: the `χ̄⁻³` Ribet class of `ρ_f` is
  locally nonzero at `q`, from the fields of `NewformRep` alone.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain

namespace TauTrack.GaloisSelmer

section ZetaValue

local instance factPrimeThirteenZetaValue : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneZetaValue : Fact (Nat.Prime 61) := ⟨by norm_num⟩

/-- **`ζ(−3) = 1/120`** as a statement about rationals: a rational `r` with `r = ζ(−3)` in `ℂ` is
`120⁻¹`. -/
theorem eq_inv_of_cast_eq_riemannZeta_neg_three {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    r = 120⁻¹ :=
  Rat.cast_injective (α := ℂ) (by rw [hr, riemannZeta_neg_three]; simp)

/-- `v₁₃(ζ(−3)) = 0`. -/
theorem padicValRat_thirteen_inv_oneHundredTwenty : padicValRat 13 (120⁻¹ : ℚ) = 0 := by
  rw [padicValRat.inv, show (120 : ℚ) = ((120 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by norm_num)]
  simp

/-- `v₆₁(ζ(−3)) = 0`. -/
theorem padicValRat_sixtyOne_inv_oneHundredTwenty : padicValRat 61 (120⁻¹ : ℚ) = 0 := by
  rw [padicValRat.inv, show (120 : ℚ) = ((120 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by norm_num)]
  simp

/-- `v₁₃((5⁴ − 1) ζ(−3)) = v₁₃(26/5) = 1`. -/
theorem padicValRat_thirteen_five_zeta : padicValRat 13 ((5 ^ 4 - 1) * 120⁻¹ : ℚ) = 1 := by
  rw [show ((5 : ℚ) ^ 4 - 1) * 120⁻¹ = ((2 : ℕ) : ℚ) * ((13 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) by
      norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.self (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (a := 13) (b := 2) (by norm_num),
    multiplicity_eq_zero_of_not_dvd (a := 13) (b := 5) (by norm_num)]
  simp

/-- `v₆₁((11⁴ − 1) ζ(−3)) = v₆₁(122) = 1`. -/
theorem padicValRat_sixtyOne_eleven_zeta : padicValRat 61 ((11 ^ 4 - 1) * 120⁻¹ : ℚ) = 1 := by
  rw [show ((11 : ℚ) ^ 4 - 1) * 120⁻¹ = ((2 : ℕ) : ℚ) * ((61 : ℕ) : ℚ) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.self (by norm_num),
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (a := 61) (b := 2) (by norm_num)]
  simp

end ZetaValue

section Loop

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenZeta : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneZeta : Fact (Nat.Prime 61) := ⟨by norm_num⟩

/-- **`H¹(ℚ₂, 𝔽₁₃(ω⁹)) = 0`**: `2⁹ ≢ 1` and `2⁸ ≢ 1 (mod 13)`. -/
theorem natCard_H1_q2_cycloPow_nine (v : HeightOneSpectrum (𝓞 ℚ)) (κ : Type) [Field κ]
    [CharP κ 13] [Finite κ] (hv : natGen v = 2) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 9))) = 1 := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 13) (by rw [hv]; norm_num)
  have h9 : ((2 : ℕ) : ZMod 13) ^ (8 + 1) ≠ 1 := by decide
  have h8 : ((2 : ℕ) : ZMod 13) ^ 8 ≠ 1 := by decide
  rw [natCard_H1_cycloPow κ (natGen v) hℓ (by rw [hv]; norm_num) 8,
    natCard_residueField_rat, hv]
  simp only [h9, h8, ↓reduceIte, add_zero, pow_zero]

/-- **`H¹(ℚ₂, 𝔽₆₁(ω⁵⁷)) = 0`**: `2` is a primitive root modulo `61`, so `2⁵⁷ ≢ 1` and
`2⁵⁶ ≢ 1 (mod 61)`. -/
theorem natCard_H1_q2_cycloPow_fiftySeven (v : HeightOneSpectrum (𝓞 ℚ)) (κ : Type) [Field κ]
    [CharP κ 61] [Finite κ] (hv : natGen v = 2) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 57))) = 1 := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 61) (by rw [hv]; norm_num)
  have h57 : ((2 : ℕ) : ZMod 61) ^ (56 + 1) ≠ 1 := by decide
  have h56 : ((2 : ℕ) : ZMod 61) ^ 56 ≠ 1 := by decide
  rw [natCard_H1_cycloPow κ (natGen v) hℓ (by rw [hv]; norm_num) 56,
    natCard_residueField_rat, hv]
  simp only [h57, h56, ↓reduceIte, add_zero, pow_zero]

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **The primitive Selmer group of `κ(ω⁻³)` for `S = {5, 13}` has `13 ^ v₁₃(ζ(−3)) = 1`
element.** For any local conditions that are zero at the places of `S` (at `5` the zero condition
is the unramified one: `natCard_H1_q5_cycloPow_nine`), the Selmer group is zero. Herbrand: the
Stickelberger scalar of `ω⁹` is a unit mod 13, and relaxing at a place over `2` costs
`#H¹(ℚ₂, 𝔽₁₃(ω⁹)) = 1`. -/
theorem natCard_selmerH1_bot_five_four_nine_eq_zeta {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (hL : ∀ v ∈ S, L v = ⊥) {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) =
      13 ^ (padicValRat 13 r).toNat := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 2) (by norm_num)
  have hc := natCard_H1_q2_cycloPow_nine v₀ κ hv₀
  have hle := natCard_selmerH1_le_cycloPow S (by norm_num) (by decide)
    stickelbergerScalar_thirteen_nine hSfin (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L v₀
    (fun v hv _ ↦ hL v hv) (by rw [hc]; norm_num)
  rw [hc] at hle
  rw [eq_inv_of_cast_eq_riemannZeta_neg_three hr, padicValRat_thirteen_inv_oneHundredTwenty,
    Int.toNat_zero, pow_zero]
  exact le_antisymm hle Nat.card_pos

/-- **The primitive Selmer group of `κ(ω⁻³)` for `S = {11, 61}` has `61 ^ v₆₁(ζ(−3)) = 1`
element.** For any local conditions that are zero at the places of `S` (at `11` the zero
condition is the unramified one: `natCard_H1_q11_cycloPow_fiftySeven`), the Selmer group is zero:
the Stickelberger scalar of `ω⁵⁷` is a unit mod 61, and `#H¹(ℚ₂, 𝔽₆₁(ω⁵⁷)) = 1`. -/
theorem natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta {κ : Type} [Field κ] [CharP κ 61]
    [Finite κ] (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (hL : ∀ v ∈ S, L v = ⊥) {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) =
      61 ^ (padicValRat 61 r).toNat := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 2) (by norm_num)
  have hc := natCard_H1_q2_cycloPow_fiftySeven v₀ κ hv₀
  have hle := natCard_selmerH1_le_cycloPow S (by norm_num) (by decide)
    stickelbergerScalar_sixtyOne_fiftySeven hSfin (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L
    v₀ (fun v hv _ ↦ hL v hv) (by rw [hc]; norm_num)
  rw [hc] at hle
  rw [eq_inv_of_cast_eq_riemannZeta_neg_three hr, padicValRat_sixtyOne_inv_oneHundredTwenty,
    Int.toNat_zero, pow_zero]
  exact le_antisymm hle Nat.card_pos

/-- **The Selmer group of `κ(ω⁻³)` strict at `13` and free at `5` has
`13 ^ v₁₃((5⁴ − 1) ζ(−3)) = 13` elements** (`natCard_selmerH1_strict_five_four_nine`). -/
theorem natCard_selmerH1_strict_five_four_nine_eq_zeta {κ : Type} [Field κ] [CharP κ 13]
    [Finite κ] (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 ^ (padicValRat 13 ((5 ^ 4 - 1) * r)).toNat := by
  rw [eq_inv_of_cast_eq_riemannZeta_neg_three hr, padicValRat_thirteen_five_zeta, Int.toNat_one,
    pow_one]
  exact natCard_selmerH1_strict_five_four_nine S hκ hS hψ τ

/-- **The Selmer group of `κ(ω⁻³)` strict at `61` and free at `11` has
`61 ^ v₆₁((11⁴ − 1) ζ(−3)) = 61` elements**
(`natCard_selmerH1_strict_eleven_four_fiftySeven`). -/
theorem natCard_selmerH1_strict_eleven_four_fiftySeven_eq_zeta {κ : Type} [Field κ] [CharP κ 61]
    [Finite κ] (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 ^ (padicValRat 61 ((11 ^ 4 - 1) * r)).toNat := by
  rw [eq_inv_of_cast_eq_riemannZeta_neg_three hr, padicValRat_sixtyOne_eleven_zeta, Int.toNat_one,
    pow_one]
  exact natCard_selmerH1_strict_eleven_four_fiftySeven S hκ hS hψ τ

/-- **Every nonzero class of the strict Selmer line of `5.4.a.a` mod 13 is locally nonzero at
`5`.** A class zero at `5` and strict at `13` lies in a Selmer group with zero conditions on `S`,
which is trivial (`natCard_selmerH1_bot_five_four_nine_eq_zeta`). Since
`H¹_ur(ℚ₅, 𝔽₁₃(ω⁹)) = 0` (`natCard_H1_q5_cycloPow_nine`), the restriction is a ramified class. -/
theorem charLocalRes_ne_zero_of_mem_strict_five_four_nine {κ : Type} [Field κ] [CharP κ 13]
    [Finite κ]
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {c : H1 G_S (CharMod ψ)}
    (hc : c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ))
    (hc0 : c ≠ 0) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : natGen v = 5) :
    charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) c ≠ 0 := by
  classical
  intro h
  let L : ∀ w, AddSubgroup (H1 (AbsoluteGaloisGroup (w.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S w (τ w) :
        AbsoluteGaloisGroup (w.adicCompletion ℚ) →* G_S)))) := fun w ↦ if w ∈ S then ⊥ else ⊤
  have h1 := natCard_selmerH1_bot_five_four_nine_eq_zeta S hS hψ τ L (fun w hw ↦ ite_eq_left hw)
    (r := 120⁻¹) (by rw [riemannZeta_neg_three]; norm_num)
  rw [padicValRat_thirteen_inv_oneHundredTwenty, Int.toNat_zero, pow_zero] at h1
  have hmem : c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L := by
    refine mem_selmerH1_iff.2 fun w ↦ ?_
    by_cases hw : w ∈ S
    · simp only [L, hw, ↓reduceIte, AddSubgroup.mem_bot]
      rcases (hS w).1 hw with hq | hl
      · obtain rfl := Rat.HeightOneSpectrum.natGenerator_injective (hq.trans hv.symm)
        exact h
      · simpa [strictAtCond, hl] using mem_selmerH1_iff.1 hc w
    · simp only [L, hw, ↓reduceIte]
      exact AddSubgroup.mem_top _
  rw [AddSubgroup.eq_bot_of_card_eq _ h1, AddSubgroup.mem_bot] at hmem
  exact hc0 hmem

/-- **Every nonzero class of the strict Selmer line of `11.4.a.a` mod 61 is locally nonzero at
`11`.** A class zero at `11` and strict at `61` lies in a Selmer group with zero conditions on `S`,
which is trivial (`natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta`). Since
`H¹_ur(ℚ₁₁, 𝔽₆₁(ω⁵⁷)) = 0` (`natCard_H1_q11_cycloPow_fiftySeven`), the restriction is a ramified
class. -/
theorem charLocalRes_ne_zero_of_mem_strict_eleven_four_fiftySeven {κ : Type} [Field κ]
    [CharP κ 61] [Finite κ]
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {c : H1 G_S (CharMod ψ)}
    (hc : c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ))
    (hc0 : c ≠ 0) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : natGen v = 11) :
    charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) c ≠ 0 := by
  classical
  intro h
  let L : ∀ w, AddSubgroup (H1 (AbsoluteGaloisGroup (w.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S w (τ w) :
        AbsoluteGaloisGroup (w.adicCompletion ℚ) →* G_S)))) := fun w ↦ if w ∈ S then ⊥ else ⊤
  have h1 := natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta S hS hψ τ L
    (fun w hw ↦ ite_eq_left hw) (r := 120⁻¹) (by rw [riemannZeta_neg_three]; norm_num)
  rw [padicValRat_sixtyOne_inv_oneHundredTwenty, Int.toNat_zero, pow_zero] at h1
  have hmem : c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L := by
    refine mem_selmerH1_iff.2 fun w ↦ ?_
    by_cases hw : w ∈ S
    · simp only [L, hw, ↓reduceIte, AddSubgroup.mem_bot]
      rcases (hS w).1 hw with hq | hl
      · obtain rfl := Rat.HeightOneSpectrum.natGenerator_injective (hq.trans hv.symm)
        exact h
      · simpa [strictAtCond, hl] using mem_selmerH1_iff.1 hc w
    · simp only [L, hw, ↓reduceIte]
      exact AddSubgroup.mem_top _
  rw [AddSubgroup.eq_bot_of_card_eq _ h1, AddSubgroup.mem_bot] at hmem
  exact hc0 hmem

/-- **The ζ(−3) loop for `5.4.a.a` mod 13**, both halves: with `r = ζ(−3)`, the primitive Selmer
group of `κ(ω⁻³)` has `13 ^ v₁₃(r)` elements and the one free at `5` has `13 ^ v₁₃((5⁴ − 1) r)`. -/
theorem zetaLoop_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    (∀ L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
        (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
          AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))), (∀ v ∈ S, L v = ⊥) →
      Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) =
        13 ^ (padicValRat 13 r).toNat) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 ^ (padicValRat 13 ((5 ^ 4 - 1) * r)).toNat :=
  ⟨fun L hL ↦ natCard_selmerH1_bot_five_four_nine_eq_zeta S hS hψ τ L hL hr,
    natCard_selmerH1_strict_five_four_nine_eq_zeta S hκ hS hψ τ hr⟩

/-- **The ζ(−3) loop for `11.4.a.a` mod 61**, both halves: with `r = ζ(−3)`, the primitive
Selmer group of `κ(ω⁻³)` has `61 ^ v₆₁(r)` elements and the one free at `11` has
`61 ^ v₆₁((11⁴ − 1) r)`. -/
theorem zetaLoop_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {r : ℚ} (hr : (r : ℂ) = riemannZeta (-3)) :
    (∀ L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
        (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
          AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))), (∀ v ∈ S, L v = ⊥) →
      Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) =
        61 ^ (padicValRat 61 r).toNat) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 ^ (padicValRat 61 ((11 ^ 4 - 1) * r)).toNat :=
  ⟨fun L hL ↦ natCard_selmerH1_bot_eleven_four_fiftySeven_eq_zeta S hS hψ τ L hL hr,
    natCard_selmerH1_strict_eleven_four_fiftySeven_eq_zeta S hκ hS hψ τ hr⟩

end Loop

/-! ## The Ribet class of `ρ_f` is ramified at `q` -/

section Ramified

open Matrix IsLocalRing TauTrack.LatticeWalks.RibetWalk

local notation "Ω" => SeparableClosure ℚ
local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenRamified : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneRamified : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

/-- **`5.4.a.a` mod 13: the `χ̄⁻³` Ribet class of `ρ_f` is ramified at `5`.** From the cited
inputs of `NewformRep` alone: the class of §3k spans the strict Selmer line, and every nonzero class
of that line is locally nonzero at `5`, where `H¹_ur = 0`. This replaces the Fontaine–Laffaille and
Herbrand citations of S74 §3a by Wiles's ordinary line (a field of `NewformRep`) and Herbrand in
Lean (Stickelberger). -/
theorem NewformRep.ribet_class_ramified_five_four_nine [CharP k 13] [Finite k]
    (hk : Nat.card k = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (R : NewformRep ϖ 13 TauTrack.EisensteinCongruences.FiveFour.newform5 4 {5, 13} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 k 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {13} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 13) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧
        selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) =
          AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) ∧
        ∀ v, natGen v = 5 →
          charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) (z : H1 G_S (CharMod ψ)) ≠ 0 := by
  obtain ⟨P, σ, hP, hρ, z, hz, hz0, hsel, -⟩ :=
    TauTrack.GaloisSelmer.NewformRep.ribet_class_kummerLine_five_four_nine S hk hS hϖ R hψ τ hζ
      hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂
  refine ⟨P, σ, hP, hρ, z, hz, hz0, hsel, fun v hv ↦ ?_⟩
  exact charLocalRes_ne_zero_of_mem_strict_five_four_nine S hS hψ τ
    (hsel ▸ AddSubgroup.mem_zmultiples _) hz0 hv

-- Matching the `G_S` types unfolds `galoisGroupS` past the default recursion depth.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **`11.4.a.a` mod `(61, √3 − 8)`: the `χ̄⁻³` Ribet class of `ρ_f` is ramified at `11`**, from
the cited inputs of `NewformRep` alone, as for `5.4.a.a`. -/
theorem NewformRep.ribet_class_ramified_eleven_four_fiftySeven [CharP k 61] [Finite k]
    (hk : Nat.card k = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (R : NewformRep ϖ 61 TauTrack.EisensteinCongruences.EisensteinGalois.a11 4 {11, 61} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 k 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {61} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 61) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧
        selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) =
          AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) ∧
        ∀ v, natGen v = 11 →
          charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) (z : H1 G_S (CharMod ψ)) ≠ 0 := by
  obtain ⟨P, σ, hP, hρ, z, hz, hz0, hsel, -⟩ :=
    TauTrack.GaloisSelmer.NewformRep.ribet_class_kummerLine_eleven_four_fiftySeven S hk hS hϖ R hψ
      τ hζ hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂
  refine ⟨P, σ, hP, hρ, z, hz, hz0, hsel, fun v hv ↦ ?_⟩
  exact charLocalRes_ne_zero_of_mem_strict_eleven_four_fiftySeven S hS hψ τ
    (hsel ▸ AddSubgroup.mem_zmultiples _) hz0 hv

end Ramified

end TauTrack.GaloisSelmer
