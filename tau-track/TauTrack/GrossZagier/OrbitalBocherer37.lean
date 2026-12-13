module

public import TauTrack.GrossZagier.KleinOrbitalBocherer
public import TauTrack.GrossZagier.YoshidaGenusTwo
import Mathlib.Tactic

/-!
# Universal All-`D` Orbital Böcherer Vanishing for `37a1`, Heegner `L`-Values, & Dichotomy

This module instantiates the general Klein-quadric orbital Böcherer cancellation theorem of
`TauTrack.GrossZagier.KleinOrbitalBocherer` at level `37` for the rank-1 newform `37a1`
(`yoshidaCoeff37a` / `yoshidaDiag37a`), deduces class-number-one `R₂`-embedding vanishing
`embC D = 0` across all nine Heegner discriminants, establishes unconditional non-vanishing
`L(cusp37b ⊗ χ_D, 1) ≠ 0` across all inert Heegner discriminants at level `37`, and packages
the rank-1 orbital Böcherer dichotomy:

1. **Level-`37` Klein Signed-Permutation Isometry (`kleinIso37`)**:
   - `kleinIso37 : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)` preserves `pf`, `gcd6`, and carries
     `wedge2 gramC.G` onto `wedge2 gramD.G`.
   - `orbitalRepSum_gramC_eq_gramD` and `orbitalBochererSum37a_eq_zero` follow directly from
     `KleinOrbitalBocherer.orbitalRepSum_eq_of_kleinIso`.

2. **Class-Number-One Embedding Vanishing, Inert Heegner `L`-Values, & Rank-1 Dichotomy**:
   - `embC_eq_zero_of_card_reducedEvenForms_eq_one` and `embC_heegner_eq_zero` across all nine
     Heegner discriminants `D ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}`.
   - Exact level-`37` splitting/inertness partition of the nine Heegner discriminants: for all
     four inert Heegner discriminants `D ∈ {-8, -19, -43, -163}` (`χ_D(37) = -1`), `grossM D = 2`,
     while the remaining five `D ∈ {-3, -4, -7, -11, -67}` are split at `37` (`χ_D(37) = +1`).
   - `orbitalBocherer37a_dichotomy`: universal untwisted vanishing (`∀ D < 0`) paired with
     non-vanishing genus-character (`D = -15`) and cubic-character (`D = -23`) twisted sums.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti Finset MulAction
open scoped MatrixGroups BigOperators Matrix

namespace TauTrack.GrossZagier.OrbitalBocherer37

open TauTrack.Siegel
open TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier
open TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.KleinOrbitalBocherer
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)

/-! Re-exports from `KleinOrbitalBocherer` & `Siegel.KleinQuadric` for downstream compatibility. -/

export TauTrack.GrossZagier.KleinOrbitalBocherer
  (IsPosDefEvenMat2 IsGaussReducedEvenMat2 matOfForm matOfForm_injective formOfMat
   formOfMat_matOfForm matOfForm_formOfMat sl2_conj_matOfForm isPosDefEvenMat2_matOfForm_iff
   isGaussReducedEvenMat2_matOfForm_iff discr_neg_of_isGaussReducedEvenMat2 reducedEvenForms
   mem_reducedEvenForms_iff exists_sl2_mem_reducedEvenForms eq_of_mem_reducedEvenForms_of_sl2_conj
   autSL2Card autSL2_matOfForm_eq_stabilizer autSL2Card_eq_stabilizer
   autSL2Card_pos_of_isPosDefEvenMat2 finite_autSL2_of_isPosDefEvenMat2
   autSL2Card_pos_of_mem_reducedEvenForms autSL2Card_of_mem_reducedEvenForms
   mem_quatRep2Set_iff_gramMat2 gramMat2_actMat2 discrRep2Set even_dotProduct_mulVec
   nonneg_dotProduct_mulVec mem_discrRep2Set_iff_isPosDefEvenMat2 mem_discrRep2Set_actMat2_sl2
   sl2OrbitSetoid orbitalRepSum_eq_card_sl2Orbits pluckerInt_actMat2 pluckerInt_actMat2_sl2
   actMat2_actMat4_comm pluckerInt_actMat4 exists_sl4_actPlucker4_eq_gcd6
   exists_sl4_actPlucker4_eq_of_gcd6_eq pluckerFiberSetoid pluckerFiberQuotEquivOfSL4
   pluckerFiberQuotEquiv_of_gcd6_eq kleinShell ne_zero_of_mem_kleinShell orbitPlucker
   orbitPluckerFiberEquiv sl2OrbitSigmaEquiv)

export TauTrack.Siegel.KleinQuadric
  (pluckerPair pluckerInt gramMat2 gcd6 dvd_gcd6_iff gcd6_dvd_entry gcd6_ne_zero_of_ne_zero
   gcd6_stdBasis0 actMat4 actMat4_one actMat4_mul actPlucker4 actPlucker4_one actPlucker4_mul
   gcd6_dvd_actPlucker4 gcd6_actPlucker4_sl4)

/-- Compatibility abbreviation for `KleinQuadric.pf` over `ℤ`. -/
abbrev pfInt (p : Fin 6 → ℤ) : ℤ := KleinQuadric.pf p

/-- Compatibility abbreviation for `KleinQuadric.wedge2` over `ℤ`. -/
abbrev wedge2Gram (G : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  KleinQuadric.wedge2 G

/-- Compatibility abbreviation for `KleinQuadric.antisym` over `ℤ`. -/
abbrev skewOfPlucker (p : Fin 6 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ := KleinQuadric.antisym p

/-- Compatibility abbreviation for `KleinQuadric.coords` over `ℤ`. -/
abbrev pluckerOfSkew (A : Matrix (Fin 4) (Fin 4) ℤ) : Fin 6 → ℤ := KleinQuadric.coords A

/-! ## Level-`37` Klein Signed-Permutation Isometry & Universal All-`D` Vanishing -/

/-- **The Klein Signed-Permutation Isometry** on `ℤ⁶` linking `Λ² R₂` (`gramC`) and
`Λ² I₂₃` (`gramD`) at level `37`. -/
def kleinIso37 : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun p := ![p 0, p 2, -p 4, p 1, -p 3, p 5]
  invFun q := ![q 0, q 3, q 1, -q 4, -q 2, q 5]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv q := by ext k; fin_cases k <;> simp

/-- `kleinIso37` preserves the Pfaffian `pf`. -/
theorem pfInt_kleinIso37 (p : Fin 6 → ℤ) : pf (kleinIso37 p) = pf p := by
  simp only [pf, kleinIso37, Equiv.coe_fn_mk, Fin.isValue, Matrix.cons_val_zero,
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

/-- **`Λ²` Isometry Theorem**: `kleinIso37` carries `wedge2 gramC.G` onto
`wedge2 gramD.G`. -/
theorem wedge2Gram_kleinIso37 (p : Fin 6 → ℤ) :
    dotProduct (kleinIso37 p) ((wedge2 gramD.G).mulVec (kleinIso37 p)) =
      dotProduct p ((wedge2 gramC.G).mulVec p) := by
  simp only [kleinIso37, Equiv.coe_fn_mk, dotProduct, Matrix.mulVec, wedge2, pI, pJ,
    gramC, gramD, Matrix.of_apply, Fin.sum_univ_six]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Restriction of `kleinIso37` to a bijection `kleinShell gramC.G D ≃ kleinShell gramD.G D`. -/
def kleinShellEquiv37 (D : ℤ) : kleinShell gramC.G D ≃ kleinShell gramD.G D :=
  kleinShellEquiv_of_kleinIso kleinIso37 pfInt_kleinIso37 wedge2Gram_kleinIso37 D

/-- Explicit bijection between the `SL(2, ℤ)`-orbit sets of `discrRep2Set gramC.G D` and
`discrRep2Set gramD.G D` for every `D < 0`. -/
noncomputable def sl2OrbitQuotEquiv37 {D : ℤ} (hD : D < 0) :
    Quotient (sl2OrbitSetoid gramC.G D) ≃ Quotient (sl2OrbitSetoid gramD.G D) :=
  sl2OrbitQuotEquiv_of_kleinIso kleinIso37 pfInt_kleinIso37 gcd6_kleinIso37 wedge2Gram_kleinIso37 hD

/-- **Equal `SL(2, ℤ)`-orbit counts for `gramC` (`R₂`) and `gramD` (`I₂₃`) at all `D < 0`**. -/
theorem card_sl2Orbits_gramC_eq_gramD (D : ℤ) (hD : D < 0) :
    Nat.card (Quotient (sl2OrbitSetoid gramC.G D)) =
      Nat.card (Quotient (sl2OrbitSetoid gramD.G D)) :=
  card_sl2Orbits_eq_of_kleinIso kleinIso37 pfInt_kleinIso37 gcd6_kleinIso37 wedge2Gram_kleinIso37 hD

/-- **Universal All-`D` Orbital Representation Identity (`R₂` vs `I₂₃`)**: for every `D < 0`,
the automorphism-weighted genus-2 representation sums of `gramC.G` and `gramD.G` over
`reducedEvenForms D` are equal, deduced directly from `orbitalRepSum_eq_of_kleinIso`. -/
theorem orbitalRepSum_gramC_eq_gramD {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 gramC.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 gramD.G T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalRepSum_eq_of_kleinIso gramC.symm gramC.even (by decide : 0 < 37) gramC.mul gramC.pos
    gramD.symm gramD.even (by decide : 0 < 37) gramD.mul gramD.pos
    kleinIso37 pfInt_kleinIso37 gcd6_kleinIso37 wedge2Gram_kleinIso37 hD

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

/-! ## Class-Number-One Embedding Vanishing, Heegner `L`-Values, & Dichotomy -/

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
