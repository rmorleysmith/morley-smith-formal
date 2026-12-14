module

public import TauTrack.GrossZagier.AtkinLiTwist
public import TauTrack.GrossZagier.CongruentSixtyFour
public import TauTrack.Zeta12.Rank288
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Birch–Stephens (1966) Functional Equation, Analytic Rank Parity, and Congruent Numbers

This module establishes the complete all-squarefree analytic continuation, exact conductor,
Birch–Stephens (1966) root-number functional equation, critical-line reflection symmetry,
unconditional analytic rank parity, central vanishing (`n ≡ 5, 6, 7 mod 8`), unconditional small
congruent/non-congruent classification (`n ∈ {1, 2, 3, 5, 6, 7}`), BSD-rank-clause parity and
congruence consequences, and Tunnell's ternary criterion for all squarefree `n ≡ 3, 5, 6, 7 (mod 8)`
on the congruent-number elliptic curves `E_n : y² = x³ − n² x`.

1. **Conductor, Root Number, and Fundamental Discriminant Arithmetic**:
   - `congruentConductor n := if n % 2 = 1 then 32 * n ^ 2 else 16 * n ^ 2`
   - `birchStephensSign n := if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1`
   - `oddFundDiscr m := if m % 4 = 1 then (m : ℤ) else -(m : ℤ)` is a fundamental discriminant
     with `|oddFundDiscr m| = m` for every odd squarefree `m ≥ 1` (including `m = 1`).
   - `chiD_oddFundDiscr_neg_32` and `chiD_oddFundDiscr_neg_64` evaluate the Atkin–Li twist signs
     `χ_{D(n)}(−32) = birchStephensSign n` (odd `n`) and `χ_{D(m)}(−64) = birchStephensSign (2m)`
     (even `2m`).

2. **Unconditional Rank 0 and BSD Rank Clause for `E₃ : y² = x³ − 9x` (`288a1`)**:
   - Wires `TauTrack.Zeta12.finrank_point_curve288` with `TunnellCongruentNumber` to prove
     `finrank_point_congruentCurve_three`, `not_isCongruentNumber_three`, and
     `analyticOrderAt_eq_finrank_congruentCurve_three`.

3. **All-Squarefree Modularity and Birch–Stephens Functional Equation**:
   - Every odd squarefree `n` matches `twistCuspForm 32 eta32FormGamma0 (chiD hD)` at level
     `32 n² = congruentConductor n`; every even squarefree `n = 2 m` (`m` odd squarefree)
     matches `twistCuspForm 64 eta64FormGamma0 (chiD hD)` at level `64 m² = 16 n² = congruentConductor n`.
   - `exists_birchStephens_continuation` produces entire `F, Λ : ℂ → ℂ` for **every** `Squarefree n`
     with `Λ s = N^{s/2} (2π)^{-s} Γ(s) F(s)` away from non-positive integers,
     `Λ(2 − s) = birchStephensSign n · Λ(s)`, reflection `Λ(s̄) = conj (Λ s)` (hence real on
     `Re s = 1` for sign `+1` and purely imaginary on `Re s = 1` for sign `−1`), and
     `analyticOrderAt F 1 ≠ ⊤`.

4. **Analytic Rank Parity, Central Vanishing, and BSD / Tunnell Consequences**:
   - `analyticOrderAt_congruentCurve_parity`: `(-1 : ℂ) ^ analyticOrderNatAt F 1 = birchStephensSign n`.
   - `birchStephens_central_vanishing`: `Odd (analyticOrderNatAt F 1) ∧ F 1 = 0` for all squarefree
     `n ≡ 5, 6, 7 (mod 8)`.
   - `birchStephens_congruent_of_bsd_rank_clause`: under the BSD rank clause, every squarefree
     `n ≡ 5, 6, 7 (mod 8)` is congruent with odd Mordell–Weil rank, and every squarefree
     `n ≡ 1, 2, 3 (mod 8)` has even Mordell–Weil rank.
   - `tunnell_central_vanishing_mod8_3_5_7`, `tunnell_central_vanishing_mod8_6`,
     `tunnell_equivalence_mod8_3_5_7`, and `tunnell_equivalence_mod8_6`.
-/

@[expose] public section

open Complex ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
  WeierstrassCurve TauCeti TauCeti.Multiquadratic MeasureTheory Set Filter
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups BigOperators Real ComplexConjugate Topology

namespace TauTrack.GrossZagier.BirchStephens

open TauTrack.GrossZagier.QuadraticTwistChar (chiD chiD_neg_two apply_mul_self_of_isQuadratic)
open TauTrack.GrossZagier.AtkinLiTwist hiding two_pos
open TauTrack.GrossZagier.CongruentSixtyFour
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0 qExpansion_eta32FormGamma0_coeff)
open TauTrack.BirchSwinnertonDyerCM
open TauTrack.CMCurves (curve32)

/-! ## Section 1: Conductor, Birch–Stephens Sign, and Fundamental Discriminants -/

/-- The level in the functional equation of `L(E_n, s)` for the congruent-number elliptic curve
`E_n : y² = x³ − n² x`, squarefree `n ≥ 1`: `32 n²` when `n` is odd, and `16 n²` when `n` is even.
This is the classical conductor of `E_n`; no comparison with a conductor defined from the
reduction of `E_n` is made in this file. -/
def congruentConductor (n : ℕ) : ℕ :=
  if n % 2 = 1 then 32 * n ^ 2 else 16 * n ^ 2

/-- Birch–Stephens (1966) global root number of `E_n : y² = x³ − n² x` for squarefree `n ≥ 1`:
`−1` if `n ≡ 5, 6, 7 (mod 8)` and `+1` if `n ≡ 1, 2, 3 (mod 8)`. -/
def birchStephensSign (n : ℕ) : ℂ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

/-- Signed odd fundamental discriminant associated to an odd natural number `m`:
`+m` if `m ≡ 1 (mod 4)` and `−m` if `m ≡ 3 (mod 4)`. -/
def oddFundDiscr (m : ℕ) : ℤ :=
  if m % 4 = 1 then (m : ℤ) else -(m : ℤ)

theorem squarefree_pos {n : ℕ} (hsq : Squarefree n) : 0 < n :=
  Nat.pos_of_ne_zero hsq.ne_zero

theorem squarefree_mod_eight_cases {n : ℕ} (hsq : Squarefree n) :
    n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  have h4 : ¬ 4 ∣ n := by
    intro h
    have h22 : 2 * 2 ∣ n := by simpa using h
    exact absurd (Nat.isUnit_iff.mp (hsq 2 h22)) (by norm_num)
  omega

theorem congruentConductor_pos {n : ℕ} (hn : 0 < n) : 0 < congruentConductor n := by
  unfold congruentConductor
  split_ifs <;> positivity

theorem birchStephensSign_eq_one_or_neg_one (n : ℕ) :
    birchStephensSign n = 1 ∨ birchStephensSign n = -1 := by
  unfold birchStephensSign
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem birchStephensSign_of_mod_eight_123 {n : ℕ}
    (h : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) : birchStephensSign n = 1 := by
  unfold birchStephensSign
  exact ite_eq_right (by omega)

theorem birchStephensSign_of_mod_eight_567 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : birchStephensSign n = -1 := by
  unfold birchStephensSign
  exact ite_eq_left h

theorem natAbs_oddFundDiscr (m : ℕ) : (oddFundDiscr m).natAbs = m := by
  unfold oddFundDiscr
  split_ifs <;> simp

theorem isFundamentalDiscr_oddFundDiscr {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) :
    Int.IsFundamentalDiscr (oddFundDiscr m) := by
  obtain ⟨k, rfl⟩ := hodd
  unfold oddFundDiscr
  split_ifs with h4
  · exact Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨by omega, Int.squarefree_natCast.mpr hsq⟩)
  · exact Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨by omega, (Int.squarefree_natCast.mpr hsq).neg⟩)

theorem neZero_natAbs_oddFundDiscr {m : ℕ} (hsq : Squarefree m) :
    NeZero (oddFundDiscr m).natAbs := by
  rw [natAbs_oddFundDiscr]
  exact ⟨hsq.ne_zero⟩

theorem coprime_32_oddFundDiscr {m : ℕ} (hodd : Odd m) :
    Nat.Coprime 32 (oddFundDiscr m).natAbs := by
  rw [natAbs_oddFundDiscr, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact (Nat.coprime_two_left.mpr hodd).pow_left 5

theorem coprime_64_oddFundDiscr {m : ℕ} (hodd : Odd m) :
    Nat.Coprime 64 (oddFundDiscr m).natAbs := by
  rw [natAbs_oddFundDiscr, show (64 : ℕ) = 2 ^ 6 by norm_num]
  exact (Nat.coprime_two_left.mpr hodd).pow_left 6

/-- For any odd squarefree `m`, `(chiD hD 2) ^ 2 = 1`. -/
private theorem chiD_oddFundDiscr_two_sq {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) :
    let hD := isFundamentalDiscr_oddFundDiscr hsq hodd
    chiD hD 2 * chiD hD 2 = 1 := by
  intro hD
  have hcop2 : Nat.Coprime 2 (oddFundDiscr m).natAbs := by
    rw [natAbs_oddFundDiscr]; exact Nat.coprime_two_left.mpr hodd
  let u2 : (ZMod (oddFundDiscr m).natAbs)ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu2 : (u2 : ZMod (oddFundDiscr m).natAbs) = 2 := by simp [u2]
  have h := apply_mul_self_of_isQuadratic
    (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD) u2
  simpa [chiD, hu2] using h

/-- **Atkin–Li root-number evaluation (odd `n`)**:
`χ_{D(n)}(−32) = birchStephensSign n` for every odd squarefree `n`. -/
theorem chiD_oddFundDiscr_neg_32 {n : ℕ} (hsq : Squarefree n) (hodd : Odd n) :
    chiD (isFundamentalDiscr_oddFundDiscr hsq hodd) (-((32 : ℕ) : ZMod (oddFundDiscr n).natAbs)) =
      birchStephensSign n := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have h2sq : chiD hD 2 * chiD hD 2 = 1 := chiD_oddFundDiscr_two_sq hsq hodd
  have h32 : (-((32 : ℕ) : ZMod (oddFundDiscr n).natAbs)) = (-2) * (2 * 2) * (2 * 2) := by
    push_cast; ring
  simp only [h32, map_mul, h2sq, mul_one]
  rw [chiD_neg_two]
  have hn_pos : 0 < n := squarefree_pos hsq
  obtain ⟨k, rfl⟩ := hodd
  have h8 := ZMod.χ₈_int_eq_if_mod_eight (oddFundDiscr (2 * k + 1))
  unfold oddFundDiscr at h8 ⊢
  unfold birchStephensSign
  by_cases h4 : (2 * k + 1) % 4 = 1
  · simp only [h4, ↓reduceIte] at h8 ⊢
    have hsign : ((2 * k + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    rw [hsign]
    push_cast at h8 ⊢
    rw [h8]
    split_ifs <;> first | omega | norm_num
  · simp only [h4, ↓reduceIte] at h8 ⊢
    have hsign : (-((2 * k + 1 : ℕ) : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    rw [hsign]
    push_cast at h8 ⊢
    rw [h8]
    split_ifs <;> first | omega | norm_num

/-- **Atkin–Li root-number evaluation (even `2 m`)**:
`χ_{D(m)}(−64) = birchStephensSign (2 * m)` for every odd squarefree `m`. -/
theorem chiD_oddFundDiscr_neg_64 {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) :
    chiD (isFundamentalDiscr_oddFundDiscr hsq hodd) (-((64 : ℕ) : ZMod (oddFundDiscr m).natAbs)) =
      birchStephensSign (2 * m) := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have h2sq : chiD hD 2 * chiD hD 2 = 1 := chiD_oddFundDiscr_two_sq hsq hodd
  have h64 : (-((64 : ℕ) : ZMod (oddFundDiscr m).natAbs)) =
      (-1) * (2 * 2) * (2 * 2) * (2 * 2) := by
    push_cast; ring
  simp only [h64, map_mul, h2sq, mul_one]
  simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one]
  have hm_pos : 0 < m := squarefree_pos hsq
  obtain ⟨k, rfl⟩ := hodd
  unfold oddFundDiscr birchStephensSign
  split_ifs with h4 h8
  · omega
  · have hsign : ((2 * k + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    rw [hsign]; norm_num
  · have hsign : (-((2 * k + 1 : ℕ) : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    rw [hsign]; norm_num
  · omega

/-! ## Section 2: Unconditional `¬ IsCongruentNumber 3` and BSD Rank Clause for `E₃` (`288a1`) -/

/-- `congruentCurve 3` (`y² = x³ − 9x`) is literally `TauTrack.Zeta12.curve288.baseChange ℚ`. -/
theorem congruentCurve_three_eq_curve288 :
    congruentCurve 3 = TauTrack.Zeta12.curve288.baseChange ℚ := by
  have h : congruentCurveInt 3 = TauTrack.Zeta12.curve288 := by
    ext <;> simp [congruentCurveInt]
  rw [congruentCurve, h]

/-- **Mordell–Weil rank 0 for `E₃ : y² = x³ − 9x` (`288a1`)**, from complete 2-descent
(`TauTrack.Zeta12.finrank_point_curve288`). -/
theorem finrank_point_congruentCurve_three :
    Module.finrank ℤ (congruentCurve 3).toAffine.Point = 0 := by
  rw [congruentCurve_three_eq_curve288]
  exact TauTrack.Zeta12.finrank_point_curve288

/-- **`3` is not a congruent number**, unconditionally via complete 2-descent on `E₃` and the
torsion theorem (`E₃(ℚ)_tors = E₃[2]`). -/
theorem not_isCongruentNumber_three : ¬ IsCongruentNumber 3 := by
  rw [isCongruentNumber_iff_finrank_ne_zero (by norm_num)]
  exact not_not.mpr finrank_point_congruentCurve_three

/-- **Unconditional BSD rank clause for `E₃ : y² = x³ − 9x` (`288a1`)**:
every analytic continuation `F` of `L(E₃, s)` to an open set containing `1` satisfies
`analyticOrderAt F 1 = Module.finrank ℤ E₃(ℚ) = 0`. -/
theorem analyticOrderAt_eq_finrank_congruentCurve_three ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 3).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve 3).toAffine.Point := by
  rw [finrank_point_congruentCurve_three, Nat.cast_zero,
    (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero]
  exact L_congruentCurve_three_one_ne_zero hF h₁

/-! ## Section 3: All-Squarefree Modularity (`Odd n` and `Even n = 2 m`) -/

private noncomputable def twistAF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (a : ArithmeticFunction ℤ) : ArithmeticFunction ℤ where
  toFun k := fundamentalDiscriminantChar D hD (k : ZMod D.natAbs) * a k
  map_zero' := by simp

private theorem twistAF_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (a : ArithmeticFunction ℤ) (k : ℕ) :
    twistAF hD a k = fundamentalDiscriminantChar D hD (k : ZMod D.natAbs) * a k := rfl

private theorem isMultiplicative_twistAF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {a : ArithmeticFunction ℤ} (ha : a.IsMultiplicative) :
    (twistAF hD a).IsMultiplicative := by
  refine ⟨?_, fun {x y} hxy ↦ ?_⟩
  · simp [twistAF_apply, ha.map_one]
  · simp only [twistAF_apply, Nat.cast_mul, map_mul, ha.map_mul_of_coprime hxy]
    ring

/-- Frobenius trace twist identity over `𝔽_p` (`p ≠ 2`, `p ∤ n`) for ANY odd squarefree `n`:
`a_p(E_n) = χ_{D(n)}(p) · a_p(E_1)`. -/
theorem frobeniusTrace_congruentCurveInt_odd_zmod {n p : ℕ} [hp : Fact p.Prime]
    (hsq : Squarefree n) (hodd : Odd n) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      fundamentalDiscriminantChar (oddFundDiscr n) (isFundamentalDiscr_oddFundDiscr hsq hodd)
        (p : ZMod (oddFundDiscr n).natAbs) * (curve32 (ZMod p)).frobeniusTrace := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have hn_zmod : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmap : (congruentCurveInt n).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * (n : ZMod p) ^ 2) (0 * (n : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
  have hχ_leg : fundamentalDiscriminantChar (oddFundDiscr n) hD
      (p : ZMod (oddFundDiscr n).natAbs) = legendreSym p (oddFundDiscr n) := by
    simpa using fundamentalDiscriminantCharCast_natCast_eq_legendreSym (R := ℤ) hD hp2
  have htw : ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      quadraticChar (ZMod p) (n : ZMod p) * (curve32 (ZMod p)).frobeniusTrace := by
    rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
      (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 (n : ZMod p) hn_zmod,
      ← TauTrack.Zeta12.curve32_eq_shortW p]
  rw [htw, hχ_leg]
  unfold oddFundDiscr
  split_ifs with h4
  · rw [legendreSym]; simp
  · calc quadraticChar (ZMod p) (n : ZMod p) * (curve32 (ZMod p)).frobeniusTrace
        = quadraticChar (ZMod p) (n : ZMod p) *
            (quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace) := by
            rw [TauTrack.Zeta12.quadraticChar_neg_one_mul_frobeniusTrace_curve32 p]
      _ = quadraticChar (ZMod p) ((n : ZMod p) * (-1)) * (curve32 (ZMod p)).frobeniusTrace := by
            rw [← mul_assoc, ← map_mul]
      _ = legendreSym p (-(n : ℤ)) * (curve32 (ZMod p)).frobeniusTrace := by
            rw [legendreSym]; congr 2; push_cast; ring

/-- **All-`k` integer `LFunction` match for ALL odd squarefree `n`**:
`(congruentCurve n).LFunction k = χ_{D(n)}(k) · E32Q.LFunction k`. -/
theorem congruentCurve_LFunction_eq_odd {n : ℕ} (hsq : Squarefree n) (hodd : Odd n) (k : ℕ) :
    (congruentCurve n).LFunction k =
      fundamentalDiscriminantChar (oddFundDiscr n) (isFundamentalDiscr_oddFundDiscr hsq hodd)
        (k : ZMod (oddFundDiscr n).natAbs) * E32Q.LFunction k := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have key : (congruentCurve n).LFunction = twistAF hD E32Q.LFunction := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve n).isMultiplicative_LFunction
      _ (isMultiplicative_twistAF hD E32Q.isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
          (isMultiplicative_twistAF hD E32Q.isMultiplicative_LFunction).map_one]
      | succ e =>
        have hΔ2 : (2 : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]; exact ⟨32 * (n : ℤ) ^ 6, by ring⟩
        have hc₄2 : (2 : ℤ) ∣ (congruentCurveInt n).c₄ := by
          rw [c₄_congruentCurveInt]; exact ⟨24 * (n : ℤ) ^ 2, by ring⟩
        have h12_2 : ¬ (2 : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          rintro ⟨q, hq⟩
          have hn6_Z : (2 : ℤ) ∣ (n : ℤ) ^ 6 := ⟨32 * q, by linarith⟩
          have hn6 : 2 ∣ n ^ 6 := by exact_mod_cast hn6_Z
          have h2n : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow hn6
          obtain ⟨r, rfl⟩ := hodd
          omega
        rw [congruentCurve,
          LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) 2 Nat.prime_two
            hΔ2 hc₄2 h12_2 e,
          twistAF_apply, LFunction_E32Q_two_pow e, mul_zero]
    · by_cases hpn : p ∣ n
      · cases i with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistAF hD E32Q.isMultiplicative_LFunction).map_one]
        | succ e =>
          have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
          have hΔp : (p : ℤ) ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 64
          have hc₄p : (p : ℤ) ∣ (congruentCurveInt n).c₄ := by
            rw [c₄_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 48
          have h12_p : ¬ (p : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            intro hdvd
            have hdvd_nat : p ^ 12 ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
            have hcop64 : Nat.Coprime (p ^ 12) 64 := by
              rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
              exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left 12).pow_right 6
            have hp12_n6 : (p ^ 2) ^ 6 ∣ n ^ 6 := by
              rw [show (p ^ 2) ^ 6 = p ^ 12 by ring]
              exact hcop64.dvd_of_dvd_mul_left hdvd_nat
            have hp2_n : p * p ∣ n := by
              rw [← sq]; exact (Nat.pow_dvd_pow_iff (by norm_num : 6 ≠ 0)).mp hp12_n6
            exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2_n))
          have hnonunit : ¬ IsUnit ((p ^ (e + 1) : ℕ) : ZMod (oddFundDiscr n).natAbs) := by
            rw [ZMod.isUnit_iff_coprime, natAbs_oddFundDiscr]
            intro hcop
            exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero e)) hpn)
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) p hp
              hΔp hc₄p h12_p e,
            twistAF_apply, MulChar.map_nonunit _ hnonunit, zero_mul]
      · have hnot_dvd_Δ : ¬ (p : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
          rcases hp.dvd_mul.mp hdvd_nat with hp64 | hpn6
          · rw [show (64 : ℕ) = 2 ^ 6 by norm_num] at hp64
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp64))
          · exact hpn (hp.dvd_of_dvd_pow hpn6)
        set χ := fundamentalDiscriminantChar (oddFundDiscr n) hD
        have hχp_sq : χ (p : ZMod (oddFundDiscr n).natAbs) ^ 2 = 1 := by
          have hχ_leg : χ (p : ZMod (oddFundDiscr n).natAbs) = legendreSym p (oddFundDiscr n) := by
            simpa [χ] using fundamentalDiscriminantCharCast_natCast_eq_legendreSym (R := ℤ) hD hp2
          rw [hχ_leg]
          refine legendreSym.sq_one p ?_
          intro h0
          have h0' : (n : ZMod p) = 0 := by
            unfold oddFundDiscr at h0
            split_ifs at h0
            · simpa using h0
            · exact neg_eq_zero.mp (by simpa using h0)
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h0')
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistAF hD E32Q.isMultiplicative_LFunction).map_one]
        | one =>
          rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt n) p
            hnot_dvd_Δ, frobeniusTrace_congruentCurveInt_odd_zmod hsq hodd hp2 hpn,
            twistAF_apply, LFunction_E32Q_prime p hp2]
        | more e ih0 ih1 =>
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt n) p hnot_dvd_Δ e]
          change _ * (congruentCurve n).LFunction (p ^ (e + 1)) -
            (p : ℤ) * (congruentCurve n).LFunction (p ^ e) = _
          rw [ih0, ih1, frobeniusTrace_congruentCurveInt_odd_zmod hsq hodd hp2 hpn,
            twistAF_apply, twistAF_apply, twistAF_apply, LFunction_E32Q_prime_pow_add_two p hp2 e]
          simp only [Nat.cast_pow, map_pow]
          set c : ℤ := χ (p : ZMod (oddFundDiscr n).natAbs)
          set ap : ℤ := (curve32 (ZMod p)).frobeniusTrace
          calc (c * ap) * (c ^ (e + 1) * E32Q.LFunction (p ^ (e + 1))) -
                (p : ℤ) * (c ^ e * E32Q.LFunction (p ^ e))
              = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                1 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by ring
            _ = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                c ^ 2 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by rw [hχp_sq]
            _ = c ^ (e + 2) *
                (ap * E32Q.LFunction (p ^ (e + 1)) - (p : ℤ) * E32Q.LFunction (p ^ e)) := by ring
  rw [key, twistAF_apply]

/-- **All-`k` Modularity for ALL odd squarefree `n`**:
`[q^k] (f₃₂ ⊗ χ_{D(n)}) = (congruentCurve n).LFunction k`. -/
theorem qExpansion_twist_eta32_eq_congruentCurve_odd {n : ℕ} (hsq : Squarefree n) (hodd : Odd n)
    [NeZero (oddFundDiscr n).natAbs] (k : ℕ) :
    (qExpansion 1 (twistCuspForm 32 eta32FormGamma0
      (chiD (isFundamentalDiscr_oddFundDiscr hsq hodd)))).coeff k =
      ((congruentCurve n).LFunction k : ℂ) := by
  rw [qExpansion_twistCuspForm_coeff, qExpansion_eta32FormGamma0_coeff, ← modularity_32a k,
    congruentCurve_LFunction_eq_odd hsq hodd k, Int.cast_mul, chiD,
    fundamentalDiscriminantCharCast_apply]

/-- Frobenius trace twist identity over `𝔽_p` (`p ≠ 2`, `p ∤ m`) for ANY even squarefree `2 m`:
`a_p(E_{2m}) = χ_{D(m)}(p) · a_p(E_2)`. -/
theorem frobeniusTrace_congruentCurveInt_even_zmod {m p : ℕ} [hp : Fact p.Prime]
    (hsq : Squarefree m) (hodd : Odd m) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) :
    ((congruentCurveInt (2 * m)).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      fundamentalDiscriminantChar (oddFundDiscr m) (isFundamentalDiscr_oddFundDiscr hsq hodd)
        (p : ZMod (oddFundDiscr m).natAbs) *
      ((congruentCurveInt 2).map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have h2m_zmod : ((2 * m : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases hp.out.dvd_mul.mp h with h2 | hm
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2)
    · exact hpm hm
  have hmap : (congruentCurveInt (2 * m)).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * ((2 * m : ℕ) : ZMod p) ^ 2)
        (0 * ((2 * m : ℕ) : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
  have hχ_leg : fundamentalDiscriminantChar (oddFundDiscr m) hD
      (p : ZMod (oddFundDiscr m).natAbs) = legendreSym p (oddFundDiscr m) := by
    simpa using fundamentalDiscriminantCharCast_natCast_eq_legendreSym (R := ℤ) hD hp2
  have h2m_tw : ((congruentCurveInt (2 * m)).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      quadraticChar (ZMod p) (2 : ZMod p) *
        (quadraticChar (ZMod p) (m : ZMod p) * (curve32 (ZMod p)).frobeniusTrace) := by
    rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
      (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 ((2 * m : ℕ) : ZMod p) h2m_zmod,
      ← TauTrack.Zeta12.curve32_eq_shortW p, Nat.cast_mul, Nat.cast_ofNat, map_mul, mul_assoc]
  have h2_tw : ((congruentCurveInt 2).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      quadraticChar (ZMod p) (2 : ZMod p) * (curve32 (ZMod p)).frobeniusTrace := by
    rw [frobeniusTrace_congruentCurveInt_two hp2]
    have hleg : quadraticChar (ZMod p) 2 = ZMod.χ₈ (p : ZMod 8) := by
      have h1 : legendreSym p 2 = quadraticChar (ZMod p) 2 := by simp [legendreSym]
      rw [← h1, legendreSym.at_two hp2]
    rw [hleg]
  rw [h2m_tw, h2_tw, hχ_leg]
  unfold oddFundDiscr
  split_ifs with h4
  · rw [legendreSym]; simp only [Int.cast_natCast]; ring
  · calc quadraticChar (ZMod p) 2 *
            (quadraticChar (ZMod p) (m : ZMod p) * (curve32 (ZMod p)).frobeniusTrace)
        = quadraticChar (ZMod p) 2 *
            (quadraticChar (ZMod p) (m : ZMod p) *
              (quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace)) := by
            rw [TauTrack.Zeta12.quadraticChar_neg_one_mul_frobeniusTrace_curve32 p]
      _ = quadraticChar (ZMod p) ((m : ZMod p) * (-1)) *
            (quadraticChar (ZMod p) 2 * (curve32 (ZMod p)).frobeniusTrace) := by
            rw [map_mul]; ring
      _ = legendreSym p (-(m : ℤ)) *
            (quadraticChar (ZMod p) 2 * (curve32 (ZMod p)).frobeniusTrace) := by
            rw [legendreSym]; congr 2; push_cast; ring

/-- **All-`k` integer `LFunction` match for ALL even squarefree `2 m` (`m` odd squarefree)**:
`(congruentCurve (2 * m)).LFunction k = χ_{D(m)}(k) · (congruentCurve 2).LFunction k`. -/
theorem congruentCurve_LFunction_eq_even {m : ℕ} (hsq : Squarefree m) (hodd : Odd m) (k : ℕ) :
    (congruentCurve (2 * m)).LFunction k =
      fundamentalDiscriminantChar (oddFundDiscr m) (isFundamentalDiscr_oddFundDiscr hsq hodd)
        (k : ZMod (oddFundDiscr m).natAbs) * (congruentCurve 2).LFunction k := by
  set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
  have key : (congruentCurve (2 * m)).LFunction = twistAF hD (congruentCurve 2).LFunction := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve (2 * m)).isMultiplicative_LFunction
      _ (isMultiplicative_twistAF hD (congruentCurve 2).isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve (2 * m)).isMultiplicative_LFunction.map_one,
          (isMultiplicative_twistAF hD (congruentCurve 2).isMultiplicative_LFunction).map_one]
      | succ e =>
        have h2m := LFunction_congruentCurve_even_two_pow hodd e
        have h21 := LFunction_congruentCurve_even_two_pow odd_one e
        rw [mul_one] at h21
        rw [h2m, twistAF_apply, h21, mul_zero]
    · by_cases hpm : p ∣ m
      · cases i with
        | zero =>
          rw [pow_zero, (congruentCurve (2 * m)).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistAF hD (congruentCurve 2).isMultiplicative_LFunction).map_one]
        | succ e =>
          have hpmZ : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
          have h2mZ : (p : ℤ) ∣ ((2 * m : ℕ) : ℤ) := by
            push_cast; exact dvd_mul_of_dvd_right hpmZ 2
          have hΔp : (p : ℤ) ∣ (congruentCurveInt (2 * m)).Δ := by
            rw [Δ_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow h2mZ (by norm_num)) 64
          have hc₄p : (p : ℤ) ∣ (congruentCurveInt (2 * m)).c₄ := by
            rw [c₄_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow h2mZ (by norm_num)) 48
          have h12_p : ¬ (p : ℤ) ^ 12 ∣ (congruentCurveInt (2 * m)).Δ := by
            rw [Δ_congruentCurveInt]
            intro hdvd
            have hdvd_nat : p ^ 12 ∣ 2 ^ 12 * m ^ 6 := by
              have : (p : ℤ) ^ 12 ∣ ((2 ^ 12 * m ^ 6 : ℕ) : ℤ) := by
                convert hdvd using 1; push_cast; ring
              exact_mod_cast this
            have hcop2 : Nat.Coprime (p ^ 12) (2 ^ 12) :=
              ((hp.coprime_iff_not_dvd.mpr fun h ↦
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left 12).pow_right 12
            have hp12_m6 : (p ^ 2) ^ 6 ∣ m ^ 6 := by
              rw [show (p ^ 2) ^ 6 = p ^ 12 by ring]
              exact hcop2.dvd_of_dvd_mul_left hdvd_nat
            have hp2_m : p * p ∣ m := by
              rw [← sq]; exact (Nat.pow_dvd_pow_iff (by norm_num : 6 ≠ 0)).mp hp12_m6
            exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2_m))
          have hnonunit : ¬ IsUnit ((p ^ (e + 1) : ℕ) : ZMod (oddFundDiscr m).natAbs) := by
            rw [ZMod.isUnit_iff_coprime, natAbs_oddFundDiscr]
            intro hcop
            exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero e)) hpm)
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt (2 * m)) p hp
              hΔp hc₄p h12_p e,
            twistAF_apply, MulChar.map_nonunit _ hnonunit, zero_mul]
      · have hnot_dvd_Δ2m : ¬ (p : ℤ) ∣ (congruentCurveInt (2 * m)).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 2 ^ 12 * m ^ 6 := by
            have : (p : ℤ) ∣ ((2 ^ 12 * m ^ 6 : ℕ) : ℤ) := by
              convert hdvd using 1; push_cast; ring
            exact_mod_cast this
          rcases hp.dvd_mul.mp hdvd_nat with hp212 | hpm6
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp212))
          · exact hpm (hp.dvd_of_dvd_pow hpm6)
        have hnot_dvd_Δ2 : ¬ (p : ℤ) ∣ (congruentCurveInt 2).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 2 ^ 12 := by
            have : (p : ℤ) ∣ ((2 ^ 12 : ℕ) : ℤ) := by
              convert hdvd using 1; norm_num
            exact_mod_cast this
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd_nat))
        set χ := fundamentalDiscriminantChar (oddFundDiscr m) hD
        have hχp_sq : χ (p : ZMod (oddFundDiscr m).natAbs) ^ 2 = 1 := by
          have hχ_leg : χ (p : ZMod (oddFundDiscr m).natAbs) = legendreSym p (oddFundDiscr m) := by
            simpa [χ] using fundamentalDiscriminantCharCast_natCast_eq_legendreSym (R := ℤ) hD hp2
          rw [hχ_leg]
          refine legendreSym.sq_one p ?_
          intro h0
          have h0' : (m : ZMod p) = 0 := by
            unfold oddFundDiscr at h0
            split_ifs at h0
            · simpa using h0
            · exact neg_eq_zero.mp (by simpa using h0)
          exact hpm ((ZMod.natCast_eq_zero_iff m p).mp h0')
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero, (congruentCurve (2 * m)).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistAF hD (congruentCurve 2).isMultiplicative_LFunction).map_one]
        | one =>
          rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt (2 * m)) p
            hnot_dvd_Δ2m, frobeniusTrace_congruentCurveInt_even_zmod hsq hodd hp2 hpm,
            twistAF_apply, LFunction_baseChange_prime (congruentCurveInt 2) p hnot_dvd_Δ2]
        | more e ih0 ih1 =>
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt (2 * m)) p hnot_dvd_Δ2m e]
          change _ * (congruentCurve (2 * m)).LFunction (p ^ (e + 1)) -
            (p : ℤ) * (congruentCurve (2 * m)).LFunction (p ^ e) = _
          rw [ih0, ih1, frobeniusTrace_congruentCurveInt_even_zmod hsq hodd hp2 hpm,
            twistAF_apply, twistAF_apply, twistAF_apply, congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt 2) p hnot_dvd_Δ2 e]
          simp only [Nat.cast_pow, map_pow]
          set c : ℤ := χ (p : ZMod (oddFundDiscr m).natAbs)
          set ap : ℤ := ((congruentCurveInt 2).map (Int.castRingHom (ZMod p))).frobeniusTrace
          set L2 : ArithmeticFunction ℤ := ((congruentCurveInt 2).baseChange ℚ).LFunction
          calc (c * ap) * (c ^ (e + 1) * L2 (p ^ (e + 1))) -
                (p : ℤ) * (c ^ e * L2 (p ^ e))
              = c ^ (e + 2) * (ap * L2 (p ^ (e + 1))) -
                1 * (c ^ e * ((p : ℤ) * L2 (p ^ e))) := by ring
            _ = c ^ (e + 2) * (ap * L2 (p ^ (e + 1))) -
                c ^ 2 * (c ^ e * ((p : ℤ) * L2 (p ^ e))) := by rw [hχp_sq]
            _ = c ^ (e + 2) *
                (ap * L2 (p ^ (e + 1)) - (p : ℤ) * L2 (p ^ e)) := by ring
  rw [key, twistAF_apply]

/-- **All-`k` Modularity for ALL even squarefree `2 m` (`m` odd squarefree)**:
`[q^k] (f₆₄ ⊗ χ_{D(m)}) = (congruentCurve (2 * m)).LFunction k`. -/
theorem qExpansion_twist_eta64_eq_congruentCurve_even {m : ℕ} (hsq : Squarefree m) (hodd : Odd m)
    [NeZero (oddFundDiscr m).natAbs] (k : ℕ) :
    (qExpansion 1 (twistCuspForm 64 eta64FormGamma0
      (chiD (isFundamentalDiscr_oddFundDiscr hsq hodd)))).coeff k =
      ((congruentCurve (2 * m)).LFunction k : ℂ) := by
  rw [qExpansion_twistCuspForm_coeff, ← modularity_congruentCurve_two k,
    congruentCurve_LFunction_eq_even hsq hodd k, Int.cast_mul, chiD,
    fundamentalDiscriminantCharCast_apply]

/-! ## Section 4: Reflection Symmetry, Completed `L`-Function, and Birch–Stephens (1966) -/

/-- A cusp form on `Γ₁(M)` with real width-1 `q`-expansion coefficients is real on the positive
imaginary axis. -/
private theorem conj_cuspForm_ofComplex_I_mul {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hreal : ∀ k : ℕ, conj ((qExpansion 1 g).coeff k) = (qExpansion 1 g).coeff k)
    {t : ℝ} (ht : 0 < t) :
    conj (g (ofComplex (I * t))) = g (ofComplex (I * t)) := by
  have hh : (0 : ℝ) < (1 : ℝ) := zero_lt_one
  have hΓ : (1 : ℝ) ∈ ((Gamma1 M).map (mapGL ℝ)).strictPeriods := by
    have h0 := ((Gamma1 M).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h0
  have hsum := ModularForm.hasSum_qExpansion g hh hΓ (ofComplex (I * t))
  have hq : Function.Periodic.qParam (1 : ℝ) (ofComplex (I * t) : ℂ) =
      ((Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos (by simpa using ht), ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hconj_sum :
      HasSum (fun k ↦ conj ((qExpansion 1 g).coeff k *
          Function.Periodic.qParam (1 : ℝ) (ofComplex (I * t) : ℂ) ^ k))
        (conj (g (ofComplex (I * t)))) :=
    hsum.map (starRingEnd ℂ) continuous_conj
  have hterm : (fun k ↦ conj ((qExpansion 1 g).coeff k *
        Function.Periodic.qParam (1 : ℝ) (ofComplex (I * t) : ℂ) ^ k)) =
      (fun k ↦ (qExpansion 1 g).coeff k *
        Function.Periodic.qParam (1 : ℝ) (ofComplex (I * t) : ℂ) ^ k) := by
    funext k
    rw [map_mul, map_pow, hreal k, hq, conj_ofReal]
  rw [hterm] at hconj_sum
  exact hconj_sum.unique hsum

/-- Reflection symmetry `Λ_M(s̄) = conj (Λ_M s)` for a cusp form on `Γ₁(M)` with real
`q`-expansion coefficients. -/
private theorem frickeCompletedL_conj {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hreal : ∀ k : ℕ, conj ((qExpansion 1 g).coeff k) = (qExpansion 1 g).coeff k)
    (s : ℂ) :
    CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) (conj s) =
      conj (CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) s) := by
  have hΛ : ModularForm.Λ AtkinLiTwist.two_pos g (conj s) =
      conj (ModularForm.Λ AtkinLiTwist.two_pos g s) := by
    rw [CuspForm.Λ_eq_mellin, mellin, mellin, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have harg : (t : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg ht.le]
      exact Real.pi_pos.ne
    rw [smul_eq_mul, smul_eq_mul, map_mul, conj_cuspForm_ofComplex_I_mul g hreal ht]
    congr 1
    have h := Complex.cpow_conj (t : ℂ) (s - 1) harg
    rw [conj_ofReal, map_sub, map_one] at h
    exact h
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ g _ AtkinLiTwist.two_pos,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ g _ AtkinLiTwist.two_pos,
    map_mul, hΛ]
  congr 1
  have hargM : ((M : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg M)]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj ((M : ℝ) : ℂ) (s / 2) hargM
  rw [conj_ofReal, map_div₀, map_ofNat] at h
  have hMcoe : ((M.toPNat (NeZero.pos M) : ℕ) : ℂ) = ((M : ℝ) : ℂ) := by
    change (M : ℂ) = ((M : ℝ) : ℂ)
    norm_cast
  rw [hMcoe]
  exact h

/-- Exact Gamma-factor identity: away from non-positive integers `s ≠ 0, −1, −2, …`,
`frickeCompletedL g M s = M^{s/2} (2π)^{-s} Γ(s) L(g, s)`. -/
private theorem frickeCompletedL_eq_gamma_mul_L {M : ℕ} [NeZero M]
    (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) s =
      (M : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        ModularForm.L AtkinLiTwist.two_pos g s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi]
    exact Complex.exp_ne_zero _
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ g _ AtkinLiTwist.two_pos,
    ModularForm.L_apply_of_ne_zero AtkinLiTwist.two_pos g hs0,
    Complex.Gammaℂ_def]
  change (M : ℂ) ^ (s / 2) * ModularForm.Λ AtkinLiTwist.two_pos g s = _
  field_simp [hΓ, hpow]

/-- Package a modular cusp form `g` on `Γ₁(M)` whose `q`-expansion matches `(congruentCurve n).LFunction`
and whose `frickeCompletedL` satisfies the sign-`ε` functional equation into the unified analytic
continuation theorem. -/
private theorem birchStephens_continuation_of_cuspForm {n M : ℕ} [NeZero M]
    (hM : M = congruentConductor n) (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hcoeff : ∀ k : ℕ, (qExpansion 1 g).coeff k = ((congruentCurve n).LFunction k : ℂ))
    (hfe : ∀ s : ℂ,
      CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) (2 - s) =
        birchStephensSign n * CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) s) :
    ∃ F Λ : ℂ → ℂ,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ ∧
      Differentiable ℂ F ∧
      (∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, (∀ k : ℕ, s ≠ -(k : ℂ)) →
        Λ s = (congruentConductor n : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          Complex.Gamma s * F s) ∧
      (∀ s : ℂ, Λ (2 - s) = birchStephensSign n * Λ s) ∧
      (∀ s : ℂ, Λ (conj s) = conj (Λ s)) ∧
      analyticOrderAt F 1 ≠ ⊤ := by
  let F : ℂ → ℂ := ModularForm.L AtkinLiTwist.two_pos g
  let Λ : ℂ → ℂ := CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M))
  have hF_diff : Differentiable ℂ F := CuspForm.differentiable_L AtkinLiTwist.two_pos g
  have hF_eq : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s := by
    intro s hs
    have hL := CuspForm.LSeries_qExpansion_coeff_eq AtkinLiTwist.two_pos g (s := s)
      (by norm_num; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
    have hL' : F s = LSeries (fun k ↦ (qExpansion 1 g).coeff k) s := by
      simpa [F] using hL.symm
    rw [hL', WeierstrassCurve.LSeries]
    congr 1
    funext k
    exact hcoeff k
  have hF_cont : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ := by
    have h := CuspForm.hasEntireExtension_qExpansion_coeff g
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
    have ha : (fun k ↦ (qExpansion 1 g).coeff k) = ((↑) ∘ (congruentCurve n).LFunction : ℕ → ℂ) := by
      funext k; exact hcoeff k
    rw [ha] at h
    obtain ⟨G, hG⟩ := h.exists_isContinuationOn_univ
    have hGF : Set.EqOn G F Set.univ :=
      TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hG hF_diff (c := 2)
        fun {s} hs ↦ hF_eq s hs
    have heq : G = F := funext fun z ↦ hGF (Set.mem_univ z)
    rwa [heq] at hG
  have hreal : ∀ k : ℕ, conj ((qExpansion 1 g).coeff k) = (qExpansion 1 g).coeff k := fun k ↦ by
    rw [hcoeff k, map_intCast]
  have hcoeff1 : (qExpansion ((Gamma1 M).map (mapGL ℝ)).strictWidthInfty g).coeff 1 ≠ 0 := by
    rw [CongruenceSubgroup.strictWidthInfty_Gamma1, hcoeff 1,
      (congruentCurve n).isMultiplicative_LFunction.map_one]
    norm_num
  refine ⟨F, Λ, hF_cont, hF_diff, hF_eq,
    CuspForm.differentiable_frickeCompletedL g _,
    fun s hs ↦ ?_, hfe, fun s ↦ frickeCompletedL_conj g hreal s,
    CuspForm.analyticOrderAt_L_ne_top_of_qExpansion_coeff_ne_zero g AtkinLiTwist.two_pos 1 hcoeff1⟩
  subst hM
  exact frickeCompletedL_eq_gamma_mul_L g hs

/-- **Birch–Stephens (1966) Functional Equation for ALL Squarefree `n`**:
for every squarefree `n ≥ 1`, `(congruentCurve n).LSeries` extends to an entire function `F`
(not identically zero near `s = 1`, that is `analyticOrderAt F 1 ≠ ⊤`) whose completion `Λ(s) = N^{s/2} (2π)^{-s} Γ(s) F(s)` at
conductor `N = congruentConductor n` (`32 n²` for odd `n`, `16 n²` for even `n`) is entire,
satisfies `Λ(2 − s) = birchStephensSign n · Λ(s)` and `Λ(s̄) = conj (Λ s)` for all `s ∈ ℂ`. -/
theorem exists_birchStephens_continuation {n : ℕ} (hsq : Squarefree n) :
    ∃ F Λ : ℂ → ℂ,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ ∧
      Differentiable ℂ F ∧
      (∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, (∀ k : ℕ, s ≠ -(k : ℂ)) →
        Λ s = (congruentConductor n : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          Complex.Gamma s * F s) ∧
      (∀ s : ℂ, Λ (2 - s) = birchStephensSign n * Λ s) ∧
      (∀ s : ℂ, Λ (conj s) = conj (Λ s)) ∧
      analyticOrderAt F 1 ≠ ⊤ := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · -- Even squarefree `n = 2 * m`: `m` is odd and squarefree.
    have hm_eq : m + m = 2 * m := by ring
    rw [hm_eq] at hsq ⊢
    have hsq_m : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m 2)
    have hodd_m : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | h
      · exfalso
        have h4 : 2 * 2 ∣ 2 * (r + r) := ⟨r, by ring⟩
        exact absurd (Nat.isUnit_iff.mp (hsq 2 h4)) (by norm_num)
      · exact h
    have : NeZero (oddFundDiscr m).natAbs := neZero_natAbs_oddFundDiscr hsq_m
    set hD := isFundamentalDiscr_oddFundDiscr hsq_m hodd_m
    have hM : 64 * (oddFundDiscr m).natAbs ^ 2 = congruentConductor (2 * m) := by
      rw [natAbs_oddFundDiscr, congruentConductor, ite_eq_right (by omega)]
      ring
    refine birchStephens_continuation_of_cuspForm hM
      (twistCuspForm 64 eta64FormGamma0 (chiD hD))
      (qExpansion_twist_eta64_eq_congruentCurve_even hsq_m hodd_m) ?_
    intro s
    have hfr := twistCuspForm_frickeCompletedL_eq 64 eta64FormGamma0
      (ε := 1) (by simpa using eta64FormGamma0_fricke)
      (isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) hD)
      (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD)
      (coprime_64_oddFundDiscr hodd_m) s
    rw [one_mul, chiD_oddFundDiscr_neg_64 hsq_m hodd_m] at hfr
    exact hfr
  · -- Odd squarefree `n`.
    have : NeZero (oddFundDiscr n).natAbs := neZero_natAbs_oddFundDiscr hsq
    set hD := isFundamentalDiscr_oddFundDiscr hsq hodd
    have hn2 : n % 2 = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
    have hM : 32 * (oddFundDiscr n).natAbs ^ 2 = congruentConductor n := by
      rw [natAbs_oddFundDiscr, congruentConductor, ite_eq_left hn2]
    refine birchStephens_continuation_of_cuspForm hM
      (twistCuspForm 32 eta32FormGamma0 (chiD hD))
      (qExpansion_twist_eta32_eq_congruentCurve_odd hsq hodd) ?_
    intro s
    have hfr := twistCuspForm_frickeCompletedL_eq 32 eta32FormGamma0
      (ε := 1) (by simpa using eta32FormGamma0_fricke)
      (isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) hD)
      (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD)
      (coprime_32_oddFundDiscr hodd) s
    rw [one_mul, chiD_oddFundDiscr_neg_32 hsq hodd] at hfr
    exact hfr

/-- Uniqueness of entire analytic continuation of `(congruentCurve n).LSeries`. -/
theorem eq_of_entire_congruentCurve {n : ℕ} {F₁ F₂ : ℂ → ℂ}
    (h1d : Differentiable ℂ F₁) (h1e : ∀ s : ℂ, 2 < s.re → F₁ s = (congruentCurve n).LSeries s)
    (h2d : Differentiable ℂ F₂) (h2e : ∀ s : ℂ, 2 < s.re → F₂ s = (congruentCurve n).LSeries s) :
    F₁ = F₂ := by
  have ha₁ : AnalyticOnNhd ℂ F₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h1d
  have ha₂ : AnalyticOnNhd ℂ F₂ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h2d
  have hev : F₁ =ᶠ[𝓝 (3 : ℂ)] F₂ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | (2 : ℝ) < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num),
        fun z hz ↦ (h1e z hz).trans (h2e z hz).symm⟩
  funext z
  exact ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ isPreconnected_univ
    (Set.mem_univ (3 : ℂ)) hev (Set.mem_univ z)

/-- Every squarefree `n` admits an `LSeries.IsContinuationOn` on `Set.univ`. -/
theorem exists_isContinuationOn_univ_congruentCurve_all {n : ℕ} (hsq : Squarefree n) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ := by
  obtain ⟨F, _, hcont, _⟩ := exists_birchStephens_continuation hsq
  exact ⟨F, hcont⟩

/-! ## Section 5: Unconditional Analytic Rank Parity, Central Vanishing, and BSD Consequences -/

/-- Generic analytic rank parity from a functional equation `Λ(2 − s) = ε Λ(s)` around `s = 1`:
if `Λ` is analytic at `1` with finite order `r = analyticOrderNatAt Λ 1`, then `(-1)^r = ε`. -/
theorem neg_one_pow_analyticOrderNatAt_eq_of_functional_equation {Λ : ℂ → ℂ} {ε : ℂ}
    (hΛ : AnalyticAt ℂ Λ 1) (hne : analyticOrderAt Λ 1 ≠ ⊤)
    (hfe : ∀ s : ℂ, Λ (2 - s) = ε * Λ s) :
    (-1 : ℂ) ^ analyticOrderNatAt Λ 1 = ε := by
  set r : ℕ := analyticOrderNatAt Λ 1
  have hr : analyticOrderAt Λ 1 = (r : ℕ∞) := (Nat.cast_analyticOrderNatAt hne).symm
  obtain ⟨g, hg, hg1, hfg⟩ := hΛ.analyticOrderAt_eq_natCast.mp hr
  have hcont_sub : Continuous (fun z : ℂ ↦ 2 - z) := continuous_const.sub continuous_id
  have htend : Tendsto (fun z : ℂ ↦ 2 - z) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have := hcont_sub.continuousAt (x := (1 : ℂ))
    simpa [ContinuousAt, show (2 : ℂ) - 1 = 1 by norm_num] using this
  have hfg2 : ∀ᶠ z in 𝓝 (1 : ℂ), Λ (2 - z) = ((2 - z) - 1) ^ r * g (2 - z) := by
    filter_upwards [htend.eventually hfg] with z hz
    simpa [smul_eq_mul] using hz
  have heq_nhds : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ r * g (2 - z) = ε * g z := by
    have hmem : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ 1 := eventually_nhdsWithin_of_forall fun _ hz ↦ hz
    filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hfg2, hmem] with z hz1 hz2 hne1
    have hpow_ne : (z - 1) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hne1)
    have hsub : (2 - z) - 1 = (-1 : ℂ) * (z - 1) := by ring
    have h1 : (z - 1) ^ r * ((-1 : ℂ) ^ r * g (2 - z)) = (z - 1) ^ r * (ε * g z) := by
      calc (z - 1) ^ r * ((-1 : ℂ) ^ r * g (2 - z))
          = ((-1 : ℂ) * (z - 1)) ^ r * g (2 - z) := by rw [mul_pow]; ring
        _ = Λ (2 - z) := by rw [← hsub, hz2]
        _ = ε * Λ z := hfe z
        _ = (z - 1) ^ r * (ε * g z) := by rw [hz1, smul_eq_mul]; ring
    exact mul_left_cancel₀ hpow_ne h1
  have hlim_l : Tendsto (fun z : ℂ ↦ (-1 : ℂ) ^ r * g (2 - z)) (𝓝[≠] (1 : ℂ))
      (𝓝 ((-1 : ℂ) ^ r * g 1)) :=
    (hg.continuousAt.tendsto.comp (htend.mono_left nhdsWithin_le_nhds)).const_mul _
  have hlim_r : Tendsto (fun z : ℂ ↦ ε * g z) (𝓝[≠] (1 : ℂ)) (𝓝 (ε * g 1)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have hlim_eq : (-1 : ℂ) ^ r * g 1 = ε * g 1 :=
    tendsto_nhds_unique (hlim_l.congr' heq_nhds) hlim_r
  exact mul_right_cancel₀ hg1 hlim_eq

/-- The Archimedean-and-conductor factor `N^{s/2} (2π)^{-s} Γ(s)` is analytic and nonzero at `s = 1`,
so `analyticOrderAt Λ 1 = analyticOrderAt F 1`. -/
private theorem analyticOrderAt_completed_eq {N : ℕ} (hN : 0 < N) {F Λ : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hrel : ∀ s : ℂ, (∀ k : ℕ, s ≠ -(k : ℂ)) →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * F s) :
    analyticOrderAt Λ 1 = analyticOrderAt F 1 := by
  let Φ : ℂ → ℂ := fun s ↦ (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hU_open : IsOpen {s : ℂ | (0 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re} := by simp
  have hΦ_diff : DifferentiableOn ℂ Φ {s : ℂ | (0 : ℝ) < s.re} := by
    intro s hs
    have hs_nat : ∀ k : ℕ, s ≠ -(k : ℂ) := by
      intro k hk
      have hre : s.re = -(k : ℝ) := by rw [hk]; simp
      have : (0 : ℝ) < -(k : ℝ) := hre ▸ hs
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ (z / 2)) s :=
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hN0)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl h2pi0)
    have hd3 : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hs_nat
    exact ((hd1.mul hd2).mul hd3).differentiableWithinAt
  have hΦ_ana : AnalyticAt ℂ Φ 1 := hΦ_diff.analyticAt (hU_open.mem_nhds h1U)
  have hF_ana : AnalyticAt ℂ F 1 := hF.analyticAt 1
  have hΦ1 : Φ 1 ≠ 0 := by
    dsimp only [Φ]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (by rw [Complex.Gamma_one]; exact one_ne_zero)
    · rw [Complex.cpow_def_of_ne_zero hN0]; exact Complex.exp_ne_zero _
    · rw [Complex.cpow_def_of_ne_zero h2pi0]; exact Complex.exp_ne_zero _
  have hev : Λ =ᶠ[𝓝 (1 : ℂ)] Φ * F := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | (0 : ℝ) < s.re}, hU_open.mem_nhds h1U,
      fun s hs ↦ hrel s fun k hk ↦ ?_⟩
    have hre : s.re = -(k : ℝ) := by rw [hk]; simp
    have : (0 : ℝ) < -(k : ℝ) := hre ▸ hs
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hΦ_ana hF_ana,
    analyticOrderAt_eq_zero.mpr (Or.inr hΦ1), zero_add]

/-- **Unconditional Birch–Stephens Analytic Rank Parity for ALL Squarefree `n`**:
for every squarefree `n` and every entire continuation `F` of `(congruentCurve n).LSeries`,
`analyticOrderAt F 1` is finite and `(-1 : ℂ) ^ analyticOrderNatAt F 1 = birchStephensSign n`. -/
theorem analyticOrderAt_congruentCurve_parity {n : ℕ} (hsq : Squarefree n)
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFe : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) :
    analyticOrderAt F 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ analyticOrderNatAt F 1 = birchStephensSign n := by
  obtain ⟨F₀, Λ, _, hF₀d, hF₀e, hΛd, hrel, hfe, _, hne⟩ := exists_birchStephens_continuation hsq
  have hFF₀ : F = F₀ := eq_of_entire_congruentCurve hFd hFe hF₀d hF₀e
  subst hFF₀
  have hord : analyticOrderAt Λ 1 = analyticOrderAt F 1 :=
    analyticOrderAt_completed_eq (congruentConductor_pos (squarefree_pos hsq)) hFd hrel
  have hneΛ : analyticOrderAt Λ 1 ≠ ⊤ := hord ▸ hne
  have hpar := neg_one_pow_analyticOrderNatAt_eq_of_functional_equation (hΛd.analyticAt 1) hneΛ hfe
  have hnat : analyticOrderNatAt Λ 1 = analyticOrderNatAt F 1 := by
    have h1 := Nat.cast_analyticOrderNatAt hneΛ
    have h2 := Nat.cast_analyticOrderNatAt hne
    rw [hord] at h1
    exact Nat.cast_injective (R := ℕ∞) (h1.trans h2.symm)
  exact ⟨hne, hnat ▸ hpar⟩

/-- **Unconditional Birch–Stephens Central Vanishing (`n ≡ 5, 6, 7 mod 8`)**:
for every squarefree `n ≡ 5, 6, 7 (mod 8)` and every entire continuation `F` of `L(E_n, s)`,
the analytic rank at `s = 1` is odd and `F 1 = 0`. -/
theorem birchStephens_central_vanishing {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) (hFe : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) :
    Odd (analyticOrderNatAt F 1) ∧ F 1 = 0 := by
  obtain ⟨hne, hpar⟩ := analyticOrderAt_congruentCurve_parity hsq hFd hFe
  rw [birchStephensSign_of_mod_eight_567 hn8] at hpar
  have hodd : Odd (analyticOrderNatAt F 1) := by
    rcases Nat.even_or_odd (analyticOrderNatAt F 1) with hev | hodd
    · exfalso
      rw [hev.neg_one_pow] at hpar
      norm_num at hpar
    · exact hodd
  have hne0 : analyticOrderNatAt F 1 ≠ 0 := by
    rintro h0; rw [h0] at hodd; exact absurd hodd (by decide)
  exact ⟨hodd, apply_eq_zero_of_analyticOrderNatAt_ne_zero hne0⟩

/-- **Unconditional Even Analytic Rank (`n ≡ 1, 2, 3 mod 8`)**:
for every squarefree `n ≡ 1, 2, 3 (mod 8)` and every entire continuation `F` of `L(E_n, s)`,
the analytic rank at `s = 1` is even. -/
theorem birchStephens_even_analytic_rank {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) (hFe : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) :
    Even (analyticOrderNatAt F 1) := by
  obtain ⟨_, hpar⟩ := analyticOrderAt_congruentCurve_parity hsq hFd hFe
  rw [birchStephensSign_of_mod_eight_123 hn8] at hpar
  rcases Nat.even_or_odd (analyticOrderNatAt F 1) with hev | hodd
  · exact hev
  · exfalso
    rw [hodd.neg_one_pow] at hpar
    norm_num at hpar

/-- **Birch–Stephens Congruence and Parity Theorem from the BSD Rank Clause**:
for every squarefree `n` satisfying the BSD rank clause on `E_n`:
* if `n ≡ 5, 6, 7 (mod 8)`, then `E_n(ℚ)` has **odd** Mordell–Weil rank and `IsCongruentNumber n`;
* if `n ≡ 1, 2, 3 (mod 8)`, then `E_n(ℚ)` has **even** Mordell–Weil rank. -/
theorem birchStephens_congruent_of_bsd_rank_clause {n : ℕ} (hsq : Squarefree n)
    (hrank : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) →
      Odd (Module.finrank ℤ (congruentCurve n).toAffine.Point) ∧ IsCongruentNumber n) ∧
    ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
      Even (Module.finrank ℤ (congruentCurve n).toAffine.Point)) := by
  obtain ⟨F, _, _, hFd, hFe, _, _, _, _, hne⟩ := exists_birchStephens_continuation hsq
  have hord_eq : analyticOrderNatAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point := by
    have h1 := Nat.cast_analyticOrderNatAt hne
    have h2 := hrank F hFd hFe
    exact Nat.cast_injective (R := ℕ∞) (h1.trans h2)
  refine ⟨fun hn8 ↦ ?_, fun hn8 ↦ ?_⟩
  · have hodd : Odd (Module.finrank ℤ (congruentCurve n).toAffine.Point) :=
      hord_eq ▸ (birchStephens_central_vanishing hsq hn8 hFd hFe).1
    have hrne : Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0 := by
      intro h0; rw [h0] at hodd; exact absurd hodd (by decide)
    exact ⟨hodd, (isCongruentNumber_iff_finrank_ne_zero (squarefree_pos hsq)).mpr hrne⟩
  · exact hord_eq ▸ birchStephens_even_analytic_rank hsq hn8 hFd hFe

/-! ## Section 6: Tunnell's Ternary Criterion for `n ≡ 3, 5, 6, 7 (mod 8)` -/

/-- Number of integer solutions to `x² + 2 y² + c z² = n` (used for Tunnell's odd criterion with
`c = 8, 32`). -/
noncomputable def oddTernaryCount (c n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (n : ℤ)}.ncard

/-- Number of integer solutions to `x² + 4 y² + c z² = m` (used for Tunnell's even criterion
`n = 2 m` with `c = 8, 32`). -/
noncomputable def evenTernaryCount (c m : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (m : ℤ)}.ncard

/-- Neither `x² + 2y² + 8z²` nor `x² + 2y² + 32z²` (more generally `x² + 2y² + c z²` with `8 ∣ c`)
represents an integer `n ≡ 5, 7 (mod 8)`: modulo `8` the form is `x² + 2y²`, which misses `5`
and `7`. -/
theorem oddTernaryCount_eq_zero_of_mod_eight {c n : ℕ} (hc : 8 ∣ c)
    (hn8 : n % 8 = 5 ∨ n % 8 = 7) : oddTernaryCount c n = 0 := by
  unfold oddTernaryCount
  have hmod8 : ∀ a b : ZMod 8, a ^ 2 + 2 * b ^ 2 ≠ 5 ∧ a ^ 2 + 2 * b ^ 2 ≠ 7 := by decide
  have hempty : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (n : ℤ)} = ∅ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨q, rfl⟩ := hc
    have h1 := congrArg (Int.cast : ℤ → ZMod 8) h
    have hz : (x : ZMod 8) ^ 2 + 2 * (y : ZMod 8) ^ 2 = (n : ZMod 8) := by
      push_cast at h1
      simpa [(by decide : (8 : ZMod 8) = 0)] using h1
    have hn_zmod : (n : ZMod 8) = ((n % 8 : ℕ) : ZMod 8) := by
      rw [← ZMod.natCast_mod n 8]
    rw [hn_zmod] at hz
    rcases hn8 with h5 | h7
    · rw [h5] at hz; exact (hmod8 x y).1 hz
    · rw [h7] at hz; exact (hmod8 x y).2 hz
  rw [hempty, Set.ncard_empty]

/-- Neither `x² + 4y² + 8z²` nor `x² + 4y² + 32z²` (more generally `x² + 4y² + c z²` with `4 ∣ c`)
represents an integer `m ≡ 3 (mod 4)`: modulo `4` the form is `x²`. -/
theorem evenTernaryCount_eq_zero_of_mod_four {c m : ℕ} (hc : 4 ∣ c) (hm4 : m % 4 = 3) :
    evenTernaryCount c m = 0 := by
  unfold evenTernaryCount
  have hmod4 : ∀ a : ZMod 4, a ^ 2 ≠ 3 := by decide
  have hempty : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (m : ℤ)} = ∅ := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨q, rfl⟩ := hc
    have h1 := congrArg (Int.cast : ℤ → ZMod 4) h
    have hz : (x : ZMod 4) ^ 2 = (m : ZMod 4) := by
      push_cast at h1
      simpa [(by decide : (4 : ZMod 4) = 0)] using h1
    have hm_zmod : (m : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := by
      rw [← ZMod.natCast_mod m 4]
    rw [hm_zmod, hm4] at hz
    exact hmod4 x hz
  rw [hempty, Set.ncard_empty]

/-- **Unconditional Central Vanishing ↔ Tunnell Ternary Count (`n ≡ 3, 5, 7 mod 8`)**:
for every squarefree `n ≡ 3, 5, 7 (mod 8)` and every entire continuation `F` of `L(E_n, s)`,
`F 1 = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`. For `n ≡ 5, 7` both sides hold
outright: `F 1 = 0` by the root number and both counts vanish by
`oddTernaryCount_eq_zero_of_mod_eight`. The arithmetic content is the class `n ≡ 3`. -/
theorem tunnell_central_vanishing_mod8_3_5_7 {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) (hFe : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) :
    F 1 = 0 ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n := by
  rcases hn8 with h3 | h57
  · obtain ⟨F₀, _, hcont, hF₀d, hF₀e, _⟩ := exists_birchStephens_continuation hsq
    have hFF₀ : F = F₀ := eq_of_entire_congruentCurve hFd hFe hF₀d hF₀e
    subst hFF₀
    rw [L_congruentCurve_one_eq_zero_iff hsq h3 hcont (Set.mem_univ 1),
      coeff_tunnellSeries_one_eq_zero_iff_ncard h3]
    rfl
  · have hF0 : F 1 = 0 :=
      (birchStephens_central_vanishing hsq (by omega) hFd hFe).2
    have h8 : oddTernaryCount 8 n = 0 :=
      oddTernaryCount_eq_zero_of_mod_eight (by norm_num) h57
    have h32 : oddTernaryCount 32 n = 0 :=
      oddTernaryCount_eq_zero_of_mod_eight (by norm_num) h57
    rw [hF0, h8, h32]
    simp

/-- **Unconditional Central Vanishing ↔ Tunnell Ternary Count (`n = 2 m ≡ 6 mod 8`)**:
for every squarefree `2 * m` with `(2 * m) % 8 = 6` (i.e. `m ≡ 3 mod 4`) and every entire
continuation `F` of `L(E_{2m}, s)`,
`F 1 = 0 ↔ #{x² + 4y² + 8z² = m} = 2 · #{x² + 4y² + 32z² = m}`. -/
theorem tunnell_central_vanishing_mod8_6 {m : ℕ} (hsq : Squarefree (2 * m))
    (hm8 : (2 * m) % 8 = 6) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F)
    (hFe : ∀ s : ℂ, 2 < s.re → F s = (congruentCurve (2 * m)).LSeries s) :
    F 1 = 0 ↔ evenTernaryCount 8 m = 2 * evenTernaryCount 32 m := by
  have hm4 : m % 4 = 3 := by omega
  have hF0 : F 1 = 0 :=
    (birchStephens_central_vanishing hsq (Or.inr (Or.inl hm8)) hFd hFe).2
  have h8 : evenTernaryCount 8 m = 0 := evenTernaryCount_eq_zero_of_mod_four (by norm_num) hm4
  have h32 : evenTernaryCount 32 m = 0 := evenTernaryCount_eq_zero_of_mod_four (by norm_num) hm4
  rw [hF0, h8, h32]
  simp

/-- **Tunnell's Congruent-Number Equivalence for `n ≡ 3, 5, 7 (mod 8)` from the BSD Rank Clause**:
`IsCongruentNumber n ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`. -/
theorem tunnell_equivalence_mod8_3_5_7 {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7)
    (hrank : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ s : ℂ, 2 < s.re → F s = (congruentCurve n).LSeries s) →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n := by
  obtain ⟨F, _, _, hFd, hFe, _⟩ := exists_birchStephens_continuation hsq
  have hrank0 : Module.finrank ℤ (congruentCurve n).toAffine.Point = 0 ↔ F 1 ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← hrank F hFd hFe,
      (hFd.analyticAt 1).analyticOrderAt_eq_zero]
  rw [isCongruentNumber_iff_finrank_ne_zero (squarefree_pos hsq), ne_eq, hrank0, not_not,
    tunnell_central_vanishing_mod8_3_5_7 hsq hn8 hFd hFe]

/-- **Tunnell's Congruent-Number Equivalence for `n = 2 m ≡ 6 (mod 8)` from the BSD Rank Clause**:
`IsCongruentNumber (2 * m) ↔ #{x² + 4y² + 8z² = m} = 2 · #{x² + 4y² + 32z² = m}`. -/
theorem tunnell_equivalence_mod8_6 {m : ℕ} (hsq : Squarefree (2 * m))
    (hm8 : (2 * m) % 8 = 6)
    (hrank : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ s : ℂ, 2 < s.re → F s = (congruentCurve (2 * m)).LSeries s) →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve (2 * m)).toAffine.Point) :
    IsCongruentNumber (2 * m) ↔ evenTernaryCount 8 m = 2 * evenTernaryCount 32 m := by
  obtain ⟨F, _, _, hFd, hFe, _⟩ := exists_birchStephens_continuation hsq
  have hrank0 : Module.finrank ℤ (congruentCurve (2 * m)).toAffine.Point = 0 ↔ F 1 ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← hrank F hFd hFe,
      (hFd.analyticAt 1).analyticOrderAt_eq_zero]
  rw [isCongruentNumber_iff_finrank_ne_zero (squarefree_pos hsq), ne_eq, hrank0, not_not,
    tunnell_central_vanishing_mod8_6 hsq hm8 hFd hFe]

/-! ## Section 7: Critical-Line Symmetry for `eta32FormGamma0` and `eta64FormGamma0` -/

/-- Reflection symmetry on the critical line for `eta32FormGamma0`: `32^{(1 + it)/2} Λ(f₃₂, 1 + it)`
is real for all `t : ℝ`. -/
theorem im_cpow_mul_Λ_eta32FormGamma0 (t : ℝ) :
    ((32 : ℂ) ^ ((1 + t * I) / 2) *
      ModularForm.Λ AtkinLiTwist.two_pos eta32FormGamma0 (1 + t * I)).im = 0 := by
  have h32_eq : (32 : ℂ) ^ ((1 + t * I) / 2) *
      ModularForm.Λ AtkinLiTwist.two_pos eta32FormGamma0 (1 + t * I) =
      CuspForm.frickeCompletedL (toGamma1 eta32FormGamma0) ((32 : ℕ).toPNat (by norm_num))
        (1 + t * I) := by
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ AtkinLiTwist.two_pos, Λ_toGamma1]
    change (32 : ℂ) ^ ((1 + t * I) / 2) * _ = ((32 : ℕ) : ℂ) ^ ((1 + t * I) / 2) * _
    norm_num
  rw [h32_eq, ← conj_eq_iff_im]
  have hreal : ∀ k : ℕ, conj ((qExpansion 1 (toGamma1 eta32FormGamma0)).coeff k) =
      (qExpansion 1 (toGamma1 eta32FormGamma0)).coeff k := fun k ↦ by
    change conj ((qExpansion 1 eta32FormGamma0).coeff k) = (qExpansion 1 eta32FormGamma0).coeff k
    rw [qExpansion_eta32FormGamma0_coeff, ← modularity_32a k, map_intCast]
  have hconj : conj (1 + t * I) = 2 - (1 + t * I) := by
    rw [map_add, map_one, map_mul, conj_ofReal, conj_I]; ring
  rw [← frickeCompletedL_conj (toGamma1 eta32FormGamma0) hreal, hconj]
  have hfe := frickeCompletedL_two_sub_of_fricke eta32FormGamma0 (ε := 1)
    (by simpa using eta32FormGamma0_fricke) (1 + t * I)
  simpa using hfe

/-- Reflection symmetry on the critical line for `eta64FormGamma0`: `64^{(1 + it)/2} Λ(f₆₄, 1 + it)`
is real for all `t : ℝ`. -/
theorem im_cpow_mul_Λ_eta64FormGamma0 (t : ℝ) :
    ((64 : ℂ) ^ ((1 + t * I) / 2) *
      ModularForm.Λ AtkinLiTwist.two_pos eta64FormGamma0 (1 + t * I)).im = 0 := by
  have h64_eq : (64 : ℂ) ^ ((1 + t * I) / 2) *
      ModularForm.Λ AtkinLiTwist.two_pos eta64FormGamma0 (1 + t * I) =
      CuspForm.frickeCompletedL (toGamma1 eta64FormGamma0) ((64 : ℕ).toPNat (by norm_num))
        (1 + t * I) := by
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ AtkinLiTwist.two_pos, Λ_toGamma1]
    change (64 : ℂ) ^ ((1 + t * I) / 2) * _ = ((64 : ℕ) : ℂ) ^ ((1 + t * I) / 2) * _
    norm_num
  rw [h64_eq, ← conj_eq_iff_im]
  have hreal : ∀ k : ℕ, conj ((qExpansion 1 (toGamma1 eta64FormGamma0)).coeff k) =
      (qExpansion 1 (toGamma1 eta64FormGamma0)).coeff k := fun k ↦ by
    change conj ((qExpansion 1 eta64FormGamma0).coeff k) = (qExpansion 1 eta64FormGamma0).coeff k
    rw [← modularity_congruentCurve_two k, map_intCast]
  have hconj : conj (1 + t * I) = 2 - (1 + t * I) := by
    rw [map_add, map_one, map_mul, conj_ofReal, conj_I]; ring
  rw [← frickeCompletedL_conj (toGamma1 eta64FormGamma0) hreal, hconj]
  have hfe := frickeCompletedL_two_sub_of_fricke eta64FormGamma0 (ε := 1)
    (by simpa using eta64FormGamma0_fricke) (1 + t * I)
  simpa using hfe

end TauTrack.GrossZagier.BirchStephens
