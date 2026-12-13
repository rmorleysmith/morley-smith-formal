module

public import TauTrack.GrossZagier.BochererBridge
public import TauTrack.GrossZagier.YoshidaGenusTwo
public import TauTrack.Zeta12.Twists
public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Tactic

/-!
# Tunnell's (1983) Congruent-Number Equivalence (`n ≡ 3 (mod 8)`) and Fermat's Rank-0 Descent

This module closes the Diophantine and elliptic-curve congruent-number bridge at level `N = 32`
(`E_n : y² = x³ - n² x`, base curve `E₃₂ : y² = x³ - x`), connecting `formal-conjectures` #316
(`IsCongruentNumber`) directly to `TunnellWaldspurger`, `BochererBridge`, and `YoshidaGenusTwo`:

1. **Right-Triangle ↔ Elliptic-Curve Point Bijection (`IsCongruentNumber n`, `congruentCurve n`)**:
   - `IsCongruentNumber n` (`formal-conjectures` Issue #316) and positivity normalization
     `isCongruentNumber_iff_pos` for `0 < n`.
   - `congruentCurveInt n` (`y² = x³ - n² x` over `ℤ`) and `congruentCurve n` (over `ℚ`), with
     `congruentCurve_one_eq_E32Q`, `Δ_congruentCurveInt`, `c₄_congruentCurveInt`, and
     `isElliptic_congruentCurve`.
   - `isCongruentNumber_iff_exists_point_y_ne_zero`: for `0 < n`, `n` is a congruent number iff
     `congruentCurve n` admits a rational point `(x, y)` with `y ≠ 0`.

2. **Torsion of `congruentCurve n` (`E_n(ℚ)_tors = E_n[2]`) & Mordell–Weil Rank Equivalence**:
   - Scaling isomorphism `(congruentCurve m)(ℚ) ≃+ (congruentCurve (d² m))(ℚ)` reducing torsion
     to squarefree `m ≥ 1`, non-collapse of `y ≠ 0` under doubling `2 • P`, and two-step descent
     via `ShortNagellLutz.isInteger_of_torsion`.
   - `two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve`: for every `n ≥ 1`, every rational
     torsion point `P` on `congruentCurve n` satisfies `2 • P = 0`.
   - `isCongruentNumber_iff_finrank_ne_zero`: for `0 < n`,
     `IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0`.

3. **Fermat's Infinite Descent on `u⁴ - v⁴ = w²`, `¬ IsCongruentNumber 1`, & `E32Q` BSD Rank**:
   - `not_exists_pow_four_sub_pow_four_eq_sq`: no `u, v, w > 0` in `ℕ` satisfy `u⁴ - v⁴ = w²`.
   - `not_isCongruentNumber_one` (`¬ IsCongruentNumber 1`) and `finrank_point_E32Q`
     (`Module.finrank ℤ E32Q.toAffine.Point = 0`).
   - `exists_isContinuationOn_univ_E32Q` and `analyticOrderAt_eq_finrank_E32Q`: the **unconditional
     BSD rank clause for `E32Q`** (`y² = x³ - x`), pairing Fermat's rank-0 descent with
     `Modularity32All.modularity_32a` and `TunnellWaldspurger.L_eta32_one_ne_zero`.

4. **All-`m` Modularity of `congruentCurve n`, Genus-2 Yoshida Bridge, & Tunnell's Equivalence**:
   - `qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction`: for every squarefree `n ≡ 3 (mod 8)`
     and **every** `m : ℕ`, `[q^m] (f₃₂ ⊗ χ_{-n}) = (congruentCurve n).LFunction m`.
   - `exists_isContinuationOn_univ_congruentCurve`, `eqOn_L_twistChiD_of_isContinuationOn`, and
     unconditional central-value equivalences `L_congruentCurve_one_eq_zero_iff` against
     `(tunnellSeries 1).coeff n = 0`, `yoshidaCoeff32 (principalMatRed (-n)) = 0`,
     `yoshidaCusp32Coeff (principalMatRed (-n)) = 0`, and Tunnell's ternary count
     `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`.
   - `tunnell_congruent_number_iff` (under `(congruentCurve n).BirchSwinnertonDyer`) and
     `tunnell_congruent_number_iff_of_rankClause` (under the rank clause alone), plus concrete
     unconditional witnesses at `n = 3, 11, 19` (`L(E_n, 1) ≠ 0`) and `n = 219` (first rank-2
     `n ≡ 3 (mod 8)` congruent number: `IsCongruentNumber 219` and `L(E₂₁₉, 1) = 0`).
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  WeierstrassCurve TauCeti PowerSeries
open scoped MatrixGroups BigOperators

namespace TauTrack.GrossZagier.TunnellCongruentNumber

open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossHeightTunnell
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)
open TauTrack.CMCurves (curve32 eta32Series frobeniusTrace_curve32_eq_coeff)
open TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder
open TauTrack.Siegel.Tunnell (tunnellSeries coeff_tunnellSeries_eq_zero_iff)

/-! ## Section 1: `IsCongruentNumber n` & `congruentCurve n` Right-Triangle Bijection -/

/-- A natural number `n` is a **congruent number** (`google-deepmind/formal-conjectures` #316) if
it is the area `a * b / 2` of a right triangle with rational sides `a, b, c : ℚ` satisfying
`a ^ 2 + b ^ 2 = c ^ 2`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- For `0 < n`, `IsCongruentNumber n` is equivalent to the existence of a rational right triangle
with strictly positive sides `0 < a`, `0 < b`, `0 < c`. -/
theorem isCongruentNumber_iff_pos {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔
      ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n := by
  constructor
  · rintro ⟨a, b, c, hpyth, harea⟩
    have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hab_pos : 0 < a * b := by linarith
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_pos.ne'
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_pos.ne'
    have hc_sq_pos : 0 < c ^ 2 := by
      rw [← hpyth]
      exact add_pos (sq_pos_of_ne_zero ha_ne) (sq_pos_of_ne_zero hb_ne)
    have hc_ne : c ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp hc_sq_pos.ne'
    refine ⟨|a|, |b|, |c|, abs_pos.mpr ha_ne, abs_pos.mpr hb_ne, abs_pos.mpr hc_ne, ?_, ?_⟩
    · simp only [sq_abs, hpyth]
    · rw [← abs_mul, abs_of_pos hab_pos, harea]
  · rintro ⟨a, b, c, _, _, _, hpyth, harea⟩
    exact ⟨a, b, c, hpyth, harea⟩

/-- The integral congruent-number Weierstrass model `E_n : y² = x³ - n² x` over `ℤ`. -/
def congruentCurveInt (n : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩

/-- The rational congruent-number elliptic curve `E_n : y² = x³ - n² x` over `ℚ`. -/
noncomputable abbrev congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  (congruentCurveInt n).baseChange ℚ

instance instIsShortNF_congruentCurveInt (n : ℕ) : (congruentCurveInt n).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

instance instIsShortNF_congruentCurve (n : ℕ) : (congruentCurve n).IsShortNF :=
  ⟨by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange],
   by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange],
   by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]⟩

/-- At `n = 1`, `congruentCurve 1` is `E32Q` (`y² = x³ - x`, Cremona `32a2`). -/
theorem congruentCurve_one_eq_E32Q : congruentCurve 1 = E32Q := by
  have h : congruentCurveInt 1 = curve32Int := by
    ext <;> simp [congruentCurveInt]
  rw [congruentCurve, h]

/-- Discriminant of `congruentCurveInt n`: `Δ = 64 · n⁶`. -/
theorem Δ_congruentCurveInt (n : ℕ) : (congruentCurveInt n).Δ = 64 * (n : ℤ) ^ 6 := by
  simp only [congruentCurveInt, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `c₄`-invariant of `congruentCurveInt n`: `c₄ = 48 · n²`. -/
theorem c₄_congruentCurveInt (n : ℕ) : (congruentCurveInt n).c₄ = 48 * (n : ℤ) ^ 2 := by
  simp only [congruentCurveInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Discriminant of `congruentCurve n` over `ℚ`: `Δ = 64 · n⁶`. -/
theorem Δ_congruentCurve (n : ℕ) : (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  rw [congruentCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_congruentCurveInt]
  push_cast
  rfl

instance isElliptic_congruentCurve (n : ℕ) [NeZero n] : (congruentCurve n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_congruentCurve, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr (NeZero.ne n)))

@[simp]
theorem congruentCurve_a₁ (n : ℕ) : (congruentCurve n).a₁ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₂ (n : ℕ) : (congruentCurve n).a₂ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₃ (n : ℕ) : (congruentCurve n).a₃ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₄ (n : ℕ) : (congruentCurve n).a₄ = -((n : ℚ) ^ 2) := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₆ (n : ℕ) : (congruentCurve n).a₆ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

/-- Affine equation of `congruentCurve n`: `y² = x³ - n² x`. -/
theorem congruentCurve_equation_iff (n : ℕ) (x y : ℚ) :
    (congruentCurve n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [Affine.equation_iff]
  simp only [congruentCurve_a₁, congruentCurve_a₂, congruentCurve_a₃, congruentCurve_a₄,
    congruentCurve_a₆]
  constructor <;> intro h <;> linarith

/-- For `n ≠ 0`, an affine pair `(x, y)` is nonsingular on `congruentCurve n` iff
`y² = x³ - n² x`. -/
theorem congruentCurve_nonsingular_iff (n : ℕ) [NeZero n] (x y : ℚ) :
    (congruentCurve n).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [← Affine.equation_iff_nonsingular, congruentCurve_equation_iff]

/-- **Right-Triangle ↔ Non-2-Torsion Rational Point Equivalence**:
for `0 < n`, `n` is a congruent number iff `congruentCurve n` has a rational point `(x, y)` with
`y ≠ 0`. -/
theorem isCongruentNumber_iff_exists_point_y_ne_zero {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔
      ∃ x y : ℚ, ∃ _ : (congruentCurve n).toAffine.Nonsingular x y, y ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isCongruentNumber_iff_pos hn]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hab : a * b = 2 * (n : ℚ) := by linarith
    let x : ℚ := (n : ℚ) * (a + c) / b
    let y : ℚ := 2 * (n : ℚ) ^ 2 * (a + c) / b ^ 2
    have hy_pos : 0 < y :=
      div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hn_rat)) (add_pos ha hc))
        (sq_pos_of_pos hb)
    have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
      have hy2 : y ^ 2 * b ^ 4 = 4 * (n : ℚ) ^ 4 * (a + c) ^ 2 := by
        dsimp only [y]
        field_simp [hb.ne']
        ring
      have hx3 : (x ^ 3 - (n : ℚ) ^ 2 * x) * b ^ 4 =
          b * (n : ℚ) ^ 3 * (a + c) ^ 3 - b ^ 3 * (n : ℚ) ^ 3 * (a + c) := by
        dsimp only [x]
        field_simp [hb.ne']
      apply mul_right_cancel₀ (pow_ne_zero 4 hb.ne')
      rw [hy2, hx3]
      linear_combination
        (n : ℚ) ^ 3 * b * (a + c) * hpyth - 2 * (n : ℚ) ^ 3 * (a + c) ^ 2 * hab
    exact ⟨x, y, (congruentCurve_nonsingular_iff n x y).mpr heq, hy_pos.ne'⟩
  · rintro ⟨x, y, hns, hy⟩
    rw [← isCongruentNumber_iff_pos hn]
    have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x :=
      (congruentCurve_nonsingular_iff n x y).mp hns
    let a₀ : ℚ := (x ^ 2 - (n : ℚ) ^ 2) / y
    let b₀ : ℚ := 2 * (n : ℚ) * x / y
    let c₀ : ℚ := (x ^ 2 + (n : ℚ) ^ 2) / y
    refine ⟨|a₀|, |b₀|, |c₀|, ?_, ?_⟩
    · simp only [sq_abs, a₀, b₀, c₀, div_pow]
      ring
    · have hprod : a₀ * b₀ = 2 * (n : ℚ) := by
        dsimp only [a₀, b₀]
        rw [div_mul_div_comm,
          show (x ^ 2 - (n : ℚ) ^ 2) * (2 * (n : ℚ) * x) =
            2 * (n : ℚ) * (x ^ 3 - (n : ℚ) ^ 2 * x) by ring,
          ← heq, ← sq]
        exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)
      have hn_nn : (0 : ℚ) ≤ 2 * (n : ℚ) := by positivity
      rw [← abs_mul, hprod, abs_of_nonneg hn_nn]
      ring

/-! ## Section 2: Torsion of `congruentCurve n` (`E_n(ℚ)_tors = E_n[2]`) & Rank Equivalence -/

/-- `(2 : ℚ)` is not a rational square. -/
private theorem not_rat_sq_eq_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_den : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hint_q : ((q.num ^ 2 : ℤ) : ℚ) = ((2 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    have hq' := hq
    rw [hnum_den, div_pow] at hq'
    field_simp [hden] at hq'
    linarith
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hint_q
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2a : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h2a
  have h2b_sq : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat
    nlinarith
  have h2b : 2 ∣ q.den :=
    Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, h2b_sq⟩
  have h2gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
  rw [q.reduced] at h2gcd
  omega

/-- If a rational square `(a / b)²` (`b ≠ 0`) equals an integer `z`, then `b ∣ a` in `ℤ` and
`z = u²` for some `u : ℕ`. -/
private theorem int_dvd_and_eq_sq_of_rat_div_sq_eq_int {a b z : ℤ} (hb : b ≠ 0)
    (h : ((a : ℚ) / (b : ℚ)) ^ 2 = (z : ℚ)) :
    b ∣ a ∧ ∃ u : ℕ, z = (u : ℤ) ^ 2 := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hden1 : q.den = 1 := by
    have h1 : (q ^ 2).den = 1 := by
      rw [h]
      exact Rat.den_intCast z
    rw [Rat.den_pow] at h1
    exact (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  have hq : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hden1
  have hb_rat : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ha_eq : a = b * q.num := by
    have hrat : (a : ℚ) = ((b * q.num : ℤ) : ℚ) := by
      push_cast
      rw [hq]
      dsimp only [q]
      field_simp [hb_rat]
    exact_mod_cast hrat
  have hz_eq : z = (q.num.natAbs : ℤ) ^ 2 := by
    have hrat : (z : ℚ) = (q.num : ℚ) ^ 2 := by rw [hq, h]
    have hint : z = q.num ^ 2 := by exact_mod_cast hrat
    rw [hint, Int.natAbs_sq]
  exact ⟨⟨q.num, ha_eq⟩, q.num.natAbs, hz_eq⟩

theorem variableChangeScale_smul {d m : ℕ} (hd : (d : ℚ) ≠ 0) :
    (⟨Units.mk0 (d : ℚ) hd, 0, 0, 0⟩ : VariableChange ℚ) •
      congruentCurve (d ^ 2 * m) = congruentCurve m := by
  have h1 : congruentCurve (d ^ 2 * m) = shortCurve (-(((d ^ 2 * m : ℕ) : ℚ) ^ 2)) 0 := by
    ext <;> simp [congruentCurveInt]
  have h2 : congruentCurve m = shortCurve (-((m : ℚ) ^ 2)) 0 := by
    ext <;> simp [congruentCurveInt]
  rw [h1, h2, smul_shortCurve]
  congr 1
  · simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    push_cast
    field_simp [hd]
  · ring

/-- Scaling variable change `(x, y) ↦ (d² x, d³ y)` giving the group isomorphism
`(congruentCurve m).toAffine.Point ≃+ (congruentCurve (d ^ 2 * m)).toAffine.Point`. -/
noncomputable def congruentCurveScaleEquiv {d m : ℕ} (hd : 0 < d) :
    (congruentCurve m).toAffine.Point ≃+ (congruentCurve (d ^ 2 * m)).toAffine.Point := by
  have hd_rat : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← variableChangeScale_smul (m := m) hd_rat]
  exact Affine.Point.addEquivVariableChange (congruentCurve (d ^ 2 * m))
    ⟨Units.mk0 (d : ℚ) hd_rat, 0, 0, 0⟩

/-- **Non-collapse under doubling on `congruentCurve n`**: for `0 < n`, doubling any rational
point `Q = (x, y)` with `y ≠ 0` produces an affine point `2 • Q = (x', y')` with
`x' = ((x² + n²) / (2y))²` and **`y' ≠ 0`**. -/
theorem two_nsmul_congruentCurve_of_y_ne_zero {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (congruentCurve n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x' y' : ℚ, ∃ hns' : (congruentCurve n).toAffine.Nonsingular x' y',
      2 • Affine.Point.some x y hns = .some x' y' hns' ∧
        x' = ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 ∧ y' ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x :=
    (congruentCurve_nonsingular_iff n x y).mp hns
  have hy_neg : y ≠ (congruentCurve n).toAffine.negY x y := by
    simp only [Affine.negY, congruentCurve_a₁, congruentCurve_a₃, zero_mul, sub_zero]
    intro h
    exact hy (by linarith)
  have hns_add :
      (congruentCurve n).toAffine.Nonsingular
        ((congruentCurve n).toAffine.addX x x ((congruentCurve n).toAffine.slope x x y y))
        ((congruentCurve n).toAffine.addY x x y ((congruentCurve n).toAffine.slope x x y y)) :=
    Affine.nonsingular_add hns hns fun hxy ↦ hy_neg hxy.right
  have hx_add :
      (congruentCurve n).toAffine.addX x x ((congruentCurve n).toAffine.slope x x y y) =
        ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy_neg]
    simp only [congruentCurve_a₁, congruentCurve_a₂, congruentCurve_a₃, congruentCurve_a₄,
      Affine.negY, zero_mul, mul_zero, add_zero, sub_zero]
    have h2y : y - -y = 2 * y := by ring
    rw [h2y, div_pow, div_pow]
    have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
    apply mul_right_cancel₀ h4y2
    rw [div_mul_cancel₀ _ h4y2, sub_mul, sub_mul, div_mul_cancel₀ _ h4y2]
    linear_combination -8 * x * heq
  obtain ⟨x', hx'_eq⟩ :
      ∃ x', (congruentCurve n).toAffine.addX x x
        ((congruentCurve n).toAffine.slope x x y y) = x' := ⟨_, rfl⟩
  obtain ⟨y', hy'_eq⟩ :
      ∃ y', (congruentCurve n).toAffine.addY x x y
        ((congruentCurve n).toAffine.slope x x y y) = y' := ⟨_, rfl⟩
  have h2P : 2 • Affine.Point.some x y hns =
      Affine.Point.some x' y' (hx'_eq ▸ hy'_eq ▸ hns_add) := by
    subst hx'_eq hy'_eq
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_ne (h₁ := hns) hy_neg
  have hx' : x' = ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := hx'_eq.symm.trans hx_add
  have heq' : y' ^ 2 = x' ^ 3 - (n : ℚ) ^ 2 * x' :=
    (congruentCurve_nonsingular_iff n x' y').mp (hx'_eq ▸ hy'_eq ▸ hns_add)
  have hy' : y' ≠ 0 := by
    intro hy'0
    rw [hy'0] at heq'
    have hfac : x' * (x' - (n : ℚ)) * (x' + (n : ℚ)) = 0 := by
      linear_combination -heq'
    rcases mul_eq_zero.mp hfac with h01 | hneg_n
    · rcases mul_eq_zero.mp h01 with hx'0 | hpos_n
      · rw [hx'] at hx'0
        have hnum0 : x ^ 2 + (n : ℚ) ^ 2 = 0 := by
          have hdiv0 : (x ^ 2 + (n : ℚ) ^ 2) / (2 * y) = 0 := sq_eq_zero_iff.mp hx'0
          exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_ne_zero two_ne_zero hy)
        nlinarith [sq_nonneg x, sq_pos_of_pos hn_rat]
      · have hx'_n : x' = (n : ℚ) := sub_eq_zero.mp hpos_n
        rw [hx'] at hx'_n
        have hpoly : (x ^ 2 - 2 * (n : ℚ) * x - (n : ℚ) ^ 2) ^ 2 = 0 := by
          have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
          have hclear : (x ^ 2 + (n : ℚ) ^ 2) ^ 2 = 4 * (n : ℚ) * y ^ 2 := by
            rw [div_pow] at hx'_n
            have h1 := (div_eq_iff h4y2).mp hx'_n
            linarith
          linear_combination hclear + 4 * (n : ℚ) * heq
        have hquad : x ^ 2 - 2 * (n : ℚ) * x - (n : ℚ) ^ 2 = 0 := sq_eq_zero_iff.mp hpoly
        have hsq2 : ((x - (n : ℚ)) / (n : ℚ)) ^ 2 = 2 := by
          rw [div_pow]
          have hn2 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_rat.ne'
          rw [div_eq_iff hn2]
          linear_combination hquad
        exact not_rat_sq_eq_two ((x - (n : ℚ)) / (n : ℚ)) hsq2
    · have hx'_neg : x' = -(n : ℚ) := by linarith
      have hx'_nn : 0 ≤ x' := by rw [hx']; exact sq_nonneg _
      linarith
  exact ⟨x', y', hx'_eq ▸ hy'_eq ▸ hns_add, h2P, hx', hy'⟩

/-- Pure-`ℕ` arithmetic core of the torsion descent for squarefree `m > 0`:
no `u, w : ℕ` with `0 < u`, `0 < w` satisfy `w ^ 2 + m ^ 2 = u ^ 4` and
`2 * u * w ∣ u ^ 4 + m ^ 2`. -/
private theorem not_torsion_diophantine_squarefree {m u w : ℕ} (hm : 0 < m) (hsq : Squarefree m)
    (hu : 0 < u) (hw : 0 < w) (hpyth : w ^ 2 + m ^ 2 = u ^ 4)
    (hdvd : 2 * u * w ∣ u ^ 4 + m ^ 2) : False := by
  -- Step 1: Prove `u ∣ m` via `g = Nat.gcd u m`.
  set g := Nat.gcd u m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hu
  obtain ⟨u₁, hu₁_eq⟩ : g ∣ u := Nat.gcd_dvd_left u m
  obtain ⟨m₁, hm₁_eq⟩ : g ∣ m := Nat.gcd_dvd_right u m
  have hcop_um : Nat.Coprime u₁ m₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmul : g * Nat.gcd u₁ m₁ = g := by
      rw [← Nat.gcd_mul_left, ← hu₁_eq, ← hm₁_eq]
    have hmul' : g * Nat.gcd u₁ m₁ = g * 1 := by rw [hmul, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul'
  have hg_dvd_w : g ∣ w := by
    have hgw2 : g ^ 2 ∣ w ^ 2 := by
      refine ⟨g ^ 2 * u₁ ^ 4 - m₁ ^ 2, ?_⟩
      have h1 : w ^ 2 + g ^ 2 * m₁ ^ 2 = g ^ 2 * (g ^ 2 * u₁ ^ 4) := by
        calc w ^ 2 + g ^ 2 * m₁ ^ 2
            = w ^ 2 + m ^ 2 := by rw [hm₁_eq]; ring
          _ = u ^ 4 := hpyth
          _ = g ^ 2 * (g ^ 2 * u₁ ^ 4) := by rw [hu₁_eq]; ring
      have hle : m₁ ^ 2 ≤ g ^ 2 * u₁ ^ 4 := by
        by_contra hlt
        push Not at hlt
        have : g ^ 2 * (g ^ 2 * u₁ ^ 4) < g ^ 2 * m₁ ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hg_pos 2)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hgw2
  obtain ⟨w₁, hw₁_eq⟩ := hg_dvd_w
  have hu₁_eq_one : u₁ = 1 := by
    have hdvd_g2 : g ^ 2 * (2 * u₁ * w₁) ∣ g ^ 2 * (g ^ 2 * u₁ ^ 4 + m₁ ^ 2) := by
      convert hdvd using 1
      · rw [hu₁_eq, hw₁_eq]; ring
      · rw [hu₁_eq, hm₁_eq]; ring
    have hdvd_red : 2 * u₁ * w₁ ∣ g ^ 2 * u₁ ^ 4 + m₁ ^ 2 :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)).mp hdvd_g2
    have hu₁_dvd_sum : u₁ ∣ g ^ 2 * u₁ ^ 4 + m₁ ^ 2 :=
      dvd_trans ⟨2 * w₁, by ring⟩ hdvd_red
    have hu₁_dvd_lhs : u₁ ∣ g ^ 2 * u₁ ^ 4 := ⟨g ^ 2 * u₁ ^ 3, by ring⟩
    have hu₁_dvd_m₁_sq : u₁ ∣ m₁ ^ 2 := (Nat.dvd_add_right hu₁_dvd_lhs).mp hu₁_dvd_sum
    exact (hcop_um.pow_right 2).eq_one_of_dvd hu₁_dvd_m₁_sq
  have hu_dvd_m : u ∣ m := by
    rw [hu₁_eq, hu₁_eq_one, mul_one]
    exact Nat.gcd_dvd_right u m
  -- Step 2: Write `m = u * k` with `Nat.Coprime u k` (since `Squarefree m`).
  obtain ⟨k, hk_eq⟩ := hu_dvd_m
  have hk_pos : 0 < k := by
    by_contra hk0
    simp only [not_lt, Nat.le_zero] at hk0
    rw [hk0, mul_zero] at hk_eq
    omega
  have hcop_uk : Nat.Coprime u k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd u k
    have hd1 : d ∣ u := Nat.gcd_dvd_left u k
    have hd2 : d ∣ k := Nat.gcd_dvd_right u k
    have hdd : d * d ∣ m := by
      rw [hk_eq]
      exact mul_dvd_mul hd1 hd2
    exact Nat.isUnit_iff.mp (hsq d hdd)
  -- Step 3: Write `w = u * z` (`0 < z`), giving `z ^ 2 + k ^ 2 = u ^ 2` and
  -- `2 * z ∣ z ^ 2 + 2 * k ^ 2`.
  have hu_dvd_w : u ∣ w := by
    have hu2_w2 : u ^ 2 ∣ w ^ 2 := by
      refine ⟨u ^ 2 - k ^ 2, ?_⟩
      have h1 : w ^ 2 + u ^ 2 * k ^ 2 = u ^ 2 * u ^ 2 := by
        calc w ^ 2 + u ^ 2 * k ^ 2 = w ^ 2 + m ^ 2 := by rw [hk_eq]; ring
          _ = u ^ 4 := hpyth
          _ = u ^ 2 * u ^ 2 := by ring
      have hle : k ^ 2 ≤ u ^ 2 := by
        by_contra hlt
        push Not at hlt
        have : u ^ 2 * u ^ 2 < u ^ 2 * k ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hu 2)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hu2_w2
  obtain ⟨z, hz_eq⟩ := hu_dvd_w
  have hz_pos : 0 < z := by
    by_contra hz0
    simp only [not_lt, Nat.le_zero] at hz0
    rw [hz0, mul_zero] at hz_eq
    omega
  have hzk : z ^ 2 + k ^ 2 = u ^ 2 := by
    have hmul : u ^ 2 * (z ^ 2 + k ^ 2) = u ^ 2 * u ^ 2 := by
      calc u ^ 2 * (z ^ 2 + k ^ 2) = (u * z) ^ 2 + (u * k) ^ 2 := by ring
        _ = w ^ 2 + m ^ 2 := by rw [← hz_eq, ← hk_eq]
        _ = u ^ 4 := hpyth
        _ = u ^ 2 * u ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) hmul
  have h2z_dvd : 2 * z ∣ z ^ 2 + 2 * k ^ 2 := by
    have hdvd_u2 : u ^ 2 * (2 * z) ∣ u ^ 2 * (u ^ 2 + k ^ 2) := by
      convert hdvd using 1
      · rw [hz_eq]; ring
      · rw [hk_eq]; ring
    have h1 : 2 * z ∣ u ^ 2 + k ^ 2 :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hu 2)).mp hdvd_u2
    have hsum : u ^ 2 + k ^ 2 = z ^ 2 + 2 * k ^ 2 := by omega
    rwa [hsum] at h1
  have hz_dvd_2k2 : z ∣ 2 * k ^ 2 := by
    have hz_sum : z ∣ z ^ 2 + 2 * k ^ 2 := dvd_trans ⟨2, mul_comm 2 z⟩ h2z_dvd
    exact (Nat.dvd_add_right ⟨z, sq z⟩).mp hz_sum
  have hcop_zk : Nat.Coprime z k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd z k
    have hd_z : d ∣ z := Nat.gcd_dvd_left z k
    have hd_k : d ∣ k := Nat.gcd_dvd_right z k
    have hd_u2 : d ^ 2 ∣ u ^ 2 := by
      rw [← hzk]
      exact dvd_add (pow_dvd_pow_of_dvd hd_z 2) (pow_dvd_pow_of_dvd hd_k 2)
    have hd_u : d ∣ u := (Nat.pow_dvd_pow_iff two_ne_zero).mp hd_u2
    exact Nat.eq_one_of_dvd_coprimes hcop_uk hd_u hd_k
  have hz_dvd_2 : z ∣ 2 := (hcop_zk.pow_right 2).dvd_of_dvd_mul_right hz_dvd_2k2
  have hz_le_2 : z ≤ 2 := Nat.le_of_dvd two_pos hz_dvd_2
  have hku : k < u := by nlinarith
  rcases (by omega : z = 1 ∨ z = 2) with rfl | rfl
  · -- `z = 1`: `1 + k² = u²` with `1 ≤ k < u` is impossible since `(k + 1)² ≥ k² + 3`.
    nlinarith
  · -- `z = 2`: `4 + k² = u²` with `1 ≤ k < u` forces `u = k + 1` or `k + 2 ≤ u`, both impossible.
    rcases (by omega : u = k + 1 ∨ k + 2 ≤ u) with rfl | hge2
    · have hlin : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    · nlinarith

/-- On `congruentCurve m` with `0 < m` and `Squarefree m`, every nonzero rational torsion point
`(x, y)` has `y = 0`. -/
theorem y_eq_zero_of_isOfFinAddOrder_congruentCurve_squarefree {m : ℕ} (hm : 0 < m)
    (hsq : Squarefree m) {x y : ℚ}
    (hns : (congruentCurve m).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) : y = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  by_contra hy0
  obtain ⟨x₁, y₁, hns₁, h2P₀, hx₁, hy₁⟩ :=
    two_nsmul_congruentCurve_of_y_ne_zero hm hns hy0
  have htor₁ : IsOfFinAddOrder (Affine.Point.some x₁ y₁ hns₁) := by
    rw [← h2P₀]
    exact htor.nsmul
  obtain ⟨x₂, y₂, hns₂, h2P₁, hx₂, _⟩ :=
    two_nsmul_congruentCurve_of_y_ne_zero hm hns₁ hy₁
  have htor₂ : IsOfFinAddOrder (Affine.Point.some x₂ y₂ hns₂) := by
    rw [← h2P₁]
    exact htor₁.nsmul
  -- Apply ShortNagellLutz integrality to `P₀`, `P₁`, `P₂`.
  obtain ⟨⟨X₀, hX₀⟩, ⟨Y₀, hY₀⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns htor
  obtain ⟨⟨X₁, hX₁⟩, ⟨Y₁, hY₁⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns₁ htor₁
  obtain ⟨⟨X₂, hX₂⟩, -⟩ := WeierstrassCurve.isInteger_of_torsion hns₂ htor₂
  change (X₀ : ℚ) = x at hX₀
  change (Y₀ : ℚ) = y at hY₀
  change (X₁ : ℚ) = x₁ at hX₁
  change (Y₁ : ℚ) = y₁ at hY₁
  change (X₂ : ℚ) = x₂ at hX₂
  have hY₀_ne : Y₀ ≠ 0 := fun h ↦ hy0 (by rw [← hY₀, h]; simp)
  have hY₁_ne : Y₁ ≠ 0 := fun h ↦ hy₁ (by rw [← hY₁, h]; simp)
  -- `X₁ = u²` for `u : ℕ`, `0 < u`.
  have hX₁_sq_rat : (((X₀ ^ 2 + (m : ℤ) ^ 2 : ℤ) : ℚ) / ((2 * Y₀ : ℤ) : ℚ)) ^ 2 = (X₁ : ℚ) := by
    push_cast
    rw [hX₀, hY₀, hX₁, hx₁]
  obtain ⟨-, u, hX₁_u⟩ :=
    int_dvd_and_eq_sq_of_rat_div_sq_eq_int (mul_ne_zero two_ne_zero hY₀_ne) hX₁_sq_rat
  have hu_pos : 0 < u := by
    by_contra hu0
    simp only [not_lt, Nat.le_zero] at hu0
    rw [hu0] at hX₁_u
    have hx₁0 : x₁ = 0 := by rw [← hX₁, hX₁_u]; norm_num
    rw [hx₁0] at hx₁
    have hnum0 : x ^ 2 + (m : ℚ) ^ 2 = 0 := by
      have hdiv0 : (x ^ 2 + (m : ℚ) ^ 2) / (2 * y) = 0 := sq_eq_zero_iff.mp hx₁.symm
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_ne_zero two_ne_zero hy0)
    have hm_rat : (0 : ℚ) < m := Nat.cast_pos.mpr hm
    nlinarith [sq_nonneg x, sq_pos_of_pos hm_rat]
  -- Curve equation at `P₁`: `Y₁² = u² (u⁴ - m²)`.
  have heq₁_int : Y₁ ^ 2 = (u : ℤ) ^ 2 * ((u : ℤ) ^ 4 - (m : ℤ) ^ 2) := by
    have heq₁ := (congruentCurve_nonsingular_iff m x₁ y₁).mp hns₁
    rw [← hX₁, ← hY₁, hX₁_u] at heq₁
    have hq : ((Y₁ ^ 2 : ℤ) : ℚ) = (((u : ℤ) ^ 2 * ((u : ℤ) ^ 4 - (m : ℤ) ^ 2) : ℤ) : ℚ) := by
      push_cast at heq₁ ⊢
      linear_combination heq₁
    exact_mod_cast hq
  have hu_dvd_Y₁ : u ∣ Y₁.natAbs := by
    have h1 : (u : ℤ) ^ 2 ∣ Y₁ ^ 2 := ⟨(u : ℤ) ^ 4 - (m : ℤ) ^ 2, heq₁_int⟩
    have h2 : (u : ℤ) ∣ Y₁ := (Int.pow_dvd_pow_iff two_ne_zero).mp h1
    simpa using Int.natAbs_dvd_natAbs.mpr h2
  obtain ⟨w, hw_eq⟩ := hu_dvd_Y₁
  have hw_pos : 0 < w := by
    have hY₁_pos : 0 < Y₁.natAbs := Int.natAbs_pos.mpr hY₁_ne
    rw [hw_eq] at hY₁_pos
    exact Nat.pos_of_mul_pos_left hY₁_pos
  have hpyth : w ^ 2 + m ^ 2 = u ^ 4 := by
    have hY₁_sq : Y₁ ^ 2 = (u : ℤ) ^ 2 * (w : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq Y₁, hw_eq]
      push_cast
      ring
    rw [hY₁_sq] at heq₁_int
    have hu2_ne : (u : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hu_pos.ne')
    have hw_int : (w : ℤ) ^ 2 = (u : ℤ) ^ 4 - (m : ℤ) ^ 2 :=
      mul_left_cancel₀ hu2_ne heq₁_int
    have hsum_int : ((w ^ 2 + m ^ 2 : ℕ) : ℤ) = ((u ^ 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hsum_int
  -- From `P₂`: `(2 Y₁) ∣ (X₁² + m²)` in `ℤ`, giving `2 * u * w ∣ u ^ 4 + m ^ 2` in `ℕ`.
  have hX₂_sq_rat : (((X₁ ^ 2 + (m : ℤ) ^ 2 : ℤ) : ℚ) / ((2 * Y₁ : ℤ) : ℚ)) ^ 2 = (X₂ : ℚ) := by
    push_cast
    rw [hX₁, hY₁, hX₂, hx₂]
  obtain ⟨hdvd_int, -⟩ :=
    int_dvd_and_eq_sq_of_rat_div_sq_eq_int (mul_ne_zero two_ne_zero hY₁_ne) hX₂_sq_rat
  have hdvd_nat : 2 * u * w ∣ u ^ 4 + m ^ 2 := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hL : (2 * Y₁).natAbs = 2 * u * w := by
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, hw_eq]
      ring
    have hR : (X₁ ^ 2 + (m : ℤ) ^ 2).natAbs = u ^ 4 + m ^ 2 := by
      have hval : X₁ ^ 2 + (m : ℤ) ^ 2 = ((u ^ 4 + m ^ 2 : ℕ) : ℤ) := by
        rw [hX₁_u]
        push_cast
        ring
      rw [hval, Int.natAbs_natCast]
    rwa [hL, hR] at hnat
  exact not_torsion_diophantine_squarefree hm hsq hu_pos hw_pos hpyth hdvd_nat

/-- **Torsion of `congruentCurve n`**: for EVERY `n ≥ 1`, every rational torsion point `P` on
`(congruentCurve n).toAffine.Point` satisfies `2 • P = 0` (`E_n(ℚ)_tors = E_n[2]`). -/
theorem two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve {n : ℕ} (hn : 0 < n)
    {P : (congruentCurve n).toAffine.Point} (hP : IsOfFinAddOrder P) :
    2 • P = 0 := by
  obtain ⟨d, m, hdm, hsq⟩ := exists_sq_mul_squarefree n
  have hd_pos : 0 < d := by
    by_contra hd0
    simp only [not_lt, Nat.le_zero] at hd0
    rw [hd0] at hdm
    simp at hdm
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    simp only [not_lt, Nat.le_zero] at hm0
    rw [hm0, mul_zero] at hdm
    omega
  subst hdm
  let e := congruentCurveScaleEquiv (d := d) (m := m) hd_pos
  set Q : (congruentCurve m).toAffine.Point := e.symm P
  have hPQ : P = e Q := (e.apply_symm_apply P).symm
  have hQ_tor : IsOfFinAddOrder Q := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
    obtain ⟨k, hk_pos, hkP⟩ := hP
    refine ⟨k, hk_pos, ?_⟩
    apply e.injective
    rw [map_nsmul, ← hPQ, hkP, map_zero]
  have h2Q : 2 • Q = 0 := by
    rcases Q with _ | ⟨x, y, hns⟩
    · simp [← Affine.Point.zero_def]
    · have hy0 : y = 0 :=
        y_eq_zero_of_isOfFinAddOrder_congruentCurve_squarefree hm_pos hsq hns hQ_tor
      subst hy0
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])
  rw [hPQ, ← map_nsmul, h2Q, map_zero]

/-- On `congruentCurve n` (`0 < n`), a rational point has finite order iff it is `2`-torsion. -/
theorem isOfFinAddOrder_congruentCurve_iff_two_nsmul_eq_zero {n : ℕ} (hn : 0 < n)
    (P : (congruentCurve n).toAffine.Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 :=
  ⟨two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve hn,
   fun h ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h⟩⟩

/-- For every `n ≥ 1`, every nonzero rational torsion point `(x, y)` on `congruentCurve n` has
`y = 0`. -/
theorem y_eq_zero_of_isOfFinAddOrder_congruentCurve {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (congruentCurve n).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) : y = 0 := by
  by_contra hy
  have h2 := two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve hn htor
  obtain ⟨x', y', hns', heq, -, -⟩ := two_nsmul_congruentCurve_of_y_ne_zero hn hns hy
  rw [heq] at h2
  exact Affine.Point.some_ne_zero hns' h2

/-- **Congruent-Number ↔ Positive Mordell–Weil Rank Equivalence**: for every `0 < n`,
`IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0`. -/
theorem isCongruentNumber_iff_finrank_ne_zero {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfg : AddGroup.FG (congruentCurve n).toAffine.Point :=
    Affine.fg_point_of_numberField (W := (congruentCurve n).toAffine)
  have : Module.Finite ℤ (congruentCurve n).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  rw [isCongruentNumber_iff_exists_point_y_ne_zero hn, ne_eq,
    Module.finrank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  constructor
  · rintro ⟨x, y, hns, hy⟩ hall
    exact hy (y_eq_zero_of_isOfFinAddOrder_congruentCurve hn hns (hall (.some x y hns)))
  · intro hnot
    rw [IsAddTorsion] at hnot
    push Not at hnot
    obtain ⟨P, hP⟩ := hnot
    rcases P with _ | ⟨x, y, hns⟩
    · exact absurd IsOfFinAddOrder.zero hP
    · refine ⟨x, y, hns, fun hy0 ↦ hP ?_⟩
      subst hy0
      rw [isOfFinAddOrder_congruentCurve_iff_two_nsmul_eq_zero hn, two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])

/-! ## Section 3: Fermat's Descent on `u⁴ - v⁴ = w²`, `¬ IsCongruentNumber 1`, & `E32Q` BSD Rank -/

/-- Odd-`v` case of Fermat's descent on `w² + v⁴ = u⁴`: produces `A < u` with
`(u v)² + B⁴ = A⁴`. -/
private theorem fermat_descent_case_odd {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (heq : w ^ 2 + v ^ 4 = u ^ 4) (hcop_wv2 : Nat.Coprime w (v ^ 2)) (hv_odd : v % 2 = 1) :
    ∃ A B W : ℕ, A < u ∧ 0 < A ∧ 0 < B ∧ 0 < W ∧ W ^ 2 + B ^ 4 = A ^ 4 := by
  have hpt : PythagoreanTriple ((v : ℤ) ^ 2) (w : ℤ) ((u : ℤ) ^ 2) := by
    unfold PythagoreanTriple
    have hZ : (w : ℤ) ^ 2 + (v : ℤ) ^ 4 = (u : ℤ) ^ 4 := by exact_mod_cast heq
    linear_combination hZ
  have hgcd : Int.gcd ((v : ℤ) ^ 2) (w : ℤ) = 1 := by
    rw [Int.gcd_comm, ← Int.natCast_pow, Int.gcd_natCast_natCast]
    exact hcop_wv2
  have hv2_odd : ((v : ℤ) ^ 2) % 2 = 1 := by
    have hvZ : (v : ℤ) % 2 = 1 := by exact_mod_cast hv_odd
    rw [sq, Int.mul_emod, hvZ]
    decide
  have hu2_pos : (0 : ℤ) < (u : ℤ) ^ 2 := by positivity
  obtain ⟨a, b, ha_v2, hb_w, hc_u2, -, -, ha_nn⟩ :=
    hpt.coprime_classification' hgcd hv2_odd hu2_pos
  have hwZ : (0 : ℤ) < (w : ℤ) := Nat.cast_pos.mpr hw
  have ha_pos : 0 < a := by nlinarith
  have hb_pos : 0 < b := by nlinarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, a.natAbs = A := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℕ, b.natAbs = B := ⟨_, rfl⟩
  have hA_eq : (A : ℤ) = a := by rw [← hA_def]; exact Int.natAbs_of_nonneg ha_pos.le
  have hB_eq : (B : ℤ) = b := by rw [← hB_def]; exact Int.natAbs_of_nonneg hb_pos.le
  have hA_pos : 0 < A := by rw [← hA_def]; exact Int.natAbs_pos.mpr ha_pos.ne'
  have hB_pos : 0 < B := by rw [← hB_def]; exact Int.natAbs_pos.mpr hb_pos.ne'
  have hA_lt_u : A < u := by
    have hsq_lt : (A : ℤ) ^ 2 < (u : ℤ) ^ 2 := by
      rw [hA_eq, hc_u2]
      nlinarith [sq_pos_of_pos hb_pos]
    have hnat_sq : A ^ 2 < u ^ 2 := by exact_mod_cast hsq_lt
    nlinarith
  have hnewZ : ((u * v : ℕ) : ℤ) ^ 2 + (B : ℤ) ^ 4 = (A : ℤ) ^ 4 := by
    rw [hA_eq, hB_eq]
    push_cast
    linear_combination ((u : ℤ) ^ 2 * ha_v2 + a ^ 2 * hc_u2 - b ^ 2 * hc_u2)
  exact ⟨A, B, u * v, hA_lt_u, hA_pos, hB_pos, Nat.mul_pos hu hv, by exact_mod_cast hnewZ⟩

private theorem exists_pos_nat_sq_of_gcd_eq_one {x y z : ℤ} (hx : 0 < x)
    (hgcd : Int.gcd x y = 1) (hxy : x * y = z ^ 2) :
    ∃ m : ℕ, 0 < m ∧ x = (m : ℤ) ^ 2 := by
  obtain ⟨mZ, hmZ⟩ := Int.sq_of_gcd_eq_one hgcd hxy
  have hx_sq : x = mZ ^ 2 := hmZ.resolve_right fun h ↦ by
    have hnn : 0 ≤ mZ ^ 2 := sq_nonneg mZ
    omega
  have hm_pos : 0 < mZ.natAbs := by
    by_contra h0
    simp only [not_lt, Nat.le_zero, Int.natAbs_eq_zero] at h0
    rw [h0] at hx_sq
    norm_num at hx_sq
    omega
  exact ⟨mZ.natAbs, hm_pos, by rw [hx_sq, Int.natAbs_sq]⟩

/-- Even-`v` case of Fermat's descent on `w² + v⁴ = u⁴`: two Pythagorean decompositions produce
`u₁ < u` with `s² + v₁⁴ = u₁⁴`. -/
private theorem fermat_descent_case_even {u v w : ℕ} (hu : 0 < u) (hv : 0 < v)
    (heq : w ^ 2 + v ^ 4 = u ^ 4) (hcop_wv2 : Nat.Coprime w (v ^ 2))
    (hu_odd : u % 2 = 1) (hv_even : v % 2 = 0) :
    ∃ u₁ v₁ s : ℕ, u₁ < u ∧ 0 < u₁ ∧ 0 < v₁ ∧ 0 < s ∧ s ^ 2 + v₁ ^ 4 = u₁ ^ 4 := by
  have hw_odd : (w : ℤ) % 2 = 1 := by
    have hu4_mod2 : u ^ 4 % 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
      rw [hk,
        show (2 * k + 1) ^ 4 = 2 * (8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 by ring]
      omega
    have hv4_mod2 : v ^ 4 % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
      rw [hk, show (2 * k) ^ 4 = 2 * (8 * k ^ 4) by ring]
      omega
    have hw_mod2 : w % 2 = 1 := by
      by_contra hw_even
      obtain ⟨k, hk⟩ : ∃ k, w = 2 * k := ⟨w / 2, by omega⟩
      have hw2_mod2 : w ^ 2 % 2 = 0 := by
        rw [hk, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring]
        omega
      have hmod := congrArg (· % 2) heq
      omega
    exact_mod_cast hw_mod2
  have hpt : PythagoreanTriple (w : ℤ) ((v : ℤ) ^ 2) ((u : ℤ) ^ 2) := by
    unfold PythagoreanTriple
    have hZ : (w : ℤ) ^ 2 + (v : ℤ) ^ 4 = (u : ℤ) ^ 4 := by exact_mod_cast heq
    linear_combination hZ
  have hgcd : Int.gcd (w : ℤ) ((v : ℤ) ^ 2) = 1 := by
    rw [← Int.natCast_pow, Int.gcd_natCast_natCast]
    exact hcop_wv2
  have hu2_pos : (0 : ℤ) < (u : ℤ) ^ 2 := by positivity
  obtain ⟨a, b, -, hb_v2, hc_u2, hgcd_ab, hpar_ab, ha_nn⟩ :=
    hpt.coprime_classification' hgcd hw_odd hu2_pos
  have hv2_pos : (0 : ℤ) < (v : ℤ) ^ 2 := by positivity
  have ha_ne : a ≠ 0 := by rintro rfl; simp at hb_v2; omega
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nn ha_ne.symm
  have hb_pos : 0 < b := by
    by_contra hb_le
    push Not at hb_le
    have hle0 : 2 * a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hb_le
    omega
  have hex_oe : ∃ o e : ℤ, 0 < o ∧ 0 < e ∧ Int.gcd o e = 1 ∧ o % 2 = 1 ∧ e % 2 = 0 ∧
      (v : ℤ) ^ 2 = 2 * o * e ∧ (u : ℤ) ^ 2 = o ^ 2 + e ^ 2 := by
    rcases hpar_ab with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · exact ⟨b, a, hb_pos, ha_pos, by rw [Int.gcd_comm]; exact hgcd_ab, hb1, ha0,
        by linarith, by linarith⟩
    · exact ⟨a, b, ha_pos, hb_pos, hgcd_ab, ha1, hb0, hb_v2, hc_u2⟩
  obtain ⟨o, e, ho_pos, he_pos, hgcd_oe, ho_odd, he_even, hv2_oe, hu2_oe⟩ := hex_oe
  obtain ⟨e', he'⟩ : ∃ e' : ℤ, e = 2 * e' := ⟨e / 2, by omega⟩
  have he'_pos : 0 < e' := by omega
  obtain ⟨v', hv'⟩ : ∃ v' : ℕ, v = 2 * v' := ⟨v / 2, by omega⟩
  have hv'_sq : ((v' : ℤ) ^ 2) = o * e' := by
    have hvZ : (v : ℤ) = 2 * (v' : ℤ) := by exact_mod_cast hv'
    rw [hvZ, he'] at hv2_oe
    linarith
  have hcop_oe' : Int.gcd o e' = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have hcop2 : IsCoprime o (2 * e') := by
      rw [← he']
      exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd_oe
    exact hcop2.of_mul_right_right
  obtain ⟨s, hs_pos, ho_s⟩ := exists_pos_nat_sq_of_gcd_eq_one ho_pos hcop_oe' hv'_sq.symm
  obtain ⟨r, _, he'_r⟩ := exists_pos_nat_sq_of_gcd_eq_one he'_pos
    (by rw [Int.gcd_comm]; exact hcop_oe') (by rw [mul_comm]; exact hv'_sq.symm)
  have hpt2 : PythagoreanTriple o e (u : ℤ) := by
    unfold PythagoreanTriple
    linear_combination hu2_oe.symm
  have huZ_pos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
  obtain ⟨c, d, hc_o, hd_e, hu_cd, hgcd_cd, -, hc_nn⟩ :=
    hpt2.coprime_classification' hgcd_oe ho_odd huZ_pos
  have hc_ne : c ≠ 0 := by rintro rfl; simp at hd_e; omega
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn hc_ne.symm
  have hd_pos : 0 < d := by
    by_contra hd_le
    push Not at hd_le
    have hle0 : 2 * c * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hd_le
    omega
  have hr_cd : (r : ℤ) ^ 2 = c * d := by
    rw [he', he'_r] at hd_e
    linarith
  obtain ⟨u₁, hu₁_pos, hc_u₁⟩ := exists_pos_nat_sq_of_gcd_eq_one hc_pos hgcd_cd hr_cd.symm
  obtain ⟨v₁, hv₁_pos, hd_v₁⟩ := exists_pos_nat_sq_of_gcd_eq_one hd_pos
    (by rw [Int.gcd_comm]; exact hgcd_cd) (by rw [mul_comm]; exact hr_cd.symm)
  have hu₁_lt_u : u₁ < u := by
    have h1 : u₁ ≤ u₁ ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2Z : (u₁ : ℤ) ^ 4 < (u : ℤ) := by
      have hu_eq : (u : ℤ) = (u₁ : ℤ) ^ 4 + (v₁ : ℤ) ^ 4 := by
        rw [hu_cd, hc_u₁, hd_v₁]; ring
      have hv₁4 : (0 : ℤ) < (v₁ : ℤ) ^ 4 := by positivity
      linarith
    have h2 : u₁ ^ 4 < u := by exact_mod_cast h2Z
    exact lt_of_le_of_lt h1 h2
  have hnewZ : (s : ℤ) ^ 2 + (v₁ : ℤ) ^ 4 = (u₁ : ℤ) ^ 4 := by
    have h1 : (s : ℤ) ^ 2 = (u₁ : ℤ) ^ 4 - (v₁ : ℤ) ^ 4 := by
      rw [← ho_s, hc_o, hc_u₁, hd_v₁]; ring
    linarith
  exact ⟨u₁, v₁, s, hu₁_lt_u, hu₁_pos, hv₁_pos, hs_pos, by exact_mod_cast hnewZ⟩

/-- Strong-induction core of Fermat's infinite descent on `w² + v⁴ = u⁴`. -/
private theorem fermat_descent_add_pow_four :
    ∀ u : ℕ, ∀ v w : ℕ, 0 < u → 0 < v → 0 < w → w ^ 2 + v ^ 4 ≠ u ^ 4 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro v w hu hv hw heq
    set g := Nat.gcd u v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
    by_cases hg1 : g = 1
    · have huv : Nat.Coprime u v := hg1
      have hcop_wv2 : Nat.Coprime w (v ^ 2) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd w (v ^ 2)
        have hd_w : d ∣ w := Nat.gcd_dvd_left w (v ^ 2)
        have hd_v2 : d ∣ v ^ 2 := Nat.gcd_dvd_right w (v ^ 2)
        have hd_u4 : d ^ 2 ∣ (u ^ 2) ^ 2 := by
          rw [← pow_mul, show 2 * 2 = 4 from rfl, ← heq, show v ^ 4 = (v ^ 2) ^ 2 by ring]
          exact dvd_add (pow_dvd_pow_of_dvd hd_w 2) (pow_dvd_pow_of_dvd hd_v2 2)
        have hd_u2 : d ∣ u ^ 2 := (Nat.pow_dvd_pow_iff two_ne_zero).mp hd_u4
        exact Nat.eq_one_of_dvd_coprimes ((huv.pow_left 2).pow_right 2) hd_u2 hd_v2
      have hu_odd : u % 2 = 1 := by
        by_contra hu_even
        have hu2 : u % 2 = 0 := by omega
        have hv_odd : v % 2 = 1 := by
          by_contra hv_even
          have h2g : 2 ∣ Nat.gcd u v :=
            Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hu2) (Nat.dvd_of_mod_eq_zero (by omega))
          rw [huv] at h2g
          omega
        have hv4_mod4 : v ^ 4 % 4 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
          rw [hk, show (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 by
            ring]
          omega
        have hu4_mod4 : u ^ 4 % 4 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
          rw [hk, show (2 * k) ^ 4 = 4 * (4 * k ^ 4) by ring]
          omega
        have hw2_mod4 : w ^ 2 % 4 = 0 ∨ w ^ 2 % 4 = 1 := by
          rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with hw0 | hw1
          · left
            obtain ⟨k, hk⟩ : ∃ k, w = 2 * k := ⟨w / 2, by omega⟩
            rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
            omega
          · right
            obtain ⟨k, hk⟩ : ∃ k, w = 2 * k + 1 := ⟨w / 2, by omega⟩
            rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]
            omega
        have hmod := congrArg (· % 4) heq
        rcases hw2_mod4 with hw0 | hw1 <;> omega
      rcases (by omega : v % 2 = 1 ∨ v % 2 = 0) with hv_odd | hv_even
      · obtain ⟨A, B, W, hlt, hA, hB, hW, hnew⟩ :=
          fermat_descent_case_odd hu hv hw heq hcop_wv2 hv_odd
        exact ih A hlt B W hA hB hW hnew
      · obtain ⟨u₁, v₁, s, hlt, hu₁, hv₁, hs, hnew⟩ :=
          fermat_descent_case_even hu hv heq hcop_wv2 hu_odd hv_even
        exact ih u₁ hlt v₁ s hu₁ hv₁ hs hnew
    · -- `g > 1`: divide `(u, v, w)` by `(g, g, g²)` and invoke `ih`.
      have hg_gt1 : 1 < g := by omega
      obtain ⟨u₁, hu₁_eq⟩ : g ∣ u := Nat.gcd_dvd_left u v
      obtain ⟨v₁, hv₁_eq⟩ : g ∣ v := Nat.gcd_dvd_right u v
      have hu₁_pos : 0 < u₁ := by
        rw [hu₁_eq] at hu
        exact Nat.pos_of_mul_pos_left hu
      have hv₁_pos : 0 < v₁ := by
        rw [hv₁_eq] at hv
        exact Nat.pos_of_mul_pos_left hv
      have hu₁_lt : u₁ < u := by
        rw [hu₁_eq]
        exact lt_mul_of_one_lt_left hu₁_pos hg_gt1
      have hg2_dvd_w : g ^ 2 ∣ w := by
        have hg4_w2 : (g ^ 2) ^ 2 ∣ w ^ 2 := by
          refine ⟨u₁ ^ 4 - v₁ ^ 4, ?_⟩
          have h1 : w ^ 2 + g ^ 4 * v₁ ^ 4 = g ^ 4 * u₁ ^ 4 := by
            calc w ^ 2 + g ^ 4 * v₁ ^ 4 = w ^ 2 + v ^ 4 := by rw [hv₁_eq]; ring
              _ = u ^ 4 := heq
              _ = g ^ 4 * u₁ ^ 4 := by rw [hu₁_eq]; ring
          have hle : v₁ ^ 4 ≤ u₁ ^ 4 := by
            by_contra hlt
            push Not at hlt
            have : g ^ 4 * u₁ ^ 4 < g ^ 4 * v₁ ^ 4 :=
              Nat.mul_lt_mul_of_pos_left hlt (pow_pos hg_pos 4)
            omega
          rw [show (g ^ 2) ^ 2 = g ^ 4 by ring, Nat.mul_sub_left_distrib]
          omega
        exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hg4_w2
      obtain ⟨w₁, hw₁_eq⟩ := hg2_dvd_w
      have hw₁_pos : 0 < w₁ := by
        rw [hw₁_eq] at hw
        exact Nat.pos_of_mul_pos_left hw
      have hnew : w₁ ^ 2 + v₁ ^ 4 = u₁ ^ 4 := by
        have hmul : g ^ 4 * (w₁ ^ 2 + v₁ ^ 4) = g ^ 4 * u₁ ^ 4 := by
          calc g ^ 4 * (w₁ ^ 2 + v₁ ^ 4) = (g ^ 2 * w₁) ^ 2 + (g * v₁) ^ 4 := by ring
            _ = w ^ 2 + v ^ 4 := by rw [← hw₁_eq, ← hv₁_eq]
            _ = u ^ 4 := heq
            _ = g ^ 4 * u₁ ^ 4 := by rw [hu₁_eq]; ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 4) hmul
      exact ih u₁ hu₁_lt v₁ w₁ hu₁_pos hv₁_pos hw₁_pos hnew

/-- **Fermat's Theorem on `u⁴ - v⁴ = w²`**: no strictly positive natural numbers `u, v, w`
satisfy `u ^ 4 - v ^ 4 = w ^ 2`. -/
theorem not_exists_pow_four_sub_pow_four_eq_sq :
    ¬ ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ^ 4 - v ^ 4 = w ^ 2 := by
  rintro ⟨u, v, w, hu, hv, hw, hsub⟩
  have hle : v ^ 4 ≤ u ^ 4 := by
    by_contra hgt
    push Not at hgt
    have hz : u ^ 4 - v ^ 4 = 0 := Nat.sub_eq_zero_of_le hgt.le
    rw [hz] at hsub
    exact (pow_pos hw 2).ne hsub
  have hadd : w ^ 2 + v ^ 4 = u ^ 4 := by omega
  exact fermat_descent_add_pow_four u v w hu hv hw hadd

/-- **Fermat's Non-Congruence Theorem (`1` is not a congruent number)**:
no rational right triangle has area `1`. -/
theorem not_isCongruentNumber_one : ¬ IsCongruentNumber 1 := by
  intro h1
  obtain ⟨a, b, c, ha, hb, hc, hpyth, harea⟩ := (isCongruentNumber_iff_pos one_pos).mp h1
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have ha_num_pos : 0 < a.num := Rat.num_pos.mpr ha
  have hb_num_pos : 0 < b.num := Rat.num_pos.mpr hb
  have hc_num_pos : 0 < c.num := Rat.num_pos.mpr hc
  let A : ℕ := a.num.natAbs * b.den * c.den
  let B : ℕ := b.num.natAbs * a.den * c.den
  let C : ℕ := c.num.natAbs * a.den * b.den
  have hA_pos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha_num_pos.ne') b.den_pos) c.den_pos
  have hB_pos : 0 < B :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hb_num_pos.ne') a.den_pos) c.den_pos
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hc_num_pos.ne') a.den_pos) b.den_pos
  have hA_rat : (A : ℚ) = a * (D : ℚ) := by
    have hnumZ : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg ha_num_pos.le
    have hnum : (a.num.natAbs : ℚ) = (a.num : ℚ) := by rw [← Int.cast_natCast, hnumZ]
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have ha_eq : (a.num : ℚ) = a * (a.den : ℚ) := by
      calc (a.num : ℚ) = ((a.num : ℚ) / (a.den : ℚ)) * (a.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = a * (a.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [A, D]
    push_cast
    rw [hnum, ha_eq]
    ring
  have hB_rat : (B : ℚ) = b * (D : ℚ) := by
    have hnumZ : (b.num.natAbs : ℤ) = b.num := Int.natAbs_of_nonneg hb_num_pos.le
    have hnum : (b.num.natAbs : ℚ) = (b.num : ℚ) := by rw [← Int.cast_natCast, hnumZ]
    have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hb_eq : (b.num : ℚ) = b * (b.den : ℚ) := by
      calc (b.num : ℚ) = ((b.num : ℚ) / (b.den : ℚ)) * (b.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = b * (b.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [B, D]
    push_cast
    rw [hnum, hb_eq]
    ring
  have hC_rat : (C : ℚ) = c * (D : ℚ) := by
    have hnumZ : (c.num.natAbs : ℤ) = c.num := Int.natAbs_of_nonneg hc_num_pos.le
    have hnum : (c.num.natAbs : ℚ) = (c.num : ℚ) := by rw [← Int.cast_natCast, hnumZ]
    have hden : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have hc_eq : (c.num : ℚ) = c * (c.den : ℚ) := by
      calc (c.num : ℚ) = ((c.num : ℚ) / (c.den : ℚ)) * (c.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = c * (c.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [C, D]
    push_cast
    rw [hnum, hc_eq]
    ring
  have hAB_sq : A ^ 2 + B ^ 2 = C ^ 2 := by
    have hq : ((A ^ 2 + B ^ 2 : ℕ) : ℚ) = ((C ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [hA_rat, hB_rat, hC_rat]
      linear_combination (D : ℚ) ^ 2 * hpyth
    exact_mod_cast hq
  have hAB_prod : A * B = 2 * D ^ 2 := by
    have hq : ((A * B : ℕ) : ℚ) = ((2 * D ^ 2 : ℕ) : ℚ) := by
      push_cast
      rw [hA_rat, hB_rat]
      have hab2 : a * b = 2 := by
        simp only [Nat.cast_one] at harea
        linarith
      linear_combination (D : ℚ) ^ 2 * hab2
    exact_mod_cast hq
  have hAB_ne : A ≠ B := by
    intro hEq
    rw [hEq] at hAB_sq
    have hsq2 : ((C : ℚ) / (B : ℚ)) ^ 2 = 2 := by
      have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      have hq : (C : ℚ) ^ 2 = 2 * (B : ℚ) ^ 2 := by
        have h' : ((B ^ 2 + B ^ 2 : ℕ) : ℚ) = ((C ^ 2 : ℕ) : ℚ) := by exact_mod_cast hAB_sq
        push_cast at h'
        linarith
      rw [div_pow, hq]
      field_simp [hB0]
    exact not_rat_sq_eq_two ((C : ℚ) / (B : ℚ)) hsq2
  let w : ℕ := if A < B then B ^ 2 - A ^ 2 else A ^ 2 - B ^ 2
  have hw_pos : 0 < w := by
    dsimp only [w]
    split_ifs with hlt
    · have : A ^ 2 < B ^ 2 := Nat.pow_lt_pow_left hlt two_ne_zero
      omega
    · have hgt : B < A := lt_of_le_of_ne (not_lt.mp hlt) hAB_ne.symm
      have : B ^ 2 < A ^ 2 := Nat.pow_lt_pow_left hgt two_ne_zero
      omega
  have hw_sq_int : (w : ℤ) ^ 2 = ((A : ℤ) ^ 2 - (B : ℤ) ^ 2) ^ 2 := by
    dsimp only [w]
    split_ifs with hlt
    · have hle : A ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hlt.le 2
      rw [Nat.cast_sub hle]
      push_cast
      ring
    · have hle : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (not_lt.mp hlt) 2
      rw [Nat.cast_sub hle]
      push_cast
      ring
  have hfermat_int : (w : ℤ) ^ 2 + (2 * (D : ℤ)) ^ 4 = (C : ℤ) ^ 4 := by
    have hsqZ : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = (C : ℤ) ^ 2 := by exact_mod_cast hAB_sq
    have hprZ : (A : ℤ) * (B : ℤ) = 2 * (D : ℤ) ^ 2 := by exact_mod_cast hAB_prod
    rw [hw_sq_int]
    linear_combination
      ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) * hsqZ -
        4 * ((A : ℤ) * (B : ℤ) + 2 * (D : ℤ) ^ 2) * hprZ
  have hfermat_nat : w ^ 2 + (2 * D) ^ 4 = C ^ 4 := by exact_mod_cast hfermat_int
  exact not_exists_pow_four_sub_pow_four_eq_sq
    ⟨C, 2 * D, w, hC_pos, Nat.mul_pos two_pos hD_pos, hw_pos, by omega⟩

/-- **Mordell–Weil Rank 0 for `E32Q` (`y² = x³ - x`, Cremona `32a2`)**, deduced directly from
Fermat's descent `¬ IsCongruentNumber 1` and the torsion theorem on `congruentCurve 1`. -/
theorem finrank_point_E32Q : Module.finrank ℤ E32Q.toAffine.Point = 0 := by
  rw [← congruentCurve_one_eq_E32Q]
  by_contra hne
  exact not_isCongruentNumber_one ((isCongruentNumber_iff_finrank_ne_zero one_pos).mpr hne)

/-- `L(E32Q, s)` extends to an entire function on `ℂ`, via `Modularity32All.modularity_32a` and
`CuspForm.hasEntireExtension_qExpansion_coeff eta32FormGamma0`. -/
theorem exists_isContinuationOn_univ_E32Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E32Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff eta32FormGamma0
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun m ↦ (qExpansion 1 eta32FormGamma0).coeff m) =
      ((↑) ∘ E32Q.LFunction : ℕ → ℂ) := by
    funext m
    simp [qExpansion_eta32FormGamma0_coeff, modularity_32a]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- Every continuation `F` on `U` of `L(E32Q, s)` agrees on `U` with
`ModularForm.L two_pos eta32FormGamma0`. -/
theorem eqOn_L_eta32_of_isContinuationOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E32Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos eta32FormGamma0) U := by
  refine TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos eta32FormGamma0) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos eta32FormGamma0 (s := s)
    (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  have hL' : ModularForm.L two_pos eta32FormGamma0 s =
      LSeries (fun m ↦ (qExpansion 1 eta32FormGamma0).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  simp [qExpansion_eta32FormGamma0_coeff, modularity_32a]

/-- **The Rank Clause of Birch–Swinnerton-Dyer for `E32Q` (`y² = x³ - x`), Unconditionally**:
every analytic continuation `F` of `L(E32Q, s)` to a connected open set containing `1` satisfies
`analyticOrderAt F 1 = Module.finrank ℤ E32Q.toAffine.Point` (`= 0`). -/
theorem analyticOrderAt_eq_finrank_E32Q ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E32Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E32Q.toAffine.Point := by
  rw [finrank_point_E32Q, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
    eqOn_L_eta32_of_isContinuationOn hF h₁]
  exact L_eta32_one_ne_zero

/-! ## Section 4: Modularity of `congruentCurve n`, Genus-2 Yoshida Bridge, & Tunnell (1983) -/

/-- The integer-valued twisted arithmetic function `m ↦ χ_{-n}(m) · E32Q.LFunction m`. -/
private noncomputable def twistEta32AF {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
      (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m,
    by simp⟩

private theorem twistEta32AF_apply {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) (m : ℕ) :
    twistEta32AF hD_fund m =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m := rfl

private theorem isMultiplicative_twistEta32AF {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) :
    (twistEta32AF hD_fund).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · simp [twistEta32AF_apply]
  · simp only [twistEta32AF_apply, Nat.cast_mul, map_mul,
      E32Q.isMultiplicative_LFunction.map_mul_of_coprime hab]
    ring

/-- Frobenius trace twist identity over `𝔽_p` (`p ≠ 2`, `p ∤ n`):
`a_p(congruentCurveInt n) = χ_{-n}(p) · a_p(curve32)`. -/
theorem frobeniusTrace_congruentCurveInt_zmod {n p : ℕ} [hp : Fact p.Prime]
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (p : ZMod (-(n : ℤ)).natAbs) * (curve32 (ZMod p)).frobeniusTrace := by
  have hn_zmod : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmap : (congruentCurveInt n).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * (n : ZMod p) ^ 2) (0 * (n : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
  have hχ_leg : TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
      (p : ZMod (-(n : ℤ)).natAbs) = legendreSym p (-(n : ℤ)) := by
    simpa using
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_natCast_eq_legendreSym
        (R := ℤ) hD_fund hp2
  calc ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace
      = quadraticChar (ZMod p) (n : ZMod p) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
            (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 (n : ZMod p) hn_zmod,
            ← TauTrack.Zeta12.curve32_eq_shortW p]
    _ = quadraticChar (ZMod p) (n : ZMod p) *
          (quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace) := by
          rw [TauTrack.Zeta12.quadraticChar_neg_one_mul_frobeniusTrace_curve32 p]
    _ = quadraticChar (ZMod p) ((n : ZMod p) * (-1)) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [← mul_assoc, ← map_mul]
    _ = TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
          (p : ZMod (-(n : ℤ)).natAbs) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [hχ_leg, legendreSym]
          congr 2
          push_cast
          ring

/-- **Exact all-`m` integer `LFunction` match for `congruentCurve n` (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)` and every `m : ℕ`,
`(congruentCurve n).LFunction m = χ_{-n}(m) · E32Q.LFunction m`. -/
theorem congruentCurve_LFunction_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    (m : ℕ) :
    (congruentCurve n).LFunction m =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m := by
  have key : (congruentCurve n).LFunction = twistEta32AF hD_fund := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve n).isMultiplicative_LFunction
      _ (isMultiplicative_twistEta32AF hD_fund)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
          (isMultiplicative_twistEta32AF hD_fund).map_one]
      | succ e =>
        have hΔ2 : (2 : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          exact ⟨32 * (n : ℤ) ^ 6, by ring⟩
        have hc₄2 : (2 : ℤ) ∣ (congruentCurveInt n).c₄ := by
          rw [c₄_congruentCurveInt]
          exact ⟨24 * (n : ℤ) ^ 2, by ring⟩
        have h12_2 : ¬ (2 : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          rintro ⟨k, hk⟩
          have hn6_even : (2 : ℤ) ∣ (n : ℤ) ^ 6 := ⟨32 * k, by linarith⟩
          have h2n6 : 2 ∣ n ^ 6 := by exact_mod_cast hn6_even
          have h2n : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h2n6
          omega
        rw [congruentCurve,
          LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) 2 Nat.prime_two
            hΔ2 hc₄2 h12_2 e,
          twistEta32AF_apply, LFunction_E32Q_two_pow e, mul_zero]
    · by_cases hpn : p ∣ n
      · cases i with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistEta32AF hD_fund).map_one]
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
              rw [← sq]
              exact (Nat.pow_dvd_pow_iff (by norm_num : 6 ≠ 0)).mp hp12_n6
            exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2_n))
          have hnonunit : ¬ IsUnit ((p ^ (e + 1) : ℕ) : ZMod (-(n : ℤ)).natAbs) := by
            rw [ZMod.isUnit_iff_coprime, show (-(n : ℤ)).natAbs = n by simp]
            intro hcop
            have hp_dvd_pow : p ∣ p ^ (e + 1) := dvd_pow_self p (Nat.succ_ne_zero e)
            exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_pow hpn)
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) p hp
              hΔp hc₄p h12_p e,
            twistEta32AF_apply, MulChar.map_nonunit _ hnonunit, zero_mul]
      · -- Good reduction: `p ≠ 2` and `p ∤ n`.
        have hnot_dvd_Δ : ¬ (p : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
          rcases hp.dvd_mul.mp hdvd_nat with hp64 | hpn6
          · rw [show (64 : ℕ) = 2 ^ 6 by norm_num] at hp64
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp64))
          · exact hpn (hp.dvd_of_dvd_pow hpn6)
        set χ := TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        have hχp_sq : χ (p : ZMod (-(n : ℤ)).natAbs) ^ 2 = 1 := by
          have hχ_leg : χ (p : ZMod (-(n : ℤ)).natAbs) = legendreSym p (-(n : ℤ)) := by
            simpa [χ] using
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_natCast_eq_legendreSym
                (R := ℤ) hD_fund hp2
          rw [hχ_leg]
          refine legendreSym.sq_one p ?_
          intro h0
          have h0' : (n : ZMod p) = 0 :=
            neg_eq_zero.mp (by simpa using h0 : -(n : ZMod p) = 0)
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h0')
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistEta32AF hD_fund).map_one]
        | one =>
          rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt n) p
            hnot_dvd_Δ, frobeniusTrace_congruentCurveInt_zmod hD_fund hp2 hpn,
            twistEta32AF_apply, LFunction_E32Q_prime p hp2]
        | more e ih0 ih1 =>
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt n) p hnot_dvd_Δ e]
          change _ * (congruentCurve n).LFunction (p ^ (e + 1)) -
            (p : ℤ) * (congruentCurve n).LFunction (p ^ e) = _
          rw [ih0, ih1, frobeniusTrace_congruentCurveInt_zmod hD_fund hp2 hpn,
            twistEta32AF_apply, twistEta32AF_apply, twistEta32AF_apply,
            LFunction_E32Q_prime_pow_add_two p hp2 e]
          simp only [Nat.cast_pow, map_pow]
          set c : ℤ := χ (p : ZMod (-(n : ℤ)).natAbs)
          set ap : ℤ := (curve32 (ZMod p)).frobeniusTrace
          have hc2 : c ^ 2 = 1 := hχp_sq
          calc (c * ap) * (c ^ (e + 1) * E32Q.LFunction (p ^ (e + 1))) -
                (p : ℤ) * (c ^ e * E32Q.LFunction (p ^ e))
              = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                1 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by ring
            _ = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                c ^ 2 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by rw [hc2]
            _ = c ^ (e + 2) *
                (ap * E32Q.LFunction (p ^ (e + 1)) - (p : ℤ) * E32Q.LFunction (p ^ e)) := by ring
  rw [key, twistEta32AF_apply]

/-- **All-`m` Modularity Coefficient Match for `congruentCurve n` (`n ≡ 3 (mod 8)`)**:
every width-1 `q^m`-coefficient of the modular cusp form `twistChiD 32 hD_fund eta32FormGamma0`
equals `(congruentCurve n).LFunction m`. -/
theorem qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] (m : ℕ) :
    (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m =
      ((congruentCurve n).LFunction m : ℂ) := by
  rw [qExpansion_twistChiD_eta32_eq_E32Q_LFunction hD_fund m,
    congruentCurve_LFunction_eq hn_sq hn8 hD_fund m, Int.cast_mul, chiD,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]

/-- **Entire analytic continuation of `L(congruentCurve n, s)` (`n ≡ 3 (mod 8)`)**:
`L(congruentCurve n, s)` extends to an entire function on `ℂ`. -/
theorem exists_isContinuationOn_univ_congruentCurve {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have hD_fund := isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  have h := CuspForm.hasEntireExtension_qExpansion_coeff (twistChiD 32 hD_fund eta32FormGamma0)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m) =
      ((↑) ∘ (congruentCurve n).LFunction : ℕ → ℂ) := by
    funext m
    exact qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction hn_sq hn8 hD_fund m
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- Every analytic continuation `F` on `U` of `L(congruentCurve n, s)` (`n ≡ 3 (mod 8)`) agrees on
`U` with `ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0)`. -/
theorem eqOn_L_twistChiD_of_isContinuationOn {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0)) U := by
  refine TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos (twistChiD 32 hD_fund eta32FormGamma0)) (c := 2)
    fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos
    (twistChiD 32 hD_fund eta32FormGamma0) (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) s =
      LSeries (fun m ↦ (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction hn_sq hn8 hD_fund m

/-! ### Genus-2 Siegel–Yoshida & Ternary Representation Count Bridges -/

/-- Exact agreement of the analytic genus-2 Siegel Fourier coefficient `yoshidaCusp32Coeff T`
(`YoshidaGenusTwo`, Fourier coefficient of `yoshidaCusp32` on `ℍ₂`) with the arithmetic
quaternionic genus-2 Yoshida coefficient `yoshidaCoeff32 T` (`BochererBridge`). -/
theorem yoshidaCusp32Coeff_eq_yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCusp32Coeff T = (yoshidaCoeff32 T : ℂ) := by
  rw [yoshidaCusp32Coeff, yoshidaCoeff32,
    repNumber_evenQuaternaryLattice gramR1.G T,
    repNumber_evenQuaternaryLattice gramR2.G T,
    repNumber_evenQuaternaryLattice gramI12.G T,
    ← quatRep2_eq_card_subtype gramR1.G T,
    ← quatRep2_eq_card_subtype gramR2.G T,
    ← quatRep2_eq_card_subtype gramI12.G T]
  push_cast
  ring

/-- For every `n ≡ 3 (mod 8)`, the genus-2 Siegel–Yoshida lift `yoshidaCusp32` has Fourier
coefficient at `principalMatRed (-n)` equal to Tunnell's weight-`3/2` coefficient
`(tunnellSeries 1).coeff n`. -/
theorem yoshidaCusp32Coeff_principalMat {n : ℕ} (hn8 : n % 8 = 3) :
    yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) = (((tunnellSeries 1).coeff n : ℤ) : ℂ) := by
  rw [yoshidaCusp32Coeff_eq_yoshidaCoeff32, yoshidaCoeff32_principalMat hn8, Rat.cast_intCast]

/-- For `n ≡ 3 (mod 8)`, Tunnell's weight-`3/2` coefficient `(tunnellSeries 1).coeff n` vanishes
iff `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}` (in `Set.ncard`). -/
theorem coeff_tunnellSeries_one_eq_zero_iff_ncard {n : ℕ} (hn8 : n % 8 = 3) :
    (tunnellSeries 1).coeff n = 0 ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard := by
  rw [coeff_tunnellSeries_one_eq_emb_sub hn8, ncard_tunnell8_eq hn8, ncard_tunnell32_eq hn8]
  omega

/-- **Unconditional Central `L`-Value Vanishing Equivalence for `congruentCurve n`
(`n ≡ 3 (mod 8)`)**: for every continuation `F` on `U` (`1 ∈ U`) of `L(congruentCurve n, s)`,
`F 1 = 0 ↔ (tunnellSeries 1).coeff n = 0`. -/
theorem L_congruentCurve_one_eq_zero_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 ↔ (tunnellSeries 1).coeff n = 0 := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have hD_fund := isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  rw [eqOn_L_twistChiD_of_isContinuationOn hn_sq hn8 hD_fund hF h₁,
    L_twist_eta32_one_eq_zero_iff hn_sq hn8 hD_fund]

/-- **Unconditional Böcherer–Yoshida Central `L`-Value Vanishing Equivalence for
`congruentCurve n` (`n ≡ 3 (mod 8)`)**:
`F 1 = 0 ↔ yoshidaCoeff32 (principalMatRed (-n)) = 0`. -/
theorem L_congruentCurve_one_eq_zero_iff_yoshidaCoeff32 {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0 := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have hD_fund := isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  rw [eqOn_L_twistChiD_of_isContinuationOn hn_sq hn8 hD_fund hF h₁,
    L_twist_eta32_eq_zero_iff_yoshidaCoeff32 hn_sq hn8 hD_fund]

/-- **Unconditional Genus-2 Siegel–Yoshida Central `L`-Value Vanishing Equivalence for
`congruentCurve n` (`n ≡ 3 (mod 8)`)**:
`F 1 = 0 ↔ yoshidaCusp32Coeff (principalMatRed (-n)) = 0`. -/
theorem L_congruentCurve_one_eq_zero_iff_yoshidaCusp32Coeff {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = 0 ↔ yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) = 0 := by
  rw [L_congruentCurve_one_eq_zero_iff_yoshidaCoeff32 hn_sq hn8 hF h₁,
    yoshidaCusp32Coeff_eq_yoshidaCoeff32, Rat.cast_eq_zero]

/-! ### Tunnell's (1983) Congruent-Number Equivalence (`n ≡ 3 (mod 8)`) -/

/-- **Tunnell's (1983) Congruent-Number Theorem (`n ≡ 3 (mod 8)`) from the BSD Rank Clause Alone**:
for every squarefree `n ≡ 3 (mod 8)` satisfying the rank clause of BSD on `congruentCurve n`
(no finiteness of `Ш` or leading-coefficient input needed),
`IsCongruentNumber n ↔ (tunnellSeries 1).coeff n = 0`. -/
theorem tunnell_congruent_number_iff_of_rankClause {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n ↔ (tunnellSeries 1).coeff n = 0 := by
  have hn_pos : 0 < n := by omega
  obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_congruentCurve hn_sq hn8
  have h1 : (1 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 1
  have hrank0_iff : Module.finrank ℤ (congruentCurve n).toAffine.Point = 0 ↔ F 1 ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← hrank hF h1,
      (hF.analyticOnNhd 1 h1).analyticOrderAt_eq_zero]
  rw [isCongruentNumber_iff_finrank_ne_zero hn_pos, ne_eq, hrank0_iff, not_not,
    L_congruentCurve_one_eq_zero_iff hn_sq hn8 hF h1]

/-- **Tunnell's (1983) Congruent-Number Theorem (`n ≡ 3 (mod 8)`), Genus-2 Yoshida Form (Rank
Clause Only)**: `IsCongruentNumber n ↔ yoshidaCoeff32 (principalMatRed (-n)) = 0`. -/
theorem tunnell_congruent_number_iff_yoshidaCoeff32_of_rankClause {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0 := by
  rw [tunnell_congruent_number_iff_of_rankClause hn_sq hn8 hrank,
    yoshidaCoeff32_principalMat hn8, Int.cast_eq_zero]

/-- **Tunnell's (1983) Congruent-Number Theorem (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)`, assuming `(congruentCurve n).BirchSwinnertonDyer`,
`IsCongruentNumber n ↔ (tunnellSeries 1).coeff n = 0`
(and `↔ yoshidaCoeff32 (principalMatRed (-n)) = 0`). -/
theorem tunnell_congruent_number_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [NeZero n] (hBSD : (congruentCurve n).BirchSwinnertonDyer) :
    (IsCongruentNumber n ↔ (tunnellSeries 1).coeff n = 0) ∧
      (IsCongruentNumber n ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0) :=
  ⟨tunnell_congruent_number_iff_of_rankClause hn_sq hn8 hBSD.analyticOrderAt_eq_finrank,
   tunnell_congruent_number_iff_yoshidaCoeff32_of_rankClause hn_sq hn8
     hBSD.analyticOrderAt_eq_finrank⟩

/-- **Tunnell's (1983) Ternary Quadratic Form Criterion (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)`, assuming `(congruentCurve n).BirchSwinnertonDyer`,
`n` is a congruent number iff `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}` (both in
`Set.ncard` and in `TauTrack.Siegel.Tunnell`'s `finsum` representation count). -/
theorem tunnell_congruent_number_iff_ternary {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [NeZero n] (hBSD : (congruentCurve n).BirchSwinnertonDyer) :
    (IsCongruentNumber n ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard) ∧
    (IsCongruentNumber n ↔
      (∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (1 : ℕ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}, (1 : ℤ)) =
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (1 : ℕ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n},
          (1 : ℤ)) := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  exact ⟨(tunnell_congruent_number_iff hn_sq hn8 hBSD).1.trans
      (coeff_tunnellSeries_one_eq_zero_iff_ncard hn8),
    (tunnell_congruent_number_iff hn_sq hn8 hBSD).1.trans
      (coeff_tunnellSeries_eq_zero_iff 1 hodd)⟩

/-! ## Section 5: Concrete Unconditional `L(congruentCurve n, 1)` & Congruent-Number Witnesses -/

/-- `5`, `6`, and `7` are congruent numbers (`(3/2, 20/3, 41/6)`, `(3, 4, 5)`,
`(35/12, 24/5, 337/60)`). -/
theorem isCongruentNumber_five_six_seven :
    IsCongruentNumber 5 ∧ IsCongruentNumber 6 ∧ IsCongruentNumber 7 :=
  ⟨⟨3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num⟩,
   ⟨3, 4, 5, by norm_num, by norm_num⟩,
   ⟨35 / 12, 24 / 5, 337 / 60, by norm_num, by norm_num⟩⟩

/-- **Unconditional non-vanishing `L(congruentCurve 3, 1) ≠ 0`**: for every continuation `F` on `U`
(`1 ∈ U`) of `L(congruentCurve 3, s)`, `F 1 ≠ 0` (`c₃ = 2 ≠ 0`). -/
theorem L_congruentCurve_three_one_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 3).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 ≠ 0 := by
  rw [Ne, L_congruentCurve_one_eq_zero_iff Nat.prime_three.squarefree (by decide) hF h₁,
    coeff_tunnellSeries_one_three]
  decide

private theorem e1_eq_zero_of_lt_24_not_three_dvd {n : ℕ} (hn8 : n % 8 = 3) (hn24 : n < 24)
    (h3 : ¬ 3 ∣ n) : e1 n = 0 := by
  rw [e1_eq_ncard_mod8 hn8]
  have hempty : setMod8Eq n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [setMod8Eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hsum, hxy, hyz⟩
    obtain ⟨hx_odd, hy_odd, hz_odd⟩ :=
      TauTrack.HurwitzQuaternions.HurwitzEmbeddings.odd_of_sum_sq hsum (by omega)
    have hx_bd : -3 ≤ x ∧ x ≤ 3 := by
      have hx2 : x ^ 2 < 24 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hx4 : -4 ≤ x ∧ x ≤ 4 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hy_bd : -3 ≤ y ∧ y ≤ 3 := by
      have hy2 : y ^ 2 < 24 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hy4 : -4 ≤ y ∧ y ≤ 4 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hz_bd : -3 ≤ z ∧ z ≤ 3 := by
      have hz2 : z ^ 2 < 24 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hz4 : -4 ≤ z ∧ z ≤ 4 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hxy_eq : x = y := by omega
    have hyz_eq : y = z := by omega
    subst hxy_eq hyz_eq
    have h3n : (3 : ℤ) ∣ (n : ℤ) := ⟨x ^ 2, by linarith⟩
    exact h3 (Int.natCast_dvd_natCast.mp h3n)
  rw [hempty, Set.ncard_empty]

/-- At `n = 11`, Tunnell's weight-`3/2` coefficient is `(tunnellSeries 1).coeff 11 = -2`. -/
theorem coeff_tunnellSeries_one_eleven : (tunnellSeries 1).coeff 11 = -2 := by
  have he1 : e1 11 = 0 := e1_eq_zero_of_lt_24_not_three_dvd (by decide) (by decide) (by decide)
  have hr3 := r3_eq_four_mul_e1_add_three_e2 (n := 11) (by decide)
  have hr3_val : TauTrack.HurwitzQuaternions.LatticeShells.r3 11 = 24 := by decide +kernel
  rw [hr3_val, he1] at hr3
  have he2 : e2 11 = 2 := by omega
  rw [coeff_tunnellSeries_one_eq_emb_sub (by decide), he1, he2]
  norm_num

/-- **Unconditional non-vanishing `L(congruentCurve 11, 1) ≠ 0`** (`c₁₁ = -2 ≠ 0`). -/
theorem L_congruentCurve_eleven_one_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 11).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 ≠ 0 := by
  have hsq11 : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
  rw [Ne, L_congruentCurve_one_eq_zero_iff hsq11 (by decide) hF h₁, coeff_tunnellSeries_one_eleven]
  decide

/-- At `n = 19`, Tunnell's weight-`3/2` coefficient is `(tunnellSeries 1).coeff 19 = -2`. -/
theorem coeff_tunnellSeries_one_nineteen : (tunnellSeries 1).coeff 19 = -2 := by
  have he1 : e1 19 = 0 := e1_eq_zero_of_lt_24_not_three_dvd (by decide) (by decide) (by decide)
  have hr3 := r3_eq_four_mul_e1_add_three_e2 (n := 19) (by decide)
  have hr3_val : TauTrack.HurwitzQuaternions.LatticeShells.r3 19 = 24 := by decide +kernel
  rw [hr3_val, he1] at hr3
  have he2 : e2 19 = 2 := by omega
  rw [coeff_tunnellSeries_one_eq_emb_sub (by decide), he1, he2]
  norm_num

/-- **Unconditional non-vanishing `L(congruentCurve 19, 1) ≠ 0`** (`c₁₉ = -2 ≠ 0`). -/
theorem L_congruentCurve_nineteen_one_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 19).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 ≠ 0 := by
  have hsq19 : Squarefree (19 : ℕ) := (by decide : Nat.Prime 19).squarefree
  rw [Ne, L_congruentCurve_one_eq_zero_iff hsq19 (by decide) hF h₁,
    coeff_tunnellSeries_one_nineteen]
  decide

/-- **First `n ≡ 3 (mod 8)` congruent-number witness (`n = 219 = 3 · 73`, root number `+1`,
rank `2`)**: `219` is unconditionally a congruent number via the right triangle
`(55 / 4, 1752 / 55, 7633 / 220)`, hence `(congruentCurve 219)(ℚ)` has strictly positive rank. -/
theorem isCongruentNumber_219 : IsCongruentNumber 219 :=
  ⟨55 / 4, 1752 / 55, 7633 / 220, by norm_num, by norm_num⟩

theorem finrank_point_congruentCurve_219_ne_zero :
    Module.finrank ℤ (congruentCurve 219).toAffine.Point ≠ 0 :=
  (isCongruentNumber_iff_finrank_ne_zero (by decide)).mp isCongruentNumber_219

private theorem ncard_ternary_eq_finset {c : ℤ} {n bx by_ bz : ℕ} (hc : 0 < c)
    (hx_bd : (n : ℤ) < ((bx : ℤ) + 1) ^ 2)
    (hy_bd : (n : ℤ) < 2 * ((by_ : ℤ) + 1) ^ 2)
    (hz_bd : (n : ℤ) < c * ((bz : ℤ) + 1) ^ 2) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + c * v.2.2 ^ 2 = (n : ℤ)}.ncard =
    ((Finset.Icc (-(bx : ℤ)) bx ×ˢ Finset.Icc (-(by_ : ℤ)) by_ ×ˢ Finset.Icc (-(bz : ℤ)) bz).filter
      (fun v : ℤ × ℤ × ℤ ↦ v.1 ^ 2 + 2 * v.2.1 ^ 2 + c * v.2.2 ^ 2 = (n : ℤ))).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨fun hsum ↦ ⟨?_, hsum⟩, fun h ↦ h.2⟩
  have hx2 : x ^ 2 < ((bx : ℤ) + 1) ^ 2 := by
    nlinarith [sq_nonneg y, sq_nonneg z]
  have hy2 : y ^ 2 < ((by_ : ℤ) + 1) ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg z]
  have hz2 : z ^ 2 < ((bz : ℤ) + 1) ^ 2 := by
    have hcz : c * z ^ 2 < c * ((bz : ℤ) + 1) ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_nonneg z]
  exact ⟨⟨by nlinarith [sq_nonneg (x + bx + 1)], by nlinarith [sq_nonneg (x - bx - 1)]⟩,
         ⟨by nlinarith [sq_nonneg (y + by_ + 1)], by nlinarith [sq_nonneg (y - by_ - 1)]⟩,
         ⟨by nlinarith [sq_nonneg (z + bz + 1)], by nlinarith [sq_nonneg (z - bz - 1)]⟩⟩

/-- At `n = 219 = 3 · 73`, `#{x² + 2y² + 8z² = 219} = 48 = 2 · 24 = 2 · #{x² + 2y² + 32z² = 219}`,
so Tunnell's weight-`3/2` coefficient vanishes: `(tunnellSeries 1).coeff 219 = 0`. -/
theorem coeff_tunnellSeries_one_219 : (tunnellSeries 1).coeff 219 = 0 := by
  rw [coeff_tunnellSeries_one_eq_zero_iff_ncard (by decide)]
  have h8 :
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((219 : ℕ) : ℤ)}.ncard = 48 := by
    rw [ncard_ternary_eq_finset (c := 8) (n := 219) (bx := 14) (by_ := 10) (bz := 5)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  have h32 :
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = ((219 : ℕ) : ℤ)}.ncard = 24 := by
    rw [ncard_ternary_eq_finset (c := 32) (n := 219) (bx := 14) (by_ := 10) (bz := 2)
      (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  rw [h8, h32]

/-- **Unconditional central vanishing `L(congruentCurve 219, 1) = 0`** at the first rank-2
`n ≡ 3 (mod 8)` congruent number `n = 219` (root number `+1`): both `IsCongruentNumber 219` and
`F 1 = 0` hold unconditionally without assuming BSD. -/
theorem L_congruentCurve_219_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 219).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 := by
  have hsq219 : Squarefree (219 : ℕ) := by
    rw [show (219 : ℕ) = 3 * 73 by norm_num, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 73).squarefree⟩
  rw [L_congruentCurve_one_eq_zero_iff hsq219 (by decide) hF h₁]
  exact coeff_tunnellSeries_one_219

end TauTrack.GrossZagier.TunnellCongruentNumber
