module

public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The rational point of order 5 on the curve 11a1, and `5 ∣ #E(F)`

For the curve `E: y² + y = x³ − x² − 10x − 20` (Cremona 11a1, LMFDB 11.a2; TauCeti's
`curve11a2`), over any field `F` in which `11 ≠ 0`, the point `P = (5, 5)` has order 5:

`2P = (16, −61)`,   `4P = 2(16, −61) = (5, −6) = −P`,

the tangent slopes being `55/11 = 5` and `726/(−121) = −6` (`two_nsmul_P`, `four_nsmul_P`,
`five_nsmul_P`). Hence over a finite field with `11 ≠ 0`, **`5 ∣ #E(F)`** (`five_dvd_card`)
and the Frobenius trace satisfies **`a ≡ |F| + 1 (mod 5)`** (`frobeniusTrace_modEq`).

Over `𝔽_p`, `p ≠ 11`, this is the geometric side of the congruence `a(p) ≡ 1 + p (mod 5)` for the
newform of level 11 (`Congruence.lean`); the two `a(p)` are equal by the modularity of 11a1
(Eichler 1954, not formalised).

Part of S35(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples

namespace TauTrack.ElevenFive

variable {F : Type*} [Field F]

/-- The curve 11a1 over `F`. -/
noncomputable abbrev E11 (F : Type*) [Field F] : WeierstrassCurve F := curve11a2.baseChange F

@[simp] theorem E11_a₁ : (E11 F).a₁ = 0 := by simp [E11, WeierstrassCurve.baseChange]
@[simp] theorem E11_a₂ : (E11 F).a₂ = -1 := by simp [E11, WeierstrassCurve.baseChange]
@[simp] theorem E11_a₃ : (E11 F).a₃ = 1 := by simp [E11, WeierstrassCurve.baseChange]
@[simp] theorem E11_a₄ : (E11 F).a₄ = -10 := by simp [E11, WeierstrassCurve.baseChange]
@[simp] theorem E11_a₆ : (E11 F).a₆ = -20 := by simp [E11, WeierstrassCurve.baseChange]

/-- A point of `y² + y = x³ − x² − 10x − 20` with `2y + 1 ≠ 0` is nonsingular. -/
theorem nonsingular_E11 {x y : F} (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20)
    (hy : 2 * y + 1 ≠ 0) : (E11 F).toAffine.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    simp only [E11_a₁, E11_a₂, E11_a₃, E11_a₄, E11_a₆]
    linear_combination h
  · simp only [E11_a₁, E11_a₃]
    intro h'
    exact hy (by linear_combination h')

variable (h11 : (11 : F) ≠ 0)
include h11

theorem ns_P : (E11 F).toAffine.Nonsingular 5 5 :=
  nonsingular_E11 (by norm_num) (by norm_num; exact h11)

theorem ns_R : (E11 F).toAffine.Nonsingular 16 (-61) :=
  nonsingular_E11 (by norm_num) (by
    have : (2 * (-61) + 1 : F) = -(11 * 11) := by norm_num
    rw [this, neg_ne_zero]
    exact mul_ne_zero h11 h11)

/-- The point `P = (5, 5)`. -/
noncomputable def P11 : (E11 F).toAffine.Point := .some _ _ (ns_P h11)

/-- The point `2P = (16, −61)`. -/
noncomputable def R11 : (E11 F).toAffine.Point := .some _ _ (ns_R h11)

variable [DecidableEq F]

theorem two_nsmul_P : 2 • P11 h11 = R11 h11 := by
  rw [two_nsmul, P11, R11]
  have hy : (5 : F) ≠ (E11 F).toAffine.negY 5 5 := by
    simp only [negY, E11_a₁, E11_a₃]
    intro h
    exact h11 (by linear_combination h)
  rw [Point.add_self_of_Y_ne hy]
  have hs : (E11 F).toAffine.slope 5 5 5 5 = 5 := by
    rw [slope_of_Y_ne rfl hy]
    simp only [negY, E11_a₁, E11_a₂, E11_a₃, E11_a₄]
    have h : (5 : F) - (-5 - 0 * 5 - 1) = 11 := by norm_num
    rw [h, div_eq_iff h11]
    norm_num
  simp only [Point.some.injEq, addX, addY, negAddY, negY, hs, E11_a₁, E11_a₂, E11_a₃]
  constructor <;> norm_num

theorem two_nsmul_R : 2 • R11 h11 = -P11 h11 := by
  rw [two_nsmul, P11, R11, Point.neg_some]
  have hy : (-61 : F) ≠ (E11 F).toAffine.negY 16 (-61) := by
    simp only [negY, E11_a₁, E11_a₃]
    intro h
    have : (11 : F) * 11 = 0 := by linear_combination -h
    exact mul_ne_zero h11 h11 this
  rw [Point.add_self_of_Y_ne hy]
  have hs : (E11 F).toAffine.slope 16 16 (-61) (-61) = -6 := by
    rw [slope_of_Y_ne rfl hy]
    simp only [negY, E11_a₁, E11_a₂, E11_a₃, E11_a₄]
    have h : (-61 : F) - (-(-61) - 0 * 16 - 1) = -(11 * 11) := by norm_num
    rw [h, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h11 h11))]
    norm_num
  simp only [Point.some.injEq, addX, addY, negAddY, negY, hs, E11_a₁, E11_a₂, E11_a₃]
  constructor <;> norm_num

/-- **`P = (5, 5)` has order 5**: `5P = 2(2P) + P = −P + P = 0`. -/
theorem five_nsmul_P : 5 • P11 h11 = 0 := by
  have h : 5 • P11 h11 = 2 • (2 • P11 h11) + P11 h11 := by
    rw [smul_smul]
    abel
  rw [h, two_nsmul_P, two_nsmul_R, neg_add_cancel]

theorem addOrderOf_P : addOrderOf (P11 h11) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact addOrderOf_eq_prime (five_nsmul_P h11) (Point.some_ne_zero _)

omit [DecidableEq F] in
/-- **`5 ∣ #E(F)`** over every field in which `11 ≠ 0` (for an infinite field, `Nat.card = 0`). -/
theorem five_dvd_card : 5 ∣ Nat.card (E11 F).toAffine.Point := by
  classical
  rw [← addOrderOf_P h11]
  exact addOrderOf_dvd_natCard _

omit [DecidableEq F] in
theorem isElliptic_E11 : (E11 F).IsElliptic := by
  rw [isElliptic_iff, E11, WeierstrassCurve.baseChange, map_Δ, Δ_curve11a2]
  simp only [map_neg, map_pow, map_ofNat]
  exact (neg_ne_zero.mpr (pow_ne_zero _ h11)).isUnit

omit [DecidableEq F] in
/-- **The trace of Frobenius is `|F| + 1` modulo 5** over every finite field with `11 ≠ 0`. -/
theorem frobeniusTrace_modEq [Finite F] :
    (E11 F).frobeniusTrace ≡ Nat.card F + 1 [ZMOD 5] := by
  have := isElliptic_E11 h11
  rw [frobeniusTrace_eq_card_point]
  obtain ⟨m, hm⟩ := five_dvd_card h11
  rw [hm, Int.modEq_iff_dvd]
  exact ⟨m, by push_cast; ring⟩

omit h11 in
/-- **Over `𝔽_p`, `p ≠ 11` prime: `a_p(E) = p + 1 − #E(𝔽_p) ≡ 1 + p (mod 5)`.** -/
theorem frobeniusTrace_zmod_modEq {p : ℕ} [hp' : Fact (Nat.Prime p)] (hp : p ≠ 11) :
    (E11 (ZMod p)).frobeniusTrace ≡ 1 + p [ZMOD 5] := by
  have h11 : (11 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have h := frobeniusTrace_modEq h11
  rwa [Nat.card_zmod, add_comm] at h

end TauTrack.ElevenFive
