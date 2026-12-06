module

public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Four Heegner points on 11a1, and the rational points they give on its quadratic twists

`E` is the curve `y² + y = x³ − x² − 10x − 20` (Cremona 11a1; TauCeti's `curve11a2`). Among the nine Heegner numbers,
11 splits in `ℚ(√−d)` exactly for `d = 2, 7, 19, 43`. For each, the level-11 Abel–Jacobi map sends the CM point
`τ_D` to a point `P_D` of `E` with coordinates in the quadratic field (`scripts/numerics/heegner_points_11a.py`, to
60 digits; this identification is `[script]`). This file proves the algebra that follows, over any commutative ring:

* `equation_heegner_neg7`, `…_neg8`, `…_neg19`, `…_neg43`: **the four points lie on `E`**, over every commutative ring
  containing the relevant square root (for `D = −7`, an element `ω` with `ω² = ω − 2`, i.e. `ω = (1 − √−7)/2`).
* `heegnerTwist D`: the quadratic twist of `E` by `D`, defined as TauCeti's `quadraticTwistOf 0 (−D)`; it is
  `V² = U³ − 4D U² − 160 D² U − 1264 D³` (`equation_heegnerTwist_iff`).
* `equation_heegnerTwist_of_equation`: **the twist map on points**: if `s² = D` and `(x, y)` lies on `E`, then
  `(4Dx, 4Ds(2y + 1))` lies on the twist.
* `equation_minus_neg7`, …: the minus parts `Q_D = P_D − c(P_D) = (x, −1/2 + t√D)` lie on `E` (that `Q_D` is this
  difference is `[script]`, exact, `scripts/numerics/heegner_twists_11a.py`).
* `equation_twistPoint_neg7`, …: **the rational points `(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`,
  `(769209/16, 675794317/64)` lie on the twists**; they are the images of the minus parts under the twist map
  (`twistPoint_neg7_eq`, …).
* `QuadraticAlgebra` instances: the points with coordinates in `ℤ[ω]`, `ω² = ω − 2`, and in `ℤ[√−2]`, `ℤ[√−19]`,
  `ℤ[√−43]`.

That the twist points have infinite order is the next file (stage 1(c)).

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open WeierstrassCurve TauCeti.WorkedExamples

namespace TauTrack.BirchSwinnertonDyer

/-! ### The four points on `E` -/

/-- `D = −7`: with `ω = (1 − √−7)/2`, so `ω² = ω − 2`, the point `(ω, 4ω − 4)` lies on 11a1. -/
theorem equation_heegner_neg7 {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 = ω - 2) :
    (curve11a2.baseChange R).toAffine.Equation ω (4 * ω - 4) := by
  rw [equation_curve11a2_iff]
  linear_combination (16 - ω) * hω

/-- `D = −8`: with `s = √−2`, the point `(−3 + s, 3 + 3s)` lies on 11a1. -/
theorem equation_heegner_neg8 {R : Type*} [CommRing R] (s : R) (hs : s ^ 2 = -2) :
    (curve11a2.baseChange R).toAffine.Equation (-3 + s) (3 + 3 * s) := by
  rw [equation_curve11a2_iff]
  linear_combination (19 - s) * hs

/-- `D = −19`: with `s = √−19`, the point `(−7 + 2s, 37 + 2s)` lies on 11a1. -/
theorem equation_heegner_neg19 {R : Type*} [CommRing R] (s : R) (hs : s ^ 2 = -19) :
    (curve11a2.baseChange R).toAffine.Equation (-7 + 2 * s) (37 + 2 * s) := by
  rw [equation_curve11a2_iff]
  linear_combination (92 - 8 * s) * hs

/-- `D = −43`: with `s = √−43`, the point `(53 + 4s, −347 − 44s)` lies on 11a1. -/
theorem equation_heegner_neg43 {R : Type*} [CommRing R] (s : R) (hs : s ^ 2 = -43) :
    (curve11a2.baseChange R).toAffine.Equation (53 + 4 * s) (-347 - 44 * s) := by
  rw [equation_curve11a2_iff]
  linear_combination (-592 - 64 * s) * hs

/-! ### The quadratic twists -/

/-- The quadratic twist of 11a1 by `D`: TauCeti's twist by a generator `θ` of trace `0` and norm `−D`
(so `θ² = D`). -/
abbrev heegnerTwist (D : ℤ) : WeierstrassCurve ℤ := curve11a2.quadraticTwistOf 0 (-D)

/-- The twist is `V² = U³ − 4D U² − 160 D² U − 1264 D³`. -/
theorem heegnerTwist_eq (D : ℤ) :
    heegnerTwist D = ⟨0, -4 * D, 0, -160 * D ^ 2, -1264 * D ^ 3⟩ := by
  ext <;> simp [heegnerTwist] <;> ring

/-- Over any commutative ring, the affine points of the twist are the solutions of
`V² = U³ − 4D U² − 160 D² U − 1264 D³`. -/
theorem equation_heegnerTwist_iff {R : Type*} [CommRing R] (D : ℤ) (U V : R) :
    ((heegnerTwist D).baseChange R).toAffine.Equation U V ↔
      V ^ 2 = U ^ 3 - 4 * (D : R) * U ^ 2 - 160 * (D : R) ^ 2 * U - 1264 * (D : R) ^ 3 := by
  rw [heegnerTwist_eq, Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_neg, map_mul,
    map_pow, map_ofNat, eq_intCast]
  constructor <;> intro h <;> linear_combination h

/-- **The twist map on points.** If `s² = D` and `(x, y)` lies on 11a1, then `(4Dx, 4Ds(2y + 1))` lies on the twist
by `D`. Over `ℚ(√D)` this is the isomorphism of the curve with its twist. -/
theorem equation_heegnerTwist_of_equation {R : Type*} [CommRing R] (D : ℤ) (s x y : R) (hs : s ^ 2 = (D : R))
    (h : (curve11a2.baseChange R).toAffine.Equation x y) :
    ((heegnerTwist D).baseChange R).toAffine.Equation (4 * D * x) (4 * D * s * (2 * y + 1)) := by
  rw [equation_curve11a2_iff] at h
  rw [equation_heegnerTwist_iff]
  linear_combination (64 * (D : R) ^ 3) * h + (16 * (D : R) ^ 2 * (2 * y + 1) ^ 2) * hs

/-! ### The minus parts, on `E` -/

section Minus

variable {K : Type*} [Field K] [CharZero K]

/-- A point `(x, −1/2 + t s)` with `s² = D` lies on 11a1 as soon as `D t² = x³ − x² − 10x − 79/4`. -/
theorem equation_minus {D x t : ℚ} (s : K) (hs : s ^ 2 = (D : K))
    (h : D * t ^ 2 = x ^ 3 - x ^ 2 - 10 * x - 79 / 4) :
    (curve11a2.baseChange K).toAffine.Equation (x : K) (-1 / 2 + t * s) := by
  rw [equation_curve11a2_iff]
  have h' : (D : K) * (t : K) ^ 2 = (x : K) ^ 3 - (x : K) ^ 2 - 10 * (x : K) - 79 / 4 := by
    have := congrArg (fun q : ℚ => (q : K)) h
    push_cast at this
    exact this
  linear_combination ((t : K) ^ 2) * hs + h'

/-- `D = −7`: the minus part `(−9/7, −1/2 + (121/98)√−7)` lies on 11a1. -/
theorem equation_minus_neg7 (s : K) (hs : s ^ 2 = -7) :
    (curve11a2.baseChange K).toAffine.Equation ((-9 / 7 : ℚ) : K) (-1 / 2 + ((121 / 98 : ℚ) : K) * s) :=
  equation_minus (D := -7) s (by push_cast; exact hs) (by norm_num)

/-- `D = −8`: the minus part `(7/8, −1/2 + (121/64)√−8)` lies on 11a1. -/
theorem equation_minus_neg8 (s : K) (hs : s ^ 2 = -8) :
    (curve11a2.baseChange K).toAffine.Equation ((7 / 8 : ℚ) : K) (-1 / 2 + ((121 / 64 : ℚ) : K) * s) :=
  equation_minus (D := -8) s (by push_cast; exact hs) (by norm_num)

/-- `D = −19`: the minus part `(−1065/304, −1/2 + (33517/23104)√−19)` lies on 11a1. -/
theorem equation_minus_neg19 (s : K) (hs : s ^ 2 = -19) :
    (curve11a2.baseChange K).toAffine.Equation ((-1065 / 304 : ℚ) : K)
      (-1 / 2 + ((33517 / 23104 : ℚ) : K) * s) :=
  equation_minus (D := -19) s (by push_cast; exact hs) (by norm_num)

/-- `D = −43`: the minus part `(−769209/2752, −1/2 + (675794317/946688)√−43)` lies on 11a1. -/
theorem equation_minus_neg43 (s : K) (hs : s ^ 2 = -43) :
    (curve11a2.baseChange K).toAffine.Equation ((-769209 / 2752 : ℚ) : K)
      (-1 / 2 + ((675794317 / 946688 : ℚ) : K) * s) :=
  equation_minus (D := -43) s (by push_cast; exact hs) (by norm_num)

/-- The twist map sends `(x, −1/2 + t s)` to the rational point `(4Dx, 8D²t)`. -/
theorem twistMap_minus {D : ℤ} (x t : ℚ) (s : K) (hs : s ^ 2 = (D : K)) :
    (4 * (D : K) * (x : K), 4 * (D : K) * s * (2 * (-1 / 2 + (t : K) * s) + 1)) =
      (((4 * D * x : ℚ) : K), ((8 * D ^ 2 * t : ℚ) : K)) := by
  refine Prod.ext (by push_cast; ring) ?_
  push_cast
  linear_combination (8 * (D : K) * (t : K)) * hs

end Minus

/-! ### The rational points on the twists -/

/-- `D = −7`: `(36, 484)` lies on `V² = U³ + 28U² − 7840U + 433552`. -/
theorem equation_twistPoint_neg7 : ((heegnerTwist (-7)).baseChange ℚ).toAffine.Equation 36 484 := by
  rw [equation_heegnerTwist_iff]; norm_num

/-- `D = −8`: `(−28, 968)` lies on `V² = U³ + 32U² − 10240U + 647168`. -/
theorem equation_twistPoint_neg8 : ((heegnerTwist (-8)).baseChange ℚ).toAffine.Equation (-28) 968 := by
  rw [equation_heegnerTwist_iff]; norm_num

/-- `D = −19`: `(1065/4, 33517/8)` lies on `V² = U³ + 76U² − 57760U + 8669776`. -/
theorem equation_twistPoint_neg19 :
    ((heegnerTwist (-19)).baseChange ℚ).toAffine.Equation (1065 / 4) (33517 / 8) := by
  rw [equation_heegnerTwist_iff]; norm_num

/-- `D = −43`: `(769209/16, 675794317/64)` lies on `V² = U³ + 172U² − 295840U + 100496848`. -/
theorem equation_twistPoint_neg43 :
    ((heegnerTwist (-43)).baseChange ℚ).toAffine.Equation (769209 / 16) (675794317 / 64) := by
  rw [equation_heegnerTwist_iff]; norm_num

/-- The four twist points are the images `(4Dx, 8D²t)` of the four minus parts. -/
theorem twistPoint_eq :
    ((4 * (-7 : ℤ) * (-9 / 7) : ℚ), (8 * (-7 : ℤ) ^ 2 * (121 / 98) : ℚ)) = (36, 484) ∧
    ((4 * (-8 : ℤ) * (7 / 8) : ℚ), (8 * (-8 : ℤ) ^ 2 * (121 / 64) : ℚ)) = (-28, 968) ∧
    ((4 * (-19 : ℤ) * (-1065 / 304) : ℚ), (8 * (-19 : ℤ) ^ 2 * (33517 / 23104) : ℚ)) = (1065 / 4, 33517 / 8) ∧
    ((4 * (-43 : ℤ) * (-769209 / 2752) : ℚ), (8 * (-43 : ℤ) ^ 2 * (675794317 / 946688) : ℚ)) =
      (769209 / 16, 675794317 / 64) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### The points in the quadratic orders -/

open QuadraticAlgebra in
/-- In `ℤ[ω]`, `ω² = ω − 2` (the ring of integers of `ℚ(√−7)`), the Heegner point `(ω, 4ω − 4)` lies on 11a1. -/
theorem equation_heegner_neg7_order :
    (curve11a2.baseChange (QuadraticAlgebra ℤ (-2) 1)).toAffine.Equation ω (4 * ω - 4) :=
  equation_heegner_neg7 _ (by rw [sq, omega_mul_omega_eq_mk]; ext <;> simp)

open QuadraticAlgebra in
/-- In `ℤ[√−2]`, the Heegner point `(−3 + √−2, 3 + 3√−2)` lies on 11a1. -/
theorem equation_heegner_neg8_order :
    (curve11a2.baseChange (QuadraticAlgebra ℤ (-2) 0)).toAffine.Equation (-3 + ω) (3 + 3 * ω) :=
  equation_heegner_neg8 _ (by rw [sq, omega_mul_omega_eq_mk]; ext <;> simp)

open QuadraticAlgebra in
/-- In `ℤ[√−19]`, the Heegner point `(−7 + 2√−19, 37 + 2√−19)` lies on 11a1. -/
theorem equation_heegner_neg19_order :
    (curve11a2.baseChange (QuadraticAlgebra ℤ (-19) 0)).toAffine.Equation (-7 + 2 * ω) (37 + 2 * ω) :=
  equation_heegner_neg19 _ (by rw [sq, omega_mul_omega_eq_mk]; ext <;> simp)

open QuadraticAlgebra in
/-- In `ℤ[√−43]`, the Heegner point `(53 + 4√−43, −347 − 44√−43)` lies on 11a1. -/
theorem equation_heegner_neg43_order :
    (curve11a2.baseChange (QuadraticAlgebra ℤ (-43) 0)).toAffine.Equation (53 + 4 * ω) (-347 - 44 * ω) :=
  equation_heegner_neg43 _ (by rw [sq, omega_mul_omega_eq_mk]; ext <;> simp)

end TauTrack.BirchSwinnertonDyer
