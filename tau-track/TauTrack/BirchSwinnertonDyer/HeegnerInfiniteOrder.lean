module

public import TauTrack.BirchSwinnertonDyer.HeegnerPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.InfiniteOrder
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import Mathlib.Tactic

/-!
# The rational points on the twists of 11a1 have infinite order

`BirchSwinnertonDyer/HeegnerPoints.lean` put four rational points on the quadratic twists of 11a1 by `D = −7, −8, −19, −43`: the minus
parts of the Heegner points. Here each is shown to have **infinite order**, by TauCeti's two-prime certificate
(`WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_of_coprime`): if a point is non-zero and its reductions at two
primes `p`, `q` of good reduction are killed by `m`, `n` with `p·m` and `q·n` coprime, the point is not torsion
(reduction is injective on torsion of order prime to the residue characteristic).

* `twistModel D`: the explicit model `V² = U³ − 4D U² − 160 D² U − 1264 D³`, equal to `heegnerTwist D`.
* `equation_heegnerTwist_sq_mul`: the twists by `D` and by `c²D` are the same curve up to `(U, V) ↦ (c²U, c³V)`.
  It moves the points for `D = −19, −43` to the integral points `(1065, 33517)` and `(769209, 675794317)` on the
  twists by `−76 = 2²·(−19)` and `−688 = 4²·(−43)`.
* `not_isOfFinAddOrder_of_certificate`: the certificate for an integral point of any integral Weierstrass model.
* `not_isOfFinAddOrder_twistPoint_neg7`, `…_neg8`, `…_neg76`, `…_neg688`: **the four points have infinite order.**
  Certificates `(p, m; q, n)`: `(3, 3; 5, 7)`, `(5, 7; 13, 9)`, `(3, 3; 5, 5)`, `(3, 3; 5, 7)`
  (`scripts/numerics/heegner_twists_11a.py`).
* `finrank_heegnerTwist_pos`: **the four twists have positive rank** (with TauCeti's Mordell–Weil theorem).

The finite computations are made in the kernel over `ZMod p`, as in TauCeti's `Curve37a1.lean`, whose proof this
follows.

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing

namespace TauTrack.BirchSwinnertonDyer

/-! ### The explicit model -/

/-- The twist of 11a1 by `D`, written out: `V² = U³ − 4D U² − 160 D² U − 1264 D³`. -/
abbrev twistModel (D : ℤ) : WeierstrassCurve ℤ := ⟨0, -4 * D, 0, -160 * D ^ 2, -1264 * D ^ 3⟩

/-- TauCeti's quadratic twist of 11a1 is this model. -/
theorem heegnerTwist_eq_twistModel (D : ℤ) : heegnerTwist D = twistModel D := heegnerTwist_eq D

/-- The discriminant of the twist is `−11⁵ (4D)⁶`. -/
theorem Δ_twistModel (D : ℤ) : (twistModel D).Δ = -11 ^ 5 * (4 * D) ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

/-- The twist is an elliptic curve over `ℚ` when `D ≠ 0`. -/
theorem isElliptic_twistModel {D : ℤ} (hD : D ≠ 0) : ((twistModel D).baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_twistModel]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  refine IsUnit.mk0 _ ?_
  simp [hD']

/-- The twists by `D` and by `c²D` are the same curve up to `(U, V) ↦ (c²U, c³V)`. -/
theorem equation_heegnerTwist_sq_mul {R : Type*} [CommRing R] (D c : ℤ) (U V : R)
    (h : ((heegnerTwist D).baseChange R).toAffine.Equation U V) :
    ((heegnerTwist (c ^ 2 * D)).baseChange R).toAffine.Equation ((c : R) ^ 2 * U) ((c : R) ^ 3 * V) := by
  rw [equation_heegnerTwist_iff] at h ⊢
  push_cast
  linear_combination ((c : R) ^ 6) * h

/-- The points for `D = −19` and `D = −43` become integral on the twists by `−76` and `−688`. -/
theorem twistPoint_scaled :
    (((2 : ℤ) : ℚ) ^ 2 * (1065 / 4), ((2 : ℤ) : ℚ) ^ 3 * (33517 / 8)) = ((1065 : ℚ), (33517 : ℚ)) ∧
    (((4 : ℤ) : ℚ) ^ 2 * (769209 / 16), ((4 : ℤ) : ℚ) ^ 3 * (675794317 / 64)) =
      ((769209 : ℚ), (675794317 : ℚ)) ∧
    (2 : ℤ) ^ 2 * (-19) = -76 ∧ (4 : ℤ) ^ 2 * (-43) = -688 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### The certificate for an integral point -/

section Certificate

variable {W : WeierstrassCurve ℤ}

/-- A point with coordinates the images of integers `a`, `b`, on a curve equal to the image of `W` over `ZMod p`, is
killed by whatever kills the point `(a, b)` of `W` over `ZMod p`. -/
private theorem nsmul_some_eq_zero {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [DecidableEq k]
    [CharP k p] {V : WeierstrassCurve k}
    (hV : V = (W.map (Int.castRingHom (ZMod p))).map (ZMod.castHom dvd_rfl k)) (a b : ℤ)
    {x y : k} (hx : x = (a : k)) (hy : y = (b : k)) (h : V.toAffine.Nonsingular x y)
    (h₀ : (W.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (a : ZMod p) (b : ZMod p)) {m : ℕ}
    (hm : m • (Point.some _ _ h₀) = 0) : m • (Point.some x y h : V.toAffine.Point) = 0 := by
  subst hV hx hy
  have := congrArg (Point.mapAlong (ZMod.castHom dvd_rfl k) (RingHom.injective _)) hm
  rw [← natCast_zsmul, Point.mapAlong_zsmul, natCast_zsmul, Point.mapAlong_some,
    Point.mapAlong_zero] at this
  simpa using this

/-- At a prime of good reduction containing `p`, the reduction of the integral point `(a, b)` is killed by whatever
kills the point `(a, b)` of the reduced curve over `ZMod p`. -/
private theorem nsmul_reductionHom_int (v : HeightOneSpectrum ℤ) {p : ℕ} [Fact p.Prime]
    (hp : (p : ℤ) ∈ v.asIdeal)
    [(integralModel (v.valuation ℚ).valuationSubring (W.baseChange ℚ)).IsElliptic]
    [DecidableEq (ResidueField (v.valuation ℚ).valuationSubring)] (a b : ℤ)
    (hP : (W.baseChange ℚ).toAffine.Nonsingular (a : ℚ) (b : ℚ))
    (h₀ : (W.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (a : ZMod p) (b : ZMod p)) {m : ℕ}
    (hm : m • (Point.some _ _ h₀) = 0) :
    m • Point.reductionHom (v.valuation ℚ) (Point.some _ _ hP) = 0 := by
  -- the residue field has characteristic `p`, since `p ∈ v`
  have : CharP (ResidueField (v.valuation ℚ).valuationSubring) p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
    rwa [← map_natCast (residue (v.valuation ℚ).valuationSubring), residue_eq_zero_iff,
      ← map_natCast (algebraMap ℤ _), v.algebraMap_mem_maximalIdeal_valuationSubring_iff]
  have hV := W.map_integralModel_baseChange_eq_map v (ZMod.castHom dvd_rfl _)
  have hval (n : ℤ) : v.valuation ℚ (n : ℚ) ≤ 1 := by
    simpa using v.valuation_le_one (K := ℚ) n
  have hres (n : ℤ) : residue (v.valuation ℚ).valuationSubring
      ⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ =
        (n : ResidueField (v.valuation ℚ).valuationSubring) := by
    have h1 : (⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ :
        (v.valuation ℚ).valuationSubring) = (n : (v.valuation ℚ).valuationSubring) :=
      Subtype.ext (by simp)
    rw [h1, map_intCast]
  rw [Point.reductionHom_some_of_valuation_le_one _ _ (hval a)]
  · exact nsmul_some_eq_zero hV a b (hres a) (hres b) _ h₀ hm
  · rw [hV, hres a, hres b]
    have := (map_nonsingular (W.map (Int.castRingHom (ZMod p)))
      (ZMod.castHom dvd_rfl (ResidueField (v.valuation ℚ).valuationSubring)).injective
      (a : ZMod p) (b : ZMod p)).mpr h₀
    simpa only [map_intCast] using this

/-- **The two-prime certificate for an integral point.** Let `(a, b)` be an integral point of `W`, and `p`, `q`
primes not dividing the discriminant. If the reductions of the point modulo `p` and `q` are killed by `m` and `n`,
and `p·m` and `q·n` are coprime, the point has infinite order in `W(ℚ)`. -/
theorem not_isOfFinAddOrder_of_certificate {a b : ℤ}
    (hP : (W.baseChange ℚ).toAffine.Nonsingular (a : ℚ) (b : ℚ)) {p q m n : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpΔ : IsCoprime (p : ℤ) W.Δ) (hqΔ : IsCoprime (q : ℤ) W.Δ)
    (hmn : (p * m).Coprime (q * n))
    (hp₀ : (W.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (a : ZMod p) (b : ZMod p))
    (hq₀ : (W.map (Int.castRingHom (ZMod q))).toAffine.Nonsingular (a : ZMod q) (b : ZMod q))
    (hm : m • (Point.some _ _ hp₀) = 0) (hn : n • (Point.some _ _ hq₀) = 0) :
    ¬IsOfFinAddOrder (Point.some _ _ hP : (W.baseChange ℚ).toAffine.Point) := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)))
  let w := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)))
  have hv : (p : ℤ) ∈ v.asIdeal := Ideal.mem_span_singleton_self _
  have hw : (q : ℤ) ∈ w.asIdeal := Ideal.mem_span_singleton_self _
  have := W.isElliptic_integralModel_baseChange (K := ℚ) v
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hpΔ hv)
  have := W.isElliptic_integralModel_baseChange (K := ℚ) w
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hqΔ hw)
  exact Point.not_isOfFinAddOrder_of_coprime v w (Point.some_ne_zero _) hv hw hmn
    (nsmul_reductionHom_int v hv a b hP hp₀ hm) (nsmul_reductionHom_int w hw a b hP hq₀ hn)

end Certificate

/-- A point of infinite order gives positive rank (with the Mordell–Weil theorem). -/
theorem finrank_pos_of_not_isOfFinAddOrder {E : WeierstrassCurve ℚ} [E.IsElliptic] {P : E.toAffine.Point}
    (hP : ¬IsOfFinAddOrder P) : 0 < Module.finrank ℤ E.toAffine.Point := by
  refine Nat.pos_of_ne_zero fun h ↦ hP ?_
  obtain ⟨a, ha, hPa⟩ := Module.finrank_eq_zero_iff.mp h P
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, ha, hPa⟩

/-! ### The four points -/

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The discriminant of the twist is prime to `p` when `p` is prime to `2·11·D`. -/
private theorem isCoprime_Δ {p : ℕ} {D : ℤ} (h : Nat.Coprime p (2 * 11 * D.natAbs)) :
    IsCoprime (p : ℤ) (twistModel D).Δ := by
  rw [Δ_twistModel]
  have h2 : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime).mpr (Nat.Coprime.coprime_mul_right_right
      (Nat.Coprime.coprime_mul_right_right h))
  have h11 : IsCoprime (p : ℤ) 11 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime).mpr (Nat.Coprime.coprime_mul_left_right
      (Nat.Coprime.coprime_mul_right_right h))
  have hD : IsCoprime (p : ℤ) D := by
    have := (Nat.isCoprime_iff_coprime).mpr (Nat.Coprime.coprime_mul_left_right h)
    rcases Int.natAbs_eq D with hD | hD
    · rw [hD]; exact_mod_cast this
    · rw [hD]; exact (IsCoprime.neg_right_iff _ _).mpr (by exact_mod_cast this)
  have h4D : IsCoprime (p : ℤ) (4 * D) := by
    have : (4 : ℤ) = 2 * 2 := by norm_num
    rw [this]
    exact (h2.mul_right h2).mul_right hD
  exact ((h11.pow_right (n := 5)).neg_right).mul_right (h4D.pow_right (n := 6))

/-! #### `D = −7`: the point `(36, 484)` -/

/-- `(36, 484)` is a nonsingular point of the twist by `−7`. -/
theorem nonsingular_twistPoint_neg7 :
    ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular ((36 : ℤ) : ℚ) ((484 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

private theorem ns_neg7_three :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular ((36 : ℤ) : ZMod 3)
      ((484 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem ns_neg7_five :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular ((36 : ℤ) : ZMod 5)
      ((484 : ℤ) : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem three_nsmul_neg7_three : 3 • (Point.some _ _ ns_neg7_three) = 0 := by decide +kernel

private theorem seven_nsmul_neg7_five : 7 • (Point.some _ _ ns_neg7_five) = 0 := by decide +kernel

/-- The rational point `(36, 484)` on the twist of 11a1 by `−7`. -/
def twistPoint_neg7 : ((twistModel (-7)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg7

/-- **`(36, 484)` has infinite order** on the twist by `−7`: orders 3 and 7 modulo 3 and 5. -/
theorem not_isOfFinAddOrder_twistPoint_neg7 : ¬IsOfFinAddOrder twistPoint_neg7 :=
  not_isOfFinAddOrder_of_certificate nonsingular_twistPoint_neg7 (isCoprime_Δ (by norm_num))
    (isCoprime_Δ (by norm_num)) (by norm_num) ns_neg7_three ns_neg7_five three_nsmul_neg7_three
    seven_nsmul_neg7_five

/-! #### `D = −8`: the point `(−28, 968)` -/

/-- `(−28, 968)` is a nonsingular point of the twist by `−8`. -/
theorem nonsingular_twistPoint_neg8 :
    ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular ((-28 : ℤ) : ℚ) ((968 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

private theorem ns_neg8_five :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular ((-28 : ℤ) : ZMod 5)
      ((968 : ℤ) : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem ns_neg8_thirteen :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular ((-28 : ℤ) : ZMod 13)
      ((968 : ℤ) : ZMod 13) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem seven_nsmul_neg8_five : 7 • (Point.some _ _ ns_neg8_five) = 0 := by decide +kernel

private theorem nine_nsmul_neg8_thirteen : 9 • (Point.some _ _ ns_neg8_thirteen) = 0 := by
  decide +kernel

/-- The rational point `(−28, 968)` on the twist of 11a1 by `−8`. -/
def twistPoint_neg8 : ((twistModel (-8)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg8

/-- **`(−28, 968)` has infinite order** on the twist by `−8`: orders 7 and 9 modulo 5 and 13. -/
theorem not_isOfFinAddOrder_twistPoint_neg8 : ¬IsOfFinAddOrder twistPoint_neg8 :=
  not_isOfFinAddOrder_of_certificate nonsingular_twistPoint_neg8 (isCoprime_Δ (by norm_num))
    (isCoprime_Δ (by norm_num)) (by norm_num) ns_neg8_five ns_neg8_thirteen seven_nsmul_neg8_five
    nine_nsmul_neg8_thirteen

/-! #### `D = −19`, on the twist by `−76`: the point `(1065, 33517)` -/

/-- `(1065, 33517)` is a nonsingular point of the twist by `−76`. -/
theorem nonsingular_twistPoint_neg76 :
    ((twistModel (-76)).baseChange ℚ).toAffine.Nonsingular ((1065 : ℤ) : ℚ) ((33517 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

private theorem ns_neg76_three :
    ((twistModel (-76)).map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular ((1065 : ℤ) : ZMod 3)
      ((33517 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem ns_neg76_five :
    ((twistModel (-76)).map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular ((1065 : ℤ) : ZMod 5)
      ((33517 : ℤ) : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem three_nsmul_neg76_three : 3 • (Point.some _ _ ns_neg76_three) = 0 := by
  decide +kernel

private theorem five_nsmul_neg76_five : 5 • (Point.some _ _ ns_neg76_five) = 0 := by decide +kernel

/-- The rational point `(1065, 33517)` on the twist of 11a1 by `−76 = 2²·(−19)`. -/
def twistPoint_neg76 : ((twistModel (-76)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg76

/-- **`(1065, 33517)` has infinite order** on the twist by `−76`: orders 3 and 5 modulo 3 and 5. -/
theorem not_isOfFinAddOrder_twistPoint_neg76 : ¬IsOfFinAddOrder twistPoint_neg76 :=
  not_isOfFinAddOrder_of_certificate nonsingular_twistPoint_neg76 (isCoprime_Δ (by norm_num))
    (isCoprime_Δ (by norm_num)) (by norm_num) ns_neg76_three ns_neg76_five three_nsmul_neg76_three
    five_nsmul_neg76_five

/-! #### `D = −43`, on the twist by `−688`: the point `(769209, 675794317)` -/

/-- `(769209, 675794317)` is a nonsingular point of the twist by `−688`. -/
theorem nonsingular_twistPoint_neg688 :
    ((twistModel (-688)).baseChange ℚ).toAffine.Nonsingular ((769209 : ℤ) : ℚ)
      ((675794317 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

private theorem ns_neg688_three :
    ((twistModel (-688)).map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular
      ((769209 : ℤ) : ZMod 3) ((675794317 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem ns_neg688_five :
    ((twistModel (-688)).map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular
      ((769209 : ℤ) : ZMod 5) ((675794317 : ℤ) : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

private theorem three_nsmul_neg688_three : 3 • (Point.some _ _ ns_neg688_three) = 0 := by
  decide +kernel

private theorem seven_nsmul_neg688_five : 7 • (Point.some _ _ ns_neg688_five) = 0 := by
  decide +kernel

/-- The rational point `(769209, 675794317)` on the twist of 11a1 by `−688 = 4²·(−43)`. -/
def twistPoint_neg688 : ((twistModel (-688)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg688

/-- **`(769209, 675794317)` has infinite order** on the twist by `−688`: orders 3 and 7 modulo 3 and 5. -/
theorem not_isOfFinAddOrder_twistPoint_neg688 : ¬IsOfFinAddOrder twistPoint_neg688 :=
  not_isOfFinAddOrder_of_certificate nonsingular_twistPoint_neg688 (isCoprime_Δ (by norm_num))
    (isCoprime_Δ (by norm_num)) (by norm_num) ns_neg688_three ns_neg688_five three_nsmul_neg688_three
    seven_nsmul_neg688_five

/-! ### Positive rank -/

/-- **The quadratic twists of 11a1 by `−7`, `−8`, `−19` (as `−76`) and `−43` (as `−688`) have positive rank.** -/
theorem finrank_heegnerTwist_pos :
    0 < Module.finrank ℤ ((heegnerTwist (-7)).baseChange ℚ).toAffine.Point ∧
    0 < Module.finrank ℤ ((heegnerTwist (-8)).baseChange ℚ).toAffine.Point ∧
    0 < Module.finrank ℤ ((heegnerTwist (-76)).baseChange ℚ).toAffine.Point ∧
    0 < Module.finrank ℤ ((heegnerTwist (-688)).baseChange ℚ).toAffine.Point := by
  have key (D : ℤ) (h : 0 < Module.finrank ℤ ((twistModel D).baseChange ℚ).toAffine.Point) :
      0 < Module.finrank ℤ ((heegnerTwist D).baseChange ℚ).toAffine.Point := by
    rw [heegnerTwist_eq_twistModel]
    exact h
  have h7 := isElliptic_twistModel (D := -7) (by norm_num)
  have h8 := isElliptic_twistModel (D := -8) (by norm_num)
  have h76 := isElliptic_twistModel (D := -76) (by norm_num)
  have h688 := isElliptic_twistModel (D := -688) (by norm_num)
  exact ⟨key _ (finrank_pos_of_not_isOfFinAddOrder not_isOfFinAddOrder_twistPoint_neg7),
    key _ (finrank_pos_of_not_isOfFinAddOrder not_isOfFinAddOrder_twistPoint_neg8),
    key _ (finrank_pos_of_not_isOfFinAddOrder not_isOfFinAddOrder_twistPoint_neg76),
    key _ (finrank_pos_of_not_isOfFinAddOrder not_isOfFinAddOrder_twistPoint_neg688)⟩

end TauTrack.BirchSwinnertonDyer
