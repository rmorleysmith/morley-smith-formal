module

public import TauTrack.Dedekind.LocalFactor
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Tactic

/-!
# The local factor of `ζ_K` for a cyclotomic field

Let `K` be the `n`-th cyclotomic field and `p` a prime with `n = p^k m`, `p ∤ m`. Let `f` be the
order of `p` modulo `m`. TauCeti's splitting law says that every prime above `p` has residue
degree `f`, and that there are `g = φ(m)/f` of them (`inertiaDegIn_eq_orderOf`,
`ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul`).

* `absNorm_eq_pow_orderOf`: every prime of `𝓞 K` above `p` has norm `p^f`.
* `bellSeries_normCoeff_one_cyclotomic`: **the Bell series at `p` of the ideal-counting function of `K`
  is `(1 + X^f + X^{2f} + …)^g = (1 − X^f)^{−g}`.**
* `stepSeries_pow_eq_geomSeries_mul`: if `(1 − X^f)^g = (1 − X)(1 − aX)(1 − bX)(1 − cX)` then
  `(1 − X^f)^{−g}` is the product of the four geometric series: the identity of Euler factors.

Batch S24(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries NumberField Ideal IsDedekindDomain
open TauCeti TauCeti.IdealArithmeticFunction TauCeti.NumberField

namespace TauTrack

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] {n p k m : ℕ} [hp : Fact p.Prime]
  [IsCyclotomicExtension {n} ℚ K]

/-- Every prime of the `n`-th cyclotomic field above `p` has norm `p^f`, `f` the order of `p`
modulo the prime-to-`p` part of `n`. -/
theorem absNorm_eq_pow_orderOf (hn : n = p ^ k * m) (hm : ¬ p ∣ m) {P : Ideal (𝓞 K)}
    (hP : P ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) :
    absNorm P = p ^ orderOf (p : ZMod m) := by
  have := hP.1
  have := hP.2
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have : NeZero n := ⟨by rw [hn]; exact mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hm0⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  rw [← Ideal.pow_inertiaDeg p P, ← inertiaDegIn_eq_orderOf (K := K) hn hm,
    Ideal.inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P (K ≃ₐ[ℚ] K)]

/-- **The local factor of `ζ_K` at `p` for a cyclotomic field.** -/
theorem bellSeries_normCoeff_one_cyclotomic (hn : n = p ^ k * m) (hm : ¬ p ∣ m) {g : ℕ}
    (hg : g * orderOf (p : ZMod m) = m.totient) :
    bellSeries p (normCoeff K (1 : IdealArithmeticFunction K)) =
      stepSeries (orderOf (p : ZMod m)) ^ g := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hφ : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hcount := ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul (K := K) hn hm
  have hf : orderOf (p : ZMod m) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    omega
  refine bellSeries_normCoeff_one hf (fun P hP => absNorm_eq_pow_orderOf hn hm hP) ?_
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf) (hcount.trans hg.symm)

end Cyclotomic

/-! ## The identity of Euler factors -/

theorem eq_of_mul_eq_one {F G Q : PowerSeries ℂ} (hF : F * Q = 1) (hG : G * Q = 1) : F = G :=
  calc F = F * (G * Q) := by rw [hG, mul_one]
    _ = G * (F * Q) := by ring
    _ = G := by rw [hF, mul_one]

/-- If `(1 − X^f)^g = (1 − X)(1 − aX)(1 − bX)(1 − cX)`, then `(1 − X^f)^{−g}` is the product of
the geometric series of `1, a, b, c`. -/
theorem stepSeries_pow_eq_geomSeries_mul {f g : ℕ} (hf : f ≠ 0) {a b c : ℂ}
    (hpoly : (1 - (PowerSeries.X : PowerSeries ℂ) ^ f) ^ g =
      (1 - PowerSeries.C 1 * PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X) *
        (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X)) :
    stepSeries f ^ g = geomSeries 1 * geomSeries a * geomSeries b * geomSeries c := by
  refine eq_of_mul_eq_one (Q := (1 - (PowerSeries.X : PowerSeries ℂ) ^ f) ^ g) ?_ ?_
  · rw [← mul_pow, stepSeries_mul hf, one_pow]
  · rw [hpoly]
    calc geomSeries 1 * geomSeries a * geomSeries b * geomSeries c *
          ((1 - PowerSeries.C 1 * PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X))
        = (geomSeries 1 * (1 - PowerSeries.C 1 * PowerSeries.X)) *
          (geomSeries a * (1 - PowerSeries.C a * PowerSeries.X)) *
          (geomSeries b * (1 - PowerSeries.C b * PowerSeries.X)) *
          (geomSeries c * (1 - PowerSeries.C c * PowerSeries.X)) := by ring
      _ = 1 := by simp only [geomSeries_mul, mul_one]

end TauTrack
