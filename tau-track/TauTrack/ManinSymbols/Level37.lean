module

public import TauTrack.ManinSymbols.LinearSystem
import Mathlib.Tactic.NormNum.Prime

/-!
# Level 37: the integral from `0` to `i∞` vanishes for the eigenvalue `−2`

For every weight-2 cusp form `f` on `Γ₀(37)` with `T₂ f = −2f`, `∫₀^{i∞} f(z) dz = 0`
(`cuspIntegral_eq_zero_level37`, from `cuspIntegral_eq_zero_of_certificate`). The form of
37a1 has `a₂ = −2`; for it this says `L(f, 1) = 0`. S51 stage 11 has that vanishing from the sign of
the functional equation. Here it comes from the linear relations among the 38 Manin symbols alone:
16 of the relations (2-term, 3-term and `T₂`), with integer multipliers, add up to 60 times the
symbol of `(0 : 1)`.

The certificate was found by `scripts/numerics/manin_certificate.py 37 -2 cert37` and is checked here
by the kernel (`decide +kernel`).

S52 step 2(c) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.ManinSymbols

open Line in
/-- The certificate at level 37 for the eigenvalue -2: 16 lines, `D = 60`. -/
def cert37 : List Line := [
  .S 0 78 37 0,
  .T 0 (-18) 0 37 36,
  .H 0 (-12) 0 0 19 0 0,
  .S 1 18 36 1,
  .T 1 (-12) 1 35 18,
  .S 2 12 18 2,
  .H 2 (-6) 4 1 20 26 2,
  .T 4 6 4 8 22,
  .S 5 (-6) 22 5,
  .T 5 6 5 21 6,
  .S 6 (-3) 6 6,
  .S 7 (-6) 21 7,
  .T 7 6 7 20 23,
  .S 8 (-6) 23 8,
  .S 19 12 35 19,
  .T 26 2 26 26 26
]

instance fact_prime_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

theorem cert37_ok : ∀ l ∈ cert37, l.ok 37 = true := by decide +kernel

theorem cert37_idx : ∀ q ∈ cert37.flatMap (Line.form (-2)), q.1 < 37 + 1 := by decide +kernel

theorem cert37_sum : ∀ i < 37 + 1,
    coeffAt (cert37.flatMap (Line.form (-2))) i = if i = 37 then 60 else 0 := by decide +kernel

/-- **At level 37, `∫₀^{i∞} f = 0` for every eigenform with `T₂ f = −2f`.** -/
theorem cuspIntegral_eq_zero_level37 (f : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2)
    (hT : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) =
      ((-2 : ℤ) : ℂ) • res f) :
    cuspIntegral f ((0 : ℚ) : OnePoint ℚ) ∞ = 0 :=
  cuspIntegral_eq_zero_of_certificate f (by norm_num) hT cert37 60 (by norm_num) cert37_ok
    cert37_idx cert37_sum

end TauTrack.ManinSymbols
