module

public import TauTrack.Dedekind.LocalFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic

/-!
# The Bell series as a ring homomorphism

The ring homomorphism `bellHom`, `bellSeries_prod`, `bellSeries_moebius` (the Bell series of the Möbius
function is `1 − X`) and `eq_of_bellSeries_eq` are in `TauTrack/CauchyDirichlet/Bell.lean`, over any
commutative ring. This file keeps the complex specialisations: Dirichlet characters and `ζ` as
arithmetic functions, their Bell series, and their `L`-series.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

/-! ## Characters as arithmetic functions -/

/-- A Dirichlet character as an arithmetic function. -/
noncomputable abbrev charAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n => χ n

theorem bellSeries_charAF {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    bellSeries p (charAF χ) = geomSeries (χ p) := by
  ext k
  rw [coeff_bellSeries]
  simp [geomSeries, toArithmeticFunction, hp.ne_zero]

theorem bellSeries_zeta {p : ℕ} (hp : p.Prime) :
    bellSeries p ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = geomSeries 1 := by
  ext k
  rw [coeff_bellSeries]
  simp [geomSeries, hp.ne_zero]

theorem LSeriesSummable_charAF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun n => charAF χ n) s :=
  (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
    ZMod.LSeriesSummable_of_one_lt_re χ hs

theorem LSeries_charAF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries (fun n => charAF χ n) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

theorem LSeriesSummable_zetaC {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s :=
  ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs

theorem LSeries_zetaC {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s =
      riemannZeta s := by
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ← ArithmeticFunction.natCoe_apply]

end TauTrack
