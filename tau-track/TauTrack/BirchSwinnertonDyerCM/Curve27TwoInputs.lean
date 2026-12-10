module

public import TauTrack.BirchSwinnertonDyerCM.EulerCoeff
public import TauTrack.BirchSwinnertonDyerCM.Hecke27
public import TauTrack.BirchSwinnertonDyerCM.Period27

/-!
# BSD for 27a3 (`y² + y = x³`) from two inputs

Assembles the inputs of `BirchSwinnertonDyerCM/Curve27.lean` that have since been proved:

* the Euler factors of the library's `L`-function (`eulerFactors27`, `BirchSwinnertonDyerCM/EulerCoeff.lean`);
* the Hecke relations of `η(3z)²η(9z)²` (`hecke27`, `BirchSwinnertonDyerCM/Hecke27.lean`, from the multiplicativity of the
  first rung of the ladder at `ρ`);
* the real period (`realPeriod27`, `BirchSwinnertonDyerCM/Period27.lean`).

Results:

* `modularity_27a3`: **`E27Q.LFunction n = [qⁿ] η(3z)²η(9z)²` for every `n`**, with no input.
* `birchSwinnertonDyer_27a3_of_two`: **`E27Q.BirchSwinnertonDyer`** (TauCeti's statement) from
  `BSDInputs27Two`: the central value `L(f, 1) = Ω/9` and `#Ш = 1`.

The two inputs are not proved here. The central value is checked numerically to 30 digits
(`scripts/numerics/s56_bsd27.py`); for `Ш` the source is Rubin's theorem on CM curves.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.LatticeLadder

open TauTrack.CMCurves

/-- Modularity of `27a3` in the sense of the library's `L`-function: every coefficient. -/
theorem modularity_27a3 (n : ℕ) : E27Q.LFunction n = coeff n eta27Series :=
  LFunction_eq_coeff_of_hecke hecke27 n

/-- The two inputs that remain for BSD at `27a3`. -/
structure BSDInputs27Two : Prop where
  /-- `L(f, 1) = Ω/9` for `f = η(3z)²η(9z)²` and `Ω` the real period of the curve. -/
  centralValue : Lf27 1 = ((E27Q.minimalRealPeriod / 9 : ℝ) : ℂ)
  /-- The Tate–Shafarevich group is trivial. -/
  sha : Nat.card E27Q.sha = 1

theorem birchSwinnertonDyer_27a3_of_two (h : BSDInputs27Two) : E27Q.BirchSwinnertonDyer := by
  refine birchSwinnertonDyer_27a3_of_four ⟨hecke27, realPeriod27, ?_, h.sha⟩
  rw [h.centralValue, realPeriod27]
  congr 1
  ring

end TauTrack.BirchSwinnertonDyerCM
