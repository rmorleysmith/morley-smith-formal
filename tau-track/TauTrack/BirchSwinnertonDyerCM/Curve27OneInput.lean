module

public import TauTrack.BirchSwinnertonDyerCM.CentralValue27Mellin
public import TauTrack.BirchSwinnertonDyerCM.CentralValue27Fermat
public import TauTrack.BirchSwinnertonDyerCM.Curve27TwoInputs

/-!
# The central value of `27a3`, and BSD for `27a3` from `#Ш = 1`

`docs/batches/S56-central-value-27.md`, route F, step F9. With `f = η(3z)²η(9z)²` (`eta27Form`),
`Lf27 = L(f, ·)` and `Ω` the real period of `E : y² + y = x³` (`E27Q.minimalRealPeriod`):

* **`centralValue27`**: `L(f, 1) = Ω/9`.

The chain: the Mellin side `L(f, 1) = (1/3)∫₀¹ x^{−2/3}·P(x)²P(x³)² dx` (`mellinSide`); the
substitution `X = b/a` of the cubic theta functions of J. M. and P. B. Borwein, which carries this
integral to `∫₀¹ dX/(1 − X³)^{2/3}`, the integral of the invariant differential of the Fermat cubic
`X³ + Y³ = 1` along its real arc (`fermatSide`); Euler's beta integral, `B(1/3, 1/3) = Ω`
(`fermat_integral_eq_period`).

* **`birchSwinnertonDyer_27a3_of_sha`**: TauCeti's Birch–Swinnerton-Dyer statement for `27a3` holds
  if `#Ш(E/ℚ) = 1`.

The other quantities in that statement (rank 0, torsion 3, Tamagawa product 1, the Euler factors, the
Hecke relations, the real period and now the central value) are proved; `#Ш = 1` is the one input
left. It is known (Rubin's theorem for CM curves with `L(E, 1) ≠ 0`, together with descents at 2
and 3), and is not proved here.
-/

@[expose] public section

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.LatticeLadder

/-- **The central value**: `L(η(3z)²η(9z)², 1) = Ω/9`. -/
theorem centralValue27 : Lf27 1 = ((E27Q.minimalRealPeriod / 9 : ℝ) : ℂ) := by
  have h := fermatSide
  unfold FermatSide at h
  rw [mellinSide, h, fermat_integral_eq_period]

/-- **BSD for `27a3`** from `#Ш = 1` alone. -/
theorem birchSwinnertonDyer_27a3_of_sha (h : Nat.card E27Q.sha = 1) :
    E27Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_27a3_of_two ⟨centralValue27, h⟩

end TauTrack.BirchSwinnertonDyerCM
