module

public import TauTrack.Siegel.EvenQuatGram
public import TauTrack.LevelThirtySeven.Shells
import Mathlib.Tactic

/-!
# Quaternary lattices of prime level `p` and their theta series on `Γ₀(p)`

Thin prime-level specialization of `TauTrack.Siegel.EvenQuatGram`:
`GramPrime p := EvenQuatGram p`, delegating lattice construction, modular theta forms on `Γ₀(p)`,
Cauchy–Schwarz coordinate box bounds, and `shellCount` evaluation to `EvenQuatGram`.

Used at `p = 11` (`GrossZagier/Brandt11`). No novelty is claimed.
S79 stage G0 (`GrossZagier/Sheet`).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace TauTrack.GrossZagier

open TauCeti.IntegralLattice TauTrack.Siegel TauTrack.LevelThirtySeven

/-- An even positive-definite quaternary form of determinant `p²` and level dividing `p`. -/
abbrev GramPrime (p : ℕ) := TauTrack.Siegel.EvenQuatGram p

namespace GramPrime

variable {p : ℕ} (c : GramPrime p)

theorem level_lattice_dvd [hp : Fact p.Prime] : c.lattice.level ∣ p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact EvenQuatGram.level_lattice_dvd c

theorem level_lattice [Fact p.Prime] : c.lattice.level = p :=
  EvenQuatGram.level_lattice c

noncomputable abbrev thetaForm [hp : Fact p.Prime] : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2 :=
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  EvenQuatGram.thetaForm c

theorem coe_thetaForm [hp : Fact p.Prime] :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact EvenQuatGram.coe_thetaForm c

theorem qExpansion_thetaForm_coeff [hp : Fact p.Prime] (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact EvenQuatGram.qExpansion_thetaForm_coeff c m

theorem coord_sq_le [hp : Fact p.Prime] (x : Fin 4 → ℚ) (i : Fin 4) :
    (p : ℚ) * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact EvenQuatGram.coord_sq_le c x i

theorem representationNumber_eq_shellCount [hp : Fact p.Prime] (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < p * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < p * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < p * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < p * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact EvenQuatGram.representationNumber_eq_shellCount c n b0 b1 b2 b3 h0 h1 h2 h3

end GramPrime

end TauTrack.GrossZagier
