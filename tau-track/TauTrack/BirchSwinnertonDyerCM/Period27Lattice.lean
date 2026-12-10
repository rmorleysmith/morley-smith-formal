module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauTrack.BirchSwinnertonDyerCM.Curve27Local

/-!
# The period lattice of `y² + y = x³` is hexagonal

`E27C` is `y² + y = x³` over `ℂ`; its `j`-invariant is 0 (`j_E27C`).

* `periodLattice_E27C_smul`: **the period lattice of `E27C` (TauCeti's
  `WeierstrassCurve.periodLattice`, the lattice of periods of `dx/(2y + 1)`) is preserved by every
  sixth root of unity.** It is a lattice with complex multiplication by `ℤ[ω]`: a hexagonal lattice.

From TauCeti's `PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero` (a lattice with `g₂ = 0` is preserved
by the sixth roots of unity) and `periodLattice_eq_iff`. Not proved here: that the real period
`Ω = √3·Γ(1/3)³/(2π)` of `BirchSwinnertonDyerCM/Period27.lean` is the positive generator of the real points of this
lattice, so that the lattice is `Ω·ℤ[ω]`; the libraries have no statement joining
`WeierstrassCurve.realPeriod` (a real integral) to `WeierstrassCurve.periodLattice` (grep of
TauCeti's `Analysis/SpecialFunctions/Elliptic` for `realPeriod`, 28 Nov 2026: no hit).
-/

@[expose] public section

open WeierstrassCurve

namespace TauTrack.BirchSwinnertonDyerCM

/-- `y² + y = x³` over `ℂ`. -/
noncomputable abbrev E27C : WeierstrassCurve ℂ := E27Q.baseChange ℂ

theorem Δ_E27C : E27C.Δ = -27 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.baseChange, WeierstrassCurve.map]

instance : E27C.IsElliptic := by
  rw [isElliptic_iff, Δ_E27C]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem j_E27C : E27C.j = 0 := by
  simp [WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- **The period lattice of `y² + y = x³` is preserved by every sixth root of unity.** -/
theorem periodLattice_E27C_smul {c : ℂˣ} (hc : (c : ℂ) ^ 6 = 1) :
    E27C.periodLattice.map (LinearMap.mulLeft ℤ (c : ℂ)) = E27C.periodLattice := by
  obtain ⟨L, hL⟩ := E27C.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨C, -, hC⟩ := periodLattice_eq_iff.mp hL.symm
  have key : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic], W = E27C → W.j = 0 := by
    intro W _ h
    subst h
    exact j_E27C
  have hj : L.weierstrassCurve.j = 0 := by
    rw [← variableChange_j L.weierstrassCurve C]
    exact key _ hC
  have hg : L.g₂ = 0 := PeriodPair.weierstrassCurve_j_eq_zero_iff.mp hj
  rw [← hL, ← PeriodPair.lattice_smul]
  exact PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero hg hc

end TauTrack.BirchSwinnertonDyerCM
