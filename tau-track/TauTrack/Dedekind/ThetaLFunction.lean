module

public import TauTrack.Dedekind.Ramanujan
public import TauTrack.RamanujanTau.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Leech
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.E8
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import Mathlib.Tactic
public import Mathlib.NumberTheory.LSeries.Linearity

/-!
# The `L`-function of a theta series of rank 24 and Ramanujan's `L`-function

For an even unimodular lattice `L` of rank `24`, TauCeti proves
`Θ_L = E₁₂ + (N₂ − 65520/691) Δ` with `N₂ = r_L(2)` the number of roots, so that
`r_L(2m) = (65520/691) σ₁₁(m) + (N₂ − 65520/691) τ(m)`
(`representationNumber_two_mul_of_finrank_eq_twenty_four`; for the Leech lattice,
`representationNumber_leechLattice_two_mul`). Taking Dirichlet series:

* `LSeries_sigma_eleven`: `∑ σ₁₁(n) n^{−s} = ζ(s) ζ(s − 11)` for `Re s > 12`.
* `LSeries_ramanujanTau_eq_L`: `∑ τ(n) n^{−s}` is Mathlib's `L`-function `L(Δ, s)` for
  `Re s > 7`.
* `LSeries_representationNumber`: **the Epstein zeta function of `L`**,
  `∑_{m ≥ 1} r_L(2m) m^{−s} = (65520/691) ζ(s) ζ(s − 11) + (N₂ − 65520/691) L(Δ, s)`, for
  `Re s > 12`.
* `L_thetaForm`: the same for Mathlib's `L`-function of the modular form `Θ_L`, for `Re s > 13`:
  `L(Θ_L, s) = (65520/691) ζ(s) ζ(s − 11) + (N₂ − 65520/691) L(Δ, s)`.
* `LSeries_representationNumber_leech`: **for the Leech lattice**
  (`N₂ = 0`), `∑ r(2m) m^{−s} = (65520/691)(ζ(s) ζ(s − 11) − L(Δ, s))`.

So the Epstein zeta function of a Niemeier lattice is a combination of the `L`-function of the
Eisenstein series `E₁₂` and Ramanujan's `L`-function, and the coefficient of the latter is
`N₂ − 65520/691`, never zero (`N₂` is an integer, `65520/691` is not).
-/

@[expose] public section

open ArithmeticFunction ModularForm UpperHalfPlane
open scoped ArithmeticFunction.sigma MatrixGroups

namespace TauTrack

/-- `σ₁₁(n)` as a complex number is `sigmaC 11 n`. -/
theorem sigma_eleven_eq_sigmaC (n : ℕ) : (σ 11 n : ℂ) = sigmaC 11 n := by
  rw [sigmaC_apply, sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- `∑ σ₁₁(n) n^{−s} = ζ(s) ζ(s − 11)` for `Re s > 12`. -/
theorem LSeries_sigma_eleven {s : ℂ} (hs : 12 < s.re) :
    LSeries (fun n => (σ 11 n : ℂ)) s = riemannZeta s * riemannZeta (s - 11) := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - 11).re := by simp; linarith
  rw [LSeries_congr (fun {n} _ => sigma_eleven_eq_sigmaC n) s, sigmaC,
    LSeries_mul' (LSeriesSummable_zetaC h1) (LSeriesSummable_powC h2), LSeries_zetaC h1,
    LSeries_powC h2]

theorem LSeriesSummable_sigma_eleven {s : ℂ} (hs : 12 < s.re) :
    LSeriesSummable (fun n => (σ 11 n : ℂ)) s := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - 11).re := by simp; linarith
  refine (LSeriesSummable_congr s (fun {n} _ => sigma_eleven_eq_sigmaC n)).mpr ?_
  exact LSeriesSummable_mul (LSeriesSummable_zetaC h1) (LSeriesSummable_powC h2)

theorem discriminant_coeff_eq_tau (n : ℕ) :
    (qExpansion 1 (⇑CuspForm.discriminant)).coeff n = (ramanujanTau n : ℂ) := by
  rw [CuspForm.coe_discriminant, ← ramanujanTau_spec]

/-- `∑ τ(n) n^{−s}` converges absolutely for `Re s > 13/2`. -/
theorem LSeriesSummable_ramanujanTau {s : ℂ} (hs : 13 / 2 < s.re) :
    LSeriesSummable (fun n => (ramanujanTau n : ℂ)) s := by
  have h := CuspForm.LSeriesSummable_qExpansion_coeff CuspForm.discriminant
    (k := 12) (s := s) (by norm_num; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  simpa only [Nat.cast_one, discriminant_coeff_eq_tau] using h

/-- **Ramanujan's `L`-function**: `∑ τ(n) n^{−s} = L(Δ, s)` for `Re s > 7`. -/
theorem LSeries_ramanujanTau_eq_L {s : ℂ} (hs : 7 < s.re) :
    LSeries (fun n => (ramanujanTau n : ℂ)) s =
      ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s := by
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 12)
    CuspForm.discriminant (s := s) (by norm_num; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  simpa only [discriminant_coeff_eq_tau, Nat.cast_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul] using h

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]


/-- **The Epstein zeta function of an even unimodular lattice of rank 24**:
`∑_{m ≥ 1} r_L(2m) m^{−s} = (65520/691) ζ(s) ζ(s − 11) + (N₂ − 65520/691) L(Δ, s)`
for `Re s > 12`, with `N₂ = r_L(2)` the number of roots. -/
theorem LSeries_representationNumber (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) {s : ℂ} (hs : 12 < s.re) :
    LSeries (fun m => (ZLattice.representationNumber L (2 * m : ℝ) : ℂ)) s =
      65520 / 691 * (riemannZeta s * riemannZeta (s - 11)) +
        ((ZLattice.representationNumber L 2 : ℂ) - 65520 / 691) *
          ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s := by
  have hcoef : ∀ {m : ℕ}, m ≠ 0 →
      (ZLattice.representationNumber L (2 * m : ℝ) : ℂ) =
        ((65520 / 691 : ℂ) • (fun n => (σ 11 n : ℂ)) +
          ((ZLattice.representationNumber L 2 : ℂ) - 65520 / 691) •
            (fun n => (ramanujanTau n : ℂ))) m := by
    intro m hm
    rw [hL.representationNumber_two_mul_of_finrank_eq_twenty_four hU hr hm, ramanujanTau_spec]
    simp [smul_eq_mul]
  rw [LSeries_congr hcoef s,
    LSeries_add ((LSeriesSummable_sigma_eleven hs).smul _)
      ((LSeriesSummable_ramanujanTau (by linarith)).smul _),
    LSeries_smul, LSeries_smul, LSeries_sigma_eleven hs, LSeries_ramanujanTau_eq_L (by linarith)]

/-- **The `L`-function of the theta series** of an even unimodular lattice of rank 24:
`L(Θ_L, s) = (65520/691) ζ(s) ζ(s − 11) + (N₂ − 65520/691) L(Δ, s)` for `Re s > 13`. -/
theorem L_thetaForm (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 2 * 12) {s : ℂ} (hs : 13 < s.re) :
    ModularForm.L (by norm_num : (0 : ℤ) < (12 : ℕ)) (ZLattice.thetaForm hL hU hr) s =
      65520 / 691 * (riemannZeta s * riemannZeta (s - 11)) +
        ((ZLattice.representationNumber L 2 : ℂ) - 65520 / 691) *
          ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s := by
  have h := ModularForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < (12 : ℕ))
    (ZLattice.thetaForm hL hU hr) (s := s) (by norm_num; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  rw [← h]
  simp_rw [ZLattice.qExpansion_thetaForm_coeff hL hU hr]
  have hr' : Module.finrank ℝ E = 24 := by rw [hr]
  exact LSeries_representationNumber hL hU hr' (by linarith)

end Lattice

/-- **The Epstein zeta function of the Leech lattice**:
`∑_{m ≥ 1} r(2m) m^{−s} = (65520/691)(ζ(s) ζ(s − 11) − L(Δ, s))` for `Re s > 12`. -/
theorem LSeries_representationNumber_leech {s : ℂ} (hs : 12 < s.re) :
    LSeries (fun m =>
        ((TauCeti.leechLattice).representationNumber (2 * (m : ℚ)) : ℂ)) s =
      65520 / 691 * (riemannZeta s * riemannZeta (s - 11) -
        ModularForm.L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s) := by
  have hcoef : ∀ {m : ℕ}, m ≠ 0 →
      ((TauCeti.leechLattice).representationNumber (2 * (m : ℚ)) : ℂ) =
        ((65520 / 691 : ℂ) • ((fun n => (σ 11 n : ℂ)) - (fun n => (ramanujanTau n : ℂ)))) m := by
    intro m hm
    rw [TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul hm, ramanujanTau_spec]
    simp [smul_eq_mul]
  rw [LSeries_congr hcoef s, LSeries_smul,
    LSeries_sub (LSeriesSummable_sigma_eleven hs) (LSeriesSummable_ramanujanTau (by linarith)),
    LSeries_sigma_eleven hs, LSeries_ramanujanTau_eq_L (by linarith)]

/-! ### Ranks 8 and 16: no cusp form, so only the zeta product -/

/-- `σ_k(n)` as a complex number is `sigmaC k n`. -/
theorem sigma_eq_sigmaC (k n : ℕ) : (σ k n : ℂ) = sigmaC k n := by
  rw [sigmaC_apply, sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.cpow_natCast]

/-- **`∑ σ_k(n) n^{−s} = ζ(s) ζ(s − k)`** for `Re s > k + 1`. -/
theorem LSeries_sigma (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries (fun n => (σ k n : ℂ)) s = riemannZeta s * riemannZeta (s - k) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - k).re := by simp; linarith
  rw [LSeries_congr (fun {n} _ => sigma_eq_sigmaC k n) s, sigmaC,
    LSeries_mul' (LSeriesSummable_zetaC h1) (LSeriesSummable_powC h2), LSeries_zetaC h1,
    LSeries_powC h2]

section LatticeLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Rank 8** (the `E₈` lattice): `∑_{m ≥ 1} r_L(2m) m^{−s} = 240 ζ(s) ζ(s − 3)`. -/
theorem LSeries_representationNumber_eight (hL : ZLattice.IsEven L)
    (hU : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 8) {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun m => (ZLattice.representationNumber L (2 * m : ℝ) : ℂ)) s =
      240 * (riemannZeta s * riemannZeta (s - 3)) := by
  have hcoef : ∀ {m : ℕ}, m ≠ 0 →
      (ZLattice.representationNumber L (2 * m : ℝ) : ℂ) =
        ((240 : ℂ) • (fun n => (σ 3 n : ℂ))) m := by
    intro m hm
    rw [hL.representationNumber_two_mul_of_finrank_eq_eight hU hr hm]
    simp [smul_eq_mul]
  rw [LSeries_congr hcoef s, LSeries_smul, LSeries_sigma 3 (by norm_num; linarith)]
  norm_num

/-- **Rank 16** (`E₈ ⊕ E₈` and `D₁₆⁺`): `∑_{m ≥ 1} r_L(2m) m^{−s} = 480 ζ(s) ζ(s − 7)`.
The two lattices have the same Epstein zeta function. -/
theorem LSeries_representationNumber_sixteen (hL : ZLattice.IsEven L)
    (hU : ZLattice.IsUnimodular L) (hr : Module.finrank ℝ E = 16) {s : ℂ} (hs : 8 < s.re) :
    LSeries (fun m => (ZLattice.representationNumber L (2 * m : ℝ) : ℂ)) s =
      480 * (riemannZeta s * riemannZeta (s - 7)) := by
  have hcoef : ∀ {m : ℕ}, m ≠ 0 →
      (ZLattice.representationNumber L (2 * m : ℝ) : ℂ) =
        ((480 : ℂ) • (fun n => (σ 7 n : ℂ))) m := by
    intro m hm
    rw [hL.representationNumber_two_mul_of_finrank_eq_sixteen hU hr hm]
    simp [smul_eq_mul]
  rw [LSeries_congr hcoef s, LSeries_smul, LSeries_sigma 7 (by norm_num; linarith)]
  norm_num

end LatticeLow

/-- **The Epstein zeta function of the `E₈` root lattice** is `240 ζ(s) ζ(s − 3)`. -/
theorem LSeries_representationNumber_E₈ {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun m =>
        ((TauCeti.IntegralLattice.typeE₈RootLattice).representationNumber (2 * (m : ℚ)) : ℂ)) s =
      240 * (riemannZeta s * riemannZeta (s - 3)) := by
  have hcoef : ∀ {m : ℕ}, m ≠ 0 →
      ((TauCeti.IntegralLattice.typeE₈RootLattice).representationNumber (2 * (m : ℚ)) : ℂ) =
        ((240 : ℂ) • (fun n => (σ 3 n : ℂ))) m := by
    intro m hm
    rw [TauCeti.IntegralLattice.representationNumber_typeE₈RootLattice_two_mul hm]
    simp [smul_eq_mul]
  rw [LSeries_congr hcoef s, LSeries_smul, LSeries_sigma 3 (by norm_num; linarith)]
  norm_num

end TauTrack
