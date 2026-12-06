module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Leech
public import TauTrack.RamanujanTau.Basic
import Mathlib.Tactic

/-!
# Every even unimodular lattice of rank 24 forces Ramanujan's congruence

TauCeti proves that the theta series of an even unimodular lattice `L` of rank `24` is
`Θ_L = E₁₂ + (r_L(2) − 65520/691) Δ`, so that for `m ≥ 1`

  `r_L(2m) = (65520/691) σ₁₁(m) + (r_L(2) − 65520/691) τ(m)`

(`ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four`). The left side counts vectors, so it is an
integer; so are `σ₁₁(m)`, `τ(m)` (TauCeti, `RamanujanTau`) and `r_L(2)`. Multiplying by `691`,

  `691 (r_L(2m) − r_L(2) τ(m)) = 65520 (σ₁₁(m) − τ(m))`,

and `gcd(691, 65520) = 1` (`65520 = 2⁴·3²·5·7·13`). Read modulo `691` this is Ramanujan's congruence; read modulo
`65520` it says `r_L(2m) ≡ r_L(2) τ(m)`. The number of roots `r_L(2)` does not matter: **any** of the 24 Niemeier lattices
(the 23 with roots and the Leech lattice) forces `τ ≡ σ₁₁ (mod 691)`.

* `int_identity`, `modEq_691_of_eq`, `modEq_65520_of_eq`: the arithmetic step.
* `ramanujanTau_modEq_of_lattice`: **an even unimodular lattice of rank 24 gives `τ(n) ≡ σ₁₁(n) (mod 691)`.**
* `representationNumber_modEq_of_lattice`: `r_L(2n) ≡ r_L(2) τ(n) (mod 65520)`.
* `ramanujanTau_modEq_of_leech`: the Leech instance, unconditional.
* `leech_shell_mul_691`, `dvd_representationNumber_leech`, `ramanujanTau_le_sigma`: for the Leech lattice (no roots)
  `691 r_Λ(2n) = 65520 (σ₁₁(n) − τ(n))`, so **every shell of the Leech lattice has size divisible by `65520`**
  (`196560 = 3·65520`, `16773120 = 256·65520`), and, since a count is non-negative, `τ(n) ≤ σ₁₁(n)`.

`RamanujanTau.ramanujanTau_congr` proves the congruence from `E₄³ = E₁₂ + (720 − 65520/691) Δ`. Since `E₄ = Θ_{E₈}`,
`E₄³` is the theta series of `E₈ ⊕ E₈ ⊕ E₈`, a Niemeier lattice with `720` roots: that proof is the case `r_L(2) = 720`
of this one.

S47 stage 1(d) (`docs/batches/S47-progress.md`; numerics in `scripts/numerics/landscape_tau.py`).
-/

@[expose] public section

open UpperHalfPlane ModularForm
open scoped ArithmeticFunction.sigma

namespace TauTrack.Schottky

/-! ## The arithmetic step -/

/-- Clearing the denominator `691` in `r = (65520/691) s + (r₂ − 65520/691) t`. -/
theorem int_identity {r r₂ s t : ℤ}
    (h : (r : ℂ) = 65520 / 691 * s + ((r₂ : ℂ) - 65520 / 691) * t) :
    691 * (r - r₂ * t) = 65520 * (s - t) := by
  have hC : ((691 * (r - r₂ * t) : ℤ) : ℂ) = ((65520 * (s - t) : ℤ) : ℂ) := by
    push_cast
    rw [h]
    ring
  exact_mod_cast hC

/-- Modulo `691`: `t ≡ s`. -/
theorem modEq_691_of_eq {r r₂ s t : ℤ}
    (h : (r : ℂ) = 65520 / 691 * s + ((r₂ : ℂ) - 65520 / 691) * t) : t ≡ s [ZMOD 691] := by
  have hZ := int_identity h
  have hcop : IsCoprime (691 : ℤ) 65520 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨r - r₂ * t, hZ.symm⟩)

/-- Modulo `65520`: `r ≡ r₂ t`. -/
theorem modEq_65520_of_eq {r r₂ s t : ℤ}
    (h : (r : ℂ) = 65520 / 691 * s + ((r₂ : ℂ) - 65520 / 691) * t) : r ≡ r₂ * t [ZMOD 65520] := by
  have hZ := int_identity h
  have hcop : IsCoprime (65520 : ℤ) 691 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  have hd : (65520 : ℤ) ∣ (r - r₂ * t) * 691 := ⟨s - t, by rw [mul_comm, hZ]⟩
  exact (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_right hd)).symm

/-! ## Any even unimodular lattice of rank 24 -/

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- TauCeti's formula for `r_L(2n)`, with `τ(n)` as the integer `ramanujanTau n`. -/
theorem representationNumber_eq_of_lattice (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) {n : ℕ} (hn : n ≠ 0) :
    (((ZLattice.representationNumber L (2 * n) : ℕ) : ℤ) : ℂ) =
      65520 / 691 * (((σ 11 n : ℕ) : ℤ) : ℂ) +
        ((((ZLattice.representationNumber L 2 : ℕ) : ℤ) : ℂ) - 65520 / 691) *
          ((ramanujanTau n : ℤ) : ℂ) := by
  have h := hL.representationNumber_two_mul_of_finrank_eq_twenty_four hU hr hn
  rw [ramanujanTau_spec] at h
  exact_mod_cast h

/-- **An even unimodular lattice of rank 24 forces Ramanujan's congruence** `τ(n) ≡ σ₁₁(n) (mod 691)`, whatever its
number of roots. -/
theorem ramanujanTau_modEq_of_lattice (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (n : ℕ) : ramanujanTau n ≡ σ 11 n [ZMOD 691] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Int.ModEq]
  exact modEq_691_of_eq (representationNumber_eq_of_lattice hL hU hr hn)

/-- In rank 24, `r_L(2n) ≡ r_L(2) τ(n) (mod 65520)` for `n ≥ 1`. -/
theorem representationNumber_modEq_of_lattice (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) {n : ℕ} (hn : n ≠ 0) :
    (ZLattice.representationNumber L (2 * n) : ℤ) ≡
      ZLattice.representationNumber L 2 * ramanujanTau n [ZMOD 65520] :=
  modEq_65520_of_eq (representationNumber_eq_of_lattice hL hU hr hn)

end Lattice

/-! ## The Leech lattice -/

/-- The Leech lattice's shells: `691 r_Λ(2n) = 65520 (σ₁₁(n) − τ(n))` for `n ≥ 1`. -/
theorem leech_shell_mul_691 {n : ℕ} (hn : n ≠ 0) :
    691 * ((TauCeti.leechLattice.representationNumber (2 * n) : ℕ) : ℤ) =
      65520 * ((σ 11 n : ℕ) - ramanujanTau n) := by
  have h := TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul hn
  rw [ramanujanTau_spec] at h
  have hZ := int_identity (r := (TauCeti.leechLattice.representationNumber (2 * n) : ℕ)) (r₂ := 0)
    (s := (σ 11 n : ℕ)) (t := ramanujanTau n) (by push_cast; rw [h]; ring)
  simpa using hZ

/-- **The Leech lattice forces Ramanujan's congruence**: `τ(n) ≡ σ₁₁(n) (mod 691)`. -/
theorem ramanujanTau_modEq_of_leech (n : ℕ) : ramanujanTau n ≡ σ 11 n [ZMOD 691] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Int.ModEq]
  have h := TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul hn
  rw [ramanujanTau_spec] at h
  exact modEq_691_of_eq (r := (TauCeti.leechLattice.representationNumber (2 * n) : ℕ)) (r₂ := 0)
    (by push_cast; rw [h]; ring)

/-- **Every non-zero shell of the Leech lattice has size divisible by `65520`.** (The shell of norm `0` is `{0}`.) -/
theorem dvd_representationNumber_leech {n : ℕ} (hn : n ≠ 0) :
    (65520 : ℤ) ∣ (TauCeti.leechLattice.representationNumber (2 * n) : ℕ) := by
  have hcop : IsCoprime (65520 : ℤ) 691 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact hcop.dvd_of_dvd_mul_right ⟨_, by rw [mul_comm]; exact leech_shell_mul_691 hn⟩

/-- `τ(n) ≤ σ₁₁(n)`: the Leech lattice's shells have non-negative size. -/
theorem ramanujanTau_le_sigma (n : ℕ) : ramanujanTau n ≤ σ 11 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := leech_shell_mul_691 hn
  omega

end TauTrack.Schottky
