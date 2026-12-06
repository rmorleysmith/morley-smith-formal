module

public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauTrack.Manin.Level11Integrality
import Mathlib.Tactic

/-!
# The Manin input for 11a1, as a statement about the period lattice

S48's `BSDInputs11.maninConstant` was the equation `Ω = 5·L(f, 1)`. With the torsion order 5 and the Tamagawa
product 5 proved, that equation is the leading-coefficient clause of the Birch–Swinnerton-Dyer statement for 11a1:
the input contained its conclusion (S51 stage 0(c), finding F2). Manin's statement is about periods, not about
`L`-values: the Néron differential of `E` pulls back to `±c·2πi·f(z)dz` on `X₀(11)`, with Manin constant `c = 1` for
11a1 (`[memory]`: here `X₀(11)` is the curve itself; Cremona's tables, and Agashe–Ribet–Stein for small conductor), so
the period lattice of `E` is `2πi·Λ_f`, where `Λ_f` is the lattice of the integrals of `f(z)dz` over closed paths (`periodLattice11`, S36).

This file states the input in that form and proves the rest.

* `omegaLattice11`: the lattice `2πi·Λ_f` of the differential `2πi·f(z)dz`.
* `IsRealPeriod Λ t`: `t` is positive, lies in `Λ`, and every real point of `Λ` is an integer multiple of `t`.
* `isRealPeriod_omegaLattice11`: **the real period of `2πi·Λ_f` is `10πκ`**, `κ = Im ∫₀^{i∞} f(z)dz`. The 10 is
  `2·5`: the path from `0` to `i∞` is one fifth of a closed path (`Λ_f ∩ iℝ = ℤ·5I₀`, S36), and that 5 is the order
  of the class of `(0) − (∞)`.
* `Lf_one_eq`: `L(f, 1) = 2πκ`.
* `realPeriod_eq_five_mul_Lf_one`: **if `Ω` is the real period of `2πi·Λ_f`, then `Ω = 5·L(f, 1)`.**
* `ManinBSDInputs11`: the four inputs, with `maninLattice : IsRealPeriod omegaLattice11 Ω_E` in place of the
  equation. `ManinBSDInputs11.toBSDInputs11` recovers S48's structure, and `birchSwinnertonDyer_11a1_of_lattice` is
  the theorem.

## What the input says, and what it does not

`isRealPeriod_omegaLattice11_iff`: the input holds for `t` exactly when `t = 10πκ`. So it is one equation between
the real period of the curve and a period of the modular form. It mentions no `L`-value, no torsion and no Tamagawa
number; the factor 5 and the value `L(f, 1)` are theorems here. It is weaker than the equality of the two lattices
(it is stated with TauCeti's real period of a Weierstrass curve, `minimalRealPeriod`), and it is what the equality gives for
a curve with one real component: `IsRealPeriod` is the least positive real point of the lattice, which is the real
period `Ω = ω₁` only when `Δ < 0` (for `Δ > 0` the real period is `2ω₁`, `[memory]`); 11a1 has `Δ = −11⁵`.

**The new input is equivalent to the old one**: by `isRealPeriod_omegaLattice11_iff` and `Lf_one_eq`, it says
`Ω = 10πκ = 5·L(f, 1)`, S48's `maninConstant`. With the other inputs and the proved torsion and Tamagawa values it is
still equivalent to the leading-coefficient clause. The gain is that the 5 is now a theorem, from
`Λ_f ∩ iℝ = ℤ·5I₀` (S36), and the input is stated in Manin's terms (periods), not in terms of `L(f, 1)`.

The `rank` input is the order-of-vanishing clause of the conclusion on the arithmetic side (finding F3): it is a
statement about `E(ℚ)`, checked by an exact 2-descent (`scripts/numerics/descent_11a.py`); in this structure it
is an input, and it is now a theorem (below), so `BSDInputs11Three` drops it.
The Lean descent of 37a1 does not carry over as it stands: the real place cuts nothing and one class survives. For
the isogenous curve 11a3 that class is excluded by a parity descent on coordinates, and rank 0 is a theorem
(`TauTrack.ParityDescent.finrank_point_curve11a3`, S52 step 1). For 11a1 itself the 5-isogeny is in Lean since S52 step 1(b)
(`TauTrack.ParityDescent.finrank_point_curve11a2`), and `TauTrack.BirchSwinnertonDyer.BSDInputs11Three` is this file's structure without the
`rank` field.

S51 stage 4(b) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauTrack.Manin TauTrack.BirchSwinnertonDyer
open scoped Real

namespace TauTrack.BirchSwinnertonDyer

/-- The lattice `2πi·Λ_f` of the differential `2πi·f(z)dz` on `X₀(11)`. -/
noncomputable def omegaLattice11 : AddSubgroup ℂ :=
  periodLattice11.map (AddMonoidHom.mulLeft (2 * π * I : ℂ))

theorem mem_omegaLattice11_iff {z : ℂ} : z ∈ omegaLattice11 ↔ ∃ l ∈ periodLattice11, 2 * π * I * l = z := by
  rw [omegaLattice11, AddSubgroup.mem_map]
  rfl

/-- `t` is **the real period** of the lattice `Λ`: it is positive, it lies in `Λ`, and every real point of `Λ` is
an integer multiple of it. -/
def IsRealPeriod (Λ : AddSubgroup ℂ) (t : ℝ) : Prop :=
  0 < t ∧ (t : ℂ) ∈ Λ ∧ ∀ z ∈ Λ, z.im = 0 → ∃ n : ℤ, z = n * t

/-- A lattice has at most one real period. -/
theorem IsRealPeriod.unique {Λ : AddSubgroup ℂ} {s t : ℝ} (hs : IsRealPeriod Λ s) (ht : IsRealPeriod Λ t) :
    s = t := by
  obtain ⟨m, hm⟩ := ht.2.2 s hs.2.1 (ofReal_im s)
  obtain ⟨n, hn⟩ := hs.2.2 t ht.2.1 (ofReal_im t)
  have hm' : s = m * t := by exact_mod_cast hm
  have hn' : t = n * s := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) ht.1.le
    linarith [hs.1]
  have hnpos : (0 : ℝ) < n := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hs.1.le
    linarith [ht.1]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hmpos : (0 : ℤ) < m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hnpos : (0 : ℤ) < n)
  have h1 : t ≤ s := by rw [hm']; nlinarith [ht.1]
  have h2 : s ≤ t := by rw [hn']; nlinarith [hs.1]
  exact le_antisymm h2 h1

/-- `5I₀` is a period: five times the path from `0` to `i∞` is closed on `X₀(11)`. -/
theorem five_mul_kappa_I_mem : (5 * (κ * I) : ℂ) ∈ periodLattice11 := by
  rw [periodLattice11_eq, ← cuspIntegral_zero_infty_eq]
  exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)

/-- **The real period of `2πi·Λ_f` is `10πκ`.** -/
theorem isRealPeriod_omegaLattice11 : IsRealPeriod omegaLattice11 (10 * π * κ) := by
  refine ⟨by have := κ_pos; positivity, ?_, ?_⟩
  · rw [mem_omegaLattice11_iff]
    refine ⟨-(5 * (κ * I)), periodLattice11.neg_mem five_mul_kappa_I_mem, ?_⟩
    push_cast
    linear_combination (-(10 * (π : ℂ) * κ)) * I_sq
  · intro z hz him
    obtain ⟨l, hl, rfl⟩ := mem_omegaLattice11_iff.mp hz
    have hre : l.re = 0 := by
      have h : (2 * π * I * l).im = 2 * π * l.re := by
        simp [mul_im, mul_re]
      rw [h] at him
      exact (mul_eq_zero.mp him).resolve_left (by positivity)
    obtain ⟨n, rfl⟩ := exists_eq_of_mem_of_re_eq_zero hl hre
    refine ⟨-n, ?_⟩
    rw [cuspIntegral_zero_infty_eq]
    push_cast
    linear_combination (10 * (π : ℂ) * κ * n) * I_sq

/-- The input says exactly that `t = 10πκ`. -/
theorem isRealPeriod_omegaLattice11_iff {t : ℝ} : IsRealPeriod omegaLattice11 t ↔ t = 10 * π * κ :=
  ⟨fun h => h.unique isRealPeriod_omegaLattice11, fun h => h ▸ isRealPeriod_omegaLattice11⟩

/-- **`L(f, 1) = 2πκ`**: the central value is `−2πi` times the integral of `f(z)dz` from `0` to `i∞`. -/
theorem Lf_one_eq : Lf 1 = 2 * π * κ := by
  have h := cuspIntegral_zero_infty_eq_L
  rw [cuspIntegral_zero_infty_eq] at h
  have hne : (-2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [Lf]
  rw [eq_div_iff hne] at h
  rw [← h]
  linear_combination (-(2 * (π : ℂ) * κ)) * I_sq

/-- **If `Ω` is the real period of the lattice of `2πi·f(z)dz`, then `Ω = 5·L(f, 1)`.** The 5 is the index of the
path from `0` to `i∞` among closed paths. -/
theorem realPeriod_eq_five_mul_Lf_one {Ω : ℝ} (h : IsRealPeriod omegaLattice11 Ω) : (Ω : ℂ) = 5 * Lf 1 := by
  rw [isRealPeriod_omegaLattice11_iff.mp h, Lf_one_eq]
  push_cast
  ring

/-- The four inputs for 11a1, with Manin's as a statement about the period lattice:

* `modularity`: the Dirichlet coefficients of `L(E, s)` are those of `f = η(z)²η(11z)²`;
* `maninLattice`: the real period of the minimal model is the real period of the lattice of `2πi·f(z)dz`;
* `rank`: `E(ℚ)` has rank 0;
* `sha`: the Shafarevich–Tate group is trivial. -/
structure ManinBSDInputs11 : Prop where
  /-- **Modularity.** -/
  modularity : ∀ n : ℕ, E11Q.LFunction n = newform11 n
  /-- **Manin**: the real period of `E` is the real period of `2πi·Λ_f`. -/
  maninLattice : IsRealPeriod omegaLattice11 E11Q.minimalRealPeriod
  /-- **Rank 0.** -/
  rank : Module.finrank ℤ E11Q.toAffine.Point = 0
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E11Q.sha = 1

/-- The lattice form of the inputs gives S48's: the equation `Ω = 5·L(f, 1)` is now derived. -/
theorem ManinBSDInputs11.toBSDInputs11 (h : ManinBSDInputs11) : BSDInputs11 :=
  ⟨h.modularity, realPeriod_eq_five_mul_Lf_one h.maninLattice, h.rank, h.sha⟩

/-- **The Birch and Swinnerton-Dyer conjecture for 11a1 from the four inputs, Manin's in lattice form.** -/
theorem birchSwinnertonDyer_11a1_of_lattice (h : ManinBSDInputs11) : E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1 h.toBSDInputs11

end TauTrack.BirchSwinnertonDyer
