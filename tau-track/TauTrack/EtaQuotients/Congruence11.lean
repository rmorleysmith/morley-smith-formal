module

public import TauTrack.LevelEleven.Basic
public import TauTrack.RamanujanTau.Basic
import Mathlib.Tactic

/-!
# `η(z)²η(11z)² ≡ Δ(z) (mod 11)`, so `τ(n) ≡ a_n (mod 11)`

`Δ = q∏(1 − qⁿ)²⁴` and the newform of level 11 is `f = q∏(1 − qⁿ)²(1 − q¹¹ⁿ)² = Σ a_n qⁿ` (the form of the elliptic
curve 11a1). Modulo 11, `(1 − x)¹¹ ≡ 1 − x¹¹`, so `(1 − qⁿ)²⁴ = (1 − qⁿ)²·((1 − qⁿ)¹¹)² ≡ (1 − qⁿ)²(1 − q¹¹ⁿ)²`.

* `deltaSeries`: the integer power series `q·P²⁴`, with `P = ∏(1 − qⁿ)` (Mathlib's `pentagonalSeries`, Euler's
  pentagonal number theorem).
* `discriminant_coeff`, `ramanujanTau_eq_coeff`: **the `q`-expansion of `Δ` is `deltaSeries`**; so Ramanujan's `τ(n)` is
  the `n`-th coefficient of `q∏(1 − qⁿ)²⁴`. (In `RamanujanTau/Basic.lean`, `τ` was defined from `Δ = (E₄³ − E₆²)/1728`.)
* `map_pentagonalSeries`: `P` reduces to `P` over any ring.
* `map_deltaSeries`: **`q·P²⁴ = q·P²·P(q¹¹)²` in `𝔽₁₁⟦q⟧`** (the Frobenius of power series over a finite field,
  Mathlib's `FiniteField.PowerSeries.expand_card`).
* `ramanujanTau_modEq_newform11`: **`τ(n) ≡ a_n (mod 11)` for every `n`.**

S48 stage 7(a) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex TauCeti Filter Function PowerSeries
open scoped MatrixGroups Real Pointwise Topology

namespace TauTrack

theorem Rep.pow_add_one {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hA : Rep A F) (k : ℕ) :
    Rep (A ^ (k + 1)) (fun q ↦ F q ^ (k + 1)) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    have h := ih.mul hA
    have hF : (fun q ↦ F q ^ (k + 1 + 1)) = fun q ↦ F q ^ (k + 1) * F q := by
      funext q
      rw [pow_succ]
    rw [pow_succ A (k + 1), hF]
    exact h

/-- Powers of a represented series represent the powers of the function. -/
theorem Rep.pow {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hA : Rep A F) {k : ℕ} (hk : k ≠ 0) :
    Rep (A ^ k) (fun q ↦ F q ^ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  exact hA.pow_add_one j

/-- The integer power series `q ∏ (1 − qⁿ)²⁴`. -/
noncomputable def deltaSeries : ℤ⟦X⟧ :=
  PowerSeries.X * pentagonalSeries ℤ ^ 24

theorem rep_deltaSeries :
    Rep deltaSeries (fun q ↦ q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24) :=
  Rep.var.mul (Rep.euler.pow (by norm_num))

/-- **The `q`-expansion of `Δ` is the integer power series `q ∏ (1 − qⁿ)²⁴`.** -/
theorem discriminant_coeff (n : ℕ) :
    (qExpansion 1 discriminant).coeff n = (deltaSeries.coeff n : ℂ) := by
  symm
  rw [← CuspForm.coe_discriminant]
  refine UpperHalfPlane.qExpansion_coeff_unique (f := CuspForm.discriminant)
    (c := fun n ↦ (deltaSeries.coeff n : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant zero_lt_one
      one_mem_strictPeriods_SL) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_deltaSeries _ hq
  have hΔ : CuspForm.discriminant τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
    change discriminant τ = _
    rw [discriminant_eq_q_prod]
    congr 1
    exact (multipliable_one_sub_pow hq).tprod_pow 24
  beta_reduce at he
  rw [hΔ, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- **Ramanujan's `τ(n)` is the `n`-th coefficient of `q ∏ (1 − qⁿ)²⁴`.** -/
theorem ramanujanTau_eq_coeff (n : ℕ) : ramanujanTau n = deltaSeries.coeff n := by
  have h := ramanujanTau_spec n
  rw [discriminant_coeff] at h
  exact_mod_cast h.symm

/-- Euler's series `∏ (1 − qⁿ)` reduces to itself over any commutative ring. -/
theorem map_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (pentagonalSeries ℤ) = pentagonalSeries R := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

/-- **`q ∏ (1 − qⁿ)²⁴ = q ∏ (1 − qⁿ)² (1 − q¹¹ⁿ)²` in `𝔽₁₁⟦q⟧`.** -/
theorem map_deltaSeries :
    PowerSeries.map (Int.castRingHom (ZMod 11)) deltaSeries =
      PowerSeries.map (Int.castRingHom (ZMod 11)) eta11Series := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hF : pentagonalSeries (ZMod 11) ^ 11 =
      PowerSeries.expand 11 (by norm_num) (pentagonalSeries (ZMod 11)) := by
    have h := FiniteField.PowerSeries.expand_card (pentagonalSeries (ZMod 11))
    simpa [ZMod.card] using h.symm
  rw [deltaSeries, eta11Series]
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand, map_pentagonalSeries]
  rw [← hF]
  ring

/-- **`τ(n) ≡ a_n (mod 11)`**: Ramanujan's tau function and the coefficients of the newform of level 11 (the form of
the elliptic curve 11a1) agree modulo 11. -/
theorem ramanujanTau_modEq_newform11 (n : ℕ) : ramanujanTau n ≡ newform11 n [ZMOD 11] := by
  have h := congrArg (PowerSeries.coeff n) map_deltaSeries
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h
  rw [ramanujanTau_eq_coeff, newform11]
  exact (ZMod.intCast_eq_intCast_iff _ _ 11).1 (by simpa using h)

end TauTrack
