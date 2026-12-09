module

public import TauTrack.CMCurves.Eta16Series
public import TauTrack.EtaQuotients.TauCongruence

/-!
# `Δ`, `η(4z)²η(8z)²` and `η(4z)⁶` are the same series modulo 2

Modulo 2, `P(x)² = P(x²)` (Frobenius), so `P(q)²⁴ = P(q⁸)³`, `P(q⁴)²·P(q⁸)² = P(q⁸)³` and
`P(q⁴)⁶ = P(q⁸)³`. Hence, for every `n`,

**`τ(n) ≡ c_n(η(4z)²η(8z)²) ≡ c_n(η(4z)⁶) (mod 2)`**

(`ramanujanTau_modEq_eta32`, `ramanujanTau_modEq_eta16`). The common reduction is
`q·P(q⁸)³ = Σ_{m ≥ 0} q^{(2m+1)²}` by Jacobi's identity: Ramanujan's `τ`, the curve
`E_i : y² = x³ − x` and the transcendental part of `E_i × E_i` are one theta series modulo 2.

S54, the `τ` side of the CM triangle at level 32 (the pattern of `EtaQuotients/TauCongruence.lean`, where
`Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` for `p + 1 ∣ 24`).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.CMCurves

open TauTrack

/-- Frobenius on `𝔽₂⟦X⟧`: `φ² = φ(X²)`. -/
theorem sq_eq_expand (φ : (ZMod 2)⟦X⟧) : φ ^ 2 = expand 2 two_ne_zero φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := FiniteField.PowerSeries.expand_card φ
  simpa [ZMod.card] using h.symm

theorem expand_four (φ : (ZMod 2)⟦X⟧) :
    expand 4 (by norm_num) φ = expand 2 two_ne_zero (expand 2 two_ne_zero φ) :=
  expand_mul 2 two_ne_zero 2 two_ne_zero φ

theorem expand_eight (φ : (ZMod 2)⟦X⟧) :
    expand 8 (by norm_num) φ =
      expand 2 two_ne_zero (expand 2 two_ne_zero (expand 2 two_ne_zero φ)) := by
  have h : expand 8 (by norm_num) φ = expand 2 two_ne_zero (expand 4 (by norm_num) φ) :=
    expand_mul 2 two_ne_zero 4 (by norm_num) φ
  rw [h, expand_four]

/-- The common reduction `q·P(q⁸)³`. -/
noncomputable def thetaOdd : (ZMod 2)⟦X⟧ :=
  X * (expand 8 (by norm_num) (pentagonalSeries (ZMod 2))) ^ 3

theorem map_deltaSeries_two :
    PowerSeries.map (Int.castRingHom (ZMod 2)) deltaSeries = thetaOdd := by
  rw [deltaSeries, thetaOdd, expand_eight]
  simp only [map_mul, map_pow, PowerSeries.map_X, map_pentagonalSeries]
  rw [← sq_eq_expand, ← sq_eq_expand, ← sq_eq_expand, ← pow_mul, ← pow_mul, ← pow_mul]

theorem map_eta32Series_two :
    PowerSeries.map (Int.castRingHom (ZMod 2)) eta32Series = thetaOdd := by
  rw [eta32Series, thetaOdd]
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand, map_pentagonalSeries]
  rw [expand_eight, expand_four, sq_eq_expand (expand 2 two_ne_zero (expand 2 two_ne_zero _))]
  ring

theorem map_eta16Series_two :
    PowerSeries.map (Int.castRingHom (ZMod 2)) eta16Series = thetaOdd := by
  rw [eta16Series, thetaOdd]
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand, map_pentagonalSeries]
  rw [expand_eight, expand_four, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul,
    sq_eq_expand (expand 2 two_ne_zero (expand 2 two_ne_zero _))]

theorem modEq_two_of_map_eq {A B : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 2)) A =
      PowerSeries.map (Int.castRingHom (ZMod 2)) B) (n : ℕ) :
    coeff n A ≡ coeff n B [ZMOD 2] := by
  have h' := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h'
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).1 (by simpa using h')

/-- **`τ(n) ≡ c_n(η(4z)²η(8z)²) (mod 2)`**: `Δ` and the form of `y² = x³ − x`. -/
theorem ramanujanTau_modEq_eta32 (n : ℕ) :
    ramanujanTau n ≡ coeff n eta32Series [ZMOD 2] := by
  rw [ramanujanTau_eq_coeff]
  exact modEq_two_of_map_eq (map_deltaSeries_two.trans map_eta32Series_two.symm) n

/-- **`τ(n) ≡ c_n(η(4z)⁶) (mod 2)`**: `Δ` and the form of the transcendental part of
`E_i × E_i`. -/
theorem ramanujanTau_modEq_eta16 (n : ℕ) :
    ramanujanTau n ≡ coeff n eta16Series [ZMOD 2] := by
  rw [ramanujanTau_eq_coeff]
  exact modEq_two_of_map_eq (map_deltaSeries_two.trans map_eta16Series_two.symm) n

end TauTrack.CMCurves
