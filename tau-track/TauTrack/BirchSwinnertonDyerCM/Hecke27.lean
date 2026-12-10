module

public import TauTrack.BirchSwinnertonDyerCM.Curve27
public import TauTrack.LatticeLadder.AtRhoMultiplicative

/-!
# `η(3z)²η(9z)²` is a Hecke eigenform, from the lattice: the input `hecke` of BSD for 27a3

`Hecke27` (`BirchSwinnertonDyerCM/Curve27.lean`) asks that the coefficients `c(n)` of `η(3z)²η(9z)²` be multiplicative on
coprime indices and satisfy `c(p^{e+2}) = c(p)·c(p^{e+1}) − p·c(pᵉ)` at every prime `p ≠ 3`.
By `rung_one`, `2·c(n) = rung 1 n`, the first rung of the ladder at `ρ`, so both follow from the
case `j = 1` of `LatticeLadder/AtRhoMultiplicative.lean` (`rung_mul_coprime`, `rung_split_pow`,
`rung_inert_even`, `rung_inert_odd`), which is the instance at `ℤ[ω]` of the uniform theorem of
`LatticeLadder/Multiplicative.lean`.

* `hecke27 : Hecke27`.

No modular form enters: the proof is unique factorisation of the lattice points.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.LatticeLadder

open TauTrack.CMCurves

theorem coeff_eta27_mul {m n : ℕ} (h : m.Coprime n) :
    coeff (m * n) eta27Series = coeff m eta27Series * coeff n eta27Series := by
  have := rung_mul_coprime 1 h
  rw [rung_one, rung_one, rung_one] at this
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)

theorem coeff_eta27_prime_pow {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (e : ℕ) :
    coeff (p ^ (e + 2)) eta27Series =
      coeff p eta27Series * coeff (p ^ (e + 1)) eta27Series - p * coeff (p ^ e) eta27Series := by
  have : Fact p.Prime := ⟨hp⟩
  have h30 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    exact hp3 this.symm
  have hcase : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcase with h3 | h3
  · have := rung_split_pow p h3 1 e
    rw [rung_one, rung_one, rung_one, rung_one, pow_one] at this
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)
  · have hp0 : coeff p eta27Series = 0 := by
      have := rung_of_mod_three 1 (N := p) (by omega)
      rw [rung_one] at this
      omega
    rw [hp0, zero_mul, zero_sub]
    rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · have h2 := rung_inert_even p h3 1 (k + 1)
      have h0 := rung_inert_even p h3 1 k
      rw [rung_one, mul_one] at h2 h0
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      have e2 : coeff (p ^ (2 * (k + 1))) eta27Series = (-(p : ℤ)) ^ (k + 1) := by omega
      have e0 : coeff (p ^ (2 * k)) eta27Series = (-(p : ℤ)) ^ k := by omega
      rw [e2, e0]
      ring
    · have h2 := rung_inert_odd h3 1 (k + 1)
      have h0 := rung_inert_odd h3 1 k
      rw [rung_one] at h2 h0
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]
      have e2 : coeff (p ^ (2 * (k + 1) + 1)) eta27Series = 0 := by omega
      have e0 : coeff (p ^ (2 * k + 1)) eta27Series = 0 := by omega
      rw [e2, e0]
      ring

/-- **The input `hecke` of BSD for 27a3**, from the lattice. -/
theorem hecke27 : Hecke27 where
  mul := fun _ _ h ↦ coeff_eta27_mul h
  recur := fun _ hp hp3 e ↦ coeff_eta27_prime_pow hp hp3 e

end TauTrack.BirchSwinnertonDyerCM
