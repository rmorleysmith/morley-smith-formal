module

public import TauTrack.Hub.TauFromCurves
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import Mathlib.Tactic.NormNum.Prime

/-!
# Hub: Euler's primes `n² + n + 41` and the `163` term of `τ(p)`

Euler (1772) noticed that `n² + n + 41` is prime for `0 ≤ n ≤ 39`. Since
`4(n² + n + 41) − (2n + 1)² = 163`, a prime `p = n² + n + 41` is the norm of
`n + (1 + √−163)/2`, and Frobenius at `p` on the curve with complex multiplication by
`ℤ[(1 + √−163)/2]` (`j = −640320³`) has trace `±(2n + 1)`.

In the Eichler–Selberg sum for `τ(p)` (`ramanujanTau_prime_classNumber_sum`) the term
`t = 2n + 1` therefore carries `H(4p − t²) = H(163) = 1` (`euler_term`). By Deuring, the curves over
`𝔽_p` of trace `2n + 1` are the one curve with that CM, weighted `1/2`.

* `hurwitz_163`: `H(163) = 1`, from TauCeti's class number one for `−163`.
* `not_dvd_euler`: no prime `q < 41` divides `n² + n + 41`. Equivalently, every prime below `41` is
  inert in `ℚ(√−163)`. Rabinowitsch (1913) showed this is equivalent to `h(−163) = 1`: a split
  prime `q` would be the norm of a principal ideal, so `q = x² + xy + 41y²` with `y ≠ 0`, hence
  `q ≥ 41`. Here it is checked residue by residue.
* `euler_prime`: `n² + n + 41` is prime for `n ≤ 39`. It is less than `41²` and has no prime factor
  below `41`. At `n = 40` the value is `41²` (`euler_forty`).

The `41` of Euler is `(163 + 1)/4`, fixed by `h(−163) = L(0, χ_{−163}) = 1`. The `41` in Harder's
congruence for the weight-22 form `ΔE₁₀` is a prime dividing a critical value `L(ΔE₁₀, s)`. Both
primes come from `L`-values, but no relation between them is known; the shared `41` is a coincidence
of small primes.

Credits: Euler (1772); Rabinowitsch (1913); Heegner, Baker and Stark for the class number one list
(in TauCeti); Deuring (1941); Harder (2003) for the congruence.
-/

@[expose] public section

open TauCeti TauCeti.BinaryQuadraticForm

namespace TauTrack.Hub

/-- **`H(163) = 1`**: one reduced form, `x² + xy + 41y²`, with `w = 2`. -/
theorem hurwitz_163 : TauCeti.hurwitzClassNumber 163 = 1 := by
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms
    (by norm_num)]
  have hS : (Nat.divisors 163).filter (fun g ↦ g ^ 2 ∣ 163) = {1} := by decide
  rw [hS, Finset.sum_singleton,
    card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants
      (by simp)]
  norm_num

theorem euler_disc (n : ℕ) : 4 * ((n ^ 2 + n + 41 : ℕ) : ℤ) - (2 * n + 1 : ℤ) ^ 2 = 163 := by
  push_cast; ring

/-- **The Euler term of `τ(p)`**: for `p = n² + n + 41`, the `t = 2n + 1` term of the
Eichler–Selberg sum has class number `H(4p − t²) = H(163) = 1`. -/
theorem euler_term (n : ℕ) :
    TauCeti.hurwitzClassNumber (4 * ((n ^ 2 + n + 41 : ℕ) : ℤ) - (2 * n + 1 : ℤ) ^ 2).toNat = 1 := by
  rw [euler_disc]
  exact hurwitz_163

/-- **No prime below `41` divides `n² + n + 41`**: each is inert in `ℚ(√−163)`. -/
theorem not_dvd_euler {q : ℕ} (hq : q.Prime) (h41 : q < 41) (n : ℕ) : ¬ q ∣ n ^ 2 + n + 41 := by
  have key : ∀ q < 41, q.Prime → ∀ r < q, (r ^ 2 + r + 41) % q ≠ 0 := by decide +kernel
  intro hd
  have hmod : n ^ 2 + n + 41 ≡ (n % q) ^ 2 + n % q + 41 [MOD q] := by
    have h := (Nat.mod_modEq n q).symm
    exact ((h.pow 2).add h).add_right 41
  exact key q h41 hq (n % q) (Nat.mod_lt _ hq.pos)
    ((Nat.modEq_zero_iff_dvd.mpr hd).symm.trans hmod).symm

/-- **Euler's primes**: `n² + n + 41` is prime for `0 ≤ n ≤ 39`. -/
theorem euler_prime {n : ℕ} (hn : n ≤ 39) : (n ^ 2 + n + 41).Prime := by
  by_contra hnp
  have hm : 41 ≤ n ^ 2 + n + 41 := by omega
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n ^ 2 + n + 41) hnp
  have hmf := Nat.minFac_prime (by omega : n ^ 2 + n + 41 ≠ 1)
  have hlt : n ^ 2 + n + 41 < 41 ^ 2 := by nlinarith
  have h41 : (n ^ 2 + n + 41).minFac < 41 := by
    by_contra h
    push Not at h
    nlinarith
  exact not_dvd_euler hmf h41 n (Nat.minFac_dvd _)

/-- At `n = 40` the value is `41²`. -/
theorem euler_forty : 40 ^ 2 + 40 + 41 = 41 ^ 2 ∧ ¬ (40 ^ 2 + 40 + 41).Prime := by
  norm_num

end TauTrack.Hub
