module

public import TauTrack.HeckeBoundary.TorsionCongruence
public import TauTrack.RankinSelberg.SymSquare11
import Mathlib.Tactic.NormNum.Prime

/-!
# One recursion, two systems of eigenvalues

At level 11 the coefficients of the newform `η(z)²η(11z)²` (the bulk) and the coefficients `σ*(n)`
of the Eisenstein series (the boundary) satisfy the same Hecke recursion,

`x(p^{r+2}) = t_p·x(p^{r+1}) − p·x(p^r)`   (`p ≠ 11`),

with `t_p = a_p` in the bulk (`newform11_prime_pow`, `LevelEleven/Basic.lean`) and `t_p = 1 + p` on
the boundary (`sigmaStar_prime_pow`). At the level itself both are constant:
`a(11^r) = 1 = σ*(11^r)` (`newform11_eleven_pow'`, `sigmaStar_eleven_pow`).

* `sigmaStar_prime_pow`: the boundary recursion.
* `sigmaStar_eleven_pow`: `σ*(11^r) = 1`.
* `one_recursion`: both recursions and the congruence `a_p ≡ 1 + p (mod 5)` in one statement.
* `newform11_eleven_pow_eq_sigmaStar`: at `p = 11` the bulk and the boundary agree exactly.
* `five_dvd_manin_factor`: `5 ∣ 1 + p − a_p` for `p ≠ 11`, the factor of Manin's relation
  (`Manin/Level11.lean`).

S55 step 4 (the unpublished plan of S55).
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace TauTrack.HeckeBoundary

open TauTrack TauTrack.ElevenFive

theorem sigmaStar_prime_pow_eq {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) (k : ℕ) :
    sigmaStar (p ^ k) = ∑ i ∈ Finset.range (k + 1), (p : ℤ) ^ i := by
  have hn : ¬ 11 ∣ p ^ k := fun h ↦
    h11 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
      ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h)).symm
  rw [sigmaStar, ite_eq_right hn, Nat.cast_zero, sub_zero,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rfl

/-- **The boundary recursion**: `σ*(p^{r+2}) = (1 + p)·σ*(p^{r+1}) − p·σ*(p^r)` for `p ≠ 11`. -/
theorem sigmaStar_prime_pow {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) (r : ℕ) :
    sigmaStar (p ^ (r + 2)) = (1 + p) * sigmaStar (p ^ (r + 1)) - p * sigmaStar (p ^ r) := by
  rw [sigmaStar_prime_pow_eq hp h11, sigmaStar_prime_pow_eq hp h11, sigmaStar_prime_pow_eq hp h11,
    Finset.sum_range_succ _ (r + 2), Finset.sum_range_succ _ (r + 1)]
  ring

/-- **At the level**: `σ*(11^r) = 1`. -/
theorem sigmaStar_eleven_pow (r : ℕ) : sigmaStar (11 ^ r) = 1 := by
  rcases r with _ | r
  · decide
  · have hd : 11 ∣ 11 ^ (r + 1) := dvd_pow_self 11 (by omega)
    have hdiv : 11 ^ (r + 1) / 11 = 11 ^ r := by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [sigmaStar, ite_eq_left hd, hdiv, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num),
      ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), Finset.sum_range_succ']
    push_cast
    rw [Finset.mul_sum]
    simp only [pow_succ]
    ring_nf

/-- At `p = 11` the bulk and the boundary agree exactly: `a(11^r) = σ*(11^r) = 1`. -/
theorem newform11_eleven_pow_eq_sigmaStar (r : ℕ) : newform11 (11 ^ r) = sigmaStar (11 ^ r) := by
  rw [TauTrack.RankinSelberg.newform11_eleven_pow', sigmaStar_eleven_pow]

/-- **One recursion.** For a prime `p ≠ 11` the newform and the Eisenstein series satisfy the same
recursion along `p, p², p³, …`, with eigenvalues `a_p` and `1 + p`, and `a_p ≡ 1 + p (mod 5)`. -/
theorem one_recursion {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    (∀ r : ℕ, newform11 (p ^ (r + 2)) =
        newform11 p * newform11 (p ^ (r + 1)) - p * newform11 (p ^ r)) ∧
      (∀ r : ℕ, sigmaStar (p ^ (r + 2)) =
        (1 + p) * sigmaStar (p ^ (r + 1)) - p * sigmaStar (p ^ r)) ∧
      newform11 p ≡ 1 + p [ZMOD 5] :=
  ⟨newform11_prime_pow hp h11, sigmaStar_prime_pow hp h11, newform11_prime_modEq hp h11⟩

/-- **Manin's factor is divisible by the torsion.** For `p ≠ 11`, `5 ∣ 1 + p − a_p`. In
`Manin/Level11.lean`, `(1 + p − a_p)·∫₀^{i∞} f` is a period (`manin_mem_periodLattice11`): the
denominator `5` of `L(f, 1)` over the period is the order of the boundary torsion. -/
theorem five_dvd_manin_factor {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    (5 : ℤ) ∣ 1 + p - newform11 p :=
  Int.modEq_iff_dvd.mp (newform11_prime_modEq hp h11)

end TauTrack.HeckeBoundary
