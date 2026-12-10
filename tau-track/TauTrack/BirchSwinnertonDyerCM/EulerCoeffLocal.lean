module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# The value of an Euler product of arithmetic functions

Mathlib defines `ArithmeticFunction.eulerProduct f` as a `tprod` in the topology of pointwise
convergence and gives its values only as limits (`tendsTo_eulerProduct_of_tendsTo`,
`tendsTo_eulerProduct_ofPowerSeries`) and its multiplicativity (`isMultiplicative_eulerProduct`).
This file evaluates it.

* `ArithmeticFunction.eulerProduct_apply_of_eventually`,
  `ArithmeticFunction.eulerProduct_apply_of_forall_ne`: if every factor other than `f i₀` agrees
  with `1` on the divisors of `n`, then `eulerProduct f n = f i₀ n`.
* `ArithmeticFunction.eulerProduct_ofPowerSeries_apply_pow`: **for local factors `f_i(q_i^{-s})`
  with `f_i(0) = 1`, if `q_i` is coprime to `q_{i₀}` for every `i ≠ i₀`, then the coefficient of
  the Euler product at `q_{i₀}^e` is the `e`-th coefficient of `f_{i₀}`.**
* `ArithmeticFunction.eulerProduct_ofPowerSeries_apply_prime_pow`: the same when the `q_i` are
  distinct primes.

Nothing here is about curves. Used in `BirchSwinnertonDyerCM/EulerCoeff.lean` for the `L`-function of a Weierstrass
curve over `ℚ`.
-/

@[expose] public section

open Filter Finset

namespace ArithmeticFunction

variable {ι R : Type*} [CommSemiring R]

/-- A finite product of arithmetic functions that agree with `1` on the divisors of `n` agrees
with `1` on the divisors of `n`. -/
theorem prod_apply_eq_one_apply_of_forall {n : ℕ} (f : ι → ArithmeticFunction R) (t : Finset ι)
    (h : ∀ i ∈ t, ∀ d ∈ n.divisors, f i d = (1 : ArithmeticFunction R) d) :
    ∀ d ∈ n.divisors, (∏ i ∈ t, f i) d = (1 : ArithmeticFunction R) d := by
  classical
  induction t using Finset.induction_on with
  | empty => intro d _; simp
  | insert i t hi ih =>
    intro d hd
    have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    rw [prod_insert hi, ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction R),
      ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx ↦ ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨(Dvd.intro _ hx'.1).trans (Nat.mem_divisors.mp hd).1, hn⟩
    have h2 : x.2 ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨(Dvd.intro_left _ hx'.1).trans (Nat.mem_divisors.mp hd).1, hn⟩
    rw [h i (mem_insert_self i t) x.1 h1,
      ih (fun j hj ↦ h j (mem_insert_of_mem hj)) x.2 h2]

/-- **The value of an Euler product at `n` when one factor carries the divisors of `n`**: if the
partial products converge at `n`, and every factor other than `f i₀` agrees with `1` on the
divisors of `n`, then `eulerProduct f n = f i₀ n`. -/
theorem eulerProduct_apply_of_eventually (f : ι → ArithmeticFunction R) (i₀ : ι) (n : ℕ)
    (hs : ∀ᶠ s in atTop, (∏ i ∈ s, f i) n = eulerProduct f n)
    (h : ∀ i, i ≠ i₀ → ∀ d ∈ n.divisors, f i d = (1 : ArithmeticFunction R) d) :
    eulerProduct f n = f i₀ n := by
  classical
  obtain ⟨s, hs, hi₀⟩ := (hs.and (eventually_ge_atTop {i₀})).exists
  have hmem : i₀ ∈ s := hi₀ (mem_singleton_self i₀)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← hs, ← mul_prod_erase s f hmem, ArithmeticFunction.mul_apply, ← mul_one (f i₀),
    ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h2 : x.2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨Dvd.intro_left _ hx'.1, hn⟩
  rw [prod_apply_eq_one_apply_of_forall f (s.erase i₀)
    (fun i hi ↦ h i (ne_of_mem_erase hi)) x.2 h2, mul_one]

/-- The same, with convergence from Mathlib's criterion `tendsTo_eulerProduct_of_tendsTo`. -/
theorem eulerProduct_apply_of_forall_ne (f : ι → ArithmeticFunction R)
    (hf : ∀ n, ∀ᶠ i in cofinite, f i n = (1 : ArithmeticFunction R) n) (i₀ : ι) (n : ℕ)
    (h : ∀ i, i ≠ i₀ → ∀ d ∈ n.divisors, f i d = (1 : ArithmeticFunction R) d) :
    eulerProduct f n = f i₀ n :=
  eulerProduct_apply_of_eventually f i₀ n (tendsTo_eulerProduct_of_tendsTo f hf n) h

set_option backward.isDefEq.respectTransparency.types false in
/-- For `q ≤ 1` Mathlib's `ofPowerSeries q f` is the constant `f(0)`. -/
theorem ofPowerSeries_of_not_one_lt {q : ℕ} (hq : ¬ 1 < q) (f : PowerSeries R) :
    ofPowerSeries q f = algebraMap R (ArithmeticFunction R) f.constantCoeff := by
  simp [ofPowerSeries, dite_eq_right hq]

/-- Away from the powers of `q`, and at `1`, the arithmetic function of `f(q⁻ˢ)` with `f(0) = 1`
is that of `1`. -/
theorem ofPowerSeries_apply_eq_one_apply (q : ℕ) (f : PowerSeries R) (hf : f.constantCoeff = 1)
    (d : ℕ) (hd : ∀ k, q ^ k = d → d = 1) :
    ofPowerSeries q f d = (1 : ArithmeticFunction R) d := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simp [hf]
  rw [one_apply_ne hd1]
  by_cases hq : 1 < q
  · rw [ofPowerSeries_apply hq, Function.extend_apply', Pi.zero_apply]
    rintro ⟨k, hk⟩
    exact hd1 (hd k hk)
  · rw [ofPowerSeries_of_not_one_lt hq, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_ne hd1, smul_zero]

/-- **The coefficient of an Euler product at a power of one of its bases.** For local factors
`f_i(q_i^{-s})` with `f_i(0) = 1` and `q_i → ∞`, if `q_i` is coprime to `q_{i₀}` for every
`i ≠ i₀`, then the coefficient of the Euler product at `q_{i₀}^e` is the `e`-th coefficient of
`f_{i₀}`. -/
theorem eulerProduct_ofPowerSeries_apply_pow (q : ι → ℕ) [Northcott q] (f : ι → PowerSeries R)
    (hf : ∀ i, (f i).constantCoeff = 1) (i₀ : ι) (hq₀ : 1 < q i₀)
    (hcop : ∀ i, i ≠ i₀ → (q i).Coprime (q i₀)) (e : ℕ) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (f i)) (q i₀ ^ e) = (f i₀).coeff e := by
  rw [eulerProduct_apply_of_eventually _ i₀ _ (tendsTo_eulerProduct_ofPowerSeries q f hf _),
    ofPowerSeries_apply_pow hq₀]
  intro i hi d hd
  refine ofPowerSeries_apply_eq_one_apply (q i) (f i) (hf i) d fun k hkd ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hkd.symm
  have hdvd : q i ∣ q i₀ ^ e :=
    (dvd_pow_self (q i) hk).trans (hkd ▸ (Nat.mem_divisors.mp hd).1)
  have h1 : q i = 1 := ((hcop i hi).pow_right e).eq_one_of_dvd hdvd
  rw [← hkd, h1, one_pow]

/-- **The coefficient of an Euler product over distinct primes at a prime power**: if the bases
`q_i` are primes, pairwise distinct, then the coefficient at `q_{i₀}^e` is the `e`-th coefficient
of `f_{i₀}`. -/
theorem eulerProduct_ofPowerSeries_apply_prime_pow (q : ι → ℕ) [Northcott q]
    (f : ι → PowerSeries R) (hf : ∀ i, (f i).constantCoeff = 1) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (i₀ : ι) (e : ℕ) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (f i)) (q i₀ ^ e) = (f i₀).coeff e :=
  eulerProduct_ofPowerSeries_apply_pow q f hf i₀ (hq i₀).one_lt
    (fun i hi ↦ (Nat.coprime_primes (hq i) (hq i₀)).mpr fun h ↦ hi (hinj h)) e

end ArithmeticFunction
