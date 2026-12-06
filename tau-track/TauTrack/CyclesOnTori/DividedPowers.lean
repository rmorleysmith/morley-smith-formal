module

public import TauTrack.CyclesOnTori.MinimalClassHomology
import Mathlib.Tactic

/-!
# The integral wall: divided powers of the curve class, and what a multiple of it generates

On a principally polarised abelian variety of dimension `g`, `H_*(A, ℤ) = Λ^*H₁` with the Pontryagin product, and the
minimal class `γ` (Poincaré dual to `θ^{g−1}/(g−1)!`) is the sum of `g` commuting square-zero classes `ν_k = e_k ∧ f_k`.
Integrally the Hodge classes of a very general ppav are `ℤ·γ^d/d!` in each degree
(`scripts/numerics/integral_wall.py`, `[script]`), so the question is which multiples are algebraic.

* `esymmF_mul_esymmF`: **divided powers**: for commuting `x_i` with `x_i² = 0`, `e_a(x)·e_b(x) = C(a+b, a)·e_{a+b}(x)`,
  over any commutative ring (so over `ℤ`): `γ^{[a]} γ^{[b]} = C(a+b, a) γ^{[a+b]}` with `γ^{[d]} = e_d = γ^d/d!`.
* `esymmClass_mul`: the same for the axis classes of `E_i^g` in `Λ^*ℝ^{2g}` (stage 3(b)'s `esymmClass`).
* `natCast_mul_sum_pow`: `(m·γ)^k = m^k k!·e_k`.
* `gcd_mul_mem`: an additive subgroup containing `a·y` and `b·y` contains `gcd(a, b)·y` (Bézout).
* `curve_closure`: **if the algebraic classes `S` (an additive subgroup closed under the Pontryagin product) contain
  `m·γ` and `c!·e_k` (the Poincaré dual of `θ^c`, `c = g − k`), they contain `gcd(c!, m^k k!)·e_k`.**
* `gcd_sub_factorial_factorial_eq_one`, `gcd_sub_factorial_two_pow_mul_factorial_eq_two`, `gcd_three_factorial_eight_mul_three_factorial_eq_six`: the arithmetic. With `m = 1` (a Jacobian: the curve `W₁`) the gcd is 1
  for `g ≤ 3`; with `m = 2` (a Prym: `2γ_θ` is algebraic, Beckmann–de Gaay Fortman Thm 1.2, `[source, P]`) it is 2 for
  `g = 4, 5` and every `1 ≤ k ≤ g − 2`; at `g = 6`, `k = 3` it is 6.

So on a very general ppav of dimension 4 or 5 (a Prym, `[memory]`) twice every integral Hodge class is algebraic; that
no odd multiple is (in codimension `2 ≤ c ≤ g − 1`) is the claim of Engel–de Gaay Fortman–Schreieder
(arXiv:2507.15704, unrefereed). S47 stage 8(c) (`docs/batches/S47-progress.md`).
-/

@[expose] public section

open Finset

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures

open TauTrack.CyclesOnTori
open scoped IsMulCommutative

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- **Divided powers**: `e_a(x)·e_b(x) = C(a+b, a)·e_{a+b}(x)` for commuting square-zero `x_i`. -/
theorem esymmF_mul_esymmF (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) (a b : ℕ) :
    esymmF s x a * esymmF s x b = ((a + b).choose a : R) * esymmF s x (a + b) := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    cases a with
    | zero => simp [esymmF_zero]
    | succ a =>
      rw [esymmF_empty_succ, zero_mul, show a + 1 + b = (a + b) + 1 by ring, esymmF_empty_succ, mul_zero]
  | @insert c s hc ih =>
    have hs : ∀ i ∈ s, x i ^ 2 = 0 := fun i hi => hx i (mem_insert_of_mem hi)
    have hxc : x c * x c = 0 := by rw [← sq]; exact hx c (mem_insert_self c s)
    cases a with
    | zero => simp [esymmF_zero]
    | succ a =>
      cases b with
      | zero => simp [esymmF_zero]
      | succ b =>
        have h1 := ih hs (a + 1) (b + 1)
        have h2 := ih hs a (b + 1)
        have h3 := ih hs (a + 1) b
        rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring] at h1 ⊢
        rw [show a + (b + 1) = a + b + 1 by ring] at h2
        rw [show a + 1 + b = a + b + 1 by ring] at h3
        have hp : ((a + b + 1 + 1).choose (a + 1) : R) =
            ((a + b + 1).choose a : R) + ((a + b + 1).choose (a + 1) : R) := by
          rw [Nat.choose_succ_succ]; push_cast; ring
        rw [esymmF_insert hc, esymmF_insert hc, esymmF_insert hc]
        linear_combination h1 + x c * h2 + x c * h3 + esymmF s x a * esymmF s x b * hxc -
          x c * esymmF s x (a + b + 1) * hp

/-- **Divided powers of the minimal class on `E_i^g`**: `e_a(ν)·e_b(ν) = C(a+b, a)·e_{a+b}(ν)` for the axis classes. -/
theorem esymmClass_mul {g : ℕ} (a b : ℕ) :
    esymmClass g a * esymmClass g b =
      ((a + b).choose a : ExteriorAlgebra ℝ (Eg g)) * esymmClass g (a + b) := by
  have h := esymmF_mul_esymmF (Finset.univ : Finset (Fin g)) axisClass' (fun k _ => axisClass'_sq k) a b
  have h2 := congrArg (axisAlg g).val h
  simp only [map_mul, map_natCast, Subalgebra.coe_val] at h2
  simpa [esymmClass] using h2

/-- `(m·γ)^k = m^k k!·e_k`. -/
theorem natCast_mul_sum_pow (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) (m k : ℕ) :
    ((m : R) * ∑ i ∈ s, x i) ^ k = ((m ^ k * k.factorial : ℕ) : R) * esymmF s x k := by
  rw [mul_pow, pow_sum_eq_factorial_mul_esymm s x hx]
  push_cast
  ring

/-- **Bézout in a subgroup**: `a·y, b·y ∈ S ⟹ gcd(a, b)·y ∈ S`. -/
theorem gcd_mul_mem {S : AddSubgroup R} {y : R} {a b : ℕ} (ha : (a : R) * y ∈ S) (hb : (b : R) * y ∈ S) :
    ((Nat.gcd a b : ℕ) : R) * y ∈ S := by
  have h := Nat.gcd_eq_gcd_ab a b
  have h' : ((Nat.gcd a b : ℕ) : R) = ((↑a * Nat.gcdA a b + ↑b * Nat.gcdB a b : ℤ) : R) := by
    rw [← h, Int.cast_natCast]
  have : ((Nat.gcd a b : ℕ) : R) * y = Nat.gcdA a b • ((a : R) * y) + Nat.gcdB a b • ((b : R) * y) := by
    rw [h', zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact S.add_mem (S.zsmul_mem ha _) (S.zsmul_mem hb _)

/-- Positive powers of an element of a multiplicatively closed subgroup stay in it. -/
theorem pow_succ_mem {S : AddSubgroup R} (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {y : R} (hy : y ∈ S) (k : ℕ) :
    y ^ (k + 1) ∈ S := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [pow_succ]; exact hmul _ _ ih hy

/-- **The closure from a multiple of the curve class.** `S` (the algebraic classes: an additive subgroup closed under
the Pontryagin product) contains `m·γ` and `c!·e_k` (Poincaré dual to `θ^c`, `c = g − k`); then it contains
`gcd(c!, m^k k!)·e_k`. -/
theorem curve_closure (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) {S : AddSubgroup R}
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) (m : ℕ) (hm : (m : R) * ∑ i ∈ s, x i ∈ S) (c k : ℕ)
    (hc : (c.factorial : R) * esymmF s x k ∈ S) (hk : 1 ≤ k) :
    ((Nat.gcd c.factorial (m ^ k * k.factorial) : ℕ) : R) * esymmF s x k ∈ S := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpow := pow_succ_mem hmul hm k
  rw [natCast_mul_sum_pow s x hx] at hpow
  exact gcd_mul_mem hc hpow

/-- **A Jacobian (`m = 1`), `g ≤ 3`**: the curve and `θ` generate everything, `gcd((g−k)!, k!) = 1`. -/
theorem gcd_sub_factorial_factorial_eq_one : ∀ g ∈ ({2, 3} : Finset ℕ), ∀ k ∈ Finset.Icc 1 (g - 1),
    Nat.gcd (g - k).factorial (1 ^ k * k.factorial) = 1 := by
  decide

/-- At `g = 4` the curve alone stops at `k = 2`: `gcd(2!, 2!) = 2` (the surface `W₂` is needed). -/
theorem gcd_two_factorial_two_factorial_eq_two : Nat.gcd (4 - 2).factorial (1 ^ 2 * (2 : ℕ).factorial) = 2 := by
  decide

/-- **A Prym (`m = 2`), `g = 4, 5`**: `gcd((g−k)!, 2^k k!) = 2` for every `1 ≤ k ≤ g − 2`. -/
theorem gcd_sub_factorial_two_pow_mul_factorial_eq_two : ∀ g ∈ ({4, 5} : Finset ℕ), ∀ k ∈ Finset.Icc 1 (g - 2),
    Nat.gcd (g - k).factorial (2 ^ k * k.factorial) = 2 := by
  decide

/-- At `g = 6` the Prym closure stops at `k = 3`: `gcd(3!, 2³·3!) = 6`. -/
theorem gcd_three_factorial_eight_mul_three_factorial_eq_six : Nat.gcd (6 - 3).factorial (2 ^ 3 * (3 : ℕ).factorial) = 6 := by
  decide

end TauTrack.CyclesOnTori
