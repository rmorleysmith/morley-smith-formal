module

public import TauTrack.CyclesOnTori.IsogenyCycles
public import TauTrack.LatticeCounts.TwoSquares
public import TauTrack.CauchyDirichlet.Bell
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The isogeny cycles of `E_i × E_i` as a pair of Euler products

S48 (`CyclesOnTori/IsogenyCycles.lean`) has the isogeny cycles `T_n = ∑_{deg φ = n} Γ_φ` on `E_i × E_i` and
their classes `[T_n] = r₂(n)·([E × 0] + n·[0 × E])`. S54 (`LatticeCounts/TwoSquares.lean`) has Jacobi's
`r₂(n) = 4 ∑_{d ∣ n} χ₄(d)`. Put together, the class of `T_n / 4` has two coordinates, and each
is a multiplicative function with a degree-2 local factor:

* `gaussAF = ζ * χ₄`, `n ↦ ∑_{d ∣ n} χ₄(d)`: the coefficients of `ζ_{ℚ(i)}(s) = ζ(s) L(s, χ₄)`;
  `gaussAF_isMultiplicative`, `bellSeries_gaussAF`: local factor `1/((1 − X)(1 − χ₄(p) X))`;
* `gaussAF1`, `n ↦ n ∑_{d ∣ n} χ₄(d)`: the coefficients of `ζ_{ℚ(i)}(s − 1)`;
  `gaussAF1_isMultiplicative`, `bellSeries_gaussAF1`: local factor `1/((1 − pX)(1 − χ₄(p) pX))`.
* `r₂_eq`: S48's `r₂` (a `Finset` count) is `4·gaussAF` for `n ≥ 1`.
* `isogenyCycle_eq_gauss`: **`[T_n] / 4 = gaussAF(n)·[E × 0] + gaussAF1(n)·[0 × E]`** for `n ≥ 1`, so
  formally `∑ [T_n]/4 · n^{−s} = ζ_{ℚ(i)}(s)·[E × 0] + ζ_{ℚ(i)}(s − 1)·[0 × E]`.
* `gaussAF_eq_eulerProduct`, `gaussAF1_eq_eulerProduct`: both coordinates as formal Euler
  products.
* `r₂_mul_of_coprime`: `r₂(m) r₂(n) = 4 r₂(mn)` for coprime `m, n`: the count of
  `(φ, ψ)` with `deg φ = m`, `deg ψ = n` is four times the count of `χ` with `deg χ = mn`, one for
  each unit, as unique factorisation in `ℤ[i]` predicts for `χ = φψ`.

So the Bell map separates the isogeny classes by prime: at `p` the class of the cycles of degree
`pᵉ` is read off from two geometric pairs, `(1, χ₄(p))` on `[E × 0]` and `(p, χ₄(p) p)` on
`[0 × E]`. At a split `p` both pairs are distinct, at an inert `p` they are `(1, −1)` and
`(p, −p)`, and at `2` one member vanishes.

Jacobi's two-square theorem and Dedekind's `ζ_{ℚ(i)} = ζ · L(χ₄)` are classical. S57 item 3
(`docs/ROADMAP.md`, `docs/DIRICHLET-ALGEBRA-STRUCTURE.md` §5).
-/

@[expose] public section

open ArithmeticFunction PowerSeries Finset
open scoped ArithmeticFunction.zeta

namespace TauTrack.CauchyDirichlet

/-! ## `χ₄` and `ζ_{ℚ(i)}` as arithmetic functions -/

/-- `χ₄` as an arithmetic function. -/
def chi4AF : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ (n : ZMod 4), by simp⟩

@[simp] theorem chi4AF_apply (n : ℕ) : chi4AF n = ZMod.χ₄ (n : ZMod 4) := rfl

theorem chi4AF_isMultiplicative : chi4AF.IsMultiplicative :=
  ⟨by simp, fun {m n} _ => by simp [Nat.cast_mul, map_mul]⟩

theorem chi4AF_pow (i p : ℕ) : chi4AF (p ^ i) = chi4AF p ^ i := by
  simp [Nat.cast_pow, map_pow]

/-- For a completely multiplicative `h`, `(ζ * h)(pᵉ) = ∑_{i ≤ e} h(p)ⁱ`. -/
theorem zeta_mul_prime_pow {h : ArithmeticFunction ℤ} (hpow : ∀ i, ∀ q : ℕ, h (q ^ i) = h q ^ i)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((ζ : ArithmeticFunction ℤ) * h) (p ^ e) = ∑ i ∈ range (e + 1), h p ^ i := by
  rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => hpow i p

/-- The Hecke recursion for `ζ * h`, with `c = h(p)`. -/
theorem zeta_mul_prime_pow_rec {h : ArithmeticFunction ℤ}
    (hpow : ∀ i, ∀ q : ℕ, h (q ^ i) = h q ^ i) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((ζ : ArithmeticFunction ℤ) * h) (p ^ (e + 2)) =
      ((ζ : ArithmeticFunction ℤ) * h) p * ((ζ : ArithmeticFunction ℤ) * h) (p ^ (e + 1)) -
        h p * ((ζ : ArithmeticFunction ℤ) * h) (p ^ e) := by
  have h1 : ((ζ : ArithmeticFunction ℤ) * h) p = 1 + h p := by
    have := zeta_mul_prime_pow hpow hp 1
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]
  rw [h1, zeta_mul_prime_pow hpow hp, zeta_mul_prime_pow hpow hp, zeta_mul_prime_pow hpow hp,
    show e + 2 + 1 = (e + 1) + 1 + 1 by omega, Finset.sum_range_succ _ (e + 1 + 1),
    Finset.sum_range_succ _ (e + 1)]
  ring

/-- `n ↦ ∑_{d ∣ n} χ₄(d)`, the coefficients of `ζ_{ℚ(i)}(s) = ζ(s) L(s, χ₄)`. -/
noncomputable def gaussAF : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ) * chi4AF

theorem gaussAF_apply (n : ℕ) : gaussAF n = ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  rw [gaussAF, coe_zeta_mul_apply]
  rfl

theorem gaussAF_isMultiplicative : gaussAF.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul chi4AF_isMultiplicative

theorem gaussAF_prime {p : ℕ} (hp : p.Prime) : gaussAF p = 1 + chi4AF p := by
  have := zeta_mul_prime_pow (h := chi4AF) chi4AF_pow hp 1
  rw [pow_one] at this
  rw [gaussAF, this]
  simp [Finset.sum_range_succ]

theorem gaussAF_prime_pow_rec {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gaussAF (p ^ (e + 2)) = gaussAF p * gaussAF (p ^ (e + 1)) - chi4AF p * gaussAF (p ^ e) :=
  zeta_mul_prime_pow_rec chi4AF_pow hp e

/-- **The local factor of `ζ_{ℚ(i)}`**: `bellSeries p gaussAF · (1 − (1 + χ₄(p))X + χ₄(p)X²) = 1`. -/
theorem bellSeries_gaussAF {p : ℕ} (hp : p.Prime) :
    TauTrack.bellSeries p gaussAF * TauTrack.heckePoly (gaussAF p) (chi4AF p) = 1 :=
  TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative gaussAF_isMultiplicative
    (gaussAF_prime_pow_rec hp)

theorem gaussAF_eq_eulerProduct :
    gaussAF = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (TauTrack.heckePoly (gaussAF p) (chi4AF p)) 1) := by
  conv_lhs => rw [← TauTrack.eulerProduct_bellSeries gaussAF_isMultiplicative]
  congr 1
  funext p
  rw [TauTrack.bellSeries_eq_invOfUnit (bellSeries_gaussAF p.prop)]

/-- `n ↦ n ∑_{d ∣ n} χ₄(d)`, the coefficients of `ζ_{ℚ(i)}(s − 1)`. -/
noncomputable def gaussAF1 : ArithmeticFunction ℤ := ⟨fun n => n * gaussAF n, by simp⟩

@[simp] theorem gaussAF1_apply (n : ℕ) : gaussAF1 n = n * gaussAF n := rfl

theorem gaussAF1_isMultiplicative : gaussAF1.IsMultiplicative :=
  ⟨by simp [gaussAF_isMultiplicative.map_one], fun {m n} hmn => by
    simp only [gaussAF1_apply, gaussAF_isMultiplicative.map_mul_of_coprime hmn, Nat.cast_mul]
    ring⟩

theorem gaussAF1_prime_pow_rec {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gaussAF1 (p ^ (e + 2)) =
      gaussAF1 p * gaussAF1 (p ^ (e + 1)) - (chi4AF p * (p : ℤ) ^ 2) * gaussAF1 (p ^ e) := by
  simp only [gaussAF1_apply, gaussAF_prime_pow_rec hp, Nat.cast_pow]
  ring

/-- **The local factor of `ζ_{ℚ(i)}(s − 1)`**:
`bellSeries p gaussAF1 · (1 − p(1 + χ₄(p))X + χ₄(p)p²X²) = 1`. -/
theorem bellSeries_gaussAF1 {p : ℕ} (hp : p.Prime) :
    TauTrack.bellSeries p gaussAF1 * TauTrack.heckePoly (gaussAF1 p) (chi4AF p * (p : ℤ) ^ 2) = 1 :=
  TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative gaussAF1_isMultiplicative
    (gaussAF1_prime_pow_rec hp)

theorem gaussAF1_eq_eulerProduct :
    gaussAF1 = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (TauTrack.heckePoly (gaussAF1 p) (chi4AF p * ((p : ℕ) : ℤ) ^ 2)) 1) := by
  conv_lhs => rw [← TauTrack.eulerProduct_bellSeries gaussAF1_isMultiplicative]
  congr 1
  funext p
  rw [TauTrack.bellSeries_eq_invOfUnit (bellSeries_gaussAF1 p.prop)]

/-! ## The isogeny cycles -/

/-- S48's count `r₂(n)` is `4 ∑_{d ∣ n} χ₄(d)` for `n ≥ 1`. -/
theorem r₂_eq {n : ℕ} (hn : n ≠ 0) : (TauTrack.CyclesOnTori.r₂ n : ℤ) = 4 * gaussAF n := by
  rw [gaussAF_apply, ← TauTrack.LatticeCounts.Lattice.card_two_squares_chi hn]
  have hset : {v : ℤ × ℤ | v.1 ^ 2 + v.2 ^ 2 = n} = ↑(TauTrack.CyclesOnTori.gaussNorm n) := by
    ext v
    simp [TauTrack.CyclesOnTori.mem_gaussNorm]
  rw [hset, finsum_mem_coe_finset]
  simp [TauTrack.CyclesOnTori.r₂]

/-- **`[T_n] / 4 = gaussAF(n)·[E × 0] + gaussAF1(n)·[0 × E]`** for `n ≥ 1`. -/
theorem isogenyCycle_eq_gauss {n : ℕ} (hn : n ≠ 0) :
    (1 / 4 : ℝ) • TauTrack.CyclesOnTori.isogenyCycle n =
      (gaussAF n : ℝ) • TauTrack.CyclesOnTori.endoGraph 0 0 + (gaussAF1 n : ℝ) • TauTrack.CyclesOnTori.vertClass := by
  have h : (TauTrack.CyclesOnTori.r₂ n : ℝ) = 4 * gaussAF n := by exact_mod_cast r₂_eq hn
  rw [TauTrack.CyclesOnTori.isogenyCycle_eq, h, gaussAF1_apply, smul_add, smul_smul, smul_smul]
  push_cast
  congr 2 <;> ring

/-- **`r₂(m) r₂(n) = 4 r₂(mn)` for coprime `m, n`.** -/
theorem r₂_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    TauTrack.CyclesOnTori.r₂ m * TauTrack.CyclesOnTori.r₂ n = 4 * TauTrack.CyclesOnTori.r₂ (m * n) := by
  have := r₂_eq (mul_ne_zero hm hn)
  rw [gaussAF_isMultiplicative.map_mul_of_coprime hmn] at this
  have h := congrArg₂ (· * ·) (r₂_eq hm) (r₂_eq hn)
  have : ((TauTrack.CyclesOnTori.r₂ m * TauTrack.CyclesOnTori.r₂ n : ℕ) : ℤ) = ((4 * TauTrack.CyclesOnTori.r₂ (m * n) : ℕ) : ℤ) := by
    push_cast
    rw [h, this]
    ring
  exact_mod_cast this

end TauTrack.CauchyDirichlet
