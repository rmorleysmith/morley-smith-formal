module

public import TauTrack.CMCurves.KunnethTrace16
public import TauTrack.LatticeLadder.PlanePowers
public import TauTrack.TatePoles.TensorEuler
public import TauTrack.LatticeLadder.RungBell
public import TauTrack.LatticeLadder.AtIEulerProduct
public import TauTrack.Zeros.TwoSquares
public import TauTrack.TatePoles.PoleCount

/-!
# The H² package of `E_i × E_i`: three zetas, their local factors, and the orbit sum

For `E_i : y² = x³ − x` the surface `E_i × E_i` has

  **`L(H²(E_i × E_i), s) = ζ(s − 1)³ · L(χ₋₄, s − 1) · L(η(4z)⁶, s)`**.

This file links the pieces of the corpus that carry this identity (S41, S54, S56) at three levels:
locally at each prime, formally as Euler products, and analytically. It also links the identity
to the genus-one orbit sum.

## Local: the zeta of `H²` at each prime

* `h2CharPoly a d`: `det(1 − X·Frob | H²)` by Künneth, `H² = Λ²H¹ ⊕ (H¹ ⊗ H¹) ⊕ Λ²H¹`, for
  Frobenius on `H¹` of trace `a` and determinant `d`: `(1 − dX)²·det(1 − X(g ⊗ g))`
  (`TatePoles/TensorEuler.lean`). `h2CharPoly_eq_prod` gives the six eigenvalues `αβ` (four times), `α²`, `β²`.
* `h2CharPoly_curve32`: **at every odd `p`,
  `det(1 − X·Frob_p | H²) = (1 − pX)³ (1 − χ₋₄(p)pX) (1 − c_p X + χ₋₄(p)p²X²)`**, with `c_p` the
  coefficient of `η(4z)⁶`. The proof uses S54's trace identity `kunnethTrace_eq_eta`, plus `a_p = 0`
  at inert primes.

## Formal: the Hasse–Weil gluing

* `h2Fun = id³ * (χ₋₄·id) * c`: the coefficients of `L(H², s)` as a Dirichlet convolution, where
  `c` is S56's lattice coefficient `rungIFun 2`, `c(n) = Σ_{α primary, N(α) = n} α²`. It equals
  the coefficient of `η(4z)⁶` at every `n` (`rungFun_two_eq_coeff`, from S56's `rungI_two`).
* `bellSeries_h2Fun`, `bellSeries_h2Fun_mul_h2CharPoly`: **at every odd prime `p` the Bell series of `h2Fun`
  is `det(1 − X·Frob_p | H²)⁻¹`**. At `p = 2` it is `(1 − 2X)^{−3}` (`bellSeries_h2Fun_two`). So `h2Fun`
  is the Euler product of the local zetas, as formal Dirichlet series.

## Analytic

* `rungCoeff_two_summable`: `|c(n)| ≤ n·d(n)` (`abs_rungFun_two_le`, from the prime powers and
  multiplicativity), so `Σ c(n) n^{−s}` converges absolutely on `Re s > 2`.
* `LSeries_h2Fun`: **`L(h2Fun, s) = ζ(s − 1)³ L(χ₋₄, s − 1) L(η(4z)⁶, s)`** for `Re s > 2`, the
  true half-plane of absolute convergence.

## The orbit sum at the CM point

* `LSeries_h2Fun_eq_orbit`: **`L(H², s) = ζ(s − 1)² · ¼E*(i, s − 1) · L(η(4z)⁶, s)`** for real
  `s > 2`. Here `E*(z, s) = Σ_{(c, d) ≠ 0} y^s/|cz + d|^{2s}` is the sum over the orbit of bottom
  rows `(c d)` in genus one, the Epstein zeta of `ℤ + ℤz`. At the CM point `z = i` it is
  `4ζ(s)L(χ₋₄, s) = 4ζ_{ℚ(i)}(s)` (`realEisenstein_I_eq`, `Zeros/TwoSquares.lean`). So the four
  algebraic curves give `ζ(s − 1)² ζ_{ℚ(i)}(s − 1)`: two copies of `ζ`, and the Dedekind zeta of
  `ℚ(i)`, which is the Epstein zeta of the square lattice.

## Poles

* `hasPoleOfOrder_h2_algebraic`: **`ζ(s − 1)³ L(χ₋₄, s − 1)` has a pole of order exactly `3` at
  `s = 2`**, one for each of the curves `E × 0`, `0 × E`, `Δ` defined over `ℚ`.
* `hasPoleOfOrder_h2_algebraic_gauss`: over `ℚ(i)` the algebraic part is
  `ζ_{ℚ(i)}(s − 1)⁴`, of order `4`, one for each of the four curves.

## Status (29 Nov 2026)

* Proved: everything above.
* Closed in `GaussianSurface/TatePole.lean`: `L(η(4z)⁶, 2) ≠ 0`, by positivity of `η(4it)⁶` on the imaginary
  axis, not by Hecke's nonvanishing on the edge. So the full `L(H², s)` has a pole of order
  exactly `3` at `s = 2` (`hasPoleOfOrder_LH2`).
* Done (29 Nov 2026, night): the true half-plane `Re s > 2`, from `|c(n)| ≤ n·d(n)`.
* `L(η(4z)⁶, s)` here is the Dirichlet series of the lattice coefficients. `GaussianSurface/TatePole.lean`
  identifies it with Mathlib's `L`-function of the cusp form (`LSeries_rungCoeff_two_eq_L`). There
  the two import closures build together with `LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`.
* The `H²` meaning of `h2CharPoly` is Künneth by hand, as in S56's `LatticeLadder/PlanePowers.lean`. No étale
  cohomology is formalised.

S62 stages (a)–(e) (the unpublished plan of S62).
-/

@[expose] public section

set_option linter.unusedVariables false

open Polynomial

namespace TauTrack.GaussianSurface

open TauTrack.TatePoles TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeLadder

/-- `det(1 − X·Frob | H²(E × E))` when Frobenius on `H¹(E)` has trace `a` and determinant `d`:
by Künneth `H² = Λ²H¹ ⊕ (H¹ ⊗ H¹) ⊕ Λ²H¹`, the two outer pieces contribute `1 − dX` each. -/
noncomputable def h2CharPoly {R : Type*} [CommRing R] (a d : R) : R[X] :=
  (1 - C d * X) ^ 2 * tensorCharPoly a d

/-- **The six eigenvalues on `H²`**: `αβ` four times, `α²`, `β²`. -/
theorem h2CharPoly_eq_prod {R : Type*} [CommRing R] (α β : R) :
    h2CharPoly (α + β) (α * β) =
      (1 - C (α * β) * X) ^ 4 * ((1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X)) := by
  rw [h2CharPoly, tensorCharPoly_eq_prod]
  ring

/-- **The local zeta of `H²(E_i × E_i)` at every odd prime factors into the three `L`-functions**:
`det(1 − X·Frob_p | H²) = (1 − pX)³ (1 − χ₋₄(p)pX) (1 − c_p X + χ₋₄(p)p²X²)`, with `c_p` the
`p`-th coefficient of `η(4z)⁶`. The factors are the Euler factors at `p` of `ζ(s − 1)³`,
`L(χ₋₄, s − 1)` and `L(η(4z)⁶, s)` (with `X = p^{−s}`). -/
theorem h2CharPoly_curve32 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    h2CharPoly ((curve32 (ZMod p)).frobeniusTrace) (p : ℤ) =
      (1 - C (p : ℤ) * X) ^ 3 * (1 - C (ZMod.χ₄ (p : ZMod 4) * p) * X) *
        (1 - C (PowerSeries.coeff p eta16Series) * X +
          C (ZMod.χ₄ (p : ZMod 4) * (p : ℤ) ^ 2) * X ^ 2) := by
  have h := kunnethTrace_eq_eta p hp2
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.out.eq_two_or_odd' with h2 | ⟨m, rfl⟩
    · exact absurd h2 hp2
    · omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h ⊢
    have hc : PowerSeries.coeff p eta16Series =
        (curve32 (ZMod p)).frobeniusTrace ^ 2 - 2 * p := by linarith
    rw [hc, h2CharPoly, tensorCharPoly]
    simp only [map_sub, map_mul, map_pow, map_ofNat, one_mul]
    ring
  · have ha := frobeniusTrace_curve32_inert p (by omega)
    rw [ZMod.χ₄_nat_three_mod_four h4] at h ⊢
    rw [ha] at h
    have hc : PowerSeries.coeff p eta16Series = 0 := by linarith
    rw [hc, ha, h2CharPoly, tensorCharPoly]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_zero]
    ring

/-! ### The global coefficients: Bell series -/

open ArithmeticFunction

/-- `n ↦ n`, the coefficients of `ζ(s − 1)`. -/
def idA : ArithmeticFunction ℤ := ⟨fun n ↦ (n : ℤ), Nat.cast_zero⟩

/-- `n ↦ χ₋₄(n)·n`, the coefficients of `L(χ₋₄, s − 1)`. -/
def chiIdA : ArithmeticFunction ℤ := ⟨fun n ↦ ZMod.χ₄ (n : ZMod 4) * n, by simp⟩

@[simp] theorem idA_apply (n : ℕ) : idA n = n := rfl
@[simp] theorem chiIdA_apply (n : ℕ) : chiIdA n = ZMod.χ₄ (n : ZMod 4) * n := rfl

theorem idA_isMultiplicative : idA.IsMultiplicative :=
  ⟨by simp, fun {m n} _ ↦ by simp⟩

theorem chiIdA_isMultiplicative : chiIdA.IsMultiplicative :=
  ⟨by simp, fun {m n} _ ↦ by simp only [chiIdA_apply, Nat.cast_mul, map_mul]; ring⟩

/-- **The coefficients of `L(H²(E_i × E_i), s)`**: the Dirichlet convolution
`id³ * (χ₋₄·id) * c`, with `c` the coefficients of `η(4z)⁶` (S56's `rungIFun 2`). -/
noncomputable def h2Fun : ArithmeticFunction ℤ := idA ^ 3 * chiIdA * rungIFun 2

theorem h2Fun_isMultiplicative : h2Fun.IsMultiplicative :=
  ((idA_isMultiplicative.pow : (idA ^ 3).IsMultiplicative).mul chiIdA_isMultiplicative).mul (rungFun_isMultiplicative 2)

theorem heckePoly_zero (a : ℤ) : TauTrack.heckePoly a 0 = 1 - PowerSeries.C a * PowerSeries.X := by
  simp [TauTrack.heckePoly]

theorem bellSeries_idA (p : ℕ) :
    TauTrack.bellSeries p idA * TauTrack.heckePoly (p : ℤ) 0 = 1 :=
  TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative idA_isMultiplicative fun e ↦ by
    simp only [idA_apply, zero_mul, sub_zero]; push_cast; ring

theorem bellSeries_chiIdA (p : ℕ) :
    TauTrack.bellSeries p chiIdA * TauTrack.heckePoly (ZMod.χ₄ (p : ZMod 4) * p) 0 = 1 :=
  TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative chiIdA_isMultiplicative fun e ↦ by
    simp only [chiIdA_apply, zero_mul, sub_zero]; push_cast
    rw [pow_succ (p : ZMod 4) (e + 1), map_mul]; ring

/-- `c(n)`, S56's lattice coefficient, is the `n`-th coefficient of `η(4z)⁶`. -/
theorem rungFun_two_eq_coeff (n : ℕ) : rungIFun 2 n = PowerSeries.coeff n eta16Series := by
  have h1 := two_mul_rungFun 2 n
  have h2 := rungI_two n
  omega

/-- **The Hasse–Weil gluing, prime by prime.** At every prime `p`, the Bell series of `h2Fun`
(the `p`-part of `L(H², s)` as a power series in `X = p^{−s}`) is the inverse of
`(1 − pX)³ (1 − χ₋₄(p)pX) (1 − c_p X + χ₋₄(p)p²X²)`. -/
theorem bellSeries_h2Fun (p : ℕ) [hp : Fact p.Prime] :
    TauTrack.bellSeries p h2Fun *
      ((1 - PowerSeries.C (p : ℤ) * PowerSeries.X) ^ 3 *
        (1 - PowerSeries.C (ZMod.χ₄ (p : ZMod 4) * p) * PowerSeries.X) *
        TauTrack.heckePoly (PowerSeries.coeff p eta16Series)
          (ZMod.χ₄ (p : ZMod 4) * (p : ℤ) ^ 2)) = 1 := by
  have e3 : ZMod.χ₄ (p : ZMod 4) ^ 3 = ZMod.χ₄ (p : ZMod 4) := by
    generalize (p : ZMod 4) = x
    revert x; decide
  have hr := bellSeries_rungFun 2 p
  rw [show (2 + 1 : ℕ) = 3 from rfl, e3, rungFun_two_eq_coeff] at hr
  have hi := bellSeries_idA p
  have hc := bellSeries_chiIdA p
  rw [heckePoly_zero] at hi hc
  rw [h2Fun, TauTrack.bellSeries_mul hp.out, TauTrack.bellSeries_mul hp.out, pow_succ, pow_succ, pow_one,
    TauTrack.bellSeries_mul hp.out, TauTrack.bellSeries_mul hp.out]
  calc _ = (TauTrack.bellSeries p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) ^ 3 *
        (TauTrack.bellSeries p chiIdA *
          (1 - PowerSeries.C (ZMod.χ₄ (p : ZMod 4) * p) * PowerSeries.X)) *
        (TauTrack.bellSeries p (rungIFun 2) * TauTrack.heckePoly (PowerSeries.coeff p eta16Series)
          (ZMod.χ₄ (p : ZMod 4) * (p : ℤ) ^ 2)) := by ring
    _ = 1 := by rw [hi, hc, hr]; ring

/-- **The local zeta of `H²(E_i × E_i)` at an odd prime is the `p`-part of `h2Fun`**:
`bellSeries_p(h2Fun) · det(1 − X·Frob_p | H²) = 1`, with the Künneth polynomial of
`h2CharPoly_curve32`. -/
theorem bellSeries_h2Fun_mul_h2CharPoly (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    TauTrack.bellSeries p h2Fun *
      ((h2CharPoly ((curve32 (ZMod p)).frobeniusTrace) (p : ℤ) : ℤ[X]) : PowerSeries ℤ) = 1 := by
  rw [h2CharPoly_curve32 p hp2, ← bellSeries_h2Fun p]
  congr 1
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, TauTrack.heckePoly]

/-- At `p = 2` only the three rational classes remain: `bellSeries_2(h2Fun) · (1 − 2X)³ = 1`. -/
theorem bellSeries_h2Fun_two :
    TauTrack.bellSeries 2 h2Fun * (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X) ^ 3 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := bellSeries_h2Fun 2
  have hc : PowerSeries.coeff 2 eta16Series = 0 := by
    rw [← rungFun_two_eq_coeff]; simpa using rungFun_two_pow 2 0
  have hχ : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
  rw [hc, hχ] at h
  simpa [TauTrack.heckePoly] using h

/-! ### The analytic factorisation -/

/-- Multiplying the coefficients by `n` shifts the variable: `L(n·f, s) = L(f, s − 1)`. -/
theorem term_mul_self (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ (n : ℂ) * f n) s n = LSeries.term f (s - 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ hn',
    Complex.cpow_one]
  have : (n : ℂ) ^ s ≠ 0 := by simp [hn']
  field_simp

theorem LSeries_mul_self (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n ↦ (n : ℂ) * f n) s = LSeries f (s - 1) := by
  simp only [LSeries, term_mul_self]

theorem LSeriesSummable_mul_self {f : ℕ → ℂ} {s : ℂ} :
    LSeriesSummable (fun n ↦ (n : ℂ) * f n) s ↔ LSeriesSummable f (s - 1) := by
  rw [LSeriesSummable, LSeriesSummable, funext (term_mul_self f s)]

/-! ### The three `L`-functions -/

/-- `n ↦ n` over `ℂ`. -/
theorem LSeries_id_eq {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (n : ℂ)) s = riemannZeta (s - 1) := by
  have h : (fun n : ℕ ↦ (n : ℂ)) = fun n : ℕ ↦ (n : ℂ) * (1 : ℕ → ℂ) n := by funext n; simp
  rw [h, LSeries_mul_self, LSeries_one_eq_riemannZeta (by simp; linarith)]

theorem LSeriesSummable_id {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n ↦ (n : ℂ)) s := by
  have h : (fun n : ℕ ↦ (n : ℂ)) = fun n : ℕ ↦ (n : ℂ) * (1 : ℕ → ℂ) n := by funext n; simp
  rw [h, LSeriesSummable_mul_self, LSeriesSummable_one_iff]; simp; linarith

/-- `n ↦ χ₋₄(n)·n` over `ℂ`. -/
theorem LSeries_chiId_eq {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (n : ℂ) * chiFour n) s = chiFour.LFunction (s - 1) := by
  rw [LSeries_mul_self, DirichletCharacter.LFunction_eq_LSeries _ (by simp; linarith)]

theorem LSeriesSummable_chiId {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ (n : ℂ) * chiFour n) s := by
  rw [LSeriesSummable_mul_self]
  exact chiFour.LSeriesSummable_of_one_lt_re (by simp; linarith)

/-! ### The true half-plane: `|c(n)| ≤ n·d(n)` -/

/-- A bound on prime powers passes to all `n` for multiplicative functions. -/
theorem abs_le_of_primePow {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative)
    (hpp : ∀ p e : ℕ, p.Prime → 0 < e → |f (p ^ e)| ≤ g (p ^ e)) (n : ℕ) : |f n| ≤ g n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact hpp p e hp he
  | zero => simp
  | one => simp [hf.map_one, hg.map_one]
  | coprime a b _ _ hab iha ihb =>
    rw [hf.map_mul_of_coprime hab, hg.map_mul_of_coprime hab, abs_mul]
    exact mul_le_mul iha ihb (abs_nonneg _) ((abs_nonneg _).trans iha)

/-- `(id ∗ id)(n) = n·d(n)`. -/
theorem idA_mul_idA_apply (n : ℕ) : (idA * idA) n = n * (ArithmeticFunction.sigma 0 n : ℤ) := by
  rw [ArithmeticFunction.mul_apply, sigma_zero_apply]
  have : ∀ x ∈ n.divisorsAntidiagonal, idA x.1 * idA x.2 = (n : ℤ) := fun x hx ↦ by
    rw [Nat.mem_divisorsAntidiagonal] at hx
    simp only [idA_apply]; rw [← hx.1]; push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Nat.map_div_right_divisors, Finset.card_map]

theorem idA_mul_idA_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (idA * idA) (p ^ e) = (e + 1) * (p : ℤ) ^ e := by
  rw [idA_mul_idA_apply, sigma_zero_apply_prime_pow hp]; push_cast; ring

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

theorem norm_pow' (w : GaussianInt) (n : ℕ) : (w ^ n).norm = w.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- `|Re(w²)| ≤ N(w)` in `ℤ[i]`. -/
theorem abs_re_sq_le_norm (w : GaussianInt) : |(w ^ 2).re| ≤ w.norm := by
  rw [sq, Zsqrtd.re_mul, Zsqrtd.norm_def, abs_le]
  constructor <;> nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- **`|c(pᵉ)| ≤ (e + 1)pᵉ`** for the coefficients of `η(4z)⁶`. -/
theorem abs_rungFun_two_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    |rungIFun 2 (p ^ e)| ≤ (e + 1) * (p : ℤ) ^ e := by
  have hpos : (0 : ℤ) ≤ (e + 1) * (p : ℤ) ^ e := by positivity
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rcases e with _ | e
    · simp [(rungFun_isMultiplicative 2).map_one]
    · rw [rungFun_two_pow]; simpa using hpos
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨m, rfl⟩ := hodd; omega
  rcases h4 with h4 | h4
  · obtain ⟨m, k, -, h, hm⟩ := gauss32 (F := ZMod p) (by rw [ZMod.card]; omega)
    rw [ZMod.card] at h
    obtain ⟨hπ, -, -, -⟩ := split_setup hp h hm
    set π := toG (m, k)
    have hN : π.norm = p := by
      have := Zsqrtd.norm_eq_mul_conj π
      rw [hπ] at this
      exact_mod_cast this
    rw [rungFun_apply, show ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e by push_cast; ring, cG_split hp h hm,
      hsum, re_sum]
    calc |∑ a ∈ Finset.range (e + 1), ((π ^ 2) ^ a * (star π ^ 2) ^ (e - a)).re|
        ≤ ∑ a ∈ Finset.range (e + 1), |((π ^ 2) ^ a * (star π ^ 2) ^ (e - a)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range (e + 1), (p : ℤ) ^ e := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha' : a ≤ e := by simp at ha; omega
          have hw : (π ^ 2) ^ a * (star π ^ 2) ^ (e - a) = (π ^ a * star π ^ (e - a)) ^ 2 := by
            ring
          rw [hw]
          refine (abs_re_sq_le_norm _).trans (le_of_eq ?_)
          rw [Zsqrtd.norm_mul, norm_pow', norm_pow', Zsqrtd.norm_conj, hN, ← pow_add,
            Nat.add_sub_cancel' ha']
      _ = (e + 1) * (p : ℤ) ^ e := by simp
  · rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, rungFun_inert_even p h4, abs_pow, abs_neg, Nat.abs_cast, mul_comm k 2]
      push_cast
      nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℤ) ≤ p) (2 * k)]
    · rw [rungFun_inert_odd h4]; simpa using hpos

/-- **`|c(n)| ≤ n·d(n)`**: the coefficients of `η(4z)⁶` are bounded by those of `ζ(s − 1)²`. -/
theorem abs_rungFun_two_le (n : ℕ) : |rungIFun 2 n| ≤ (idA * idA) n :=
  abs_le_of_primePow (rungFun_isMultiplicative 2) (idA_isMultiplicative.mul idA_isMultiplicative)
    (fun p e hp _ ↦ by rw [idA_mul_idA_prime_pow hp]; exact abs_rungFun_two_prime_pow hp e) n

theorem LSeriesSummable_of_norm_le {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s)
    (h : ∀ n, ‖f n‖ ≤ ‖g n‖) : LSeriesSummable f s :=
  Summable.of_norm_bounded (summable_norm_iff.mpr hg) fun n ↦ LSeries.norm_term_le s (h n)

/-- **The true half-plane**: `Σ c(n) n^{−s}` converges absolutely on `Re s > 2`. -/
theorem rungCoeff_two_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (rungICoeff 2) s := by
  have hI := LSeriesSummable_id hs
  have h2 := LSeriesSummable_mul (f := (idA : ArithmeticFunction ℂ)) (g := idA)
    (by simpa [intCoe_apply] using hI) (by simpa [intCoe_apply] using hI)
  refine LSeriesSummable_of_norm_le h2 fun n ↦ ?_
  rw [← intCoe_mul, intCoe_apply, rungICoeff, Complex.norm_intCast, Complex.norm_intCast]
  exact_mod_cast (abs_rungFun_two_le n).trans (le_abs_self _)

/-- **`L(H²(E_i × E_i), s) = ζ(s − 1)³ · L(χ₋₄, s − 1) · L(η(4z)⁶, s)`** on `Re s > 2`, with
`L(H², s)` the Dirichlet series of `h2Fun` and `L(η(4z)⁶, s) = Σ c(n) n^{−s}` (S56's
`rungICoeff 2`). `Re s > 2` is the true half-plane of absolute convergence: `ζ(s − 1)` needs it,
and `c(n)` reaches it by `rungCoeff_two_summable`. -/
theorem LSeries_h2Fun {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2Fun n : ℂ)) s =
      riemannZeta (s - 1) ^ 3 * chiFour.LFunction (s - 1) * LSeries (rungICoeff 2) s := by
  have hs2 : 2 < s.re := hs
  set I : ArithmeticFunction ℂ := ↑idA
  set Ch : ArithmeticFunction ℂ := ↑chiIdA
  set R : ArithmeticFunction ℂ := ↑(rungIFun 2)
  have hcoe : (↑h2Fun : ArithmeticFunction ℂ) = I * I * I * Ch * R := by
    rw [h2Fun, intCoe_mul, intCoe_mul, pow_succ, pow_succ, pow_one, intCoe_mul, intCoe_mul]
  have hI : (fun n ↦ I n) = fun n : ℕ ↦ (n : ℂ) := by
    funext n; simp [I, intCoe_apply]
  have hCh : (fun n ↦ Ch n) = fun n : ℕ ↦ (n : ℂ) * chiFour n := by
    funext n; simp only [Ch, intCoe_apply, chiIdA_apply, chiFour_natCast]; push_cast; ring
  have hR : (fun n ↦ R n) = rungICoeff 2 := by
    funext n; simp [R, intCoe_apply, rungICoeff]
  have sI : LSeriesSummable (fun n ↦ I n) s := hI ▸ LSeriesSummable_id hs2
  have sCh : LSeriesSummable (fun n ↦ Ch n) s := hCh ▸ LSeriesSummable_chiId hs2
  have sR : LSeriesSummable (fun n ↦ R n) s := hR ▸ rungCoeff_two_summable hs2
  have h : (fun n ↦ (h2Fun n : ℂ)) = fun n ↦ (I * I * I * Ch * R) n := by
    funext n; rw [← hcoe, intCoe_apply]
  have s2 := LSeriesSummable_mul sI sI
  have s3 := LSeriesSummable_mul s2 sI
  have s4 := LSeriesSummable_mul s3 sCh
  rw [h, LSeries_mul' s4 sR, LSeries_mul' s3 sCh, LSeries_mul' s2 sI, LSeries_mul' sI sI, hI, hCh,
    hR, LSeries_id_eq hs2, LSeries_chiId_eq hs2]
  ring

/-! ### The orbit sum at the CM point -/

/-- **The algebraic part of `L(H², s)` is the genus-one orbit sum at `i`**:
`L(H²(E_i × E_i), s) = ζ(s − 1)² · ¼E*(i, s − 1) · L(η(4z)⁶, s)` for real `s > 2`, where
`E*(z, s) = Σ_{(c,d) ≠ 0} y^s/|cz + d|^{2s}` is the Epstein zeta of `ℤ + ℤz`, the sum over the
orbit of bottom rows. At `z = i` it is `4ζ(s)L(χ₋₄, s) = 4ζ_{ℚ(i)}(s)` (`realEisenstein_I_eq`). -/
theorem LSeries_h2Fun_eq_orbit {s : ℝ} (hs : 2 < s) :
    LSeries (fun n ↦ (h2Fun n : ℂ)) s =
      riemannZeta (s - 1) ^ 2 * ((realEisenstein (s - 1) UpperHalfPlane.I : ℂ) / 4) *
        LSeries (rungICoeff 2) s := by
  rw [LSeries_h2Fun (by simpa using hs), realEisenstein_I_eq (by linarith)]
  push_cast
  ring

/-! ### Poles -/

open TauTrack.TatePoles Filter Topology in
theorem chiFour_ne_one : chiFour ≠ 1 := by
  intro h
  have h1 := chiFour_odd
  rw [h] at h1
  have : (1 : DirichletCharacter ℂ 4) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [DirichletCharacter.Odd, this] at h1
  norm_num at h1

open TauTrack.TatePoles Filter Topology in
/-- `ζ(s)^a L(χ₋₄, s)^b` has a pole of order exactly `a` at `s = 1`. -/
theorem hasPoleOfOrder_zeta_pow_mul (a b : ℕ) :
    HasPoleOfOrder (fun s ↦ riemannZeta s ^ a * chiFour.LFunction s ^ b) 1 a := by
  refine ⟨chiFour.LFunction 1 ^ b,
    pow_ne_zero _ (DirichletCharacter.LFunction_apply_one_ne_zero chiFour_ne_one), ?_⟩
  have hL : Tendsto (fun s ↦ chiFour.LFunction s ^ b) (𝓝[≠] 1) (𝓝 (chiFour.LFunction 1 ^ b)) :=
    (((DirichletCharacter.differentiable_LFunction chiFour_ne_one).continuous.tendsto 1).pow
      b).mono_left nhdsWithin_le_nhds
  have hz := riemannZeta_residue_one.pow a
  rw [one_pow] at hz
  refine ((hz.mul hL).congr' (Eventually.of_forall fun s ↦ ?_)).trans (by rw [one_mul])
  show ((s - 1) * riemannZeta s) ^ a * chiFour.LFunction s ^ b =
    (s - 1) ^ a * (riemannZeta s ^ a * chiFour.LFunction s ^ b)
  rw [mul_pow]
  ring

open TauTrack.TatePoles in
/-- **The algebraic part of `L(H², s)` over `ℚ` has a pole of order exactly `3` at `s = 2`**: the
three curves `E × 0`, `0 × E`, `Δ` defined over `ℚ`. The graph of `i` gives `L(χ₋₄, s − 1)`,
which is finite and nonzero at `s = 2`. -/
theorem hasPoleOfOrder_h2_algebraic :
    HasPoleOfOrder (fun s ↦ riemannZeta (s - 1) ^ 3 * chiFour.LFunction (s - 1)) 2 3 := by
  have h := (hasPoleOfOrder_zeta_pow_mul 3 1).comp_sub 1
  simp only [pow_one] at h
  convert h using 2
  norm_num

open TauTrack.TatePoles in
/-- **Over `ℚ(i)` the order is `4`**: after base change all four curves are defined, and the
algebraic part is `ζ_{ℚ(i)}(s − 1)⁴ = (ζ(s − 1)L(χ₋₄, s − 1))⁴`, which has a pole of order `4`. -/
theorem hasPoleOfOrder_h2_algebraic_gauss :
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1)) ^ 4) 2 4 := by
  have h := (hasPoleOfOrder_zeta_pow_mul 4 4).comp_sub 1
  convert h using 2
  · ring
  · norm_num

end TauTrack.GaussianSurface
