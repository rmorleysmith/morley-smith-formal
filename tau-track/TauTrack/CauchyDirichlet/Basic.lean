module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# The Cauchy and Dirichlet algebras on coefficient sequences, and the `q`-expansion module

A sequence `(a_n)_{n ≥ 1}` can be read as a `q`-series `∑ a_n qⁿ` or as an arithmetic function.
This gives two products on the same additive group:

* **the Cauchy algebra** `R⟦q⟧`: the product of `q`-series, `(f ⋆ g)(n) = ∑_{i + j = n} f(i) g(j)`;
* **the Dirichlet algebra** `ArithmeticFunction R`: the product of arithmetic functions,
  `(f * g)(n) = ∑_{d e = n} f(d) g(e)`.

They are related by an action. The substitution `V_d : F(q) ↦ F(q^d)` is an endomorphism of
the Cauchy algebra, and `V_d V_e = V_{de}`. For an arithmetic function `g` put

  `g • F = ∑_d g(d) · V_d F`   (`dirichletAct g F`).

Then `g • (q-series of f) = q-series of (g * f)`. So the `q`-series without constant term form a
module over the Dirichlet algebra, free of rank one on the generator `q`.

The two algebras are the completed monoid algebras of `(ℕ, +)` and `(ℕ_{>0}, ×)`. By unique
factorisation the second is a product of copies of the first, one for each prime; the Bell series
realise this (`CauchyDirichlet/Bell.lean`).

* `qSeries f`: the `q`-series `∑ f(n) qⁿ` of an arithmetic function.
* `coeff_qSeries_mul`: the product of the Cauchy algebra is the Cauchy product.
* `V d`, `V_eq_expand`, `V_mul`, `V_V`: the substitution `q ↦ q^d`, an endomorphism of the
  Cauchy algebra.
* `dirichletAct_qSeries`: the Dirichlet algebra acts through the `V_d`.
* `dirichletAct_mul`, `dirichletAct_one`: the module laws.
* `qSeries_zeta`, `dirichletAct_pow_qSeries_zeta`: the Lambert series. The geometric series
  `q/(1 − q)` is the `q`-series of `ζ`, and `n^k • q/(1 − q) = ∑ σ_k(n) qⁿ`, the non-constant part
  of an Eisenstein series.

From Mathlib: `PowerSeries.expand` (the substitution `q ↦ q^d` for `d ≠ 0`), the Dirichlet ring
`ArithmeticFunction`, and `ArithmeticFunction.zeta_mul_pow_eq_sigma` (`ζ * n^k = σ_k`).

Batch S16(a) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open PowerSeries ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

namespace TauTrack.CauchyDirichlet

variable {R : Type*} [CommRing R]

/-! ## The `q`-series of an arithmetic function -/

/-- The `q`-series `∑ f(n) qⁿ` of an arithmetic function. -/
noncomputable def qSeries (f : ArithmeticFunction R) : R⟦X⟧ := PowerSeries.mk f

@[simp] theorem coeff_qSeries (f : ArithmeticFunction R) (n : ℕ) : coeff n (qSeries f) = f n :=
  coeff_mk _ _

@[simp] theorem constantCoeff_qSeries (f : ArithmeticFunction R) :
    constantCoeff (qSeries f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qSeries, f.map_zero]

theorem qSeries_injective : Function.Injective (qSeries : ArithmeticFunction R → R⟦X⟧) := by
  intro f g h
  ext n
  rw [← coeff_qSeries f, ← coeff_qSeries g, h]

theorem qSeries_add (f g : ArithmeticFunction R) : qSeries (f + g) = qSeries f + qSeries g := by
  ext n; simp

/-- Every `q`-series without constant term is the `q`-series of an arithmetic function. -/
theorem exists_qSeries_eq {F : R⟦X⟧} (hF : constantCoeff F = 0) :
    ∃ f : ArithmeticFunction R, qSeries f = F := by
  have h0 : (fun n => coeff n F) 0 = 0 := by simpa using hF
  let f : ArithmeticFunction R := ZeroHom.mk (fun n => coeff n F) h0
  refine ⟨f, ?_⟩
  ext n
  rw [coeff_qSeries]
  rfl

/-- **The Cauchy algebra.** The product of `q`-series is the Cauchy product of the coefficients. -/
theorem coeff_qSeries_mul (f g : ArithmeticFunction R) (n : ℕ) :
    coeff n (qSeries f * qSeries g) = ∑ p ∈ antidiagonal n, f p.1 * g p.2 := by
  simp [coeff_mul]

/-! ## The substitutions `q ↦ q^d` -/

/-- `V_d F (q) = F(q^d)`, by coefficients: the coefficient of `qⁿ` is `F_{n/d}` if `d ∣ n` and
`0` otherwise. -/
noncomputable def V (d : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n then coeff (n / d) F else 0

@[simp] theorem coeff_V (d : ℕ) (F : R⟦X⟧) (n : ℕ) :
    coeff n (V d F) = if d ∣ n then coeff (n / d) F else 0 := coeff_mk _ _

/-- For `d ≠ 0`, `V_d` is Mathlib's `PowerSeries.expand`. -/
theorem V_eq_expand {d : ℕ} (hd : d ≠ 0) (F : R⟦X⟧) : V d F = expand d hd F := by
  ext n
  rw [coeff_V, coeff_expand]

/-- **`V_d` is an endomorphism of the Cauchy algebra**: `(F G)(q^d) = F(q^d) G(q^d)`. -/
theorem V_mul {d : ℕ} (hd : d ≠ 0) (F G : R⟦X⟧) : V d (F * G) = V d F * V d G := by
  rw [V_eq_expand hd, V_eq_expand hd, V_eq_expand hd, map_mul]

theorem V_one_left (F : R⟦X⟧) : V 1 F = F := by
  rw [V_eq_expand one_ne_zero, expand_one_apply]

/-- `V_d V_e = V_{de}`. -/
theorem V_V {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (F : R⟦X⟧) : V d (V e F) = V (d * e) F := by
  rw [V_eq_expand he, V_eq_expand hd, V_eq_expand (Nat.mul_ne_zero hd he), expand_mul]

/-! ## The Dirichlet algebra acts on `q`-series: the `q`-expansion module -/

/-- The action of an arithmetic function on a `q`-series, `g • F = ∑_d g(d) · F(q^d)`, by
coefficients: the coefficient of `qⁿ` is `∑_{d ∣ n} g(d) F_{n/d}`. -/
noncomputable def dirichletAct (g : ArithmeticFunction R) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, g d * coeff (n / d) F

@[simp] theorem coeff_dirichletAct (g : ArithmeticFunction R) (F : R⟦X⟧) (n : ℕ) :
    coeff n (dirichletAct g F) = ∑ d ∈ n.divisors, g d * coeff (n / d) F := coeff_mk _ _

/-- The coefficients of `g • F` are those of `∑_d g(d) V_d F`. -/
theorem coeff_dirichletAct_eq_sum_V (g : ArithmeticFunction R) (F : R⟦X⟧) (n : ℕ) :
    coeff n (dirichletAct g F) = ∑ d ∈ n.divisors, g d * coeff n (V d F) := by
  rw [coeff_dirichletAct]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [coeff_V]
  simp [Nat.dvd_of_mem_divisors hd]

/-- **The Dirichlet algebra acts through the substitutions.** `g • (q-series of f)` is the
`q`-series of the Dirichlet product `g * f`. -/
theorem dirichletAct_qSeries (g f : ArithmeticFunction R) :
    dirichletAct g (qSeries f) = qSeries (g * f) := by
  ext n
  rw [coeff_dirichletAct, coeff_qSeries, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b => g a * f b)]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_qSeries]

/-- Module law: `(g * h) • F = g • (h • F)`, on `q`-series without constant term. -/
theorem dirichletAct_mul (g h : ArithmeticFunction R) {F : R⟦X⟧} (hF : constantCoeff F = 0) :
    dirichletAct (g * h) F = dirichletAct g (dirichletAct h F) := by
  obtain ⟨f, rfl⟩ := exists_qSeries_eq hF
  rw [dirichletAct_qSeries, dirichletAct_qSeries, dirichletAct_qSeries, mul_assoc]

/-- Module law: `1 • F = F`, on `q`-series without constant term. -/
theorem dirichletAct_one {F : R⟦X⟧} (hF : constantCoeff F = 0) : dirichletAct 1 F = F := by
  obtain ⟨f, rfl⟩ := exists_qSeries_eq hF
  rw [dirichletAct_qSeries, one_mul]

theorem dirichletAct_add_left (g h : ArithmeticFunction R) {F : R⟦X⟧}
    (hF : constantCoeff F = 0) :
    dirichletAct (g + h) F = dirichletAct g F + dirichletAct h F := by
  obtain ⟨f, rfl⟩ := exists_qSeries_eq hF
  rw [dirichletAct_qSeries, dirichletAct_qSeries, dirichletAct_qSeries, add_mul, qSeries_add]

/-- The module is free of rank one on `q`: `g • q = ∑ g(n) qⁿ`. -/
theorem dirichletAct_X (g : ArithmeticFunction R) : dirichletAct g (X : R⟦X⟧) = qSeries g := by
  have hX : (X : R⟦X⟧) = qSeries (1 : ArithmeticFunction R) := by
    ext n
    rw [coeff_qSeries, ArithmeticFunction.one_apply, coeff_X]
  rw [hX, dirichletAct_qSeries, mul_one]

/-! ## Lambert series and Eisenstein series -/

/-- The `q`-series of `ζ` is the geometric series `q + q² + q³ + ⋯`. -/
theorem qSeries_zeta : qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction R) =
    X * PowerSeries.mk 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]

/-- `(1 − q) · (q-series of ζ) = q`, that is, the `q`-series of `ζ` is `q / (1 − q)`. -/
theorem qSeries_zeta_mul_one_sub :
    qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction R) * (1 - X) = X := by
  rw [qSeries_zeta, mul_assoc, mk_one_mul_one_sub_eq_one, mul_one]

/-- **The Lambert series.** `n^k • q/(1 − q) = ∑_n σ_k(n) qⁿ`: the non-constant part of an
Eisenstein series is the arithmetic function `n ↦ n^k` of the Dirichlet algebra acting on the
geometric series of the Cauchy algebra. -/
theorem dirichletAct_pow_qSeries_zeta (k : ℕ) :
    dirichletAct ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction R)
        (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction R)) =
      qSeries ((σ k : ArithmeticFunction ℕ) : ArithmeticFunction R) := by
  rw [dirichletAct_qSeries, ← natCoe_mul, mul_comm, zeta_mul_pow_eq_sigma]

/-- The same, coefficient by coefficient: `σ_k(n) = ∑_{d ∣ n} d^k`, read as the coefficient of
`qⁿ` in `∑_d d^k (q^d + q^{2d} + ⋯)`. -/
theorem coeff_lambert (k n : ℕ) :
    ((σ k n : ℕ) : R) = ∑ d ∈ n.divisors,
      ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction R) d *
        coeff n (V d (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction R))) := by
  rw [← coeff_dirichletAct_eq_sum_V, dirichletAct_pow_qSeries_zeta, coeff_qSeries]
  rfl

/-! ## The Euler derivation `θ = q · d/dq` -/

/-- Euler derivation `θ f = q · f'` on `R⟦X⟧`: multiplies the `n`-th coefficient by `n`. -/
noncomputable def thetaD (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (n : R) * coeff n f

@[simp] theorem coeff_thetaD (n : ℕ) (f : R⟦X⟧) :
    coeff n (thetaD f) = (n : R) * coeff n f := coeff_mk _ _

@[simp] theorem thetaD_zero : thetaD (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp] theorem thetaD_one : thetaD (1 : R⟦X⟧) = 0 := by
  ext n
  cases n <;> simp

@[simp] theorem thetaD_X : thetaD (X : R⟦X⟧) = X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [coeff_X, hn]

theorem thetaD_add (f g : R⟦X⟧) : thetaD (f + g) = thetaD f + thetaD g := by
  ext n; simp [mul_add]

theorem thetaD_sub (f g : R⟦X⟧) : thetaD (f - g) = thetaD f - thetaD g := by
  ext n; simp [mul_sub]

theorem thetaD_smul (c : R) (f : R⟦X⟧) : thetaD (c • f) = c • thetaD f := by
  ext n; simp; ring

theorem thetaD_mul (f g : R⟦X⟧) : thetaD (f * g) = thetaD f * g + f * thetaD g := by
  ext n
  rw [coeff_thetaD, map_add, coeff_mul, coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  rw [coeff_thetaD, coeff_thetaD, ← hp']
  push_cast
  ring

theorem V_smul (d : ℕ) (c : R) (f : R⟦X⟧) : V d (c • f) = c • V d f := by
  ext n
  simp only [coeff_V, coeff_smul, smul_eq_mul]
  split_ifs <;> simp

/-- `θ (V_d f) = d · V_d (θ f)`. -/
theorem thetaD_V {d : ℕ} (hd : d ≠ 0) (f : R⟦X⟧) :
    thetaD (V d f) = (d : R) • V d (thetaD f) := by
  ext n
  rw [coeff_thetaD, coeff_V, coeff_smul, coeff_V, smul_eq_mul]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      coeff_thetaD]
    push_cast
    ring
  · simp [h]

end TauTrack.CauchyDirichlet
