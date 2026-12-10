module

public import TauTrack.CauchyDirichlet.Bell
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Derivations of the Dirichlet algebra

Multiplying an arithmetic function by a **completely additive** `ℓ` (`ℓ(mn) = ℓ(m) + ℓ(n)` for
`m, n ≠ 0`) is a derivation of Dirichlet convolution:
`ℓ·(f ⋆ g) = (ℓ·f) ⋆ g + f ⋆ (ℓ·g)`, because `ℓ(n) = ℓ(a) + ℓ(b)` on every factorisation `n = ab`.

* `ellMul`, `ellMul_mul` (the Leibniz rule), `ellDerivation`: the derivation `D_ℓ`.
* Three choices of `ℓ`:
  - `ℓ = log` (`logDerivation`): on `L`-series it is `−d/ds` (`LSeries_logDerivation`), the
    Dirichlet-side partner of `θ = q d/dq` on the Cauchy algebra;
  - `ℓ = v_p` (`valDerivation`): under the Bell map at `p` it is `θ = X d/dX`
    (`bellSeries_valDerivation`), and it is `0` at every other prime (`bellSeries_valDerivation_of_ne`); since
    `log n = Σ_p v_p(n) log p`, `D_log = Σ_p log p · D_{v_p}` (`logDerivation_apply_eq_sum`);
  - `ℓ = Ω` (`omegaDerivation`), the number of prime factors with multiplicity.
* `vonMangoldt_eq_logDeriv_zeta`: **`Λ = μ ⋆ D_log ζ`**, the logarithmic derivative of `ζ` in the
  Dirichlet algebra (so `−ζ′/ζ = L(Λ)`, coefficient by coefficient).
* `logDeriv_mul`: the logarithmic derivative `u ↦ u⁻¹ D u` turns products of units into sums.

The arithmetic derivative of Barbeau (1961), `n′` with `p′ = 1`, is a different object: a
derivation of multiplication on `ℕ`, not of the Dirichlet algebra.

Credits: the log-derivation and `Λ = μ ⋆ log` are classical (Dirichlet, von Mangoldt); the
Dirichlet ring as power series per prime is Cashwell–Everett (1959); Mathlib's `LSeries_deriv`
(Michael Stoll) gives `−d/ds`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.vonMangoldt

namespace TauTrack

variable {R : Type*} [CommRing R]

/-- `ℓ` is completely additive on the positive integers. -/
def CompletelyAdditive (ℓ : ℕ → R) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ℓ (m * n) = ℓ m + ℓ n

/-- Pointwise multiplication by `ℓ`. -/
def ellMul (ℓ : ℕ → R) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n ↦ ℓ n * f n, by simp⟩

@[simp]
theorem ellMul_apply (ℓ : ℕ → R) (f : ArithmeticFunction R) (n : ℕ) :
    ellMul ℓ f n = ℓ n * f n := rfl

/-- **The Leibniz rule.** -/
theorem ellMul_mul {ℓ : ℕ → R} (hℓ : CompletelyAdditive ℓ) (f g : ArithmeticFunction R) :
    ellMul ℓ (f * g) = ellMul ℓ f * g + f * ellMul ℓ g := by
  ext n
  simp only [ellMul_apply, add_apply, ArithmeticFunction.mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hxn, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have ha : x.1 ≠ 0 := by rintro h; simp [h] at hxn; exact hn hxn.symm
  have hb : x.2 ≠ 0 := by rintro h; simp [h] at hxn; exact hn hxn.symm
  rw [← hxn, hℓ _ _ ha hb]
  ring

/-- `D_ℓ` as an `R`-linear map. -/
def ellLinear (ℓ : ℕ → R) : ArithmeticFunction R →ₗ[R] ArithmeticFunction R where
  toFun := ellMul ℓ
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp [smul_apply]; ring

/-- **`D_ℓ` is a derivation of the Dirichlet algebra.** -/
def ellDerivation {ℓ : ℕ → R} (hℓ : CompletelyAdditive ℓ) :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) :=
  Derivation.mk' (ellLinear ℓ) fun f g ↦ by
    change ellMul ℓ (f * g) = f • ellMul ℓ g + g • ellMul ℓ f
    rw [ellMul_mul hℓ, smul_eq_mul, smul_eq_mul, mul_comm g]
    abel

@[simp]
theorem ellDerivation_apply {ℓ : ℕ → R} (hℓ : CompletelyAdditive ℓ) (f : ArithmeticFunction R)
    (n : ℕ) : ellDerivation hℓ f n = ℓ n * f n := rfl

/-! ## Three completely additive functions -/

theorem completelyAdditive_val (p : ℕ) :
    CompletelyAdditive (fun n ↦ ((n.factorization p : ℕ) : R)) := by
  intro m n hm hn
  simp [Nat.factorization_mul hm hn]

theorem completelyAdditive_omega : CompletelyAdditive (fun n ↦ ((Ω n : ℕ) : R)) := by
  intro m n hm hn
  simp [cardFactors_mul hm hn]

theorem completelyAdditive_log : CompletelyAdditive (fun n : ℕ ↦ (Real.log n : ℝ)) := by
  intro m n hm hn
  push_cast
  exact Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)

theorem completelyAdditive_clog :
    CompletelyAdditive (fun n : ℕ ↦ (Complex.log n : ℂ)) := by
  intro m n hm hn
  have h := completelyAdditive_log m n hm hn
  have e : ∀ k : ℕ, Complex.log k = (Real.log k : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg k)]
  simp only [e] at h ⊢
  rw [h, Complex.ofReal_add]

/-- `D_{v_p}`: multiply `f(n)` by the exponent of `p` in `n`. -/
noncomputable def valDerivation (p : ℕ) :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) :=
  ellDerivation (completelyAdditive_val (R := R) p)

/-- `D_Ω`: multiply `f(n)` by the number of prime factors of `n`, with multiplicity. -/
noncomputable def omegaDerivation :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) :=
  ellDerivation (completelyAdditive_omega (R := R))

/-- `D_log` over `ℝ`. -/
noncomputable def logDerivation :
    Derivation ℝ (ArithmeticFunction ℝ) (ArithmeticFunction ℝ) :=
  ellDerivation completelyAdditive_log

/-- `D_log` over `ℂ`. -/
noncomputable def clogDerivation :
    Derivation ℂ (ArithmeticFunction ℂ) (ArithmeticFunction ℂ) :=
  ellDerivation completelyAdditive_clog

/-! ## The Bell map: `D_{v_p}` is `θ = X d/dX` at `p`, and `0` elsewhere -/

/-- `θ = X d/dX` on power series. -/
noncomputable def thetaX (F : R⟦X⟧) : R⟦X⟧ := X * d⁄dX F

theorem coeff_thetaX (F : R⟦X⟧) (k : ℕ) : coeff k (thetaX F) = k * coeff k F := by
  rcases k with _ | k
  · simp [thetaX]
  · rw [thetaX, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Under the Bell map at `p`, `D_{v_p}` is `θ = X d/dX`.** -/
theorem bellSeries_valDerivation {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction R) :
    bellSeries p (valDerivation p f) = thetaX (bellSeries p f) := by
  ext k
  rw [coeff_thetaX]
  simp [bellSeries, valDerivation, hp.factorization_self]

/-- **At every other prime the Bell series of `D_{v_p} f` is `0`.** -/
theorem bellSeries_valDerivation_of_ne {p q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    (f : ArithmeticFunction R) : bellSeries q (valDerivation p f) = 0 := by
  ext k
  simp [bellSeries, valDerivation, Nat.Prime.factorization_pow hq, hpq.symm]

/-- **`D_log = Σ_p log p · D_{v_p}`**, pointwise: `log n = Σ_{p ∣ n} v_p(n) log p`. -/
theorem logDerivation_apply_eq_sum (f : ArithmeticFunction ℝ) (n : ℕ) :
    logDerivation f n = ∑ p ∈ n.primeFactors, Real.log p * valDerivation p f n := by
  show Real.log n * f n = ∑ p ∈ n.primeFactors, Real.log p * (((n.factorization p : ℕ) : ℝ) * f n)
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul,
    Nat.support_factorization]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-! ## `L`-series: `D_log` is `−d/ds` -/

/-- **`L(D_log f, s) = −L′(f, s)`** to the right of absolute convergence. -/
theorem LSeries_logDerivation (f : ArithmeticFunction ℂ) {s : ℂ}
    (h : LSeries.abscissaOfAbsConv ⇑f < s.re) :
    LSeries ⇑(clogDerivation f) s = -deriv (LSeries ⇑f) s := by
  rw [LSeries_deriv h, neg_neg]
  rfl

/-! ## Logarithmic derivatives: `Λ = μ ⋆ D_log ζ` -/

/-- `D_log ζ = log`. -/
theorem logDerivation_zeta : logDerivation (ζ : ArithmeticFunction ℝ) = log := by
  ext n
  rcases n with _ | n
  · simp
  · simp [logDerivation, log_apply, natCoe_apply, zeta_apply]

/-- **`Λ = μ ⋆ D_log ζ`: von Mangoldt's function is the logarithmic derivative of `ζ`**
(`−ζ′/ζ = L(Λ)`, coefficient by coefficient). -/
theorem vonMangoldt_eq_logDeriv_zeta :
    (vonMangoldt : ArithmeticFunction ℝ) = (μ : ArithmeticFunction ℝ) * logDerivation ζ := by
  rw [logDerivation_zeta, ← vonMangoldt_mul_zeta, mul_comm, mul_assoc,
    coe_zeta_mul_coe_moebius, mul_one]

/-- **The logarithmic derivative turns products into sums**: for units `u, v` of the Dirichlet
algebra (`f(1)` a unit), `(uv)⁻¹ D(uv) = u⁻¹ D u + v⁻¹ D v`. -/
theorem logDeriv_mul (D : Derivation R (ArithmeticFunction R) (ArithmeticFunction R))
    (u v : (ArithmeticFunction R)ˣ) :
    ((u * v)⁻¹ : (ArithmeticFunction R)ˣ) * D (u * v : (ArithmeticFunction R)ˣ) =
      (u⁻¹ : (ArithmeticFunction R)ˣ) * D u + (v⁻¹ : (ArithmeticFunction R)ˣ) * D v := by
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv_rev, Units.val_mul,
    mul_add]
  have hu : ((u⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) * u = 1 := u.inv_mul
  have hv : ((v⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) * v = 1 := v.inv_mul
  linear_combination ((v⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) * D v * hu +
    ((u⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) * D u * hv

end TauTrack
