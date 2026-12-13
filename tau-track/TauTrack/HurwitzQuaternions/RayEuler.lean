module

public import TauTrack.CauchyDirichlet.Bell
public import TauTrack.HurwitzQuaternions.LatticeShells
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
# Rays of `ℤ³`: Hurwitz's recursion gives the Euler factor `ζ(s)ζ(s − 1)/L(s, χ)` (S73 §11, H1)

S73-PLAN §11.1. The shells of `ℤ³` along a ray `n₀m²` (`n₀` with no odd square factor) are
governed by one two-term recursion per odd prime, Hurwitz's

  `r₃(p²n) = (p + 1 − (−n/p)) r₃(n) − p r₃(n/p²)`,

which says that `θ³` is an eigenform of the Hecke operator `T(p²)` with eigenvalue `p + 1`. After
one step `p ∣ n`, so the Legendre symbol drops out, and the values along the powers of `p` have
generating series `(1 − χ(p)X)/((1 − X)(1 − pX))`, `χ = (−n₀/·)`: the local factor of
`ζ(s)ζ(s − 1)/L(s, χ)`. In the Witt language of `Hub/LocalFactors` this is the virtual vector
`[1] + [p] − [χ(p)]`: the Eisenstein vector `[1] + [p]` minus the Teichmüller vector of `χ(p)`.

* `HurwitzRec r p`: the recursion at `p`, for any `r : ℕ → ℤ` (a named input; for `r₃` it is
  Hurwitz's theorem, checked by `decide` for small cases below and by the script for `p ≤ 13`).
* `rayCoeff p χ j = σ(pʲ) − χσ(pʲ⁻¹)`, `rayCoeff_succ_succ`: the coefficients of the local factor.
* `ray_pow`: **`r(Np^{2j}) = r(N)·rayCoeff p χ_N j`** if `p² ∤ N`, `χ_N = (−N/p)`.
* `bellSeries_ray`: the same as power series: `(∑ r(Np^{2j})Xʲ)(1 − (p + 1)X + pX²) = r(N)(1 − χX)`.
* `rayChar n₀ = (−n₀/·)` on odd `m` (zero on even `m`), completely multiplicative; `oddPart`
  the trivial character mod `2`; `rayFactor n₀ = (σ₁·1_odd) ⋆ (μ·χ)`, multiplicative.
* `ray_eq`: **`r(n₀m²) = r(n₀)·rayFactor n₀ m` for every odd `m`**, given the recursion at every
  odd prime and `p² ∤ n₀` for odd `p`.
* `LSeries_ray`: **`∑_{m odd} r(n₀m²) m^{−s} = r(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`**
  for `Re s > 2`, with `L(s, χ) = ∑ χ(m)m^{−s}` (`LSeries_rayChar_mul_mu`: `L(s, χ)·L(s, μχ) = 1`).

* `chi4`, `rayChar_one_eq`, `LSeries_rayChar_one`: for `n₀ = 1` the ray character is `χ₄`, and
  `rayOne c s = c(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ₄)` (Mathlib's `LFunction`) is the
  continuation (`LSeries_ray_one`).
* `tendsto_norm_rayOne`: **at a zero `ρ ≠ 1, 2` of `L(s, χ₄)` where the numerator does not
  vanish, `‖rayOne c s‖ → ∞`**: the zeros of the Dirichlet `L`-function are poles of the ray.
* `ray_one_shell_series`, `tendsto_norm_rayOne_half`: in the shell variable `n = m²` the series is
  `rayOne` at `2s` (the factor 2 of the DSS shift), and the poles sit at `ρ/2`.

So along a ray the zeros of `L(s, χ)` are poles of the ray series (where the numerator does not
vanish). The ray series in `n^{−s}` is `n₀^{−s}` times this at `2s`; a self-similar profile
`n^{−α}p(log₄ n)` shifts the poles to `ρ/2 − α + iθ_j`. For `n₀ ≡ 3 mod 8` the character is
`(−n₀/·)` with its value `−1` at `2` removed, so `L(s, χ) = (1 + 2^{−s})L(s, χ_{−n₀})` and the ray
has poles on the half-shifted dyadic line `s = πi(2k + 1)/log 2` (script).

Classical: Hurwitz (1907) for `r₃(p²n)`; Pall and Venkov for the quaternion proof; Shimura (1973)
and Cohen (1975) for `θ³` as a Cohen–Eisenstein series. No novelty is claimed.
-/

@[expose] public section

open ArithmeticFunction PowerSeries Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TauTrack.HurwitzQuaternions.RayEuler

/-! ### The recursion along the powers of one prime -/

/-- Hurwitz's recursion at `p` and `n`: `r(p²n) = (p + 1 − (−n/p)) r(n) − p r(n/p²)`. -/
def HurwitzRecAt (r : ℕ → ℤ) (p n : ℕ) : Prop :=
  r (p ^ 2 * n) = ((p : ℤ) + 1 - jacobiSym (-(n : ℤ)) p) * r n -
    if p ^ 2 ∣ n then (p : ℤ) * r (n / p ^ 2) else 0

/-- **Hurwitz's recursion at `p`**, for every `n`. -/
def HurwitzRec (r : ℕ → ℤ) (p : ℕ) : Prop := ∀ n : ℕ, HurwitzRecAt r p n

/-- The coefficients of `(1 − χX)/((1 − X)(1 − pX))`: `σ(pʲ) − χσ(pʲ⁻¹)`. -/
def rayCoeff (p : ℕ) (χ : ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (p : ℤ) ^ i - χ * ∑ i ∈ range j, (p : ℤ) ^ i

theorem rayCoeff_zero (p : ℕ) (χ : ℤ) : rayCoeff p χ 0 = 1 := by simp [rayCoeff]

theorem rayCoeff_one (p : ℕ) (χ : ℤ) : rayCoeff p χ 1 = p + 1 - χ := by
  simp [rayCoeff, sum_range_succ]
  ring

theorem rayCoeff_succ_succ (p : ℕ) (χ : ℤ) (j : ℕ) :
    rayCoeff p χ (j + 2) = (p + 1) * rayCoeff p χ (j + 1) - p * rayCoeff p χ j := by
  simp only [rayCoeff, sum_range_succ, pow_succ]
  ring

theorem jacobiSym_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} (h : (p : ℤ) ∣ a) :
    jacobiSym a p = 0 := by
  rw [jacobiSym.legendreSym.to_jacobiSym p a |>.symm, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

/-- **Along the powers of `p`**: if `p² ∤ N`, then `r(Np^{2j}) = r(N)·rayCoeff p χ j` with
`χ = (−N/p)`. -/
theorem ray_pow {r : ℕ → ℤ} {p : ℕ} [hp : Fact p.Prime] (hrec : HurwitzRec r p) {N : ℕ}
    (hN : ¬ p ^ 2 ∣ N) (j : ℕ) :
    r (N * p ^ (2 * j)) = r N * rayCoeff p (jacobiSym (-(N : ℤ)) p) j := by
  set χ := jacobiSym (-(N : ℤ)) p
  suffices h : ∀ j, r (N * p ^ (2 * j)) = r N * rayCoeff p χ j ∧
      r (N * p ^ (2 * (j + 1))) = r N * rayCoeff p χ (j + 1) from (h j).1
  intro j
  induction j with
  | zero =>
    refine ⟨by simp [rayCoeff_zero], ?_⟩
    have h1 : HurwitzRecAt r p N := hrec N
    unfold HurwitzRecAt at h1
    rw [ite_eq_right hN, sub_zero] at h1
    rw [zero_add, mul_one, mul_comm N, h1, rayCoeff_one]
    ring
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have h2 : HurwitzRecAt r p (N * p ^ (2 * (j + 1))) := hrec _
    unfold HurwitzRecAt at h2
    have hdvd : p ^ 2 ∣ N * p ^ (2 * (j + 1)) :=
      Dvd.dvd.mul_left (pow_dvd_pow p (by omega)) N
    have hχ : jacobiSym (-((N * p ^ (2 * (j + 1)) : ℕ) : ℤ)) p = 0 := by
      apply jacobiSym_eq_zero_of_dvd
      refine Dvd.dvd.neg_right ?_
      push_cast
      exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    have hdiv : N * p ^ (2 * (j + 1)) / p ^ 2 = N * p ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ← mul_assoc,
        Nat.mul_div_cancel _ (pow_pos hp.out.pos 2)]
    rw [ite_eq_left hdvd, hχ, hdiv, ih.1, ih.2] at h2
    rw [show N * p ^ (2 * (j + 1 + 1)) = p ^ 2 * (N * p ^ (2 * (j + 1))) by ring, h2,
      rayCoeff_succ_succ]
    ring

/-- **The local factor**: `(∑ r(Np^{2j})Xʲ)(1 − (p + 1)X + pX²) = r(N)(1 − χX)`. -/
theorem bellSeries_ray {r : ℕ → ℤ} {p : ℕ} [Fact p.Prime] (hrec : HurwitzRec r p) {N : ℕ}
    (hN : ¬ p ^ 2 ∣ N) :
    PowerSeries.mk (fun j => r (N * p ^ (2 * j))) * heckePoly ((p : ℤ) + 1) p =
      C (r N) * (1 - C (jacobiSym (-(N : ℤ)) p) * X) := by
  ext n
  rw [coeff_mul_heckePoly]
  simp only [coeff_mk, ray_pow hrec hN]
  match n with
  | 0 => simp [rayCoeff_zero]
  | 1 => simp [rayCoeff_zero, rayCoeff_one, coeff_one]; ring
  | e + 2 =>
    simp only [show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega,
      ite_eq_left (show 1 ≤ e + 2 by omega), ite_eq_left (show 2 ≤ e + 2 by omega),
      rayCoeff_succ_succ]
    have : coeff (e + 2) (C (r N) * (1 - C (jacobiSym (-(N : ℤ)) p) * X)) = 0 := by
      rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_one, coeff_X]
      simp
    rw [this]
    ring

/-! ### Along a ray: the multiplicative function -/

/-- `m ↦ (−n₀/m)` on odd `m`, `0` on even `m`. -/
def rayChar (n₀ : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m => if Odd m then jacobiSym (-(n₀ : ℤ)) m else 0, by simp⟩

/-- The trivial character mod `2`. -/
def oddPart : ArithmeticFunction ℤ := ⟨fun m => if Odd m then 1 else 0, by simp⟩

theorem rayChar_apply (n₀ m : ℕ) :
    rayChar n₀ m = if Odd m then jacobiSym (-(n₀ : ℤ)) m else 0 := rfl

theorem oddPart_apply (m : ℕ) : oddPart m = if Odd m then 1 else 0 := rfl

theorem rayChar_mul (n₀ a b : ℕ) : rayChar n₀ (a * b) = rayChar n₀ a * rayChar n₀ b := by
  simp only [rayChar_apply, Nat.odd_mul]
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · simp only [ha, hb, and_self, ite_true]
      exact jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne'
    · simp [hb]
  · simp [ha]

theorem oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b := by
  simp only [oddPart_apply, Nat.odd_mul]
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [ha, hb]

theorem isMultiplicative_rayChar (n₀ : ℕ) : (rayChar n₀).IsMultiplicative :=
  ⟨by simp [rayChar_apply], fun _ => rayChar_mul n₀ _ _⟩

theorem isMultiplicative_oddPart : oddPart.IsMultiplicative :=
  ⟨by simp [oddPart_apply], fun _ => oddPart_mul _ _⟩

/-- A completely multiplicative `ψ` distributes over the Dirichlet product. -/
theorem pmul_mul_distrib {ψ : ArithmeticFunction ℤ} (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (f g : ArithmeticFunction ℤ) : (f * g).pmul ψ = f.pmul ψ * g.pmul ψ := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, hψ]
  ring

/-- **The ray factor** `(σ₁·1_odd) ⋆ (μ·χ)`, `χ = (−n₀/·)`. -/
noncomputable def rayFactor (n₀ : ℕ) : ArithmeticFunction ℤ :=
  (↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart * (μ : ArithmeticFunction ℤ).pmul (rayChar n₀)

theorem isMultiplicative_rayFactor (n₀ : ℕ) : (rayFactor n₀).IsMultiplicative :=
  (isMultiplicative_sigma.natCast.pmul isMultiplicative_oddPart).mul
    (isMultiplicative_moebius.pmul (isMultiplicative_rayChar n₀))

theorem bellSeries_moebius_rayChar {p : ℕ} (hp : p.Prime) (n₀ : ℕ) :
    bellSeries p ((μ : ArithmeticFunction ℤ).pmul (rayChar n₀)) = heckePoly (rayChar n₀ p) 0 := by
  ext k
  rw [coeff_bellSeries, coeff_heckePoly, pmul_apply]
  rcases k with _ | _ | k
  · simp [(isMultiplicative_rayChar n₀).map_one]
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]
    simp

theorem sigmaOdd_prime_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (i : ℕ) :
    ((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart) (p ^ i) = ∑ x ∈ range (i + 1), (p : ℤ) ^ x := by
  rw [pmul_apply, natCoe_apply, sigma_one_apply_prime_pow hp, oddPart_apply,
    ite_eq_left hodd.pow, mul_one]
  push_cast
  rfl

/-- **The ray factor at `pʲ`** for odd `p`: `σ(pʲ) − χ(p)σ(pʲ⁻¹)`. -/
theorem rayFactor_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n₀ j : ℕ) :
    rayFactor n₀ (p ^ j) = rayCoeff p (jacobiSym (-(n₀ : ℤ)) p) j := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hb := congrArg (coeff j) (bellSeries_mul hp ((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart)
    ((μ : ArithmeticFunction ℤ).pmul (rayChar n₀)))
  rw [← rayFactor, coeff_bellSeries, bellSeries_moebius_rayChar hp, coeff_mul_heckePoly] at hb
  rw [hb]
  simp only [coeff_bellSeries, sigmaOdd_prime_pow hp hodd, rayChar_apply, ite_eq_left hodd, zero_mul,
    ite_self, add_zero]
  rcases j with _ | j
  · simp [rayCoeff]
  · rw [rayCoeff, ite_eq_left (show 1 ≤ j + 1 by omega), Nat.add_sub_cancel]

/-- **The ray**: `r(n₀m²) = r(n₀)·rayFactor n₀ m` for odd `m`, given Hurwitz's recursion at every
odd prime and `p² ∤ n₀` for every odd prime `p`. -/
theorem ray_eq {r : ℕ → ℤ} {n₀ : ℕ} (hrec : ∀ p, p.Prime → p ≠ 2 → HurwitzRec r p)
    (hn₀ : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n₀) :
    ∀ m, Odd m → r (n₀ * m ^ 2) = r n₀ * rayFactor n₀ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · have : m = 1 := by obtain ⟨k, rfl⟩ := hm; omega
    subst this
    simp [(isMultiplicative_rayFactor n₀).map_one]
  · set p := m.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hpm
      exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hpm)
    obtain ⟨j, m', hm'p, hmeq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.one_lt.ne'
    have hj : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hmeq
      exact hm'p (hmeq ▸ hpm)
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
    have hm'lt : m' < m := by
      have : 1 < p ^ j := Nat.one_lt_pow hj hp.one_lt
      rw [hmeq]
      nlinarith [Nat.pos_of_ne_zero hm'0]
    have hm'odd : Odd m' := (Nat.odd_mul.mp (hmeq ▸ hm)).2
    have := Fact.mk hp
    have hcp : Nat.Coprime p m' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm'p
    have hN : ¬ p ^ 2 ∣ n₀ * m' ^ 2 := fun h =>
      hn₀ p hp hp2 ((Nat.Coprime.pow 2 2 hcp).dvd_of_dvd_mul_right h)
    have hχ : jacobiSym (-((n₀ * m' ^ 2 : ℕ) : ℤ)) p = jacobiSym (-(n₀ : ℤ)) p := by
      push_cast
      rw [← neg_mul, jacobiSym.mul_left, jacobiSym.sq_one', mul_one]
      rw [Int.gcd_natCast_natCast]
      exact hcp.symm
    calc r (n₀ * m ^ 2) = r ((n₀ * m' ^ 2) * p ^ (2 * j)) := by
          rw [hmeq]
          ring_nf
      _ = r (n₀ * m' ^ 2) * rayCoeff p (jacobiSym (-((n₀ * m' ^ 2 : ℕ) : ℤ)) p) j :=
          ray_pow (hrec p hp hp2) hN j
      _ = r n₀ * rayFactor n₀ m' * rayFactor n₀ (p ^ j) := by
          rw [ih m' hm'lt hm'odd, hχ, rayFactor_prime_pow hp hp2]
      _ = r n₀ * rayFactor n₀ m := by
          rw [hmeq, (isMultiplicative_rayFactor n₀).map_mul_of_coprime (hcp.pow_left j)]
          ring

/-- The ray factor vanishes at even arguments. -/
theorem rayFactor_eq_zero_of_even (n₀ : ℕ) {m : ℕ} (hm : ¬ Odd m) : rayFactor n₀ m = 0 := by
  have hχ : (μ : ArithmeticFunction ℤ).pmul (rayChar n₀) =
      ((μ : ArithmeticFunction ℤ).pmul (rayChar n₀)).pmul oddPart := by
    ext n
    simp only [pmul_apply, rayChar_apply, oddPart_apply]
    split_ifs <;> simp
  rw [rayFactor, hχ, ← pmul_mul_distrib oddPart_mul, pmul_apply, oddPart_apply, ite_eq_right hm,
    mul_zero]

/-! ### The ray `L`-series -/

open Complex

/-- `χ ⋆ μχ = δ`: the Dirichlet inverse of `χ` is `μχ`. -/
theorem rayChar_mul_moebius (n₀ : ℕ) :
    rayChar n₀ * (μ : ArithmeticFunction ℤ).pmul (rayChar n₀) = 1 := by
  have hz : rayChar n₀ = (↑ζ : ArithmeticFunction ℤ).pmul (rayChar n₀) := by
    ext n
    rcases n with _ | n
    · simp
    · simp
  calc rayChar n₀ * (μ : ArithmeticFunction ℤ).pmul (rayChar n₀) =
        (↑ζ : ArithmeticFunction ℤ).pmul (rayChar n₀) * (μ : ArithmeticFunction ℤ).pmul
          (rayChar n₀) := by rw [← hz]
    _ = ((↑ζ : ArithmeticFunction ℤ) * μ).pmul (rayChar n₀) :=
        (pmul_mul_distrib (rayChar_mul n₀) _ _).symm
    _ = 1 := ?_
  rw [coe_zeta_mul_moebius]
  ext n
  rw [pmul_apply]
  by_cases h : n = 1
  · subst h
    simp [(isMultiplicative_rayChar n₀).map_one]
  · simp [ArithmeticFunction.one_apply_ne h]

theorem norm_rayChar_le (n₀ n : ℕ) : ‖((rayChar n₀ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [rayChar_apply]
  split_ifs
  · rcases jacobiSym.trichotomy (-(n₀ : ℤ)) n with h | h | h <;> simp [h]
  · simp

theorem norm_oddPart_le (n : ℕ) : ‖((oddPart n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [oddPart_apply]
  split_ifs <;> simp

theorem LSeriesSummable_rayChar (n₀ : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((rayChar n₀ n : ℤ) : ℂ)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_rayChar_le n₀ n) hs

theorem LSeriesSummable_moebius_rayChar (n₀ : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (((μ : ArithmeticFunction ℤ).pmul (rayChar n₀) n : ℤ) : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
  rw [pmul_apply, Int.cast_mul, norm_mul]
  have h1 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rcases moebius_eq_or n with h | h | h <;> simp [h]
  calc ‖((μ n : ℤ) : ℂ)‖ * ‖((rayChar n₀ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul h1 (norm_rayChar_le n₀ n) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **`L(s, χ)·L(s, μχ) = 1`** for `Re s > 1`. -/
theorem LSeries_rayChar_mul_mu (n₀ : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((rayChar n₀ n : ℤ) : ℂ)) s *
      LSeries (fun n => (((μ : ArithmeticFunction ℤ).pmul (rayChar n₀) n : ℤ) : ℂ)) s = 1 := by
  have h := LSeries_mul' (f := ((rayChar n₀ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := (((μ : ArithmeticFunction ℤ).pmul (rayChar n₀) : ArithmeticFunction ℤ) :
      ArithmeticFunction ℂ)) (s := s)
    (by simpa [intCoe_apply] using LSeriesSummable_rayChar n₀ hs)
    (by simpa [intCoe_apply] using LSeriesSummable_moebius_rayChar n₀ hs)
  rw [← intCoe_mul, rayChar_mul_moebius, intCoe_one, one_eq_delta, LSeries_delta,
    Pi.one_apply] at h
  simpa [intCoe_apply] using h.symm

/-- The odd zeta function: `∑_{n odd} n^{−s} = (1 − 2^{−s})ζ(s)`. -/
theorem LSeries_oddPart {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((oddPart n : ℤ) : ℂ)) s = (1 - 2 ^ (-s)) * riemannZeta s := by
  have h := DirichletCharacter.LSeries_changeLevel (one_dvd 2) (1 : DirichletCharacter ℂ 1) hs
  rw [DirichletCharacter.changeLevel_one, DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta hs, Nat.prime_two.primeFactors, Finset.prod_singleton] at h
  rw [mul_comm]
  convert h using 1
  · refine LSeries_congr (fun {n} hn => ?_) s
    rw [oddPart_apply]
    by_cases ho : Odd n
    · rw [ite_eq_left ho, MulChar.one_apply ((ZMod.isUnit_iff_coprime n 2).mpr
        (Nat.coprime_two_right.mpr ho))]
      simp
    · rw [ite_eq_right ho, MulChar.map_nonunit]
      · simp
      · rwa [ZMod.isUnit_iff_coprime, Nat.coprime_two_right]
  · congr 1
    rw [MulChar.one_apply (isUnit_of_subsingleton _)]
    simp

theorem idOdd_apply (n : ℕ) :
    (↑(pow 1) : ArithmeticFunction ℤ).pmul oddPart n = n * oddPart n := by
  simp [pmul_apply, natCoe_apply, pow_apply]

/-- `∑_{n odd} n·n^{−s} = ∑_{n odd} n^{−(s − 1)}`. -/
theorem LSeries_idOdd (s : ℂ) :
    LSeries (fun n => (((↑(pow 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s =
      LSeries (fun n => ((oddPart n : ℤ) : ℂ)) (s - 1) := by
  refine congrArg tsum (funext fun n => ?_)
  rcases n with _ | n
  · simp
  · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
      idOdd_apply]
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [cpow_sub _ _ hn, cpow_one]
    push_cast
    field_simp

/-- `σ₁·1_odd = (ζ·1_odd) ⋆ (n·1_odd)`. -/
theorem sigmaOdd_eq :
    (↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart =
      (↑ζ : ArithmeticFunction ℤ).pmul oddPart *
        (↑(pow 1) : ArithmeticFunction ℤ).pmul oddPart := by
  rw [← pmul_mul_distrib oddPart_mul, ← zeta_mul_pow_eq_sigma, natCoe_mul]

theorem LSeriesSummable_zetaOdd {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (((↑ζ : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
  rw [pmul_apply, natCoe_apply, zeta_apply_ne hn]
  simpa using norm_oddPart_le n

theorem LSeriesSummable_idOdd {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (((↑(pow 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  have hb : ‖(((↑(pow 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)‖ ≤ n := by
    rw [idOdd_apply, Int.cast_mul, norm_mul, Int.cast_natCast, Complex.norm_natCast]
    calc (n : ℝ) * ‖((oddPart n : ℤ) : ℂ)‖ ≤ n * 1 :=
          mul_le_mul_of_nonneg_left (norm_oddPart_le n) (Nat.cast_nonneg n)
      _ = n := mul_one _
  refine hb.trans (le_of_eq ?_)
  norm_num

theorem zetaOdd_eq_oddPart {n : ℕ} (hn : n ≠ 0) :
    (((↑ζ : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ) = ((oddPart n : ℤ) : ℂ) := by
  rw [pmul_apply, natCoe_apply, zeta_apply_ne hn]
  simp

/-- **The ray `L`-series**: for `Re s > 2`,
`∑_{m odd} r(n₀m²) m^{−s} = r(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`. -/
theorem LSeries_ray {r : ℕ → ℤ} {n₀ : ℕ} (hrec : ∀ p, p.Prime → p ≠ 2 → HurwitzRec r p)
    (hn₀ : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n₀) {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun m => ((if Odd m then r (n₀ * m ^ 2) else 0 : ℤ) : ℂ)) s =
      r n₀ * ((1 - 2 ^ (-s)) * riemannZeta s) * ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1)) /
        LSeries (fun n => ((rayChar n₀ n : ℤ) : ℂ)) s := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by rw [sub_re, one_re]; linarith
  have hray : (fun m => ((if Odd m then r (n₀ * m ^ 2) else 0 : ℤ) : ℂ)) =
      (r n₀ : ℂ) • fun m => ((rayFactor n₀ m : ℤ) : ℂ) := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hm
    · rw [ray_eq hrec hn₀ m hm]
      push_cast
      ring
    · rw [rayFactor_eq_zero_of_even n₀ hm]
      simp
  have hL := LSeries_rayChar_mul_mu n₀ hs1
  have hne : LSeries (fun n => ((rayChar n₀ n : ℤ) : ℂ)) s ≠ 0 := left_ne_zero_of_mul_eq_one hL
  have hmu : LSeries (fun n => (((μ : ArithmeticFunction ℤ).pmul (rayChar n₀) n : ℤ) : ℂ)) s =
      (LSeries (fun n => ((rayChar n₀ n : ℤ) : ℂ)) s)⁻¹ := eq_inv_of_mul_eq_one_right hL
  have hz : LSeries (fun n => (((↑ζ : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s =
      (1 - 2 ^ (-s)) * riemannZeta s := by
    rw [← LSeries_oddPart hs1]
    exact LSeries_congr (fun hn => zetaOdd_eq_oddPart hn) s
  have hid := LSeries_idOdd s
  rw [LSeries_oddPart hs2, neg_sub] at hid
  -- the convolution identities in `ℂ`
  have hσ : LSeries (fun n => (((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s =
      ((1 - 2 ^ (-s)) * riemannZeta s) * ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1)) := by
    rw [← hz, ← hid]
    have h := LSeries_mul' (f := (((↑ζ : ArithmeticFunction ℤ).pmul oddPart :
      ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (g := (((↑(pow 1) : ArithmeticFunction ℤ).pmul
      oddPart : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (s := s)
      (by simpa [intCoe_apply] using LSeriesSummable_zetaOdd hs1)
      (by simpa [intCoe_apply] using LSeriesSummable_idOdd hs)
    rw [← intCoe_mul, ← sigmaOdd_eq] at h
    simpa [intCoe_apply] using h
  have hF : LSeries (fun m => ((rayFactor n₀ m : ℤ) : ℂ)) s =
      LSeries (fun n => (((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) : ℂ)) s *
        LSeries (fun n => (((μ : ArithmeticFunction ℤ).pmul (rayChar n₀) n : ℤ) : ℂ)) s := by
    have hsσ : LSeriesSummable (fun n => (((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart n : ℤ) :
        ℂ)) s := by
      have h := LSeriesSummable_mul (f := (((↑ζ : ArithmeticFunction ℤ).pmul oddPart :
        ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
        (g := (((↑(pow 1) : ArithmeticFunction ℤ).pmul
        oddPart : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (s := s)
        (by simpa [intCoe_apply] using LSeriesSummable_zetaOdd hs1)
        (by simpa [intCoe_apply] using LSeriesSummable_idOdd hs)
      rw [← intCoe_mul, ← sigmaOdd_eq] at h
      simpa [intCoe_apply] using h
    have h := LSeries_mul' (f := (((↑(σ 1) : ArithmeticFunction ℤ).pmul oddPart :
      ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (g := (((μ : ArithmeticFunction ℤ).pmul
      (rayChar n₀) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (s := s)
      (by simpa [intCoe_apply] using hsσ)
      (by simpa [intCoe_apply] using LSeriesSummable_moebius_rayChar n₀ hs1)
    rw [← intCoe_mul, ← rayFactor] at h
    simpa [intCoe_apply] using h
  rw [hray, LSeries_smul, hF, hσ, hmu, div_eq_mul_inv]
  ring

/-! ### Witnesses: the recursion for `r₃` in small cases -/

theorem r3_values : LatticeShells.r3 1 = 6 ∧ LatticeShells.r3 2 = 12 ∧ LatticeShells.r3 3 = 8 ∧
    LatticeShells.r3 9 = 30 ∧ LatticeShells.r3 18 = 36 ∧ LatticeShells.r3 27 = 32 ∧
    LatticeShells.r3 25 = 30 ∧ LatticeShells.r3 50 = 84 := by
  decide +kernel

/-- **Hurwitz's recursion for `r₃`** at `p = 3`, `n = 1, 2, 3` and `p = 5`, `n = 1, 2`. -/
theorem hurwitzRecAt_r3_small :
    HurwitzRecAt (fun n => LatticeShells.r3 n) 3 1 ∧
    HurwitzRecAt (fun n => LatticeShells.r3 n) 3 2 ∧
    HurwitzRecAt (fun n => LatticeShells.r3 n) 3 3 ∧
    HurwitzRecAt (fun n => LatticeShells.r3 n) 5 1 ∧
    HurwitzRecAt (fun n => LatticeShells.r3 n) 5 2 := by
  obtain ⟨h1, h2, h3, h9, h18, h27, h25, h50⟩ := r3_values
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [HurwitzRecAt, show (3 : ℕ) ^ 2 * 1 = 9 by norm_num,
      show (3 : ℕ) ^ 2 * 2 = 18 by norm_num,
      show (3 : ℕ) ^ 2 * 3 = 27 by norm_num, show (5 : ℕ) ^ 2 * 1 = 25 by norm_num,
      show (5 : ℕ) ^ 2 * 2 = 50 by norm_num, h1, h2, h3, h9, h18, h27, h25, h50] <;>
    norm_num

/-! ### The ray through `n₀ = 1`: zeros of `L(s, χ₄)` are poles

For `n₀ = 1` the ray character is `χ₄`, the character of `ℚ(i)`, and Mathlib's `LFunction` gives
the continuation of the ray series. At a zero `ρ` of `L(s, χ₄)` where the numerator
`(1 − 2^{-ρ})ζ(ρ)(1 − 2^{1−ρ})ζ(ρ − 1)` does not vanish, the ray series has a pole; in the shell
variable `n = m²` the pole sits at `ρ/2` (the factor 2 of the DSS shift). The nonvanishing of the
numerator at `ρ` is a hypothesis (simultaneous zeros of `ζ` and `L(s, χ₄)` are not excluded here).
-/

open Filter Topology

/-- `χ₄`, the character of `ℚ(i)`, as a complex Dirichlet character of level 4. -/
noncomputable def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem rayChar_one_eq (n : ℕ) : ((rayChar 1 n : ℤ) : ℂ) = chi4 n := by
  rw [rayChar_apply, chi4, MulChar.ringHomComp_apply]
  split_ifs with h
  · rw [show (-((1 : ℕ) : ℤ)) = -1 by simp, jacobiSym.at_neg_one h]; rfl
  · rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)]

theorem chi4_ne_one : chi4 ≠ 1 := by
  rw [chi4, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  refine MulChar.ne_one_iff.mpr ⟨-1, ?_⟩
  rw [Units.val_neg, Units.val_one]
  decide

theorem LSeries_rayChar_one {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((rayChar 1 n : ℤ) : ℂ)) s = chi4.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi4 hs]
  congr 1
  funext n
  exact rayChar_one_eq n

/-- The continuation of the ray series `∑_{m odd} r(m²) m^{-s}` (ray through `n₀ = 1`). -/
noncomputable def rayOne (c s : ℂ) : ℂ :=
  c * ((1 - 2 ^ (-s)) * riemannZeta s) * ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1)) /
    chi4.LFunction s

theorem LSeries_ray_one {r : ℕ → ℤ} (hrec : ∀ p, p.Prime → p ≠ 2 → HurwitzRec r p)
    {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun m => ((if Odd m then r (m ^ 2) else 0 : ℤ) : ℂ)) s = rayOne (r 1) s := by
  have h := LSeries_ray (n₀ := 1) hrec (fun p hp _ h => (Nat.one_lt_pow two_ne_zero
    hp.one_lt).ne' (Nat.dvd_one.mp h)) hs
  simp only [one_mul] at h
  rw [h, rayOne, LSeries_rayChar_one (by linarith)]

theorem LFunction_chi4_eventually_ne (ρ : ℂ) : ∀ᶠ s in 𝓝[≠] ρ, chi4.LFunction s ≠ 0 := by
  have hd := DirichletCharacter.differentiable_LFunction chi4_ne_one
  have han : AnalyticOnNhd ℂ chi4.LFunction Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hd
  refine (han ρ (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hev
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ρ) hev (Set.mem_univ 2)
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi4 h2
    ((DirichletCharacter.LFunction_eq_LSeries chi4 h2).symm.trans h0)

/-- **Zeros of `L(s, χ₄)` are poles of the ray series.** At a zero `ρ ≠ 1, 2` of `L(s, χ₄)` where
the numerator does not vanish, `‖rayOne c s‖ → ∞` as `s → ρ`. -/
theorem tendsto_norm_rayOne {c ρ : ℂ} (hL : chi4.LFunction ρ = 0) (h1 : ρ ≠ 1) (h2 : ρ ≠ 2)
    (hN : c * ((1 - 2 ^ (-ρ)) * riemannZeta ρ) * ((1 - 2 ^ (1 - ρ)) * riemannZeta (ρ - 1)) ≠ 0) :
    Tendsto (fun s => ‖rayOne c s‖) (𝓝[≠] ρ) atTop := by
  have hζ1 : ContinuousAt riemannZeta ρ := (differentiableAt_riemannZeta h1).continuousAt
  have h2' : ρ - 1 ≠ 1 := fun h => h2 (by linear_combination h)
  have hζ2 : ContinuousAt (fun s => riemannZeta (s - 1)) ρ :=
    ((differentiableAt_riemannZeta h2').comp ρ (differentiableAt_id.sub_const 1)).continuousAt
  have hc1 : ContinuousAt (fun s : ℂ => (2 : ℂ) ^ (-s)) ρ :=
    (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)).continuousAt
  have hc2 : ContinuousAt (fun s : ℂ => (2 : ℂ) ^ (1 - s)) ρ :=
    ((differentiableAt_id.const_sub 1).const_cpow (Or.inl two_ne_zero)).continuousAt
  have hNc : ContinuousAt (fun s : ℂ =>
      c * ((1 - 2 ^ (-s)) * riemannZeta s) * ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1))) ρ :=
    (continuousAt_const.mul ((continuousAt_const.sub hc1).mul hζ1)).mul
      ((continuousAt_const.sub hc2).mul hζ2)
  have hLc : ContinuousAt chi4.LFunction ρ :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one ρ).continuousAt
  have hnorm : Tendsto (fun s => ‖chi4.LFunction s‖) (𝓝[≠] ρ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (hLc.norm).tendsto
      rw [hL, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [LFunction_chi4_eventually_ne ρ] with s hs
      exact norm_pos_iff.mpr hs
  have hinv := tendsto_inv_nhdsGT_zero.comp hnorm
  have hN'' : Tendsto (fun s : ℂ =>
      ‖c * ((1 - 2 ^ (-s)) * riemannZeta s) * ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1))‖)
      (𝓝[≠] ρ) (𝓝 ‖c * ((1 - 2 ^ (-ρ)) * riemannZeta ρ) *
        ((1 - 2 ^ (1 - ρ)) * riemannZeta (ρ - 1))‖) :=
    (hNc.norm).tendsto.mono_left nhdsWithin_le_nhds
  refine (Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hN) hN'' hinv).congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply, rayOne]
  rw [norm_div, div_eq_mul_inv]

/-- **The factor 2 (the DSS shift).** Written in the shell index `n = m²`, the ray series is the
`m`-series at `2s`: `∑_{m odd} r(m²) (m²)^{-s} = rayOne (r 1) (2s)` for `Re s > 1`. -/
theorem ray_one_shell_series {r : ℕ → ℤ} (hrec : ∀ p, p.Prime → p ≠ 2 → HurwitzRec r p)
    {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, ((if Odd m then r (m ^ 2) else 0 : ℤ) : ℂ) * ((m ^ 2 : ℕ) : ℂ) ^ (-s) =
      rayOne (r 1) (2 * s) := by
  rw [← LSeries_ray_one hrec (by simp; linarith), LSeries_def₀ (by simp)]
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, div_eq_mul_inv, ← Complex.cpow_neg]
    push_cast
    ring_nf

/-- In the shell variable the poles sit at `ρ/2`: if `ρ` is a zero of `L(s, χ₄)` as in
`tendsto_norm_rayOne`, then `‖rayOne c (2s)‖ → ∞` as `s → ρ/2`. -/
theorem tendsto_norm_rayOne_half {c ρ : ℂ} (hL : chi4.LFunction ρ = 0) (h1 : ρ ≠ 1)
    (h2 : ρ ≠ 2)
    (hN : c * ((1 - 2 ^ (-ρ)) * riemannZeta ρ) * ((1 - 2 ^ (1 - ρ)) * riemannZeta (ρ - 1)) ≠ 0) :
    Tendsto (fun s => ‖rayOne c (2 * s)‖) (𝓝[≠] (ρ / 2)) atTop := by
  refine (tendsto_norm_rayOne hL h1 h2 hN).comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℂ => 2 * s) (𝓝 (ρ / 2)) (𝓝 (2 * (ρ / 2))) :=
      (continuous_const.mul continuous_id).tendsto _
    rw [mul_div_cancel₀ ρ two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h
    apply hs
    simp only [Set.mem_singleton_iff] at h ⊢
    rw [← h]
    ring

end TauTrack.HurwitzQuaternions.RayEuler
