module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# The Dirichlet algebra is a product of power-series algebras, one for each prime

The arithmetic functions `ArithmeticFunction R` under Dirichlet convolution form the (completed)
algebra of the multiplicative monoid `(ℕ_{>0}, ×)`; the power series `R⟦X⟧` form the completed
algebra of the additive monoid `(ℕ, +)`. Unique factorisation, `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)`, makes
the first a product of copies of the second, one for each prime. The coordinate at `p` is the
**Bell series** `bellSeries p f = ∑_k f(p^k) X^k`, and its inverse is the formal Euler product of
Mathlib's `ArithmeticFunction.ofPowerSeries` and `ArithmeticFunction.eulerProduct`.

* `bellSeries`, `bellHom`: the Bell series at a prime is a ring homomorphism, over any commutative ring.
* `bellPi`: all Bell series at once, `ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧)`;
  `bellPi_injOn`: it is injective on multiplicative functions.
* `bellSeries_eulerProduct`, `eulerProduct_bellSeries`: the Euler product of a family of power series with
  constant term `1` has those Bell series, and every multiplicative function is the Euler product
  of its Bell series.
* `multiplicativeEquiv`: **the multiplicative functions are the product over the primes of the
  power series with constant term `1`**, as monoids: Dirichlet convolution becomes the product of
  power series, prime by prime.
* `bellSeries_mul_heckePoly_eq_one_iff`: **the multiplicative sieve.** `bellSeries p f · (1 − aX + cX²) = 1`
  if and only if `f(1) = 1`, `f(p) = a` and `f(p^{e+2}) = a·f(p^{e+1}) − c·f(p^e)` for all `e`.
  A Hecke eigenform's coefficients satisfy the recursion with `c = χ(p)p^{k−1}`, so their Bell
  series is the local factor `1/(1 − a_p X + χ(p)p^{k−1}X²)`.
* `hecke_eigenvalues`: if a family of linear maps `T n` satisfies the Hecke relations
  (`T 1 = 1`, `T(mn) = T(m)T(n)` for coprime `m, n`, and the two-term recursion at prime powers),
  the eigenvalues `n ↦ λ_n` of a common eigenvector form a multiplicative function with these
  local factors.
* `exists_inverse_of_bellSeries_mul_heckePoly`, `apply_prime_pow_of_bellSeries_eq_heckePoly`,
  `apply_eq_zero_of_cube_dvd`: **the fermionic inverse.** The Dirichlet inverse of such an Euler
  product is multiplicative with local factor `1 − a_p X + c_p X²`, so it is `−a_p` at `p`, `c_p`
  at `p²`, and it vanishes off the cube-free numbers (the primon-gas reading in
  the unpublished notes on physical parallels §A16).

Credits: Bell series (E. T. Bell, 1915); the Dirichlet ring as power series in one variable per
prime (Cashwell–Everett, 1959); Hecke's Euler products (1937); the formal Euler product API is
Thomas Browning's (Mathlib, `Mathlib/NumberTheory/ArithmeticFunction/LFunction.lean`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

variable {R : Type*} [CommRing R]

/-! ## The Bell series at a prime -/

/-- The Bell series of an arithmetic function at `p`: `∑_k f(p^k) X^k`. -/
noncomputable def bellSeries (p : ℕ) (f : ArithmeticFunction R) : R⟦X⟧ :=
  PowerSeries.mk fun k => f (p ^ k)

@[simp]
theorem coeff_bellSeries (p : ℕ) (f : ArithmeticFunction R) (k : ℕ) :
    PowerSeries.coeff k (bellSeries p f) = f (p ^ k) := by
  simp [bellSeries]

theorem constantCoeff_bellSeries (p : ℕ) (f : ArithmeticFunction R) :
    constantCoeff (bellSeries p f) = f 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bellSeries, pow_zero]

/-- **Dirichlet convolution becomes multiplication of Bell series.** -/
theorem bellSeries_mul {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction R) :
    bellSeries p (f * g) = bellSeries p f * bellSeries p g := by
  ext k
  rw [coeff_bellSeries, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.sum_divisors_prime_pow hp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, coeff_bellSeries, coeff_bellSeries]

theorem bellSeries_ofPowerSeries {p : ℕ} (hp : 1 < p) (F : R⟦X⟧) :
    bellSeries p (ofPowerSeries p F) = F := by
  ext k
  rw [coeff_bellSeries, ofPowerSeries_apply_pow hp]

/-- If two arithmetic functions have the same values at the powers of `p`, their Bell series
agree. -/
theorem bellSeries_congr {p : ℕ} {f g : ArithmeticFunction R} (h : ∀ k, f (p ^ k) = g (p ^ k)) :
    bellSeries p f = bellSeries p g := by
  ext k
  rw [coeff_bellSeries, coeff_bellSeries, h]

theorem bellSeries_one {p : ℕ} (hp : 1 < p) : bellSeries p (1 : ArithmeticFunction R) = 1 := by
  ext k
  rw [coeff_bellSeries, ArithmeticFunction.one_apply, PowerSeries.coeff_one]
  have h : p ^ k = 1 ↔ k = 0 := by
    rw [Nat.pow_eq_one]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  simp only [h]

theorem bellSeries_zero (p : ℕ) : bellSeries p (0 : ArithmeticFunction R) = 0 := by
  ext k
  simp

theorem bellSeries_add (p : ℕ) (f g : ArithmeticFunction R) :
    bellSeries p (f + g) = bellSeries p f + bellSeries p g := by
  ext k
  simp

/-- **The Bell series at a prime is a ring homomorphism** from the arithmetic functions under
Dirichlet convolution to the power series. -/
noncomputable def bellHom {p : ℕ} (hp : p.Prime) : ArithmeticFunction R →+* R⟦X⟧ where
  toFun := bellSeries p
  map_one' := bellSeries_one hp.one_lt
  map_mul' := bellSeries_mul hp
  map_zero' := bellSeries_zero p
  map_add' := bellSeries_add p

@[simp]
theorem bellHom_apply {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction R) :
    bellHom hp f = bellSeries p f := rfl

theorem bellSeries_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ArithmeticFunction R) : bellSeries p (∏ i ∈ s, f i) = ∏ i ∈ s, bellSeries p (f i) :=
  map_prod (bellHom hp) f s

/-- **The Bell series of the Möbius function is `1 − X`.** Prime by prime, Möbius inversion is
the inverse `1 − X` of the geometric series `1 + X + X² + ⋯` of `ζ`. -/
theorem bellSeries_moebius {p : ℕ} (hp : p.Prime) :
    bellSeries p ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction R) =
      1 - PowerSeries.X := by
  ext k
  rw [coeff_bellSeries, ArithmeticFunction.intCoe_apply, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [ArithmeticFunction.moebius_apply_prime_pow hp hk.ne']
    by_cases h1 : k = 1
    · subst h1
      simp
    · simp [h1, hk.ne']

/-- A multiplicative arithmetic function is determined by its Bell series at all primes. -/
theorem eq_of_bellSeries_eq {f g : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ p : ℕ, p.Prime → bellSeries p f = bellSeries p g) : f = g := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hf _ hg).mpr
    fun p k hp => ?_
  have := congrArg (PowerSeries.coeff k) (h p hp)
  simpa only [coeff_bellSeries] using this

/-! ## All primes at once -/

/-- **The Bell map**: all Bell series at once, a ring homomorphism from the Dirichlet algebra to
the product over the primes of the power-series algebras. -/
noncomputable def bellPi : ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧) :=
  RingHom.pi fun p => bellHom p.prop

@[simp]
theorem bellPi_apply (f : ArithmeticFunction R) (p : Nat.Primes) : bellPi f p = bellSeries p f := rfl

/-- The Bell map is injective on multiplicative functions. -/
theorem bellPi_injOn : Set.InjOn (bellPi (R := R)) {f | f.IsMultiplicative} := by
  intro f hf g hg h
  exact eq_of_bellSeries_eq hf hg fun p hp => congrFun h ⟨p, hp⟩

/-- The primes, counted by size, satisfy the Northcott property: finitely many lie below any
bound. This is what Mathlib's formal Euler product needs. -/
instance northcott_primes : Northcott (fun p : Nat.Primes => (p : ℕ)) where
  finite_le b := (Set.finite_Iic b).preimage Nat.Primes.coe_nat_injective.injOn

/-- At a prime `p` other than `q`, the Euler factor at `q` has constant Bell series. -/
theorem bellSeries_ofPowerSeries_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (F : R⟦X⟧) : bellSeries p (ofPowerSeries q F) = C (constantCoeff F) := by
  ext k
  rw [coeff_bellSeries, coeff_C]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [ite_eq_right hk.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    rintro ⟨a, ha⟩
    have hdvd : p ∣ q ^ a := ha ▸ dvd_pow_self p hk.ne'
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))

/-- **The Euler product has the given Bell series.** For power series `F q` with constant term
`1`, the Bell series at `p` of `∏_q F_q(q^{−s})` is `F p`. -/
theorem bellSeries_eulerProduct (F : Nat.Primes → R⟦X⟧) (hF : ∀ q, constantCoeff (F q) = 1)
    (p : Nat.Primes) :
    bellSeries p (eulerProduct fun q : Nat.Primes => ofPowerSeries q (F q)) = F p := by
  ext k
  rw [coeff_bellSeries]
  obtain ⟨s, hs, hps⟩ := ((tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => (q : ℕ))
    F hF (p ^ k)).and (Filter.eventually_ge_atTop {p})).exists
  rw [← hs, ← coeff_bellSeries, bellSeries_prod p.prop, Finset.prod_eq_single_of_mem p
    (Finset.singleton_subset_iff.mp hps), bellSeries_ofPowerSeries p.prop.one_lt]
  intro q _ hqp
  rw [bellSeries_ofPowerSeries_of_ne p.prop q.prop (fun h => hqp (Nat.Primes.coe_nat_inj _ _ |>.mp h.symm)),
    hF q, map_one]

theorem isMultiplicative_eulerProduct_ofPowerSeries (F : Nat.Primes → R⟦X⟧)
    (hF : ∀ q, constantCoeff (F q) = 1) :
    (eulerProduct fun q : Nat.Primes => ofPowerSeries q (F q)).IsMultiplicative :=
  isMultiplicative_eulerProduct _ fun q =>
    isMultiplicative_ofPowerSeries_of_isPrimePow q q.prop.isPrimePow (F q) (hF q)

/-- **A multiplicative function is the Euler product of its Bell series.** -/
theorem eulerProduct_bellSeries {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    (eulerProduct fun q : Nat.Primes => ofPowerSeries q (bellSeries q f)) = f := by
  have hF : ∀ q : Nat.Primes, constantCoeff (bellSeries q f) = 1 := fun q => by
    rw [constantCoeff_bellSeries, hf.map_one]
  exact eq_of_bellSeries_eq (isMultiplicative_eulerProduct_ofPowerSeries _ hF) hf fun p hp =>
    bellSeries_eulerProduct (fun q : Nat.Primes => bellSeries q f) hF ⟨p, hp⟩

variable (R) in
/-- The multiplicative arithmetic functions, a submonoid under Dirichlet convolution. -/
def multiplicativeSubmonoid : Submonoid (ArithmeticFunction R) where
  carrier := {f | f.IsMultiplicative}
  mul_mem' := IsMultiplicative.mul
  one_mem' := isMultiplicative_one

variable (R) in
/-- The power series with constant term `1`, a submonoid under multiplication. -/
def oneSeries : Submonoid R⟦X⟧ where
  carrier := {F | constantCoeff F = 1}
  mul_mem' {F G} hF hG := by
    change constantCoeff (F * G) = 1
    rw [map_mul, show constantCoeff F = 1 from hF, show constantCoeff G = 1 from hG, one_mul]
  one_mem' := map_one _

/-- **Multiplicative functions are families of local factors.** The Bell series identify the
multiplicative arithmetic functions under Dirichlet convolution with the product over the primes
of the power series with constant term `1`; the inverse is the formal Euler product. This is the
monoid form of `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)`. -/
noncomputable def multiplicativeEquiv :
    multiplicativeSubmonoid R ≃* (Nat.Primes → oneSeries R) where
  toFun f p := ⟨bellSeries p (f : ArithmeticFunction R), by
    change constantCoeff _ = 1
    rw [constantCoeff_bellSeries, f.prop.map_one]⟩
  invFun F := ⟨eulerProduct fun q : Nat.Primes => ofPowerSeries q (F q : R⟦X⟧),
    isMultiplicative_eulerProduct_ofPowerSeries _ fun q => (F q).prop⟩
  left_inv f := Subtype.ext (eulerProduct_bellSeries f.prop)
  right_inv F := funext fun p => Subtype.ext
    (bellSeries_eulerProduct (fun q => (F q : R⟦X⟧)) (fun q => (F q).prop) p)
  map_mul' f g := funext fun p => Subtype.ext (bellSeries_mul p.prop (f : ArithmeticFunction R) g)

/-! ## The multiplicative sieve -/

/-- The local polynomial `1 − aX + cX²`. For a Hecke eigenform of weight `k` and character `χ`,
`a = a_p` and `c = χ(p)p^{k−1}`. -/
noncomputable def heckePoly (a c : R) : R⟦X⟧ := 1 - C a * X + C c * X ^ 2

theorem coeff_mul_heckePoly (F : R⟦X⟧) (a c : R) (n : ℕ) :
    coeff n (F * heckePoly a c) =
      coeff n F - (if 1 ≤ n then a * coeff (n - 1) F else 0) +
        (if 2 ≤ n then c * coeff (n - 2) F else 0) := by
  have e : F * heckePoly a c = F - C a * (F * X ^ 1) + C c * (F * X ^ 2) := by
    rw [heckePoly, pow_one]
    ring
  rw [e, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow']
  split_ifs <;> simp

/-- **The multiplicative sieve.** The Bell series of `f` at `p` is the inverse of
`1 − aX + cX²` exactly when `f(1) = 1`, `f(p) = a`, and the values at the powers of `p` satisfy
the two-term recursion `f(p^{e+2}) = a·f(p^{e+1}) − c·f(p^e)`. -/
theorem bellSeries_mul_heckePoly_eq_one_iff {p : ℕ} {f : ArithmeticFunction R} {a c : R} :
    bellSeries p f * heckePoly a c = 1 ↔
      f 1 = 1 ∧ f p = a ∧ ∀ e, f (p ^ (e + 2)) = a * f (p ^ (e + 1)) - c * f (p ^ e) := by
  constructor
  · intro h
    have hn := fun n => congrArg (coeff n) h
    simp only [coeff_mul_heckePoly, coeff_bellSeries, coeff_one] at hn
    have h0 := hn 0
    have h1 := hn 1
    simp only [pow_zero, pow_one] at h0 h1
    norm_num at h0 h1
    refine ⟨h0, ?_, fun e => ?_⟩
    · rw [h0] at h1
      linear_combination h1
    · have h2 := hn (e + 2)
      simp only [show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega,
        ite_eq_left (show 1 ≤ e + 2 by omega), ite_eq_left (show 2 ≤ e + 2 by omega),
        ite_eq_right (show e + 2 ≠ 0 by omega)] at h2
      linear_combination h2
  · rintro ⟨h0, h1, hrec⟩
    ext n
    rw [coeff_mul_heckePoly, coeff_one]
    simp only [coeff_bellSeries]
    match n with
    | 0 => simp [h0]
    | 1 => simp [h0, h1]
    | e + 2 =>
      simp only [show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega,
        ite_eq_left (show 1 ≤ e + 2 by omega), ite_eq_left (show 2 ≤ e + 2 by omega),
        ite_eq_right (show e + 2 ≠ 0 by omega), hrec e]
      ring

/-- For a multiplicative function the sieve needs only the value at `p` and the recursion. -/
theorem bellSeries_mul_heckePoly_of_isMultiplicative {p : ℕ} {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) {c : R}
    (hrec : ∀ e, f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - c * f (p ^ e)) :
    bellSeries p f * heckePoly (f p) c = 1 :=
  bellSeries_mul_heckePoly_eq_one_iff.mpr ⟨hf.map_one, rfl, hrec⟩

/-- The local factor as an inverse: under the sieve, `bellSeries p f = (1 − aX + cX²)⁻¹`. -/
theorem bellSeries_eq_invOfUnit {p : ℕ} {f : ArithmeticFunction R} {a c : R}
    (h : bellSeries p f * heckePoly a c = 1) : bellSeries p f = invOfUnit (heckePoly a c) 1 := by
  have hc : constantCoeff (heckePoly a c) = ((1 : Rˣ) : R) := by simp [heckePoly]
  have hinv := mul_invOfUnit (heckePoly a c) 1 hc
  calc bellSeries p f = bellSeries p f * (heckePoly a c * invOfUnit (heckePoly a c) 1) := by rw [hinv, mul_one]
    _ = invOfUnit (heckePoly a c) 1 := by rw [← mul_assoc, h, one_mul]

/-! ## Hecke relations give multiplicative eigenvalues -/

/-- **Eigenvalues of a Hecke family are multiplicative, with quadratic local factors.** Let
`T n` (`n ≥ 1`) be linear maps with `T 1 = 1`, `T(mn) = T(m)T(n)` for coprime `m, n`, and
`T(p^{e+2}) = T(p)T(p^{e+1}) − c_p·T(p^e)` at every prime. If `v ≠ 0` satisfies `T n v = λ_n v`
for all `n ≥ 1`, then `n ↦ λ_n` is multiplicative and its Bell series at `p` is
`1/(1 − λ_p X + c_p X²)`. -/
theorem hecke_eigenvalues {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : ℕ → Module.End K M) (c : ℕ → K) (h1 : T 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → T (m * n) = T m * T n)
    (hpow : ∀ p e : ℕ, p.Prime → T (p ^ (e + 2)) = T p * T (p ^ (e + 1)) - c p • T (p ^ e))
    {v : M} (hv0 : v ≠ 0) (lam : ArithmeticFunction K) (hv : ∀ n, n ≠ 0 → T n v = lam n • v) :
    lam.IsMultiplicative ∧ ∀ p : ℕ, p.Prime → bellSeries p lam * heckePoly (lam p) (c p) = 1 := by
  have inj := smul_left_injective K hv0
  have hone : lam 1 = 1 := inj (by
    change lam 1 • v = (1 : K) • v
    rw [← hv 1 one_ne_zero, h1, one_smul, one_apply_eq_self])
  have hmult : lam.IsMultiplicative := by
    refine ⟨hone, fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    apply inj
    change lam (m * n) • v = (lam m * lam n) • v
    rw [← hv _ (Nat.mul_ne_zero hm.ne' hn.ne'), hmul m n hmn, mul_apply_eq_comp,
      hv n hn.ne', map_smul, hv m hm.ne', smul_smul, mul_comm]
  refine ⟨hmult, fun p hp => bellSeries_mul_heckePoly_of_isMultiplicative hmult fun e => ?_⟩
  have hpe : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.ne_zero
  apply inj
  change lam (p ^ (e + 2)) • v = (lam p * lam (p ^ (e + 1)) - c p * lam (p ^ e)) • v
  rw [← hv _ (hpe _), hpow p e hp, LinearMap.sub_apply, mul_apply_eq_comp,
    hv _ (hpe _), map_smul, hv p hp.ne_zero, LinearMap.smul_apply, hv _ (hpe _), smul_smul,
    smul_smul, sub_smul, mul_comm (lam p)]


/-! ## The fermionic inverse

If `f` has local factors `1/(1 − a_p X + c_p X²)`, its Dirichlet inverse has local factors
`1 − a_p X + c_p X²`: one "fermion" contributes `−a_p` at `p`, two contribute `c_p` at `p²`, and
there is no third, so the inverse vanishes off the cube-free numbers. For `f = ζ` (`a = 1`,
`c = 0`) this is Möbius, supported on the squarefree numbers. -/

theorem coeff_heckePoly (a c : R) (n : ℕ) :
    coeff n (heckePoly a c) =
      if n = 0 then 1 else if n = 1 then -a else if n = 2 then c else 0 := by
  rcases n with _ | _ | _ | n <;> simp [heckePoly, coeff_X_pow, coeff_one]

/-- **The fermionic inverse.** If the multiplicative `f` has Bell series `(1 − a_p X + c_p X²)⁻¹`
at every prime, the multiplicative function with Bell series `1 − a_p X + c_p X²` is its
Dirichlet inverse. -/
theorem exists_inverse_of_bellSeries_mul_heckePoly {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (a c : Nat.Primes → R)
    (h : ∀ p : Nat.Primes, bellSeries p f * heckePoly (a p) (c p) = 1) :
    ∃ g : ArithmeticFunction R, g.IsMultiplicative ∧ g * f = 1 ∧
      ∀ p : Nat.Primes, bellSeries p g = heckePoly (a p) (c p) := by
  have hc : ∀ q : Nat.Primes, constantCoeff (heckePoly (a q) (c q)) = 1 := fun q => by
    simp [heckePoly]
  refine ⟨_, isMultiplicative_eulerProduct_ofPowerSeries _ hc, ?_,
    bellSeries_eulerProduct (fun q => heckePoly (a q) (c q)) hc⟩
  refine eq_of_bellSeries_eq ((isMultiplicative_eulerProduct_ofPowerSeries _ hc).mul hf)
    isMultiplicative_one fun p hp => ?_
  rw [bellSeries_mul hp, bellSeries_one hp.one_lt,
    bellSeries_eulerProduct (fun q => heckePoly (a q) (c q)) hc ⟨p, hp⟩, mul_comm]
  exact h ⟨p, hp⟩

/-- The values of the fermionic inverse at prime powers: `g(p) = −a_p`, `g(p²) = c_p`, and
`g(p^k) = 0` for `k ≥ 3`. -/
theorem apply_prime_pow_of_bellSeries_eq_heckePoly {g : ArithmeticFunction R} {p : ℕ} {a c : R}
    (hg : bellSeries p g = heckePoly a c) :
    g p = -a ∧ g (p ^ 2) = c ∧ ∀ k, g (p ^ (k + 3)) = 0 := by
  have hk := fun n => congrArg (coeff n) hg
  simp only [coeff_bellSeries, coeff_heckePoly] at hk
  refine ⟨by simpa using hk 1, by simpa using hk 2, fun k => by simpa using hk (k + 3)⟩

/-- **The fermionic inverse lives on the cube-free numbers.** -/
theorem apply_eq_zero_of_cube_dvd {g : ArithmeticFunction R} (hg : g.IsMultiplicative)
    {a c : Nat.Primes → R} (hb : ∀ p : Nat.Primes, bellSeries p g = heckePoly (a p) (c p))
    {n : ℕ} {p : ℕ} (hp : p.Prime) (hdvd : p ^ 3 ∣ n) : g n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨v, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hv : 3 ≤ v := by
    by_contra hlt'
    have hlt : v < 3 := not_le.mp hlt'
    have : p ^ 3 ∣ p ^ v * m := hdvd
    have h1 : p ^ (v + 1) ∣ p ^ v * m :=
      (Nat.pow_dvd_pow p (by omega)).trans this
    rw [pow_succ] at h1
    exact hpm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1)
  have hcop : (p ^ v).Coprime m :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := ⟨v - 3, by omega⟩
  rw [hg.map_mul_of_coprime hcop, (apply_prime_pow_of_bellSeries_eq_heckePoly (hb ⟨p, hp⟩)).2.2 k,
    zero_mul]

end TauTrack
