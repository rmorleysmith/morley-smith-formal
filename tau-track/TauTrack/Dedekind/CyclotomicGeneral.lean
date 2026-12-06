module

public import TauTrack.Dedekind.Cyclotomic
public import TauTrack.Dedekind.BellHom
public import TauTrack.Dedekind.CharacterProduct
import Mathlib.Tactic

/-!
# Ideals of a cyclotomic field and the convolution of all Dirichlet characters

Let `K` be the `n`-th cyclotomic field, and let `B = ∏_{χ mod n} χ` be the Dirichlet convolution
of all Dirichlet characters modulo `n` (`charProd n`).

* `bellSeries_normCoeff_one_eq_bellSeries_charProd`: for a prime `p ∤ n`, the local factors agree:
  `(1 − X^f)^{−g} = ∏_χ (1 − χ(p)X)^{−1}`.
* `bellSeries_charProd_of_dvd`: for `p ∣ n` the local factor of `B` is `1`.
* `normCoeff_one_pmul_trivial_eq_charProd`: **`B(N)` is the number of ideals of `𝓞 K` of norm `N`
  when `N` is prime to `n`, and `0` otherwise.**
* `dedekindZetaCoeff_cyclotomic_of_coprime`: the same, for `N` prime to `n`.
* `LSeries_charProd`: `∏_{χ mod n} L(s, χ)` is the Dirichlet series of `B`, for `Re s > 1`.

So `∏_{χ mod n} L(s, χ) = ∑_{(N, n) = 1} #{ideals of norm N} N^{−s}`: the zeta function of `K`
with its Euler factors at the primes dividing `n` removed. The statement with all Euler factors
needs the primitive characters and is not proved here (for `n = 12` it is `Twelve.lean`).

The number field side is `bellSeries_normCoeff_one_cyclotomic` (`Cyclotomic.lean`, from TauCeti's
cyclotomic splitting law); the character side is `prod_one_sub_dirichletCharacter`
(`CharacterProduct.lean`).

Batch S24(b), general `n` (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries NumberField Ideal
open TauCeti TauCeti.IdealArithmeticFunction TauCeti.NumberField

namespace TauTrack

/-- The Dirichlet convolution of all Dirichlet characters modulo `n`. -/
noncomputable def charProd (n : ℕ) : ArithmeticFunction ℂ :=
  ∏ χ : DirichletCharacter ℂ n, charAF χ

theorem geomSeries_zero : geomSeries 0 = 1 := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [geomSeries]
  · simp [geomSeries, hk.ne', PowerSeries.coeff_one]

theorem bellSeries_charProd {n p : ℕ} (hp : p.Prime) :
    bellSeries p (charProd n) = ∏ χ : DirichletCharacter ℂ n, geomSeries (χ (p : ZMod n)) := by
  rw [charProd, bellSeries_prod hp]
  exact Finset.prod_congr rfl fun χ _ => bellSeries_charAF χ hp

/-- For `p ∣ n`, every character vanishes at `p`, and the local factor is `1`. -/
theorem bellSeries_charProd_of_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    bellSeries p (charProd n) = 1 := by
  rw [bellSeries_charProd hp]
  refine Finset.prod_eq_one fun χ _ => ?_
  have hnu : ¬ IsUnit ((p : ℕ) : ZMod n) := by
    rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
    exact fun h => h hpn
  rw [MulChar.map_nonunit χ hnu, geomSeries_zero]

theorem isMultiplicative_charProd (n : ℕ) : (charProd n).IsMultiplicative := by
  classical
  unfold charProd
  refine Finset.induction_on (Finset.univ : Finset (DirichletCharacter ℂ n)) ?_ ?_
  · rw [Finset.prod_empty]
    exact ArithmeticFunction.isMultiplicative_one
  · intro χ s hχ ih
    rw [Finset.prod_insert hχ]
    exact (DirichletCharacter.isMultiplicative_toArithmeticFunction χ).mul ih

section Field

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- **The local factors of `ζ_K` and of `∏_χ L(s, χ)` agree at every prime `p ∤ n`.** -/
theorem bellSeries_normCoeff_one_eq_bellSeries_charProd {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    bellSeries p (normCoeff K (1 : IdealArithmeticFunction K)) = bellSeries p (charProd n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
  set a : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop with ha
  have hacoe : ((a : (ZMod n)ˣ) : ZMod n) = (p : ZMod n) := ZMod.coe_unitOfCoprime p hcop
  have hord : orderOf ((p : ℕ) : ZMod n) = orderOf a := by
    rw [← hacoe, orderOf_units]
  have hfpos : 0 < orderOf a := orderOf_pos a
  -- `g = φ(n)/f`
  obtain ⟨g, hg⟩ : ∃ g, g * orderOf a = n.totient := by
    have hdvd : orderOf a ∣ n.totient := by
      rw [← ZMod.card_units_eq_totient n, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard a
    obtain ⟨g, hg⟩ := hdvd
    exact ⟨g, by rw [hg, mul_comm]⟩
  rw [bellSeries_normCoeff_one_cyclotomic (K := K) (k := 0) (m := n) (by rw [pow_zero, one_mul]) hpn
    (g := g) (by rw [hord]; exact hg), hord, bellSeries_charProd hp]
  -- both sides are inverse to the same polynomial
  have hpoly := congrArg (fun q : Polynomial ℂ => (q : PowerSeries ℂ))
    (prod_one_sub_dirichletCharacter a hg)
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, _root_.map_prod, _root_.map_pow,
    _root_.map_sub, _root_.map_mul, _root_.map_one] at hpoly
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
    hacoe] at hpoly
  refine eq_of_mul_eq_one (Q := (1 - (PowerSeries.X : PowerSeries ℂ) ^ orderOf a) ^ g) ?_ ?_
  · rw [← mul_pow, stepSeries_mul hfpos.ne', one_pow]
  · rw [← hpoly, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun χ _ => geomSeries_mul _

/-- **The convolution of all Dirichlet characters modulo `n` counts the ideals of norm prime to
`n` in the `n`-th cyclotomic field**: it is the ideal-counting function multiplied pointwise by
the trivial character modulo `n`. -/
theorem normCoeff_one_pmul_trivial_eq_charProd :
    (normCoeff K (1 : IdealArithmeticFunction K)).pmul (charAF (1 : DirichletCharacter ℂ n)) =
      charProd n := by
  refine eq_of_bellSeries_eq (isMultiplicative_one.normCoeff.pmul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction _)) (isMultiplicative_charProd n)
    fun p hp => ?_
  by_cases hpn : p ∣ n
  · rw [bellSeries_charProd_of_dvd hp hpn]
    ext k
    rw [coeff_bellSeries, ArithmeticFunction.pmul_apply, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [toArithmeticFunction, isMultiplicative_one.normCoeff.map_one]
    · have hnu : ¬ IsUnit ((p : ℕ) : ZMod n) := by
        rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp]
        exact fun h => h hpn
      simp [toArithmeticFunction, hp.ne_zero, MulChar.map_nonunit _ hnu, hk.ne']
  · rw [← bellSeries_normCoeff_one_eq_bellSeries_charProd K hp hpn]
    ext k
    rw [coeff_bellSeries, coeff_bellSeries, ArithmeticFunction.pmul_apply]
    have hu : IsUnit ((p : ℕ) : ZMod n) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
    simp [toArithmeticFunction, hp.ne_zero, MulChar.one_apply hu]

/-- **For `N` prime to `n`, the number of ideals of norm `N` in the `n`-th cyclotomic field is the
value at `N` of the convolution of all Dirichlet characters modulo `n`.** -/
theorem dedekindZetaCoeff_cyclotomic_of_coprime {N : ℕ} (hN0 : N ≠ 0) (hN : N.Coprime n) :
    (dedekindZetaCoeff K N : ℂ) = charProd n N := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f N)
    (normCoeff_one_pmul_trivial_eq_charProd K (n := n))
  simp only [ArithmeticFunction.pmul_apply, normCoeff_one_apply, hN0, ↓reduceIte] at h
  have hu : IsUnit ((N : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime N n).mpr hN
  rw [← h]
  simp [toArithmeticFunction, hN0, MulChar.one_apply hu]

end Field

/-! ## The product of the `L`-functions -/

theorem LSeries_prod_charAF {n : ℕ} [NeZero n] {z : ℂ} (hz : 1 < z.re)
    (s : Finset (DirichletCharacter ℂ n)) :
    LSeriesSummable (fun N => (∏ χ ∈ s, charAF χ) N) z ∧
      LSeries (fun N => (∏ χ ∈ s, charAF χ) N) z = ∏ χ ∈ s, χ.LFunction z := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty]
    have e : (fun N => (1 : ArithmeticFunction ℂ) N) = LSeries.delta :=
      ArithmeticFunction.one_eq_delta
    rw [e]
    refine ⟨?_, congrFun LSeries_delta z⟩
    rw [LSeriesSummable, funext (LSeries.term_delta z)]
    exact (hasSum_ite_eq 1 (1 : ℂ)).summable
  · intro χ t hχ ih
    rw [Finset.prod_insert hχ, Finset.prod_insert hχ]
    have hχs := LSeriesSummable_charAF χ hz
    exact ⟨ArithmeticFunction.LSeriesSummable_mul hχs ih.1,
      by rw [ArithmeticFunction.LSeries_mul' hχs ih.1, LSeries_charAF χ hz, ih.2]⟩

/-- **`∏_{χ mod n} L(s, χ)` is the Dirichlet series of the convolution of all characters modulo
`n`**, for `Re s > 1`. -/
theorem LSeries_charProd {n : ℕ} [NeZero n] {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun N => charProd n N) z = ∏ χ : DirichletCharacter ℂ n, χ.LFunction z :=
  (LSeries_prod_charAF hz Finset.univ).2

/-- **`∏_{χ mod n} L(s, χ) = ∑_{(N, n) = 1} #{ideals of ℤ[ζ_n] of norm N} · N^{−s}`** for
`Re s > 1`: the zeta function of the `n`-th cyclotomic field without its Euler factors at the
primes dividing `n`. -/
theorem prod_LFunction_eq_LSeries_coprime (K : Type*) [Field K] [NumberField K] {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {z : ℂ} (hz : 1 < z.re) :
    ∏ χ : DirichletCharacter ℂ n, χ.LFunction z =
      LSeries (fun N => if N.Coprime n then (dedekindZetaCoeff K N : ℂ) else 0) z := by
  rw [← LSeries_charProd hz]
  refine LSeries_congr (fun {N} hN => ?_) z
  by_cases hc : N.Coprime n
  · rw [ite_eq_left hc, dedekindZetaCoeff_cyclotomic_of_coprime K hN hc]
  · rw [ite_eq_right hc, ← normCoeff_one_pmul_trivial_eq_charProd K (n := n),
      ArithmeticFunction.pmul_apply]
    have hnu : ¬ IsUnit ((N : ℕ) : ZMod n) := by rwa [ZMod.isUnit_iff_coprime]
    simp [toArithmeticFunction, hN, MulChar.map_nonunit _ hnu]

end TauTrack
