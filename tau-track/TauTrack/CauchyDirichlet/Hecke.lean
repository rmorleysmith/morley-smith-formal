module

public import TauTrack.CauchyDirichlet.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import Mathlib.Tactic

/-!
# Hecke operators on `q`-series: the weight-`k` action of the Dirichlet algebra

Two families of operators on `q`-series: the substitutions `V_a F(q) = F(q^a)` of
`CauchyDirichlet/Basic.lean`, and

  `U_d (∑ c_m q^m) = ∑ c_{dm} q^m`.

The Hecke operator of weight `k` is their Dirichlet convolution, twisted by `a^{k−1}`:

  `T_n = ∑_{a d = n} a^{k−1} · V_a ∘ U_d`.

* `U d`, `U_V`: the operator `U_d`, a left inverse of `V_d`.
* `heckeSeries k n F`: the series with coefficients `∑_{d ∣ (m, n)} d^{k−1} c_{mn/d²}`.
* `heckeSeries_eq_sum`: `heckeSeries k n = ∑_{a ∣ n} a^{k−1} · V_a ∘ U_{n/a}`.
* `heckeSeries_prime`: `T_p = U_p + p^{k−1} V_p`.
* `qExpansion_heckeTLevelOne`: on level-one modular forms, the `q`-expansion of TauCeti's `T_n f`
  is `heckeSeries k n` of the `q`-expansion of `f`.
* `heckeSeries_qExpansion_E`: the `q`-series of the Eisenstein series `E_k` is an eigenvector of
  every `heckeSeries k n`, with eigenvalue `σ_{k−1}(n)` (from TauCeti's `heckeTLevelOne_E`).

The comparison with TauCeti's `T_n` is its coefficient formula
`TauCeti.qExpansion_coeff_heckeTLevelOne`.

Batch S16(d) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open PowerSeries Finset ModularFormClass UpperHalfPlane
open scoped MatrixGroups

namespace TauTrack.CauchyDirichlet

/-- `U_d (∑ c_m q^m) = ∑ c_{dm} q^m`. -/
noncomputable def U {R : Type*} [CommRing R] (d : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun m => coeff (d * m) F

@[simp] theorem coeff_U {R : Type*} [CommRing R] (d : ℕ) (F : R⟦X⟧) (m : ℕ) :
    coeff m (U d F) = coeff (d * m) F := coeff_mk _ _

/-- `U_d V_d = 1`. -/
theorem U_V {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (F : R⟦X⟧) : U d (V d F) = F := by
  ext m
  rw [coeff_U, coeff_V]
  simp [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd)]

/-- The Hecke operator of weight `k` on `q`-series, by coefficients:
`c_m ↦ ∑_{d ∣ (m, n)} d^{k−1} c_{mn/d²}`. -/
noncomputable def heckeSeries (k : ℤ) (n : ℕ) (F : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m => ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) * coeff (m * n / d ^ 2) F

@[simp] theorem coeff_heckeSeries (k : ℤ) (n : ℕ) (F : ℂ⟦X⟧) (m : ℕ) :
    coeff m (heckeSeries k n F) =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) * coeff (m * n / d ^ 2) F := coeff_mk _ _

/-- **`T_n = ∑_{a d = n} a^{k−1} · V_a ∘ U_d`.** -/
theorem heckeSeries_eq_sum (k : ℤ) {n : ℕ} (hn : n ≠ 0) (F : ℂ⟦X⟧) :
    heckeSeries k n F = ∑ a ∈ n.divisors, ((a : ℂ) ^ (k - 1)) • V a (U (n / a) F) := by
  ext m
  rw [coeff_heckeSeries, map_sum]
  simp only [coeff_smul, coeff_V, coeff_U, smul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hfilter : n.divisors.filter (· ∣ m) = (m.gcd n).divisors := by
    ext a
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨han, -⟩, ham⟩
      exact ⟨⟨ham, han⟩, Nat.gcd_ne_zero_right hn⟩
    · rintro ⟨⟨ham, han⟩, -⟩
      exact ⟨⟨han, hn⟩, ham⟩
  rw [hfilter]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ham, han⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors ha)
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  obtain ⟨m', rfl⟩ := ham
  obtain ⟨n', rfl⟩ := han
  have e : a * m' * (a * n') / a ^ 2 = a * n' / a * (a * m' / a) := by
    rw [Nat.mul_div_cancel_left _ ha0, Nat.mul_div_cancel_left _ ha0]
    exact Nat.div_eq_of_eq_mul_left (pow_pos ha0 2) (by ring)
  rw [e]

/-- **`T_p = U_p + p^{k−1} V_p`** for a prime `p`. -/
theorem heckeSeries_prime (k : ℤ) {p : ℕ} (hp : p.Prime) (F : ℂ⟦X⟧) :
    heckeSeries k p F = U p F + ((p : ℂ) ^ (k - 1)) • V p F := by
  rw [heckeSeries_eq_sum k hp.ne_zero, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  have hU1 : U 1 F = F := by ext m; simp
  simp [Nat.div_self hp.pos, V_one_left, hU1]

/-- **On level-one modular forms, `T_n` acts on `q`-expansions by `heckeSeries`.** -/
theorem qExpansion_heckeTLevelOne (k : ℤ) (n : ℕ) [NeZero n] (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (TauCeti.heckeTLevelOne k n f) = heckeSeries k n (qExpansion 1 f) := by
  ext m
  rw [TauCeti.qExpansion_coeff_heckeTLevelOne, coeff_heckeSeries]

/-- For a prime `p`: the `q`-expansion of `T_p f` is `U_p + p^{k−1} V_p` applied to that of
`f`. -/
theorem qExpansion_heckeTLevelOne_prime (k : ℤ) {p : ℕ} (hp : p.Prime) (f : ModularForm 𝒮ℒ k) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    qExpansion 1 (TauCeti.heckeTLevelOne k p f) =
      U p (qExpansion 1 f) + ((p : ℂ) ^ (k - 1)) • V p (qExpansion 1 f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [qExpansion_heckeTLevelOne, heckeSeries_prime k hp]

open scoped ArithmeticFunction.sigma in
/-- **The Eisenstein series are common eigenvectors of the weight-`k` operators**, and the
eigenvalue `σ_{k−1}(n)` is the same arithmetic function that gives their coefficients. -/
theorem heckeSeries_qExpansion_E {k : ℕ} (hk : 3 ≤ k) (n : ℕ) [NeZero n] :
    heckeSeries k n (qExpansion 1 (ModularForm.E hk)) =
      (σ (k - 1) n : ℂ) • qExpansion 1 (ModularForm.E hk) := by
  rw [← qExpansion_heckeTLevelOne, TauCeti.heckeTLevelOne_E hk n]
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ (ModularForm.E hk)

end TauTrack.CauchyDirichlet
