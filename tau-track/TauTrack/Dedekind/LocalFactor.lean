module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import TauTrack.CauchyDirichlet.Bell
import Mathlib.Tactic

/-!
# Bell series, and the local factor of `ζ_K` at a rational prime

* `bellSeries p f = ∑_k f(p^k) X^k`, the Bell series of an arithmetic function at `p`.
* `bellSeries_mul`: for `p` prime, `bellSeries p (f * g) = bellSeries p f * bellSeries p g` (Dirichlet convolution becomes
  multiplication of power series).
* `geomSeries_mul`: `(∑ aᵏ Xᵏ)(1 − aX) = 1`; `stepSeries_mul`: `(∑_{f ∣ i} Xⁱ)(1 − X^f) = 1`.
* `bellSeries_normCoeff_one`: **the local factor of `ζ_K` at `p`**. If every prime of `𝓞 K` above `p`
  has norm `p^f` and there are `g` of them, then the Bell series at `p` of the ideal-counting
  function is `(∑_{f ∣ i} Xⁱ)^g = (1 − X^f)^{−g}`.

`bellSeries_normCoeff_one` rests on TauCeti's `normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor`
(the ideal count at `p^k` is the value at `p^k` of the product of the local factors at the primes
above `p`) and on Mathlib's `ofPowerSeries_pow`.

Batch S24(b) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries NumberField Ideal IsDedekindDomain
open TauCeti TauCeti.IdealArithmeticFunction TauCeti.NumberField

namespace TauTrack

/-! ## Bell series

`bellSeries`, `coeff_bellSeries`, `bellSeries_mul`, `bellSeries_ofPowerSeries`, `bellSeries_congr` are in
`TauTrack/CauchyDirichlet/Bell.lean`, over any commutative ring. -/

/-! ## Two geometric series -/

/-- `∑ aᵏ Xᵏ`. -/
noncomputable def geomSeries (a : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => a ^ k

theorem geomSeries_mul (a : ℂ) : geomSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext k
  rw [mul_sub, mul_one, _root_.map_sub, ← mul_assoc]
  cases k with
  | zero => simp [geomSeries]
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X, mul_comm, PowerSeries.coeff_C_mul]
    simp [geomSeries, pow_succ, mul_comm]

/-- `∑_{f ∣ i} Xⁱ = 1 + X^f + X^{2f} + …`. -/
noncomputable def stepSeries (f : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => if f ∣ i then 1 else 0

theorem stepSeries_mul {f : ℕ} (hf : f ≠ 0) :
    stepSeries f * (1 - PowerSeries.X ^ f) = 1 := by
  ext k
  rw [mul_sub, mul_one, _root_.map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [stepSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hk : f ≤ k
  · rw [ite_eq_left hk]
    have h1 : (f ∣ k - f) ↔ f ∣ k := by
      constructor
      · intro h
        have := Nat.dvd_add h (dvd_refl f)
        rwa [Nat.sub_add_cancel hk] at this
      · intro h
        exact Nat.dvd_sub h (dvd_refl f)
    have hk0 : k ≠ 0 := by omega
    simp [h1, hk0]
  · rw [ite_eq_right hk]
    have hlt : k < f := not_le.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have : ¬ f ∣ k := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h) (not_le.mpr hlt)
      simp [this, hk0]

/-! ## The local factor of `ζ_K` -/

section NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- At a prime of norm `p^f`, the local factor of the ideal-counting function is the arithmetic
function of the series `1 + X^f + X^{2f} + …` at `p`. -/
theorem localArithmeticFactor_one_eq {P : HeightOneSpectrum (𝓞 K)} {f : ℕ} (hf : f ≠ 0)
    (hP : absNorm P.asIdeal = p ^ f) :
    (1 : IdealArithmeticFunction K).localArithmeticFactor P =
      ofPowerSeries p (stepSeries f) := by
  rw [localArithmeticFactor_def, hP, ofPowerSeries_pow p hf]
  congr 1
  ext i
  rw [PowerSeries.coeff_subst_X_pow hf]
  simp [stepSeries]

/-- **The local factor of `ζ_K` at `p`.** If every prime of `𝓞 K` above `p` has norm `p^f` and
there are `g` of them, the Bell series at `p` of the ideal-counting function is
`(1 + X^f + X^{2f} + …)^g`. -/
theorem bellSeries_normCoeff_one {f g : ℕ} (hf : f ≠ 0)
    (hN : ∀ P ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K), absNorm P = p ^ f)
    (hg : ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = g) :
    bellSeries p (normCoeff K (1 : IdealArithmeticFunction K)) = stepSeries f ^ g := by
  classical
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun P Q h => HeightOneSpectrum.ext h
  have hfin : {P : HeightOneSpectrum (𝓞 K) |
      P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)}.Finite :=
    (IsDedekindDomain.primesOver_finite (span {(p : ℤ)}) (𝓞 K)).preimage hinj.injOn
  have hS : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ hfin.toFinset :=
    mem_of_natCast_mem_asIdeal fun P hP => hfin.mem_toFinset.mpr hP
  have himage : HeightOneSpectrum.asIdeal '' {P : HeightOneSpectrum (𝓞 K) |
      P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)} =
      (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
    ext 𝔭
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact hP
    · intro h𝔭
      have := h𝔭.1
      have := h𝔭.2
      exact ⟨heightOneSpectrumOfLiesOver p 𝔭,
        by simpa [heightOneSpectrumOfLiesOver_asIdeal] using h𝔭,
        heightOneSpectrumOfLiesOver_asIdeal p 𝔭⟩
  have hcard : hfin.toFinset.card = g := by
    have h1 := Set.ncard_image_of_injective {P : HeightOneSpectrum (𝓞 K) |
      P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)} hinj
    rw [himage, hg] at h1
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h1.symm
  have hprod : ∏ P ∈ hfin.toFinset, (1 : IdealArithmeticFunction K).localArithmeticFactor P =
      ofPowerSeries p (stepSeries f ^ g) := by
    rw [Finset.prod_congr rfl fun P hP =>
      localArithmeticFactor_one_eq hf (hN _ (hfin.mem_toFinset.mp hP)), Finset.prod_const, hcard,
      map_pow]
  rw [← bellSeries_ofPowerSeries hp.out.one_lt (stepSeries f ^ g), ← hprod]
  exact bellSeries_congr fun k =>
    normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor isMultiplicative_one hp.out _ hS k

end NumberField

end TauTrack
