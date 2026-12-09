module

public import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
public import TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Euler-system pieces (a) and (b): found in TauCeti, instantiated

S51's Leads listed two pieces of algebra as "reachable in Lean": the norm relation of cyclotomic
units, and Kolyvagin's derivative identity in a group ring. Both are already in TauCeti
(`NumberTheory/Cyclotomic/DistributionRelation.lean`, `NormRelation.lean`, and
`Algebra/MonoidAlgebra/KolyvaginDerivative.lean`), in greater generality than the leads asked for.
This file states them in the form of the leads, over `ℚ`, and adds the value of the derivative on
a character.

* `cyclotomic_norm_relation`: **(a)** for a prime `ℓ ∤ m`, `ζ` a primitive `mℓ`-th root of unity
  and `η = ζ^ℓ`: `N_{ℚ(μ_{mℓ})/ℚ(μ_m)}(1 − ζ)·(1 − η^{ℓ'}) = 1 − η`, where `ℓℓ' ≡ 1 (mod m)`. The
  element `η^{ℓ'}` is `Frob_ℓ⁻¹(η)`.
* `cyclotomic_norm_relation_ten`: the smallest case, `(1 − ζ₁₀)(1 − ζ₅³) = 1 − ζ₅` up to the norm.
* `kolyvagin_identity`: **(b)** `(σ − 1)·D = m − N` in `ℤ[G]` for `σ^m = 1`, with
  `D = Σ_{i<m} i·σ^i` and `N = Σ_{i<m} σ^{i+1}`.
* `sub_one_mul_sum_natCast_mul_pow`: **the derivative on a character.** For `ω ≠ 1` with
  `ω^m = 1` in a domain, `(ω − 1)·Σ_{i<m} i·ω^i = m`: on the `ω`-eigenspace `D` acts by
  `m/(ω − 1)`.

S52 step 7(a), 7(b) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

namespace TauTrack.BirchSwinnertonDyer

open Polynomial

/-- **The norm relation of cyclotomic units over `ℚ`** (TauCeti's
`IsPrimitiveRoot.norm_one_sub_mul_one_sub_pow_of_not_dvd`). -/
theorem cyclotomic_norm_relation {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    [Algebra K L] [IsScalarTower ℚ K L] {m ℓ : ℕ} [NeZero m] [Fact ℓ.Prime]
    [IsCyclotomicExtension {m} ℚ K] [IsCyclotomicExtension {m * ℓ} ℚ L] {ζ : L} {η : K}
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ m) {ℓ' : ℕ}
    (hℓ' : ℓ * ℓ' ≡ 1 [MOD m]) :
    Algebra.norm K (1 - ζ) * (1 - η ^ ℓ') = 1 - η :=
  hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd (F := ℚ)
    (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero
      (mul_ne_zero (NeZero.ne m) (Fact.out : ℓ.Prime).ne_zero))) hη hdvd hℓ'

/-- **The smallest case**: `m = 5`, `ℓ = 2`, `ℓ' = 3`. Here `ℚ(μ₁₀) = ℚ(μ₅)`, the norm is the
identity, and the relation is `(1 − ζ₁₀)(1 − ζ₅³) = 1 − ζ₅`. -/
theorem cyclotomic_norm_relation_ten {K L : Type*} [Field K] [Field L] [Algebra ℚ K]
    [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L] [IsCyclotomicExtension {5} ℚ K]
    [IsCyclotomicExtension {5 * 2} ℚ L] {ζ : L} {η : K} (hζ : IsPrimitiveRoot ζ (5 * 2))
    (hη : algebraMap K L η = ζ ^ 2) :
    Algebra.norm K (1 - ζ) * (1 - η ^ 3) = 1 - η :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cyclotomic_norm_relation hζ hη (by decide) (by decide)

/-- **Kolyvagin's identity** `(σ − 1)·D = m − N` in `ℤ[G]`, for `σ^m = 1` (TauCeti's
`sub_one_mul_kolyvaginDerivative_of_pow_eq_one`). -/
theorem kolyvagin_identity {G : Type*} [Monoid G] {σ : G} {m : ℕ} (h : σ ^ m = 1) :
    (MonoidAlgebra.of ℤ G σ - 1) * TauCeti.kolyvaginDerivative ℤ σ m =
      m - TauCeti.liftedNorm ℤ σ m :=
  TauCeti.sub_one_mul_kolyvaginDerivative_of_pow_eq_one h

/-- **The derivative on a character.** For `ω ≠ 1` with `ω^m = 1` in a domain,
`(ω − 1)·Σ_{i<m} i·ω^i = m`. It is Kolyvagin's identity read through the character `σ ↦ ω`: the
norm `Σ ω^{i+1}` vanishes. -/
theorem sub_one_mul_sum_natCast_mul_pow {R : Type*} [CommRing R] [IsDomain R] {ω : R} {m : ℕ}
    (hω : ω ^ m = 1) (h1 : ω ≠ 1) :
    (ω - 1) * ∑ i ∈ Finset.range m, (i : R) * ω ^ i = m := by
  have h := congrArg (MonoidAlgebra.lift ℤ R R (MonoidHom.id R))
    (TauCeti.sub_one_mul_kolyvaginDerivative_of_pow_eq_one (k := ℤ) hω)
  have hD : MonoidAlgebra.lift ℤ R R (MonoidHom.id R) (TauCeti.kolyvaginDerivative ℤ ω m) =
      ∑ i ∈ Finset.range m, (i : R) * ω ^ i := by
    simp [TauCeti.kolyvaginDerivative_def, nsmul_eq_mul]
  have hN : MonoidAlgebra.lift ℤ R R (MonoidHom.id R) (TauCeti.liftedNorm ℤ ω m) =
      ∑ i ∈ Finset.range m, ω ^ (i + 1) := by
    simp [TauCeti.liftedNorm_def]
  have hzero : ∑ i ∈ Finset.range m, ω ^ (i + 1) = 0 := by
    have hg : (ω - 1) * ∑ i ∈ Finset.range m, ω ^ (i + 1) = 0 := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, ← mul_assoc, mul_geom_sum, hω, sub_self, zero_mul]
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr h1)
  rw [map_mul, map_sub, map_sub, map_one, hD, hN, hzero, sub_zero] at h
  simpa using h

/-- In a field, the derivative acts on the `ω`-eigenspace by `m/(ω − 1)`. -/
theorem sum_natCast_mul_pow_eq_div {F : Type*} [Field F] {ω : F} {m : ℕ} (hω : ω ^ m = 1)
    (h1 : ω ≠ 1) : ∑ i ∈ Finset.range m, (i : F) * ω ^ i = m / (ω - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr h1), mul_comm]
  exact sub_one_mul_sum_natCast_mul_pow hω h1

end TauTrack.BirchSwinnertonDyer
