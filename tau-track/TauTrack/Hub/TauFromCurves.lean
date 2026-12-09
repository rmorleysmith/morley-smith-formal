module

public import TauTrack.RamanujanTau.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Hub: `τ(n)` from class numbers, the genus-one count weighted by `P₁₂`

Since `S₁₂(SL(2, ℤ)) = ℂΔ`, the trace of `Tₙ` on `S₁₂` is `τ(n)`. TauCeti's Eichler–Selberg trace
formula (Popa–Zagier's proof) then gives, for every `n ≥ 1`,

`τ(n) = −½ Σ_{t² ≤ 4n} H(4n − t²)·P₁₂(t, n) − ½ Σ_{dd′ = n} min(d, d′)¹¹`

(`ramanujanTau_eq_classNumber_sum`). Here `P₁₂(t, n) = (α¹¹ − ᾱ¹¹)/(α − ᾱ)` with `α + ᾱ = t` and
`αᾱ = n`; it is TauCeti's second-kind Dickson polynomial `dickson 2 n 10` at `t`. At a prime `p` the
divisor term is `1`, so `Σ_t H(4p − t²)·P₁₂(t, p) = −2τ(p) − 2` (`ramanujanTau_prime_classNumber_sum`).

**The reading in our count.** By Deuring, `H(4p − t²)/2` is the number of elliptic curves over `𝔽_p`
with trace `t`, each weighted by `1/#Aut` (G3, `scripts/numerics/genus_one_tau_moment.py`). So

`Σ_{E/𝔽_p} P₁₂(a_E, p)/#Aut(E) = −τ(p) − 1`.

`P₁₂(a, p)` is a polynomial of degree 10 in `a`, so this is a combination of the moments of `a_E`
up to the tenth. Birch (1968) found `τ` first in the tenth moment. In genus one, `−1 ∈ Aut(E)` for
every `E`, so every odd moment vanishes and `τ` enters through an even moment. In genus three the
first data beyond the Eisenstein part come from the odd moments (`Hub/OddMoments.lean`), through
Teichmüller's `χ₉`.

Credits: Eichler (1955) and Selberg (1956) for the formula; Zagier for the normalisation
`H(0) = −1/12`; Popa and Zagier (2020) for the proof that TauCeti formalises; Deuring (1941) for the
count; Birch (1968) for the moments; Ramanujan (1916) for `τ`.
-/

@[expose] public section

open Polynomial ModularForm
open scoped MatrixGroups

namespace TauTrack.Hub

/-- The trace of an endomorphism of a line is its eigenvalue. -/
theorem trace_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h1 : Module.finrank ℂ V = 1) (f : V →ₗ[ℂ] V) {v : V} (hv : v ≠ 0) {c : ℂ}
    (hfv : f v = c • v) : LinearMap.trace ℂ V f = c := by
  have hf : f = c • LinearMap.id := by
    ext x
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h1 x
    simp [hfv, smul_smul, mul_comm]
  rw [hf, map_smul, LinearMap.trace_id, h1]
  simp

theorem cuspForm_discriminant_ne_zero : CuspForm.discriminant ≠ 0 := by
  intro h
  have := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ (f : UpperHalfPlane → ℂ) UpperHalfPlane.I) h
  simp only [CuspForm.coe_discriminant, CuspForm.coe_zero, Pi.zero_apply] at this
  exact discriminant_ne_zero _ this

/-- `Tₙ Δ = τ(n) Δ` on cusp forms. -/
theorem heckeTCusp_discriminant (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant =
      (ramanujanTau n : ℂ) • CuspForm.discriminant := by
  apply CuspForm.toModularFormₗ_injective
  rw [map_smul]
  exact (TauCeti.heckeTLevelOne_coe_cuspForm 12 n CuspForm.discriminant).symm.trans
    (heckeTLevelOne_Δ₁₂ n)

/-- **`τ(n)` is the trace of `Tₙ` on `S₁₂`.** -/
theorem trace_heckeTCusp_twelve (n : ℕ) [NeZero n] :
    LinearMap.trace ℂ _ (TauCeti.heckeTCuspLevelOne 12 n) = (ramanujanTau n : ℂ) :=
  trace_eq_of_finrank_one (by
      have h := CuspForm.dimension_level_one 12 (by decide)
      norm_num [Nat.ModEq] at h
      exact h) _
    cuspForm_discriminant_ne_zero (heckeTCusp_discriminant n)

/-- **`τ(n)` from class numbers** (Eichler–Selberg at weight 12). -/
theorem ramanujanTau_eq_classNumber_sum (n : ℕ) [NeZero n] :
    (ramanujanTau n : ℂ) =
      -(∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * n)).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
          (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (n : ℂ) 10).eval (t : ℂ)) / 2 -
        (∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ 11) / 2 := by
  rw [← trace_heckeTCusp_twelve,
    TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min (w := 10) (by norm_num)
      (by decide) (by decide) n]

/-- **At a prime**: `Σ_{t² ≤ 4p} H(4p − t²)·P₁₂(t, p) = −2τ(p) − 2`. -/
theorem ramanujanTau_prime_classNumber_sum {p : ℕ} (hp : p.Prime) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ t ∈ (Finset.Icc (-4 * (p : ℤ)) (4 * p)).filter (fun t ↦ t ^ 2 ≤ 4 * (p : ℤ)),
        (TauCeti.hurwitzClassNumber (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
          (dickson 2 (p : ℂ) 10).eval (t : ℂ)) = -2 * (ramanujanTau p : ℂ) - 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h := ramanujanTau_eq_classNumber_sum p
  have hd : ∑ q ∈ p.divisorsAntidiagonal, ((min q.1 q.2 : ℕ) : ℂ) ^ 11 = 2 := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ ((min a b : ℕ) : ℂ) ^ 11), hp.divisors,
      Finset.sum_insert (by simpa using hp.one_lt.ne), Finset.sum_singleton,
      Nat.div_one, Nat.div_self hp.pos, min_eq_left hp.one_lt.le, min_eq_right hp.one_lt.le]
    norm_num
  rw [hd] at h
  linear_combination 2 * h

/-- **Ramanujan's 691 in the class-number sum.** At a prime, `Σ_t H(4p − t²)·P₁₂(t, p)` is
`−2σ₁₁(p) − 2` plus a multiple of `691`: the cusp part `τ(p)` meets the Eisenstein part `σ₁₁(p)`
modulo `691`, the numerator of `ζ(−11) = 691/32760` (`ramanujanTau_congr`). -/
theorem classNumber_sum_mod_691 {p : ℕ} (hp : p.Prime) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ∃ m : ℤ, (∑ t ∈ (Finset.Icc (-4 * (p : ℤ)) (4 * p)).filter (fun t ↦ t ^ 2 ≤ 4 * (p : ℤ)),
        (TauCeti.hurwitzClassNumber (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
          (dickson 2 (p : ℂ) 10).eval (t : ℂ)) =
      -2 * ((ArithmeticFunction.sigma 11 p : ℕ) : ℂ) - 2 + 691 * m := by
  obtain ⟨m, hm⟩ := (ramanujanTau_congr p).dvd
  refine ⟨2 * m, ?_⟩
  rw [ramanujanTau_prime_classNumber_sum hp]
  have hc : ((ArithmeticFunction.sigma 11 p : ℕ) : ℂ) - (ramanujanTau p : ℂ) = 691 * (m : ℂ) := by
    exact_mod_cast hm
  push_cast
  linear_combination 2 * hc

end TauTrack.Hub
