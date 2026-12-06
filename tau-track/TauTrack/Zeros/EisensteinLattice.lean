module

public import TauTrack.Zeros.TwoSquares
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic

/-!
# The form `c² − c d + d²`: the count of representations and the Epstein zeta function of `ℤ[ρ]`

The analogue of `TwoSquares.lean` for the Eisenstein integers.

* `card_sq_sub_mul_add_sq`: for `n ≥ 1`, **the number of `(c, d) ∈ ℤ²` with
  `c² − c d + d² = n` is `6 ∑_{e ∣ n} χ₋₃(e)`**, where `χ₋₃` is the quadratic character
  modulo `3`.
* `tsum_sq_sub_mul_add_sq_rpow`: **`∑ (c² − c d + d²)^{−s} = 6 ζ(s) L(s, χ₋₃)`** for real `s > 1`.
* `realEisenstein_ρ_eq`: `E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)`.
* `realEisenstein_ρ_two`: `E*(ρ, 2) = (3π²/4) L(2, χ₋₃)`.

The Eisenstein integers are realised as the ring of integers of a field `K` with
`IsCyclotomicExtension {3} ℚ K`: a principal ideal ring (Mathlib's
`IsCyclotomicExtension.Rat.three_pid`) with six units, discriminant `−3`, and norm
`N(a + b ζ) = a² − a b + b²` (TauCeti). The number of ideals of norm `n` is TauCeti's
`TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors`.

Batch S22(b), S24(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open NumberField Ideal Module UpperHalfPlane
open TauCeti.Multiquadratic

namespace TauTrack

section Eisenstein

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- `(c, d) ↦ d + c ζ₃`. -/
noncomputable def eisCoord (x : Fin 2 → ℤ) : 𝓞 K :=
  (x 1 : 𝓞 K) + (x 0 : 𝓞 K) * (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

theorem norm_eisCoord (x : Fin 2 → ℤ) :
    Algebra.norm ℤ (eisCoord K x) = x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 := by
  unfold eisCoord
  rw [(IsCyclotomicExtension.zeta_spec 3 ℚ K).norm_intCast_add_intCast_mul_toInteger_of_three]
  ring

theorem sq_sub_mul_add_sq_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

theorem absNorm_span_eisCoord (x : Fin 2 → ℤ) :
    (absNorm (span {eisCoord K x}) : ℤ) = x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 := by
  rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs, norm_eisCoord,
    abs_of_nonneg (sq_sub_mul_add_sq_nonneg _ _)]

theorem eisCoord_bijective : Function.Bijective (eisCoord K) := by
  constructor
  · intro x y h
    have h0 : eisCoord K (x - y) = 0 := by
      unfold eisCoord at h ⊢
      simp only [Pi.sub_apply, Int.cast_sub]
      linear_combination h
    have hN := norm_eisCoord K (x - y)
    rw [h0, Algebra.norm_zero] at hN
    simp only [Pi.sub_apply] at hN
    have e1 : x 1 - y 1 = 0 := by
      nlinarith [sq_nonneg (2 * (x 0 - y 0) - (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
    have e0 : x 0 - y 0 = 0 := by
      rw [e1] at hN
      nlinarith [sq_nonneg (x 0 - y 0)]
    funext i
    fin_cases i
    · exact sub_eq_zero.mp e0
    · exact sub_eq_zero.mp e1
  · intro α
    obtain ⟨a, b, hab⟩ :=
      (IsCyclotomicExtension.zeta_spec 3 ℚ K).exists_intCast_add_intCast_mul_toInteger_eq
        (by decide) α
    exact ⟨![b, a], by simpa [eisCoord] using hab⟩

end Eisenstein

/-- The character of a fundamental discriminant equal to `−3` is the quadratic character modulo
`3`. -/
theorem fundamentalDiscriminantChar_eq_quadraticChar_three {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (h : D = -3) (d : ℕ) :
    fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) = quadraticChar (ZMod 3) (d : ZMod 3) := by
  subst h
  have := fundamentalDiscriminantChar_neg_three hD (d : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this, legendreSym]
  simp

theorem card_sq_sub_mul_add_sq_aux (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)} : ℤ) =
      6 * ∑ d ∈ n.divisors, quadraticChar (ZMod 3) (d : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK : finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (by norm_num)), Nat.totient_prime Nat.prime_three]
  have hdisc : discr K = -3 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 3 K]
    norm_num
  have : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  have hunits : Nat.card (𝓞 K)ˣ = 6 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hdisc]
    norm_num
  have hcard : Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)} =
      Nat.card {α : 𝓞 K // absNorm (span {α}) = n} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (eisCoord_bijective K))
      fun x => ?_)
    rw [Equiv.ofBijective_apply, ← absNorm_span_eisCoord K x, Nat.cast_inj]
  rw [hcard, card_absNorm_span_eq hn, hunits, Nat.cast_mul,
    TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors hK hn]
  congr 1
  exact Finset.sum_congr rfl fun d _ => fundamentalDiscriminantChar_eq_quadraticChar_three _ hdisc d

/-- **The number of representations by `c² − c d + d²`**: for `n ≥ 1`, the number of pairs
`(c, d)` of integers with `c² − c d + d² = n` is `6 ∑_{e ∣ n} χ₋₃(e)`. -/
theorem card_sq_sub_mul_add_sq {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)} : ℤ) =
      6 * ∑ d ∈ n.divisors, quadraticChar (ZMod 3) (d : ZMod 3) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact card_sq_sub_mul_add_sq_aux (CyclotomicField 3 ℚ) hn

/-! ## The Epstein zeta function of the hexagonal lattice -/

/-- `χ₋₃`, the quadratic character modulo `3`, as a complex Dirichlet character. -/
noncomputable def chiThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

theorem zetaMul_chiThree (n : ℕ) :
    chiThree.zetaMul n = ((∑ d ∈ n.divisors, quadraticChar (ZMod 3) (d : ZMod 3) : ℤ) : ℂ) := by
  simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [toArithmeticFunction, Nat.ne_of_gt (Nat.pos_of_mem_divisors hd), chiThree]

/-- **`∑_{(c, d) ∈ ℤ²} (c² − c d + d²)^{−s} = 6 ζ(s) L(s, χ₋₃)`** for real `s > 1`. -/
theorem tsum_sq_sub_mul_add_sq_rpow {s : ℝ} (hs : 1 < s) :
    ((∑' x : Fin 2 → ℤ,
        ((x 0 : ℝ) ^ 2 - (x 0 : ℝ) * (x 1 : ℝ) + (x 1 : ℝ) ^ 2) ^ (-s) : ℝ) : ℂ) =
      6 * (riemannZeta s * chiThree.LFunction s) := by
  set N : (Fin 2 → ℤ) → ℕ := fun x => (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2).natAbs with hN
  have hNint : ∀ x : Fin 2 → ℤ, ((N x : ℕ) : ℤ) = x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 := fun x =>
    Int.natAbs_of_nonneg (sq_sub_mul_add_sq_nonneg _ _)
  have hNx : ∀ x : Fin 2 → ℤ,
      (x 0 : ℝ) ^ 2 - (x 0 : ℝ) * (x 1 : ℝ) + (x 1 : ℝ) ^ 2 = (N x : ℝ) := fun x => by
    have h2 : ((N x : ℕ) : ℝ) = ((x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 : ℤ) : ℝ) := by
      rw [← hNint x]
      push_cast
      rfl
    rw [h2]
    push_cast
    rfl
  have hsum : Summable fun x : Fin 2 → ℤ => (N x : ℝ) ^ (-s) := by
    have hc : (0 : ℝ) < (Real.sqrt 3 / 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
    refine ((summable_epsteinTerm hs ρ).mul_left ((Real.sqrt 3 / 2) ^ s)⁻¹).congr fun x => ?_
    rw [epsteinTerm_ρ, hNx, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  simp_rw [hNx]
  refine tsum_natCast_rpow_eq chiThree N 6 (fun n hn => ?_) hs hsum
  have hcardN : Nat.card {x : Fin 2 → ℤ // N x = n} =
      Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = (n : ℤ)} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [← hNint x, Nat.cast_inj]
  have hJ := card_sq_sub_mul_add_sq hn
  rw [← hcardN] at hJ
  have := congrArg (fun t : ℤ => (t : ℂ)) hJ
  rw [zetaMul_chiThree]
  simpa using this

/-- **`E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)`** for real `s > 1`. -/
theorem realEisenstein_ρ_eq {s : ℝ} (hs : 1 < s) :
    (realEisenstein s ρ : ℂ) =
      (((Real.sqrt 3 / 2) ^ s : ℝ) : ℂ) * (6 * (riemannZeta s * chiThree.LFunction s)) := by
  rw [realEisenstein_ρ, Complex.ofReal_mul, tsum_sq_sub_mul_add_sq_rpow hs]

/-- **`E*(ρ, 2) = (3π²/4) L(2, χ₋₃)`.** -/
theorem realEisenstein_ρ_two :
    (realEisenstein 2 ρ : ℂ) = 3 * (Real.pi : ℂ) ^ 2 / 4 * chiThree.LFunction 2 := by
  have h := realEisenstein_ρ_eq (s := 2) (by norm_num)
  have e : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have h3 : (Real.sqrt 3 / 2) ^ (2 : ℝ) = 3 / 4 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [e, riemannZeta_two, h3] at h
  rw [h]
  push_cast
  ring

end TauTrack
