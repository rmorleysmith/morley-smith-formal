module

public import TauTrack.PsiRankinSelberg.PsiIdeal

/-!
# The primes of `ℤ[ζ₁₂]` above `p ≥ 5`

S69, the ideal layer of stage 5(d) (`docs/S69-RANKIN-SELBERG-P.md`).

For a prime `p ≥ 5` and a prime ideal `𝔓 = (π)` above it, `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`:

* **Norms** (`absNorm_eq_of_mem`): `N𝔓 = p^f` with `f` the order of `p` mod `12`, from Mathlib's
  cyclotomic inertia degree; `f = 1` for `p ≡ 1 (12)`, `f = 2` otherwise.
* **Unramified** (`not_sq_dvd_span`, `emultiplicity_span`): `(p) ⊄ 𝔓²`, from Mathlib's ramification index `1`.
* **Frobenius** (`frob_mem5`, `frob_mem7`, `frob_mem11`): `x ∈ 𝔓 ⇒ σ_q(x) ∈ 𝔓` for `q = p mod 12`, since `x^p ≡ σ_q(x)` mod `𝔓`.
* **The primes above `p` are the conjugates** `(π), (σ₅π), (σ₇π), (σ₁₁π)` (`conj_cover`,
  `isPrime_span_coord`): `𝔓'` contains `p^f = π·σ₅π·σ₇π·σ₁₁π`, hence a factor, and ideals
  `I ≤ J` of equal norm are equal (`eq_of_le_of_absNorm_eq`).
-/

@[expose] public section

open NumberField Ideal
open scoped nonZeroDivisors

namespace TauTrack.PsiRankinSelberg.PsiPrimes

open TauTrack TauTrack.LatticeLadder TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.CycloTwelve TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.PsiIdeal TauTrack.PsiRankinSelberg.ThetaCoeffs TauTrack.PsiRankinSelberg.RankinHecke TauTrack.PsiRankinSelberg.F1Form
  TauTrack.PsiRankinSelberg.Eta26Form

local notation "ℤ[i]" => GaussianInt

open Lean.Parser.Tactic in
/-- Unfold the coordinates in `ℤ[ω]`. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### Ideals of equal norm -/

theorem eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 Kz)} (h : I ≤ J) (hn : absNorm I = absNorm J)
    (h0 : absNorm I ≠ 0) : I = J := by
  obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hn
  have hJ : absNorm J ≠ 0 := fun h ↦ h0 (by rw [map_mul, h, zero_mul])
  have hK : absNorm K = 1 := by
    have := hn
    nth_rw 2 [← mul_one (absNorm J)] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJ) this
  rw [absNorm_eq_one_iff.mp hK, mul_top]

theorem absNorm_span_natCast (p : ℕ) : absNorm (span {(p : 𝓞 Kz)}) = p ^ 4 := by
  have e : (p : 𝓞 Kz) = coord ![(p : ℤ), 0, 0, 0] := by rw [coord_intCast]; simp
  have h : normC ![(p : ℤ), 0, 0, 0] = ((p ^ 4 : ℕ) : ℤ) := by simp [normC, normI]; ring
  rw [e, absNorm_span_coord, h, Int.toNat_natCast]

/-! ### Primes above `p ≥ 5` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem not_dvd_twelve (h5 : 5 ≤ p) : ¬ p ∣ 12 := by
  intro h
  have h12 := Nat.le_of_dvd (by norm_num) h
  have := hp.out
  interval_cases p <;> revert h this <;> decide

theorem liesOver_of_mem (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q) :
    Q.LiesOver (span {(p : ℤ)}) :=
  (Ideal.liesOver_span_iff hQ.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr (by simpa using hpQ)

/-- `N𝔓 = p^f`, `f` the order of `p` mod `12`. -/
theorem absNorm_eq_of_mem (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) : absNorm Q = p ^ orderOf (p : ZMod 12) := by
  have := liesOver_of_mem Q hpQ
  rw [← Ideal.pow_inertiaDeg p Q,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p Kz Q (not_dvd_twelve h5)]

omit hp in
theorem orderOf_one_mod (h : p % 12 = 1) : orderOf (p : ZMod 12) = 1 := by
  rw [← ZMod.natCast_mod, h, Nat.cast_one, orderOf_one]

theorem orderOf_ne_one_mod (h5 : 5 ≤ p) (h : p % 12 ≠ 1) : orderOf (p : ZMod 12) = 2 := by
  have hq : p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    have h2 : ¬ 2 ∣ p := fun hd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp hd; omega
    omega
  rw [← ZMod.natCast_mod]
  rcases hq with hq | hq | hq <;> rw [hq] <;>
    exact orderOf_eq_prime (by decide) (by decide)

/-- **Unramified**: the multiplicity of `𝔓` in `(p)` is `1`. -/
theorem emultiplicity_span (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) : emultiplicity Q (span {(p : 𝓞 Kz)}) = 1 := by
  have := liesOver_of_mem Q hpQ
  have hmap : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 Kz)) = span {(p : 𝓞 Kz)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have h0 : span {(p : 𝓞 Kz)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero
  have hQ0 : Q ≠ ⊥ := fun h ↦ h0 (by
    rw [h] at hpQ; rw [Ideal.span_singleton_eq_bot]; simpa using hpQ)
  have hr := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p Kz Q (not_dvd_twelve h5)
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(p : ℤ)}) Q
    (by rw [hmap]; exact h0), hmap] at hr
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors (Ideal.prime_of_isPrime hQ0 hQ).irreducible h0,
    normalize_eq, hr]
  rfl

theorem not_sq_dvd_span (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) : ¬ Q ^ 2 ∣ span {(p : 𝓞 Kz)} := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_span h5 Q hpQ]
  decide

theorem span_sq_ne_pow_four (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) : span {(p : 𝓞 Kz)} ^ 2 ≠ Q ^ 4 := by
  intro h
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    have : (p : 𝓞 Kz) = 0 := by simpa using hpQ
    exact hp.out.ne_zero (by exact_mod_cast this)
  have hd : Q ^ 4 ∣ span {(p : 𝓞 Kz)} ^ 2 := h ▸ dvd_rfl
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow (Ideal.prime_of_isPrime hQ0 hQ),
    emultiplicity_span h5 Q hpQ] at hd
  exact absurd hd (by decide)

/-! ### Frobenius -/

theorem frob_eq (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q) (c : Fin 4 → ℤ) :
    Ideal.Quotient.mk Q (coord c ^ p) =
      Ideal.Quotient.mk Q ((c 0 : 𝓞 Kz) + c 1 * ζ ^ (p % 12) + c 2 * (ζ ^ (p % 12)) ^ 2 +
        c 3 * (ζ ^ (p % 12)) ^ 3) := by
  have hz : ζ ^ (p % 12) = ζ ^ p := by
    conv_rhs => rw [← Nat.div_add_mod p 12, pow_add, pow_mul, zeta_twelve, one_pow, one_mul]
  have : CharP (𝓞 Kz ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  rw [hz]
  simp only [coord, map_pow, map_add, map_mul, map_intCast]
  rw [← frobenius_def p, ← frobenius_def p (Ideal.Quotient.mk Q ζ)]
  simp only [map_add, map_mul, map_intCast, map_pow]

theorem frob_mem5 (h : p % 12 = 5) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q)
    {c : Fin 4 → ℤ} (hc : coord c ∈ Q) : coord (gal5 c) ∈ Q := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, coord_gal5,
    show (c 0 : 𝓞 Kz) + c 1 * ζ ^ 5 + c 2 * ζ ^ 10 + c 3 * ζ ^ 15 =
      c 0 + c 1 * ζ ^ (p % 12) + c 2 * (ζ ^ (p % 12)) ^ 2 + c 3 * (ζ ^ (p % 12)) ^ 3 by
      rw [h]; ring, ← frob_eq Q hpQ c, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hc,
    zero_pow hp.out.ne_zero]

theorem frob_mem7 (h : p % 12 = 7) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q)
    {c : Fin 4 → ℤ} (hc : coord c ∈ Q) : coord (gal7 c) ∈ Q := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, coord_gal7,
    show (c 0 : 𝓞 Kz) + c 1 * ζ ^ 7 + c 2 * ζ ^ 14 + c 3 * ζ ^ 21 =
      c 0 + c 1 * ζ ^ (p % 12) + c 2 * (ζ ^ (p % 12)) ^ 2 + c 3 * (ζ ^ (p % 12)) ^ 3 by
      rw [h]; ring, ← frob_eq Q hpQ c, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hc,
    zero_pow hp.out.ne_zero]

theorem frob_mem11 (h : p % 12 = 11) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q)
    {c : Fin 4 → ℤ} (hc : coord c ∈ Q) : coord (gal11 c) ∈ Q := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, coord_gal11,
    show (c 0 : 𝓞 Kz) + c 1 * ζ ^ 11 + c 2 * ζ ^ 22 + c 3 * ζ ^ 33 =
      c 0 + c 1 * ζ ^ (p % 12) + c 2 * (ζ ^ (p % 12)) ^ 2 + c 3 * (ζ ^ (p % 12)) ^ 3 by
      rw [h]; ring, ← frob_eq Q hpQ c, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hc,
    zero_pow hp.out.ne_zero]

/-! ### Monomials in `ℤ[i]` and `ℤ[ω]` -/

theorem star_mono {R : Type*} [CommRing R] [StarRing R] (u x y : R) (j m : ℕ) :
    star (u * x ^ j * y ^ m) = star u * star x ^ j * star y ^ m := by
  rw [star_mul', star_mul', star_pow, star_pow]

theorem unit_star {R : Type*} [CommRing R] [StarRing R] {u : R} (hu : u * star u = 1) :
    star u * star (star u) = 1 := by rw [star_star, mul_comm, hu]

omit hp in
theorem isCoprime_p (h5 : 5 ≤ p) [hp : Fact p.Prime] : IsCoprime (p : ℤ) 6 := by
  have : Nat.Coprime p 6 := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr
    (fun h ↦ not_dvd_twelve h5 (h.trans (by norm_num)))
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr this

theorem gnrm_pow (x : ℤ[i]) (n : ℕ) : ladderGauss.nrm (x ^ n) = ladderGauss.nrm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ladderGauss.nrm_one]
  | succ n ih => rw [pow_succ, ladderGauss.nrm_mul, ih, pow_succ]

theorem gnrm_star (x : ℤ[i]) : ladderGauss.nrm (star x) = ladderGauss.nrm x :=
  ladderGauss.nrm_eq (by rw [star_star, mul_comm, ladderGauss.mul_star])

theorem phiI_pow {x : ℤ[i]} (hx : IsCoprime (ladderGauss.nrm x) 6) (n : ℕ) :
    phiI (x ^ n) = phiI x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, phiI_one]
  | succ n ih => rw [pow_succ, phiI_mul (by rw [gnrm_pow]; exact hx.pow_left) hx, ih, pow_succ]

theorem phiI_mono {u x y : ℤ[i]} (hu : u * star u = 1) (hx : IsCoprime (ladderGauss.nrm x) 6)
    (hy : IsCoprime (ladderGauss.nrm y) 6) (j m : ℕ) :
    phiI (u * x ^ j * y ^ m) = phiI x ^ j * phiI y ^ m := by
  rw [mul_assoc, phiI_unit_mul hu (by
      rw [ladderGauss.nrm_mul, gnrm_pow, gnrm_pow]; exact hx.pow_left.mul_left hy.pow_left),
    phiI_mul (by rw [gnrm_pow]; exact hx.pow_left) (by rw [gnrm_pow]; exact hy.pow_left),
    phiI_pow hx, phiI_pow hy]

theorem phiI_primary {x : ℤ[i]} (hx : ladderGauss.Primary x)
    (hc : IsCoprime (ladderGauss.nrm x) 6) : phiI x = g1 w24 w24_rel x := by
  rw [g1_eq_Phi1 w24 w24_rel hx (resI_ne_zero hc)]; rfl

theorem rnrm_star (x : Zω) : ladderRho.nrm (star x) = ladderRho.nrm x :=
  ladderRho.nrm_eq (by rw [star_star, mul_comm, ladderRho.mul_star])

theorem rnrm_pow (x : Zω) (n : ℕ) : ladderRho.nrm (x ^ n) = ladderRho.nrm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ladderRho.nrm_one]
  | succ n ih => rw [pow_succ, ladderRho.nrm_mul, ih, pow_succ]

theorem phiR_eq_g2 {x : Zω} (hx : IsCoprime (ladderRho.nrm x) 6) : phiR x = g2 w24 w24_rel x := by
  rw [g2_eq_Phi2 w24 w24_rel (resR_ne_zero hx)]; rfl

theorem phiR_mono {u x y : Zω} (hu : u * star u = 1) (hx : IsCoprime (ladderRho.nrm x) 6)
    (hy : IsCoprime (ladderRho.nrm y) 6) (j m : ℕ) :
    phiR (u * x ^ j * y ^ m) = g2 w24 w24_rel x ^ j * g2 w24 w24_rel y ^ m := by
  have hu1 : ladderRho.nrm u = 1 := ladderRho.nrm_eq (N := 1) (by rw [hu]; simp)
  rw [phiR_eq_g2 (by
      rw [ladderRho.nrm_mul, ladderRho.nrm_mul, rnrm_pow, rnrm_pow, hu1, one_mul]
      exact hx.pow_left.mul_left hy.pow_left),
    map_mul, map_mul, map_pow, map_pow, ← phiR_eq_g2 (by rw [hu1]; exact isCoprime_one_left),
    phiR_unit hu, one_mul]

/-! ### Local values at `p` in `ℤ[i]` and `ℤ[ω]` -/

/-- `p ≡ 1 (4)`, `aā = p`: `{φ_i(a), φ_i(ā)}` are the roots of `X² − a_p X + χ₁₂(p)p`. -/
theorem gauss_split (h5 : 5 ≤ p) (h4 : p % 4 = 1) {a : ℤ[i]} (ha : a * star a = (p : ℤ[i])) :
    coeffA w24 w24_rel p = phiI a + phiI (star a) ∧
      (chi12 p : ℂ) * p = phiI a * phiI (star a) := by
  obtain ⟨α, hα, hprim, hs, hP⟩ := coeffA_split_data w24 w24_rel p h5 h4
  have hnα : ladderGauss.nrm α = p := ladderGauss.nrm_eq (by rw [hα, Int.cast_natCast])
  have hpr : Prime α :=
    ladderGauss.prime_of_irreducible (ladderGauss.irreducible_of_nrm_prime hp.out hnα)
  have hp0 : (p : ℤ[i]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : IsCoprime (ladderGauss.nrm α) 6 := by rw [hnα]; exact isCoprime_p h5
  have hcs : IsCoprime (ladderGauss.nrm (star α)) 6 := by rwa [gnrm_star]
  have e1 : phiI α = g1 w24 w24_rel α := phiI_primary hprim hc
  have e2 : phiI (star α) = g1 w24 w24_rel (star α) :=
    phiI_primary (ladderGauss.primary_star hprim) hcs
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hα hpr hp0 1 a (by rw [pow_one]; exact ha)
  rw [star_mono, phiI_mono hu hc hcs, phiI_mono (unit_star hu) hcs (by rwa [star_star]),
    star_star, e1, e2, hs, hP]
  interval_cases j <;> simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] <;>
    constructor <;> first | trivial | ring

/-- `p ≡ 1 (4)`, `aā = p²`, `a` not `p` times a unit: `φ_i(a), φ_i(ā)` are the squares of the
roots. -/
theorem gauss_split_sq (h5 : 5 ≤ p) (h4 : p % 4 = 1) {a : ℤ[i]}
    (ha : a * star a = (p : ℤ[i]) ^ 2) (hna : ∀ u : ℤ[i], u * star u = 1 → a ≠ u * p) :
    ∃ x₁ x₂ : ℂ, coeffA w24 w24_rel p = x₁ + x₂ ∧ (chi12 p : ℂ) * p = x₁ * x₂ ∧
      phiI a = x₁ ^ 2 ∧ phiI (star a) = x₂ ^ 2 := by
  obtain ⟨α, hα, hprim, hs, hP⟩ := coeffA_split_data w24 w24_rel p h5 h4
  have hnα : ladderGauss.nrm α = p := ladderGauss.nrm_eq (by rw [hα, Int.cast_natCast])
  have hpr : Prime α :=
    ladderGauss.prime_of_irreducible (ladderGauss.irreducible_of_nrm_prime hp.out hnα)
  have hp0 : (p : ℤ[i]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : IsCoprime (ladderGauss.nrm α) 6 := by rw [hnα]; exact isCoprime_p h5
  have hcs : IsCoprime (ladderGauss.nrm (star α)) 6 := by rwa [gnrm_star]
  have e1 : phiI α = g1 w24 w24_rel α := phiI_primary hprim hc
  have e2 : phiI (star α) = g1 w24 w24_rel (star α) :=
    phiI_primary (ladderGauss.primary_star hprim) hcs
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hα hpr hp0 2 a ha
  rw [star_mono, phiI_mono hu hc hcs, phiI_mono (unit_star hu) hcs (by rwa [star_star]),
    star_star, e1, e2]
  interval_cases j
  · exact ⟨g1 w24 w24_rel (star α), g1 w24 w24_rel α, by rw [hs]; ring, by rw [hP]; ring,
      by simp, by simp⟩
  · exact absurd (by rw [← hα]; ring) (hna u hu)
  · exact ⟨g1 w24 w24_rel α, g1 w24 w24_rel (star α), hs, hP, by simp, by simp⟩

omit hp in
theorem primary_neg_p (h4 : p % 4 = 3) : ladderGauss.Primary (-(p : ℤ[i])) := by
  rw [ladderGauss_primary]
  unfold Primary
  simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast, neg_zero]
  constructor <;> omega

/-- `p ≡ 3 (4)`, `aā = p²`: `φ_i(a) = g₁(−p) = −χ₁₂(p)p`. -/
theorem gauss_inert (h5 : 5 ≤ p) (h4 : p % 4 = 3) {a : ℤ[i]}
    (ha : a * star a = (p : ℤ[i]) ^ 2) : phiI a = -((chi12 p : ℂ) * p) := by
  have hpr : Prime (p : ℤ[i]) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
  obtain ⟨δ, rfl, hδ⟩ := LadderRing.inert_norm hpr 1 a (by rw [mul_one]; exact ha)
  have hn : ladderGauss.nrm (-(p : ℤ[i])) = (p : ℤ) ^ 2 :=
    ladderGauss.nrm_eq (by rw [star_neg, star_natCast]; push_cast; ring)
  have hcp : IsCoprime (ladderGauss.nrm (-(p : ℤ[i]))) 6 := by
    rw [hn]; exact (isCoprime_p h5).pow_left
  have hδ' : (-δ) * star (-δ) = 1 := by rw [star_neg]; linear_combination hδ
  rw [show (p : ℤ[i]) ^ 1 * δ = (-δ) * (-(p : ℤ[i])) by ring, phiI_unit_mul hδ' hcp,
    phiI_primary (primary_neg_p h4) hcp, (coeffA_inert_data w24 w24_rel p h5 h4).2, neg_neg]

/-- `p ≡ 1 (3)`, `bb̄ = p`: `{φ_ρ(b), φ_ρ(b̄)}` are the roots of `X² − b_p X + χ₋₃(p)p²`. -/
theorem eis_split (h5 : 5 ≤ p) (h3 : p % 3 = 1) {b : Zω} (hb : b * star b = (p : Zω)) :
    coeffB w24 w24_rel p = phiR b + phiR (star b) ∧
      (chiM3 p : ℂ) * p ^ 2 = phiR b * phiR (star b) := by
  obtain ⟨β, hβ, -, hs, hP⟩ := coeffB_split_data w24 w24_rel p h5 h3
  have hnβ : ladderRho.nrm β = p := ladderRho.nrm_eq (by rw [hβ, Int.cast_natCast])
  have hpr : Prime β :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnβ)
  have hp0 : (p : Zω) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : IsCoprime (ladderRho.nrm β) 6 := by rw [hnβ]; exact isCoprime_p h5
  have hcs : IsCoprime (ladderRho.nrm (star β)) 6 := by rwa [rnrm_star]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hβ hpr hp0 1 b (by rw [pow_one]; exact hb)
  rw [star_mono, phiR_mono hu hc hcs, phiR_mono (unit_star hu) hcs (by rwa [star_star]),
    star_star, hs, hP]
  interval_cases j <;> simp only [Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] <;>
    constructor <;> first | trivial | ring

/-- `p ≡ 1 (3)`, `bb̄ = p²`, `b` not `p` times a unit. -/
theorem eis_split_sq (h5 : 5 ≤ p) (h3 : p % 3 = 1) {b : Zω}
    (hb : b * star b = (p : Zω) ^ 2) (hnb : ∀ u : Zω, u * star u = 1 → b ≠ u * p) :
    ∃ u₁ u₂ : ℂ, coeffB w24 w24_rel p = u₁ + u₂ ∧ (chiM3 p : ℂ) * p ^ 2 = u₁ * u₂ ∧
      phiR b = u₁ ^ 2 ∧ phiR (star b) = u₂ ^ 2 := by
  obtain ⟨β, hβ, -, hs, hP⟩ := coeffB_split_data w24 w24_rel p h5 h3
  have hnβ : ladderRho.nrm β = p := ladderRho.nrm_eq (by rw [hβ, Int.cast_natCast])
  have hpr : Prime β :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnβ)
  have hp0 : (p : Zω) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc : IsCoprime (ladderRho.nrm β) 6 := by rw [hnβ]; exact isCoprime_p h5
  have hcs : IsCoprime (ladderRho.nrm (star β)) 6 := by rwa [rnrm_star]
  obtain ⟨j, hj, u, hu, rfl⟩ := LadderRing.split_norm hβ hpr hp0 2 b hb
  rw [star_mono, phiR_mono hu hc hcs, phiR_mono (unit_star hu) hcs (by rwa [star_star]),
    star_star]
  interval_cases j
  · exact ⟨g2 w24 w24_rel (star β), g2 w24 w24_rel β, by rw [hs]; ring, by rw [hP]; ring,
      by simp, by simp⟩
  · exact absurd (by rw [← hβ]; ring) (hnb u hu)
  · exact ⟨g2 w24 w24_rel β, g2 w24 w24_rel (star β), hs, hP, by simp, by simp⟩

/-- `p ≡ 2 (3)`, `bb̄ = p²`: `φ_ρ(b) = g₂(−p) = −χ₋₃(p)p²`. -/
theorem eis_inert (h5 : 5 ≤ p) (h3 : p % 3 = 2) {b : Zω}
    (hb : b * star b = (p : Zω) ^ 2) : phiR b = -((chiM3 p : ℂ) * p ^ 2) := by
  have hpr := prime_natCast_of_mod_three p h3
  obtain ⟨δ, rfl, hδ⟩ := LadderRing.inert_norm hpr 1 b (by rw [mul_one]; exact hb)
  have hn : ladderRho.nrm (-(p : Zω)) = (p : ℤ) ^ 2 :=
    ladderRho.nrm_eq (by rw [star_neg, star_natCast]; push_cast; ring)
  have hcp : IsCoprime (ladderRho.nrm (-(p : Zω))) 6 := by
    rw [hn]; exact (isCoprime_p h5).pow_left
  have hδ' : (-δ) * star (-δ) = 1 := by rw [star_neg]; linear_combination hδ
  have := phiR_mono hδ' hcp hcp 1 0
  rw [pow_one, pow_zero, mul_one, pow_one, pow_zero, mul_one] at this
  rw [show (p : Zω) ^ 1 * δ = (-δ) * (-(p : Zω)) by ring, this,
    (coeffB_inert_data w24 w24_rel p h5 h3).2, neg_neg]

/-! ### `ℤ[i]` and `ℤ[ω]` inside `ℤ[ζ₁₂]` -/

/-- `ℤ[i] → ℤ[ζ₁₂]`, `i ↦ ζ³`. -/
noncomputable def giHom : ℤ[i] →+* 𝓞 Kz :=
  Zsqrtd.lift ⟨ζ ^ 3, by rw [← pow_add, zeta_six]; simp⟩

theorem giHom_toGI (v : ℤ × ℤ) : giHom (toGI v) = embI v := by
  simp [giHom, toGI, embI]

/-- `ℤ[ω] → ℤ[ζ₁₂]`, `ω ↦ ζ⁴`. -/
noncomputable def zwHom : Zω →+* 𝓞 Kz :=
  (QuadraticAlgebra.lift ⟨ζ ^ 4, by
    show ζ ^ 4 * ζ ^ 4 = (-1 : ℤ) • (1 : 𝓞 Kz) + (-1 : ℤ) • ζ ^ 4
    simp only [neg_smul, one_smul]
    linear_combination (ζ ^ 4 + ζ ^ 2 + 1) * zeta_rel⟩ : Zω →ₐ[ℤ] 𝓞 Kz).toRingHom

theorem zwHom_toZw (v : ℤ × ℤ) : zwHom (toZw v) = embRho v := by
  simp [zwHom, toZw, embRho, zsmul_eq_mul]

theorem isUnit_of_star {R : Type*} [CommRing R] [StarRing R] (g : R →+* 𝓞 Kz) {u : R}
    (hu : u * star u = 1) : IsUnit (g u) :=
  have h : g u * g (star u) = 1 := by rw [← map_mul, hu, map_one]
  ⟨⟨g u, g (star u), h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem false_of_unit_mul_mem_sq (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) {x : 𝓞 Kz} (hx : IsUnit x) (h : x * (p : 𝓞 Kz) ∈ Q ^ 2) : False := by
  obtain ⟨v, rfl⟩ := hx
  have hp2 : (p : 𝓞 Kz) ∈ Q ^ 2 := by
    have := (Q ^ 2).mul_mem_left (↑v⁻¹) h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  exact not_sq_dvd_span h5 Q hpQ (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hp2))

/-- If `σ₅` fixes `𝔓 = (π)`, then `N₁π = ππ^{σ₅}` is not `p` times a unit: else `p ∈ 𝔓²`. -/
theorem not_assoc_I (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q)
    {c : Fin 4 → ℤ} (hc : coord c ∈ Q) (hc5 : coord (gal5 c) ∈ Q) :
    ∀ u : ℤ[i], u * star u = 1 → toGI (normI c) ≠ u * p := by
  intro u hu h
  apply false_of_unit_mul_mem_sq h5 Q hpQ (isUnit_of_star giHom hu)
  rw [← map_natCast giHom p, ← map_mul, ← h, giHom_toGI, ← coord_mul_gal5, sq]
  exact Ideal.mul_mem_mul hc hc5

theorem not_assoc_R (h5 : 5 ≤ p) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hpQ : (p : 𝓞 Kz) ∈ Q)
    {c : Fin 4 → ℤ} (hc : coord c ∈ Q) (hc7 : coord (gal7 c) ∈ Q) :
    ∀ u : Zω, u * star u = 1 → toZw (normRho c) ≠ u * p := by
  intro u hu h
  apply false_of_unit_mul_mem_sq h5 Q hpQ (isUnit_of_star zwHom hu)
  rw [← map_natCast zwHom p, ← map_mul, ← h, zwHom_toZw, ← coord_mul_gal7, sq]
  exact Ideal.mul_mem_mul hc hc7

/-! ### The conjugate primes -/

theorem orderOf_pos' (h5 : 5 ≤ p) : 0 < orderOf (p : ZMod 12) := by
  by_cases h : p % 12 = 1
  · rw [orderOf_one_mod h]; norm_num
  · rw [orderOf_ne_one_mod h5 h]; norm_num

theorem coord_dvd_normC (c : Fin 4 → ℤ) : coord c ∣ (normC c : 𝓞 Kz) :=
  ⟨coord (gal5 c) * (coord (gal7 c) * coord (gal11 c)), by rw [← coord_prod_gal]; ring⟩

omit hp in
theorem absNorm_span_coord_eq {d : Fin 4 → ℤ}
    (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) :
    absNorm (span {coord d}) = p ^ orderOf (p : ZMod 12) := by
  rw [absNorm_span_coord, hN, ← Nat.cast_pow, Int.toNat_natCast]

omit hp in
theorem mem_of_coord_mem {d : Fin 4 → ℤ} (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
    (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime] (hd : coord d ∈ Q) : (p : 𝓞 Kz) ∈ Q := by
  obtain ⟨r, hr⟩ := coord_dvd_normC d
  have h1 : (normC d : 𝓞 Kz) ∈ Q := hr ▸ Q.mul_mem_right r hd
  rw [hN, Int.cast_pow, Int.cast_natCast] at h1
  exact hQ.mem_of_pow_mem _ h1

/-- A prime containing a conjugate of norm `p^f` is its span. -/
theorem eq_span_of_coord_mem (h5 : 5 ≤ p) {d : Fin 4 → ℤ}
    (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hd : coord d ∈ Q) : Q = span {coord d} := by
  have hpQ := mem_of_coord_mem hN Q hd
  refine (eq_of_le_of_absNorm_eq ((span_singleton_le_iff_mem _).mpr hd) ?_ ?_).symm
  · rw [absNorm_span_coord_eq hN, absNorm_eq_of_mem h5 Q hpQ]
  · rw [absNorm_span_coord_eq hN]; exact pow_ne_zero _ hp.out.ne_zero

theorem isPrime_span_coord (h5 : 5 ≤ p) {d : Fin 4 → ℤ}
    (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) : (span {coord d}).IsPrime := by
  have hne : span {coord d} ≠ ⊤ := by
    intro h
    have h1 := congrArg absNorm h
    rw [absNorm_span_coord_eq hN, absNorm_top] at h1
    have : 1 < p ^ orderOf (p : ZMod 12) :=
      Nat.one_lt_pow (orderOf_pos' h5).ne' hp.out.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  rw [← eq_span_of_coord_mem h5 hN M (hle (mem_span_singleton_self _))]
  exact hM.isPrime

theorem span_coord_ne_bot {d : Fin 4 → ℤ} (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) :
    span {coord d} ≠ ⊥ := by
  intro h
  have h1 := congrArg absNorm h
  rw [absNorm_span_coord_eq hN, absNorm_bot] at h1
  exact pow_ne_zero _ hp.out.ne_zero h1

/-- The prime `(π)` as a point of the height-one spectrum. -/
noncomputable def mkH (h5 : 5 ≤ p) {d : Fin 4 → ℤ}
    (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 Kz) :=
  ⟨span {coord d}, isPrime_span_coord h5 hN, span_coord_ne_bot hN⟩

/-- **Every prime above `p` is a conjugate of `(π)`.** -/
theorem conj_cover (h5 : 5 ≤ p) {c : Fin 4 → ℤ}
    (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12)) (Q : Ideal (𝓞 Kz)) [hQ : Q.IsPrime]
    (hpQ : (p : 𝓞 Kz) ∈ Q) :
    Q = span {coord c} ∨ Q = span {coord (gal5 c)} ∨ Q = span {coord (gal7 c)} ∨
      Q = span {coord (gal11 c)} := by
  have h1 : (normC c : 𝓞 Kz) ∈ Q := by
    rw [hN, Int.cast_pow, Int.cast_natCast]; exact Q.pow_mem_of_mem hpQ _ (orderOf_pos' h5)
  rw [← coord_prod_gal] at h1
  rcases hQ.mem_or_mem h1 with h | h
  · rcases hQ.mem_or_mem h with h | h
    · exact Or.inl (eq_span_of_coord_mem h5 hN Q h)
    · exact Or.inr (Or.inl (eq_span_of_coord_mem h5 ((normC_gal5 c).trans hN) Q h))
  · rcases hQ.mem_or_mem h with h | h
    · exact Or.inr (Or.inr (Or.inl (eq_span_of_coord_mem h5 ((normC_gal7 c).trans hN) Q h)))
    · exact Or.inr (Or.inr (Or.inr (eq_span_of_coord_mem h5 ((normC_gal11 c).trans hN) Q h)))

/-- There is a prime `(π)` above `p`; its norm is `p^f`. -/
theorem exists_prime_coord (h5 : 5 ≤ p) :
    ∃ c : Fin 4 → ℤ, (p : 𝓞 Kz) ∈ span {coord c} ∧
      normC c = (p : ℤ) ^ orderOf (p : ZMod 12) := by
  have hne : span {(p : 𝓞 Kz)} ≠ ⊤ := by
    intro h
    have h1 := absNorm_span_natCast p
    rw [h, absNorm_top] at h1
    have : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.out.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨x, rfl⟩ := exists_span M
  have hpM : (p : 𝓞 Kz) ∈ span {x} := hle (mem_span_singleton_self _)
  refine ⟨coords x, by rwa [coord_coords], ?_⟩
  have h1 := absNorm_eq_of_mem h5 (span {x}) (hQ := hM.isPrime) hpM
  rw [← coord_coords x, absNorm_span_coord] at h1
  have h2 := Int.toNat_of_nonneg (normC_nonneg (coords x))
  rw [h1] at h2
  rw [← h2]; push_cast; rfl

/-- The product of the four conjugate primes. -/
theorem prod_spans (c : Fin 4 → ℤ) :
    span {coord c} * span {coord (gal5 c)} * (span {coord (gal7 c)} * span {coord (gal11 c)}) =
      span {(normC c : 𝓞 Kz)} := by
  simp only [span_singleton_mul_span_singleton, coord_prod_gal]

/-! ### Values of `ψ` at the conjugates -/

theorem psiHom_span_coord {d : Fin 4 → ℤ} (h : IsCoprime (normC d) 6) :
    psiHom (span {coord d}) = phiI (toGI (normI d)) * phiR (toZw (normRho d)) := by
  have e1 : n1 (coord d) = toGI (normI d) := by rw [n1, coords_coord]
  have e2 : n2 (coord d) = toZw (normRho d) := by rw [n2, coords_coord]
  rw [psiHom_span, psiElt, coords_coord, if_pos h, e1, e2]

theorem toGI_star (v : ℤ × ℤ) : toGI (v.1, -v.2) = star (toGI v) := by
  ext <;> simp [toGI]

theorem toZw_conjRho (v : ℤ × ℤ) : toZw (conjRho v) = star (toZw v) := by
  ext <;> simp only [toZw, conjRho] <;> qs <;> ring

theorem toGI_mul_star (c : Fin 4 → ℤ) :
    toGI (normI c) * star (toGI (normI c)) = ((normC c : ℤ) : ℤ[i]) := by
  rw [mul_star_eq]; rfl

theorem toZw_mul_star (c : Fin 4 → ℤ) :
    toZw (normRho c) * star (toZw (normRho c)) = ((normC c : ℤ) : Zω) := by
  rw [mul_star_eqE]
  congr 1
  simp only [nrmE, toZw, normC, normI, normRho]
  ring

/-! ### The Satake polynomial as a power series -/

open PowerSeries in
/-- `S_p(X) = 1 − e₁X + e₂X² − e₃X³ + e₄X⁴`, the reciprocal of the local factor of `L_RS`. -/
noncomputable def satakePS (p : ℕ) : PowerSeries ℂ :=
  1 - C (e₁ (coeffA w24 w24_rel p) (coeffB w24 w24_rel p)) * X +
    C (e₂ (coeffA w24 w24_rel p) ((chi12 p : ℂ) * p) (coeffB w24 w24_rel p)
      ((chiM3 p : ℂ) * p ^ 2)) * X ^ 2 -
    C (e₃ (coeffA w24 w24_rel p) ((chi12 p : ℂ) * p) (coeffB w24 w24_rel p)
      ((chiM3 p : ℂ) * p ^ 2)) * X ^ 3 +
    C (e₄ ((chi12 p : ℂ) * p) ((chiM3 p : ℂ) * p ^ 2)) * X ^ 4

open PowerSeries in
omit hp in
theorem satakePS_C (p : ℕ) :
    satakePS p = 1 - e₁ (C (coeffA w24 w24_rel p)) (C (coeffB w24 w24_rel p)) * X +
      e₂ (C (coeffA w24 w24_rel p)) (C ((chi12 p : ℂ) * p)) (C (coeffB w24 w24_rel p))
        (C ((chiM3 p : ℂ) * p ^ 2)) * X ^ 2 -
      e₃ (C (coeffA w24 w24_rel p)) (C ((chi12 p : ℂ) * p)) (C (coeffB w24 w24_rel p))
        (C ((chiM3 p : ℂ) * p ^ 2)) * X ^ 3 +
      e₄ (C ((chi12 p : ℂ) * p)) (C ((chiM3 p : ℂ) * p ^ 2)) * X ^ 4 := by
  simp only [satakePS, e₁, e₂, e₃, e₄, map_mul, map_sub, map_add, map_pow, map_ofNat]

open PowerSeries in
theorem satakePS_split_split {x₁ x₂ u₁ u₂ : ℂ} (hs : coeffA w24 w24_rel p = x₁ + x₂)
    (hP : (chi12 p : ℂ) * p = x₁ * x₂) (hσ : coeffB w24 w24_rel p = u₁ + u₂)
    (hQ : (chiM3 p : ℂ) * p ^ 2 = u₁ * u₂) :
    satakePS p = (1 - C (x₁ * u₁) * X ^ 1) * (1 - C (x₁ * u₂) * X ^ 1) *
      (1 - C (x₂ * u₁) * X ^ 1) * (1 - C (x₂ * u₂) * X ^ 1) := by
  rw [satakePS_C, satake_eq_prod (x₁ := C x₁) (x₂ := C x₂) (u₁ := C u₁) (u₂ := C u₂) X
    (by rw [hs, map_add]) (by rw [hP, map_mul]) (by rw [hσ, map_add]) (by rw [hQ, map_mul])]
  simp only [map_mul, pow_one]

open PowerSeries in
theorem satakePS_split_inert {x₁ x₂ G : ℂ} (hs : coeffA w24 w24_rel p = x₁ + x₂)
    (hP : (chi12 p : ℂ) * p = x₁ * x₂) (hσ : coeffB w24 w24_rel p = 0)
    (hQ : (chiM3 p : ℂ) * p ^ 2 = -G) :
    satakePS p = (1 - C (x₁ ^ 2 * G) * X ^ 2) * (1 - C (x₂ ^ 2 * G) * X ^ 2) := by
  rw [satakePS_C, satake_split_inert (x₁ := C x₁) (x₂ := C x₂) (G := C G) X
    (by rw [hs, map_add]) (by rw [hP, map_mul]) (by rw [hσ, map_zero]) (by rw [hQ, map_neg])]
  simp only [map_mul, map_pow]

open PowerSeries in
theorem satakePS_inert_split {F u₁ u₂ : ℂ} (hs : coeffA w24 w24_rel p = 0)
    (hP : (chi12 p : ℂ) * p = -F) (hσ : coeffB w24 w24_rel p = u₁ + u₂)
    (hQ : (chiM3 p : ℂ) * p ^ 2 = u₁ * u₂) :
    satakePS p = (1 - C (F * u₁ ^ 2) * X ^ 2) * (1 - C (F * u₂ ^ 2) * X ^ 2) := by
  rw [satakePS_C, satake_inert_split (F := C F) (u₁ := C u₁) (u₂ := C u₂) X
    (by rw [hs, map_zero]) (by rw [hP, map_neg]) (by rw [hσ, map_add]) (by rw [hQ, map_mul])]
  simp only [map_mul, map_pow]

open PowerSeries in
theorem satakePS_inert_inert {F G : ℂ} (hs : coeffA w24 w24_rel p = 0)
    (hP : (chi12 p : ℂ) * p = -F) (hσ : coeffB w24 w24_rel p = 0)
    (hQ : (chiM3 p : ℂ) * p ^ 2 = -G) :
    satakePS p = (1 - C (F * G) * X ^ 2) * (1 - C (F * G) * X ^ 2) := by
  rw [satakePS_C, satake_inert_inert (F := C F) (G := C G) X
    (by rw [hs, map_zero]) (by rw [hP, map_neg]) (by rw [hσ, map_zero]) (by rw [hQ, map_neg])]
  simp only [map_mul, sq]

/-! ### The local identity `∏_{𝔓 ∣ p} (1 − ψ(𝔓) X^f) = S_p(X)` -/

theorem mkH_asIdeal (h5 : 5 ≤ p) {d : Fin 4 → ℤ}
    (hN : normC d = (p : ℤ) ^ orderOf (p : ZMod 12)) : (mkH h5 hN).asIdeal = span {coord d} :=
  rfl

/-- The statement of the local identity at `p`. -/
def LocalIdentity (p : ℕ) : Prop :=
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)),
    (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz), (p : 𝓞 Kz) ∈ P.asIdeal → P ∈ S) ∧
    ∃ f : ℕ, f ≠ 0 ∧ (∀ P ∈ S, absNorm P.asIdeal = p ^ f) ∧
      ∏ P ∈ S, (1 - PowerSeries.C (psiHom P.asIdeal) * PowerSeries.X ^ f) = satakePS p

theorem finish_two (h5 : 5 ≤ p) (hf : orderOf (p : ZMod 12) = 2) {d e : Fin 4 → ℤ}
    (hNd : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hNe : normC e = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hcov : ∀ Q : Ideal (𝓞 Kz), Q.IsPrime → (p : 𝓞 Kz) ∈ Q →
      Q = span {coord d} ∨ Q = span {coord e})
    (hde : span {coord d} ≠ span {coord e})
    (hval : (1 - PowerSeries.C (psiHom (span {coord d})) * PowerSeries.X ^ 2) *
      (1 - PowerSeries.C (psiHom (span {coord e})) * PowerSeries.X ^ 2) = satakePS p) :
    LocalIdentity p := by
  classical
  have hne : mkH h5 hNd ≠ mkH h5 hNe := fun h ↦ hde (congrArg (·.asIdeal) h)
  refine ⟨{mkH h5 hNd, mkH h5 hNe}, fun P hP ↦ ?_, 2, two_ne_zero, fun P hP ↦ ?_, ?_⟩
  · rcases hcov P.asIdeal P.isPrime hP with h | h
    · exact Finset.mem_insert.mpr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hNd).asIdeal from h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (IsDedekindDomain.HeightOneSpectrum.ext (show P.asIdeal = (mkH h5 hNe).asIdeal from h))))
  · rcases Finset.mem_insert.mp hP with rfl | hP
    · rw [← hf]; exact absNorm_span_coord_eq hNd
    · rw [Finset.mem_singleton.mp hP, ← hf]; exact absNorm_span_coord_eq hNe
  · rw [Finset.prod_pair hne, mkH_asIdeal, mkH_asIdeal]; exact hval

theorem finish_four (h5 : 5 ≤ p) (hf : orderOf (p : ZMod 12) = 1) {c : Fin 4 → ℤ}
    (hN : normC c = (p : ℤ) ^ orderOf (p : ZMod 12))
    (hval : (1 - PowerSeries.C (psiHom (span {coord c})) * PowerSeries.X ^ 1) *
      (1 - PowerSeries.C (psiHom (span {coord (gal5 c)})) * PowerSeries.X ^ 1) *
      (1 - PowerSeries.C (psiHom (span {coord (gal7 c)})) * PowerSeries.X ^ 1) *
      (1 - PowerSeries.C (psiHom (span {coord (gal11 c)})) * PowerSeries.X ^ 1) = satakePS p) :
    LocalIdentity p := by
  classical
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hprod := prod_spans c
  rw [hN, hf, pow_one, Int.cast_natCast] at hprod
  have key : ∀ {d e : Fin 4 → ℤ} (hNd : normC d = (p : ℤ) ^ orderOf (p : ZMod 12))
      (hNe : normC e = (p : ℤ) ^ orderOf (p : ZMod 12)),
      span {coord d} * span {coord e} ∣ span {(p : 𝓞 Kz)} → mkH h5 hNd ≠ mkH h5 hNe := by
    intro d e hNd hNe hdvd h
    have he : span {coord d} = span {coord e} := congrArg (·.asIdeal) h
    rw [← he] at hdvd
    have := isPrime_span_coord h5 hNd
    exact not_sq_dvd_span h5 _ (mem_of_coord_mem hNd _ (mem_span_singleton_self _))
      (by rwa [sq])
  set I1 := span {coord c}
  set I5 := span {coord (gal5 c)}
  set I7 := span {coord (gal7 c)}
  set I11 := span {coord (gal11 c)}
  have d15 : I1 * I5 ∣ span {(p : 𝓞 Kz)} := ⟨I7 * I11, by rw [← hprod]⟩
  have d17 : I1 * I7 ∣ span {(p : 𝓞 Kz)} := ⟨I5 * I11, by rw [← hprod]; ring⟩
  have d111 : I1 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I5 * I7, by rw [← hprod]; ring⟩
  have d57 : I5 * I7 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I11, by rw [← hprod]; ring⟩
  have d511 : I5 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I7, by rw [← hprod]; ring⟩
  have d711 : I7 * I11 ∣ span {(p : 𝓞 Kz)} := ⟨I1 * I5, by rw [← hprod]; ring⟩
  refine ⟨{mkH h5 hN, mkH h5 hN5, mkH h5 hN7, mkH h5 hN11}, fun P hP ↦ ?_, 1, one_ne_zero,
    fun P hP ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases conj_cover h5 hN P.asIdeal hP with h | h | h | h
    · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN).asIdeal from h))
    · exact Or.inr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN5).asIdeal from h)))
    · exact Or.inr (Or.inr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN7).asIdeal from h))))
    · exact Or.inr (Or.inr (Or.inr (IsDedekindDomain.HeightOneSpectrum.ext
        (show P.asIdeal = (mkH h5 hN11).asIdeal from h))))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [← hf]
    rcases hP with rfl | rfl | rfl | rfl
    · exact absNorm_span_coord_eq hN
    · exact absNorm_span_coord_eq hN5
    · exact absNorm_span_coord_eq hN7
    · exact absNorm_span_coord_eq hN11
  · rw [Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨key hN hN5 d15, key hN hN7 d17, key hN hN11 d111⟩),
      Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨key hN5 hN7 d57, key hN5 hN11 d511⟩),
      Finset.prod_pair (key hN7 hN11 d711), mkH_asIdeal, mkH_asIdeal, mkH_asIdeal, mkH_asIdeal,
      ← hval]
    ring

/-- **The local identity**: for `p ≥ 5`, `∏_{𝔓 ∣ p} (1 − ψ(𝔓) X^{f}) = S_p(X)`, the Satake
polynomial of `f₁ ⊗ f₂`, case by case in `p mod 12`. -/
theorem localIdentity (h5 : 5 ≤ p) : LocalIdentity p := by
  obtain ⟨c, hpc, hN⟩ := exists_prime_coord h5
  have hN5 := (normC_gal5 c).trans hN
  have hN7 := (normC_gal7 c).trans hN
  have hN11 := (normC_gal11 c).trans hN
  have hco : IsCoprime ((p : ℤ) ^ orderOf (p : ZMod 12)) 6 := (isCoprime_p h5).pow_left
  have v1 : psiHom (span {coord c}) = phiI (toGI (normI c)) * phiR (toZw (normRho c)) :=
    psiHom_span_coord (hN ▸ hco)
  have v5 : psiHom (span {coord (gal5 c)}) =
      phiI (toGI (normI c)) * phiR (star (toZw (normRho c))) := by
    rw [psiHom_span_coord (hN5 ▸ hco), normI_gal5, normRho_gal5, toZw_conjRho]
  have v7 : psiHom (span {coord (gal7 c)}) =
      phiI (star (toGI (normI c))) * phiR (toZw (normRho c)) := by
    rw [psiHom_span_coord (hN7 ▸ hco), normI_gal7, toGI_star, normRho_gal7]
  have v11 : psiHom (span {coord (gal11 c)}) =
      phiI (star (toGI (normI c))) * phiR (star (toZw (normRho c))) := by
    rw [psiHom_span_coord (hN11 ▸ hco), normI_gal11, toGI_star, normRho_gal11, toZw_conjRho]
  have ha : toGI (normI c) * star (toGI (normI c)) = (p : ℤ[i]) ^ orderOf (p : ZMod 12) := by
    rw [toGI_mul_star, hN]; push_cast; ring
  have hb : toZw (normRho c) * star (toZw (normRho c)) = (p : Zω) ^ orderOf (p : ZMod 12) := by
    rw [toZw_mul_star, hN]; push_cast; ring
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := three_ne_of_five_le hp.out h5
  have hprod := prod_spans c
  by_cases h1 : p % 12 = 1
  · have hf := orderOf_one_mod h1
    rw [hf, pow_one] at ha hb
    obtain ⟨hs, hP⟩ := gauss_split h5 (by omega) ha
    obtain ⟨hσ, hQ⟩ := eis_split h5 (by omega) hb
    refine finish_four h5 hf hN ?_
    rw [v1, v5, v7, v11, satakePS_split_split hs hP hσ hQ]
  have hf := orderOf_ne_one_mod h5 h1
  rw [hf] at ha hb
  have hq : p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hq with hq | hq | hq
  · -- `p ≡ 5 (12)`: `σ₅` is Frobenius, the primes are `(π)` and `(σ₇π)`.
    have e5 : span {coord c} = span {coord (gal5 c)} :=
      eq_span_of_coord_mem h5 hN5 _ (frob_mem5 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN7
    have hp7 := mem_of_coord_mem hN7 _ (mem_span_singleton_self (coord (gal7 c)))
    have e11 : span {coord (gal7 c)} = span {coord (gal11 c)} := by
      have := frob_mem5 hq _ hp7 (mem_span_singleton_self (coord (gal7 c)))
      rw [gal5_gal7] at this
      exact eq_span_of_coord_mem h5 hN11 _ this
    refine finish_two h5 hf hN hN7 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inl (h.trans e5.symm)
      · exact Or.inr h
      · exact Or.inr (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e5, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hσ0 := (coeffB_inert_data w24 w24_rel p h5 (by omega)).1
      have hG := eis_inert h5 (by omega) hb
      obtain ⟨x₁, x₂, hs, hP, hx₁, hx₂⟩ := gauss_split_sq h5 (by omega) ha
        (not_assoc_I h5 _ hpc hcc (by rw [e5]; exact mem_span_singleton_self _))
      rw [v1, v7, satakePS_split_inert (G := phiR (toZw (normRho c))) hs hP hσ0
        (by rw [hG, neg_neg]), hx₁, hx₂]
  · -- `p ≡ 7 (12)`: `σ₇` is Frobenius, the primes are `(π)` and `(σ₅π)`.
    have e7 : span {coord c} = span {coord (gal7 c)} :=
      eq_span_of_coord_mem h5 hN7 _ (frob_mem7 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN5
    have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
    have e11 : span {coord (gal5 c)} = span {coord (gal11 c)} := by
      have := frob_mem7 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
      rw [gal7_gal5] at this
      exact eq_span_of_coord_mem h5 hN11 _ this
    refine finish_two h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (h.trans e7.symm)
      · exact Or.inr (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e7, ← e11, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hs0 := (coeffA_inert_data w24 w24_rel p h5 (by omega)).1
      have hF := gauss_inert h5 (by omega) ha
      obtain ⟨u₁, u₂, hσ, hQ, hu₁, hu₂⟩ := eis_split_sq h5 (by omega) hb
        (not_assoc_R h5 _ hpc hcc (by rw [e7]; exact mem_span_singleton_self _))
      rw [v1, v5, satakePS_inert_split (F := phiI (toGI (normI c))) hs0 (by rw [hF, neg_neg])
        hσ hQ, hu₁, hu₂]
  · -- `p ≡ 11 (12)`: `σ₁₁` is Frobenius, the primes are `(π)` and `(σ₅π)`.
    have e11 : span {coord c} = span {coord (gal11 c)} :=
      eq_span_of_coord_mem h5 hN11 _ (frob_mem11 hq _ hpc hcc)
    have := isPrime_span_coord h5 hN5
    have hp5 := mem_of_coord_mem hN5 _ (mem_span_singleton_self (coord (gal5 c)))
    have e7 : span {coord (gal5 c)} = span {coord (gal7 c)} := by
      have := frob_mem11 hq _ hp5 (mem_span_singleton_self (coord (gal5 c)))
      rw [gal11_gal5] at this
      exact eq_span_of_coord_mem h5 hN7 _ this
    refine finish_two h5 hf hN hN5 (fun Q hQ hpQ ↦ ?_) (fun h ↦ ?_) ?_
    · rcases conj_cover h5 hN Q hpQ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (h.trans e7.symm)
      · exact Or.inl (h.trans e11.symm)
    · apply span_sq_ne_pow_four h5 _ hpc
      rw [← e11, ← e7, ← h, hN, hf, Int.cast_pow, Int.cast_natCast, ← span_singleton_pow] at hprod
      exact hprod.symm.trans (by ring)
    · have hs0 := (coeffA_inert_data w24 w24_rel p h5 (by omega)).1
      have hσ0 := (coeffB_inert_data w24 w24_rel p h5 (by omega)).1
      have hF := gauss_inert h5 (by omega) ha
      have hG := eis_inert h5 (by omega) hb
      have hG' := eis_inert h5 (by omega) (b := star (toZw (normRho c)))
        (by rw [star_star, mul_comm]; exact hb)
      rw [v1, v5, hG', ← hG, satakePS_inert_inert (F := phiI (toGI (normI c)))
        (G := phiR (toZw (normRho c))) hs0 (by rw [hF, neg_neg]) hσ0 (by rw [hG, neg_neg])]

end TauTrack.PsiRankinSelberg.PsiPrimes
