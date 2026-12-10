module

public import TauTrack.CMCurves.CubicCount
public import TauCeti.NumberTheory.JacobiSum.Cubic

/-!
# Gauss's theorem for `y² + y = x³`: `4q = a_q² + 27d²`

For a finite field with `q ≡ 1 (mod 3)` elements, the trace of Frobenius `a_q` of `y² + y = x³`
satisfies

**`4q = a_q² + 27d²` for an integer `d`, and `a_q ≡ 2 (mod 3)`** (`gauss27`).

For a prime `p ≡ 1 (mod 3)` these two conditions determine `a_p` (`gauss27_unique`). So the
`L`-function of the curve is written down from the primes alone, with no modular form: `a_p = 0` for
`p ≡ 2 (mod 3)` (`frobeniusTrace_curve27_of_not_dvd`), and for `p ≡ 1 (mod 3)` it is the integer
`a ≡ 2 (mod 3)` with `4p − a²` equal to `27` times a square.

The proof: `a_q = −(J + J̄)` with `J = J(χ, χ)` the Jacobi sum of a cubic character
(`CMCurves/CubicCount.lean`). Taking `χ` with values in the Eisenstein integers `ℤ[ω]`, `J = m + nω` with
`m² − mn + n² = J·J̄ = q` (Mathlib) and `J ≡ −1 (mod 3)` (TauCeti's
`three_dvd_jacobiSum_add_one`), so `3 ∣ m + 1` and `3 ∣ n`. Then `4q = (2m − n)² + 3n²`.

In the language of the ladder: `J` is the value at the prime above `p` of the Hecke character of
`ℚ(ω)` attached to the curve, and `a_p = −(J + J̄)` is the `p`-th coefficient of its `L`-function.

S54 strand C, stage 3(b) at level 27 (the unpublished plan of S54).
-/

@[expose] public section

open Finset

namespace TauTrack.CMCurves

/-- The cube root of unity `ω = (−1 + √−3)/2`. -/
noncomputable def eisω : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem eisω_sq_add : eisω ^ 2 + eisω + 1 = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [eisω, pow_two]
    nlinarith
  · simp [eisω, pow_two]
    ring

theorem eisω_pow_three : eisω ^ 3 = 1 := by
  linear_combination (eisω - 1) * eisω_sq_add

theorem conj_eisω : (starRingEnd ℂ) eisω = -1 - eisω := by
  apply Complex.ext
  · norm_num [eisω]
  · norm_num [eisω]

theorem eisω_im_ne_zero : eisω.im ≠ 0 := by
  simp [eisω]

/-- `1` and `ω` are independent over `ℤ`. -/
theorem eis_ext {a b : ℤ} (h : (a : ℂ) + b * eisω = 0) : a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
    add_zero, zero_add, Complex.zero_im] at him
  have hb : b = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact_mod_cast h
    · exact absurd h eisω_im_ne_zero
  refine ⟨?_, hb⟩
  rw [hb] at h
  simpa using h

/-- The Eisenstein integers `ℤ[ω] = {m + nω}` as a subring of `ℂ`. -/
noncomputable def eisSubring : Subring ℂ where
  carrier := {z | ∃ m n : ℤ, z = m + n * eisω}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m' - n * n', m * n' + n * m' - n * n', ?_⟩
    push_cast
    linear_combination (n * n' : ℂ) * eisω_sq_add
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

theorem isPrimitiveRoot_eisω : IsPrimitiveRoot eisω 3 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) eisω_pow_three fun l hl0 hl3 h ↦ ?_
  interval_cases l
  · have := congrArg Complex.im h
    simp [eisω] at this
  · have h2 : eisω ^ 2 = -1 - eisω := by linear_combination eisω_sq_add
    rw [h2] at h
    have := congrArg Complex.im h
    simp [eisω] at this

/-- `ω` as an element of `ℤ[ω]`. -/
noncomputable def eisζ : eisSubring := ⟨eisω, 0, 1, by simp⟩

theorem isPrimitiveRoot_eisζ : IsPrimitiveRoot eisζ 3 :=
  IsPrimitiveRoot.of_map_of_injective (f := eisSubring.subtype) isPrimitiveRoot_eisω
    Subtype.val_injective

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The Jacobi sum in coordinates.** If `q ≡ 1 (mod 3)` there are integers `m`, `n` with
`a_q = −(2m − n)`, `q = m² − mn + n²`, `3 ∣ m + 1` and `3 ∣ n`: the Jacobi sum is `m + nω`. -/
theorem exists_jacobi27 (h : 3 ∣ Fintype.card F - 1) :
    ∃ m n : ℤ, (curve27 F).frobeniusTrace = -(2 * m - n) ∧
      (Fintype.card F : ℤ) = m ^ 2 - m * n + n ^ 2 ∧ (3 : ℤ) ∣ m + 1 ∧ (3 : ℤ) ∣ n := by
  obtain ⟨ψ, hψ⟩ := MulChar.exists_mulChar_orderOf F h isPrimitiveRoot_eisζ
  set χ : MulChar F ℂ := ψ.ringHomComp eisSubring.subtype with hχ_def
  have hψ1 : ψ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hψ; norm_num at hψ
  have hχ1 : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Subtype.val_injective).mpr hψ1
  have hχ3 : χ ^ 3 = 1 := by
    have hψ3 : ψ ^ 3 = 1 := hψ ▸ pow_orderOf_eq_one ψ
    rw [hχ_def, MulChar.ringHomComp_pow, hψ3, MulChar.ringHomComp_one]
  have hχ : orderOf χ = 3 := orderOf_eq_prime hχ3 hχ1
  obtain ⟨m, n, hJ⟩ := (jacobiSum ψ ψ).2
  have hJχ : jacobiSum χ χ = m + n * eisω := by
    rw [hχ_def, jacobiSum_ringHomComp]
    exact hJ
  refine ⟨m, n, ?_, ?_, ?_⟩
  · -- the trace
    have ht := frobeniusTrace_curve27_of_orderOf hχ
    rw [hJχ] at ht
    simp only [map_add, map_mul, map_intCast, conj_eisω] at ht
    have : (((curve27 F).frobeniusTrace : ℤ) : ℂ) = ((-(2 * m - n) : ℤ) : ℂ) := by
      rw [ht]; push_cast; ring
    exact_mod_cast this
  · -- the norm
    have hχχ : χ * χ ≠ 1 := fun h2 ↦ by
      have := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2 : χ ^ 2 = 1)
      rw [hχ] at this
      norm_num at this
    have hchar : ringChar ℂ ≠ ringChar F := by
      rw [ringChar.eq_zero]
      exact (CharP.ringChar_ne_zero_of_finite F).symm
    have hn := jacobiSum_mul_jacobiSum_inv hchar hχ1 hχ1 hχχ
    rw [jacobiSum_inv_eq_conj, hJχ] at hn
    simp only [map_add, map_mul, map_intCast, conj_eisω] at hn
    have : (((Fintype.card F : ℕ) : ℤ) : ℂ) = ((m ^ 2 - m * n + n ^ 2 : ℤ) : ℂ) := by
      push_cast
      rw [← hn]
      linear_combination (-(n ^ 2 : ℂ)) * eisω_sq_add
    exact_mod_cast this
  · -- `J ≡ −1 (mod 3)`
    obtain ⟨c, hc⟩ := TauCeti.three_dvd_jacobiSum_add_one hψ
    obtain ⟨m', n', hc'⟩ := c.2
    have hc2 := congrArg (Subtype.val : eisSubring → ℂ) hc
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hc2
    rw [hJ, hc'] at hc2
    have h3 : ((3 : eisSubring) : ℂ) = 3 := rfl
    rw [h3] at hc2
    have hz : (((m + 1 - 3 * m' : ℤ)) : ℂ) + ((n - 3 * n' : ℤ) : ℂ) * eisω = 0 := by
      push_cast
      linear_combination hc2
    obtain ⟨e1, e2⟩ := eis_ext hz
    exact ⟨⟨m', by linarith⟩, ⟨n', by linarith⟩⟩

/-- **Gauss's theorem for `y² + y = x³`.** If `q ≡ 1 (mod 3)`, the trace of Frobenius `a_q`
satisfies `4q = a_q² + 27d²` for an integer `d`, and `a_q ≡ 2 (mod 3)`. -/
theorem gauss27 (h : 3 ∣ Fintype.card F - 1) :
    ∃ d : ℤ, 4 * (Fintype.card F : ℤ) = (curve27 F).frobeniusTrace ^ 2 + 27 * d ^ 2 ∧
      (3 : ℤ) ∣ (curve27 F).frobeniusTrace - 2 := by
  obtain ⟨m, n, ha, hq, ⟨m', hm⟩, ⟨d, hd⟩⟩ := exists_jacobi27 h
  refine ⟨d, ?_, ⟨-2 * m' + d, ?_⟩⟩
  · rw [ha, hq, hd]; ring
  · rw [ha, hd]; linarith

/-- If `p` divides `ad′ − a′d`, the two representations of `4p` agree. -/
theorem gauss27_unique_aux {p : ℕ} (hp : p.Prime) {a d a' d' : ℤ}
    (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (h' : 4 * (p : ℤ) = a' ^ 2 + 27 * d' ^ 2)
    (ha : (3 : ℤ) ∣ a - 2) (ha' : (3 : ℤ) ∣ a' - 2) (hdvd : (p : ℤ) ∣ a * d' - a' * d) :
    a = a' := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨k, hk⟩ := hdvd
  have hid : 16 * (p : ℤ) ^ 2 = (a * a' + 27 * d * d') ^ 2 + 27 * (a * d' - a' * d) ^ 2 := by
    have : (4 * (p : ℤ)) * (4 * p) = (a ^ 2 + 27 * d ^ 2) * (a' ^ 2 + 27 * d' ^ 2) := by
      rw [← h, ← h']
    linear_combination this
  have hk0 : k = 0 := by
    by_contra hne
    have hk1 : 1 ≤ k ^ 2 := by
      have := sq_nonneg k
      have : k ^ 2 ≠ 0 := pow_ne_zero 2 hne
      omega
    rw [hk] at hid
    nlinarith [sq_nonneg (a * a' + 27 * d * d'), mul_pos hp0 hp0]
  rw [hk0, mul_zero] at hk
  have hs : (a * a' + 27 * d * d') ^ 2 = (4 * (p : ℤ)) ^ 2 := by
    rw [hk] at hid; linear_combination -hid
  have hmul : a * (a * a' + 27 * d * d') = 4 * p * a' := by
    have e : a * d' = a' * d := by linarith
    linear_combination (27 * d) * e + a' * h.symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hs | hs
  · rw [hs] at hmul
    have : (4 * (p : ℤ)) * (a - a') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · linarith
  · rw [hs] at hmul
    have : (4 * (p : ℤ)) * (a + a') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := ha'
      omega

/-- **The two conditions determine the trace.** For a prime `p`, an integer `a ≡ 2 (mod 3)` with
`4p = a² + 27d²` is unique. -/
theorem gauss27_unique {p : ℕ} (hp : p.Prime) {a d a' d' : ℤ}
    (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (h' : 4 * (p : ℤ) = a' ^ 2 + 27 * d' ^ 2)
    (ha : (3 : ℤ) ∣ a - 2) (ha' : (3 : ℤ) ∣ a' - 2) : a = a' := by
  have hprod : (a * d' - a' * d) * (a * d' + a' * d) = (p : ℤ) * (4 * (d' ^ 2 - d ^ 2)) := by
    linear_combination (d' ^ 2) * h.symm - (d ^ 2) * h'.symm
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd (Dvd.intro _ hprod.symm) with hd | hd
  · exact gauss27_unique_aux hp h h' ha ha' hd
  · refine gauss27_unique_aux hp h (d' := -d') (by rw [h']; ring) ha ha' ?_
    have : a * -d' - a' * d = -(a * d' + a' * d) := by ring
    rw [this]
    exact (dvd_neg).mpr hd

/-- **The trace at a prime `p ≡ 1 (mod 3)`**, characterised: `a_p` is the integer `a ≡ 2 (mod 3)`
for which `4p − a²` is `27` times a square. -/
theorem frobeniusTrace_curve27_eq {p : ℕ} [Fact p.Prime] (h : 3 ∣ p - 1) {a d : ℤ}
    (had : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (ha : (3 : ℤ) ∣ a - 2) :
    (curve27 (ZMod p)).frobeniusTrace = a := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨d', h', ha'⟩ := gauss27 (F := ZMod p) (by rw [hcard]; exact h)
  rw [hcard] at h'
  exact gauss27_unique (Fact.out : p.Prime) h' had ha' ha

/-- `a₇ = −1`: `28 = 1 + 27`. -/
theorem frobeniusTrace_curve27_seven :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (curve27 (ZMod 7)).frobeniusTrace = -1 :=
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  frobeniusTrace_curve27_eq (p := 7) (by decide) (d := 1) (by norm_num) (by decide)

/-- `a₁₃ = 5`: `52 = 25 + 27`. -/
theorem frobeniusTrace_curve27_thirteen :
    haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
    (curve27 (ZMod 13)).frobeniusTrace = 5 :=
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  frobeniusTrace_curve27_eq (p := 13) (by decide) (d := 1) (by norm_num) (by decide)

/-- `a₁₉ = −7`: `76 = 49 + 27`. -/
theorem frobeniusTrace_curve27_nineteen :
    haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
    (curve27 (ZMod 19)).frobeniusTrace = -7 :=
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  frobeniusTrace_curve27_eq (p := 19) (by decide) (d := 1) (by norm_num) (by decide)

end TauTrack.CMCurves
