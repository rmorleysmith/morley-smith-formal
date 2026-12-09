module

public import TauTrack.CMCurves.QuarticCount
public import TauCeti.NumberTheory.JacobiSum.Quartic
public import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gauss's theorem for `y² = x³ − x`, and the Frobenius form of the fourth Hodge class

For a finite field with `q ≡ 1 (mod 4)` elements the trace of Frobenius of `E_i : y² = x³ − x` is

**`a_q = −2m` with `q = m² + 4k²` and `m ≡ 2k − 1 (mod 4)`** (`gauss32`),

and for a prime `p ≡ 1 (mod 4)` these conditions determine `a_p` (`frobeniusTrace_curve32_eq`). For
`q ≡ 3 (mod 4)`, `a_q = 0` (TauCeti). So the `L`-function of `E_i` is written down from the primes
alone, with no modular form.

The proof: `a_q = −(J + J̄)` with `J = χ(−1)J(χ, χ)` for a quartic character `χ`
(`CMCurves/QuarticCount.lean`). With values in the Gaussian integers, `J = m + ni` has norm `q` (Mathlib)
and `J ≡ −1 (mod (1 + i)³)` (TauCeti's `one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one`).

**The Hodge rung** (`kunnethTrace_split`, `kunnethTrace_inert`). The trace of Frobenius on
`H²(E_i × E_i)` is `2q + a_q²` (Künneth). With `π = −J`:
* `q ≡ 1 (mod 4)`: `2q + a_q² = 4q + (π² + π̄²)`. Four classes of weight `q`: the Hodge classes
  `E × 0`, `0 × E`, `Δ` and `Γ_i` of S43, all four seen by Frobenius.
* `q ≡ 3 (mod 4)`: `2q + a_q² = 3q − q`. Three classes with eigenvalue `q` and one with `−q`: the
  graph `Γ_i` of the complex multiplication is not defined over `𝔽_q`, and Frobenius sends its
  class to that of `Γ_{−i}`.
That is the local form of `L(H²(E_i × E_i), s) = ζ(s − 1)²·ζ_{ℚ(i)}(s − 1)·L(ψ², s)`: the fourth
Hodge class enters through the Dedekind zeta function of `ℚ(i)`.

S54 strand C, stages 3(b) and 6 at level 32 (the unpublished plan of S54).
-/

@[expose] public section

open Finset

namespace TauTrack.CMCurves

/-- `1` and `i` are independent over `ℤ`. -/
theorem gauss_ext {a b : ℤ} (h : (a : ℂ) + b * Complex.I = 0) : a = 0 ∧ b = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- The Gaussian integers `ℤ[i] = {m + ni}` as a subring of `ℂ`. -/
noncomputable def gaussSubring : Subring ℂ where
  carrier := {z | ∃ m n : ℤ, z = m + n * Complex.I}
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * m' - n * n', m * n' + n * m', ?_⟩
    push_cast
    linear_combination (n * n' : ℂ) * Complex.I_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

/-- `i` as an element of `ℤ[i]`. -/
noncomputable def gaussι : gaussSubring := ⟨Complex.I, 0, 1, by simp⟩

theorem isPrimitiveRoot_gaussι : IsPrimitiveRoot gaussι 4 :=
  IsPrimitiveRoot.of_map_of_injective (f := gaussSubring.subtype) Complex.isPrimitiveRoot_I
    Subtype.val_injective

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Gauss's theorem for `y² = x³ − x`.** If `q ≡ 1 (mod 4)` there are integers `m`, `k` with
`a_q = −2m`, `q = m² + 4k²` and `m ≡ 2k − 1 (mod 4)`: the Jacobi sum is `m + 2ki`. -/
theorem gauss32 (h : 4 ∣ Fintype.card F - 1) :
    ∃ m k : ℤ, (curve32 F).frobeniusTrace = -(2 * m) ∧
      (Fintype.card F : ℤ) = m ^ 2 + 4 * k ^ 2 ∧ (4 : ℤ) ∣ m + 1 - 2 * k := by
  obtain ⟨ψ, hψ⟩ := MulChar.exists_mulChar_orderOf F h isPrimitiveRoot_gaussι
  set χ : MulChar F ℂ := ψ.ringHomComp gaussSubring.subtype with hχ_def
  have hψ4 : ψ ^ 4 = 1 := hψ ▸ pow_orderOf_eq_one ψ
  have hχ4 : χ ^ 4 = 1 := by
    rw [hχ_def, MulChar.ringHomComp_pow, hψ4, MulChar.ringHomComp_one]
  have hpow : ∀ j : ℕ, χ ^ j = 1 → ψ ^ j = 1 := fun j hj ↦ by
    rw [hχ_def, MulChar.ringHomComp_pow] at hj
    exact (MulChar.ringHomComp_eq_one_iff Subtype.val_injective).mp hj
  have hχ : orderOf χ = 4 := by
    refine (orderOf_eq_iff (by norm_num)).mpr ⟨hχ4, fun j hj4 hj0 hj ↦ ?_⟩
    have := orderOf_dvd_of_pow_eq_one (hpow j hj)
    rw [hψ] at this
    exact absurd (Nat.le_of_dvd hj0 this) (by omega)
  obtain ⟨m, n, hJ⟩ := (ψ (-1) * jacobiSum ψ ψ).2
  have hJχ : χ (-1) * jacobiSum χ χ = m + n * Complex.I := by
    rw [hχ_def, jacobiSum_ringHomComp, MulChar.ringHomComp_apply, ← map_mul]
    exact hJ
  -- the congruence
  obtain ⟨c, hc⟩ := TauCeti.one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one hψ4 h
    isPrimitiveRoot_gaussι
  obtain ⟨m', n', hc'⟩ := c.2
  have hc2 := congrArg (Subtype.val : gaussSubring → ℂ) hc
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, Subring.coe_pow] at hc2
  have hJ' : ((ψ (-1) : gaussSubring) : ℂ) * ((jacobiSum ψ ψ : gaussSubring) : ℂ) =
      m + n * Complex.I := by rw [← Subring.coe_mul]; exact hJ
  have hι : ((gaussι : gaussSubring) : ℂ) = Complex.I := rfl
  have h13 : (1 + Complex.I) ^ 3 = -2 + 2 * Complex.I := by
    linear_combination (3 + Complex.I) * Complex.I_sq
  rw [hJ', hc', hι, h13] at hc2
  have hz : (((m + 1 + 2 * m' + 2 * n' : ℤ)) : ℂ) + ((n - 2 * m' + 2 * n' : ℤ) : ℂ) * Complex.I
      = 0 := by
    push_cast
    linear_combination hc2 + (2 * (n' : ℂ)) * Complex.I_sq
  obtain ⟨e1, e2⟩ := gauss_ext hz
  refine ⟨m, m' - n', ?_, ?_, ⟨-m', by linarith⟩⟩
  · -- the trace
    have ht := frobeniusTrace_curve32_of_orderOf hχ
    rw [hJχ] at ht
    simp only [map_add, map_mul, map_intCast, Complex.conj_I] at ht
    have : (((curve32 F).frobeniusTrace : ℤ) : ℂ) = ((-(2 * m) : ℤ) : ℂ) := by
      rw [ht]; push_cast; ring
    exact_mod_cast this
  · -- the norm
    have hχ1 : χ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hχ; norm_num at hχ
    have hχ3 : χ * χ ^ 2 ≠ 1 := fun h3 ↦ by
      have := orderOf_dvd_of_pow_eq_one (by rw [pow_succ']; exact h3 : χ ^ 3 = 1)
      rw [hχ] at this
      norm_num at this
    have hchar : ringChar ℂ ≠ ringChar F := by
      rw [ringChar.eq_zero]
      exact (CharP.ringChar_ne_zero_of_finite F).symm
    have hn := jacobiSum_mul_jacobiSum_inv hchar hχ1 (sq_ne_one_of_orderOf_four hχ) hχ3
    rw [jacobiSum_inv_inv_eq_conj, jacobiSum_sq_eq hχ, hJχ] at hn
    simp only [map_add, map_mul, map_intCast, Complex.conj_I] at hn
    have : (((Fintype.card F : ℕ) : ℤ) : ℂ) = ((m ^ 2 + 4 * (m' - n') ^ 2 : ℤ) : ℂ) := by
      have hn2 : n = 2 * (m' - n') := by linarith
      push_cast
      rw [← hn, hn2]
      push_cast
      linear_combination (-4 * ((m' : ℂ) - n') ^ 2) * Complex.I_sq
    exact_mod_cast this

/-- If `p` divides `mk′ − m′k`, the two representations of `p` have `m′ = ±m`. -/
theorem gauss32_unique_aux {p : ℕ} (hp : p.Prime) {m k m' k' : ℤ}
    (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2) (h' : (p : ℤ) = m' ^ 2 + 4 * k' ^ 2)
    (hdvd : (p : ℤ) ∣ m * k' - m' * k) : m' = m ∨ m' = -m := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨t, ht⟩ := hdvd
  have hid : (p : ℤ) ^ 2 = (m * m' + 4 * k * k') ^ 2 + 4 * (m * k' - m' * k) ^ 2 := by
    have : (p : ℤ) * p = (m ^ 2 + 4 * k ^ 2) * (m' ^ 2 + 4 * k' ^ 2) := by rw [← h, ← h']
    linear_combination this
  have ht0 : t = 0 := by
    by_contra hne
    have ht1 : 1 ≤ t ^ 2 := by
      have := sq_nonneg t
      have : t ^ 2 ≠ 0 := pow_ne_zero 2 hne
      omega
    rw [ht] at hid
    nlinarith [sq_nonneg (m * m' + 4 * k * k'), mul_pos hp0 hp0]
  rw [ht0, mul_zero] at ht
  have hs : (m * m' + 4 * k * k') ^ 2 = (p : ℤ) ^ 2 := by
    rw [ht] at hid; linear_combination -hid
  have hmul : m * (m * m' + 4 * k * k') = p * m' := by
    have e : m * k' = m' * k := by linarith
    linear_combination (4 * k) * e + m' * h.symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hs | hs
  · rw [hs] at hmul
    left
    have : (p : ℤ) * (m - m') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  · rw [hs] at hmul
    right
    have : (p : ℤ) * (m + m') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega

/-- **The conditions determine `m`.** For a prime `p`, a representation `p = m² + 4k²` with
`m ≡ 2k − 1 (mod 4)` has a unique `m`. -/
theorem gauss32_unique {p : ℕ} (hp : p.Prime) {m k m' k' : ℤ}
    (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2) (h' : (p : ℤ) = m' ^ 2 + 4 * k' ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) (hm' : (4 : ℤ) ∣ m' + 1 - 2 * k') : m' = m := by
  have hprod : (m * k' - m' * k) * (m * k' + m' * k) = (p : ℤ) * (k' ^ 2 - k ^ 2) := by
    linear_combination (k' ^ 2) * h.symm - (k ^ 2) * h'.symm
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : m' = m ∨ m' = -m := by
    rcases hpz.dvd_or_dvd (Dvd.intro _ hprod.symm) with hd | hd
    · exact gauss32_unique_aux hp h h' hd
    · refine gauss32_unique_aux hp h (k' := -k') (by rw [h']; ring) ?_
      have : m * -k' - m' * k = -(m * k' + m' * k) := by ring
      rw [this]
      exact (dvd_neg).mpr hd
  rcases hpm with hpm | hpm
  · exact hpm
  · exfalso
    have hk : k' ^ 2 = k ^ 2 := by rw [hpm] at h'; nlinarith
    obtain ⟨u, hu⟩ := hm
    obtain ⟨v, hv⟩ := hm'
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hk with hk | hk <;> omega

/-- **The trace at a prime `p ≡ 1 (mod 4)`**, characterised: `a_p = −2m` for the representation
`p = m² + 4k²` with `m ≡ 2k − 1 (mod 4)`. -/
theorem frobeniusTrace_curve32_eq {p : ℕ} [Fact p.Prime] (h : 4 ∣ p - 1) {m k : ℤ}
    (hmk : (p : ℤ) = m ^ 2 + 4 * k ^ 2) (hm : (4 : ℤ) ∣ m + 1 - 2 * k) :
    (curve32 (ZMod p)).frobeniusTrace = -(2 * m) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨m', k', ha, h', hm'⟩ := gauss32 (F := ZMod p) (by rw [hcard]; exact h)
  rw [hcard] at h'
  rw [ha, gauss32_unique (Fact.out : p.Prime) hmk h' hm hm']

/-- `a₅ = −2`: `5 = 1 + 4`. -/
theorem frobeniusTrace_curve32_five :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (curve32 (ZMod 5)).frobeniusTrace = -2 :=
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  frobeniusTrace_curve32_eq (p := 5) (by decide) (m := 1) (k := 1) (by norm_num) (by decide)

/-- `a₁₃ = 6`: `13 = 9 + 4`. -/
theorem frobeniusTrace_curve32_thirteen :
    haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
    (curve32 (ZMod 13)).frobeniusTrace = 6 :=
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  (frobeniusTrace_curve32_eq (p := 13) (by decide) (m := -3) (k := 1) (by norm_num)
    (by decide)).trans (by norm_num)

/-- `a₁₇ = 2`: `17 = 1 + 16`. -/
theorem frobeniusTrace_curve32_seventeen :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (curve32 (ZMod 17)).frobeniusTrace = 2 :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  (frobeniusTrace_curve32_eq (p := 17) (by decide) (m := -1) (k := 2) (by norm_num)
    (by decide)).trans (by norm_num)

/-! ### The Hodge rung: Frobenius on `H²(E_i × E_i)` -/

/-- **Split case.** For `q ≡ 1 (mod 4)`, the Künneth trace `2q + a_q²` of Frobenius on
`H²(E_i × E_i)` is `4q + (π² + π̄²)` with `π = −(m + 2ki)`: four classes of weight `q`. -/
theorem kunnethTrace_split (h : 4 ∣ Fintype.card F - 1) :
    ∃ m k : ℤ, (Fintype.card F : ℤ) = m ^ 2 + 4 * k ^ 2 ∧
      2 * (Fintype.card F : ℤ) + (curve32 F).frobeniusTrace ^ 2 =
        4 * (Fintype.card F : ℤ) + 2 * (m ^ 2 - 4 * k ^ 2) ∧
      ((-(m + 2 * k * Complex.I)) ^ 2 + (starRingEnd ℂ) (-(m + 2 * k * Complex.I)) ^ 2 : ℂ) =
        ((2 * (m ^ 2 - 4 * k ^ 2) : ℤ) : ℂ) := by
  obtain ⟨m, k, ha, hq, -⟩ := gauss32 h
  refine ⟨m, k, hq, by rw [ha, hq]; ring, ?_⟩
  simp only [map_neg, map_add, map_mul, map_intCast, Complex.conj_I, map_ofNat]
  push_cast
  linear_combination (8 * (k : ℂ) ^ 2) * Complex.I_sq

omit [DecidableEq F] in
/-- **Inert case.** For `q ≡ 3 (mod 4)` (`−1` not a square), `2q + a_q² = 3q − q`: three classes
with eigenvalue `q` and one with eigenvalue `−q`. -/
theorem kunnethTrace_inert (h : ¬IsSquare (-1 : F)) :
    2 * (Fintype.card F : ℤ) + (curve32 F).frobeniusTrace ^ 2 =
      3 * (Fintype.card F : ℤ) - Fintype.card F := by
  have h0 : (curve32 F).frobeniusTrace = 0 :=
    WeierstrassCurve.frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero _ h
      (by simp [curve32, WeierstrassCurve.b₂]) (by simp [curve32, WeierstrassCurve.b₆])
  rw [h0]
  ring

end TauTrack.CMCurves
