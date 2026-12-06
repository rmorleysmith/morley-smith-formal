module

public import TauTrack.HeckeCharacters.PrincipalIdealDomain
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The Hecke character of `ℚ(i)` behind `η(4z)⁶`

On Gaussian integers `α = a + bi` put

  `ψ(α) = λ(α) α²`,   `λ(α) = 1` if `a` is odd and `b` even, `−1` if `a` is even and `b` odd,
  `λ(α) = 0` if `a ≡ b (mod 2)`.

`λ` is the character of `(ℤ[i]/2)ˣ = {1, i}` with `λ(i) = −1`, extended by zero, so `ψ` is
trivial on the units `±1, ±i` and `ψ(α) = α²` for `α ≡ 1 (mod 2)`.

* `psiGauss`: **`ψ` as a Hecke character of modulus `(2)` and infinity type `z²`**
  (`HeckeCharacterPID ℤ[i] toComplex (2) 2`).
* `psiGauss_star`: `ψ(ᾱ) = conj ψ(α)`; `psiGauss_add_star`: **`ψ(π) + ψ(π̄) = 2(a² − b²)`** for
  `π = a + bi`, `a` odd, `b` even.
* `psiGauss_intCast_of_odd`: `ψ(n) = n²` for odd `n ∈ ℤ`; `psiGauss_mul_star`: **`ψ(α)ψ(ᾱ) = N(α)²`**
  for `α` prime to `2`.
* `psiCoeff n = (1/4) ∑_{N α = n} ψ(α)`: the `n`-th coefficient of `L(ψ, s)` (four units per
  ideal); `psiCoeff_eq_zero`: **it vanishes unless `n ≡ 1 (mod 4)`**, in particular at every
  inert prime `p ≡ 3 (mod 4)` and at `2`.

`scripts/numerics/hecke_psi_eta4.py` asserts `∑ psiCoeff n qⁿ = η(4z)⁶ = q ∏ (1 − q^{4n})⁶`
coefficient by coefficient for `n ≤ 8000`, hence `a_p = ψ(π) + ψ(π̄)` at split primes. Since 29 Nov
2026 this is a theorem for every `n`: `TauTrack.GaussianSurface.psiCoeff_eq_coeff_eta16` (`GaussianSurface/HeckeBridge.lean`). The level is
`|d_K| N(2) = 16` and the weight `2 + 1 = 3`.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open GaussianInt Complex
open scoped ComplexConjugate

local notation "ℤ[i]" => GaussianInt

namespace TauTrack.HeckeCharacters

/-! ## The sign `λ` -/

/-- The sign table on `(ℤ/2)²`: `λ(1, 0) = 1`, `λ(0, 1) = −1`, `0` otherwise. -/
def signTable (a b : ZMod 2) : ℤ :=
  if a = 1 ∧ b = 0 then 1 else if a = 0 ∧ b = 1 then -1 else 0

theorem signTable_mul : ∀ a b c d : ZMod 2,
    signTable (a * c - b * d) (a * d + b * c) = signTable a b * signTable c d := by decide

theorem signTable_ne_zero : ∀ a b : ZMod 2, signTable a b ≠ 0 → a * a + b * b = 1 := by decide

theorem signTable_eq_zero_of_sq_add_sq : ∀ a b : ZMod 2, a ^ 2 + b ^ 2 = 0 → signTable a b = 0 := by
  decide

theorem sq_add_sq_ne_three : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide

/-- `λ(a + bi)`, a character of `(ℤ[i]/2)ˣ` extended by `0`. -/
def gaussSign (z : ℤ[i]) : ℤ := signTable z.re z.im

theorem gaussSign_mul (z w : ℤ[i]) : gaussSign (z * w) = gaussSign z * gaussSign w := by
  have h := signTable_mul z.re z.im w.re w.im
  unfold gaussSign
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  convert h using 2 <;> push_cast <;> ring

theorem gaussSign_star (z : ℤ[i]) : gaussSign (star z) = gaussSign z := by
  unfold gaussSign
  rw [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg, ZMod.neg_eq_self_mod_two]

theorem gaussSign_of_sub_one_mem {α : ℤ[i]} (h : α - 1 ∈ Ideal.span {(2 : ℤ[i])}) :
    gaussSign α = 1 := by
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp h
  have hre : α.re = 2 * β.re + 1 := by
    have := congrArg Zsqrtd.re hβ
    simp at this
    linarith
  have him : α.im = 2 * β.im := by
    have := congrArg Zsqrtd.im hβ
    simp at this
    linarith
  have h2 : (2 : ZMod 2) = 0 := by decide
  unfold gaussSign
  rw [hre, him]
  push_cast
  rw [h2]
  simp [signTable]

/-- If `λ(α) ≠ 0` then `α` is prime to `2`: `N(α) = a² + b²` is odd. -/
theorem isCoprime_of_gaussSign_ne_zero {α : ℤ[i]} (h : gaussSign α ≠ 0) :
    IsCoprime (Ideal.span {α}) (Ideal.span {(2 : ℤ[i])}) := by
  rw [Ideal.isCoprime_span_singleton_iff]
  have hodd : ((α.norm : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
    rw [Zsqrtd.norm_def, Int.cast_one]
    push_cast
    convert signTable_ne_zero _ _ h using 1
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hodd
  refine ⟨star α, (k : ℤ[i]), ?_⟩
  rw [mul_comm (star α), ← Zsqrtd.norm_eq_mul_conj]
  have e : α.norm = 1 - 2 * k := by push_cast at hk; linarith
  rw [e]
  push_cast
  ring

/-! ## The character `ψ` -/

/-- `ψ(α) = λ(α) α²`. -/
noncomputable def psiGaussFun (z : ℤ[i]) : ℂ := (gaussSign z : ℂ) * (z : ℂ) ^ 2

theorem psiGaussFun_mul (z w : ℤ[i]) : psiGaussFun (z * w) = psiGaussFun z * psiGaussFun w := by
  simp only [psiGaussFun, gaussSign_mul, toComplex_mul]
  push_cast
  ring

@[simp] private theorem zmod2_neg_one : (-1 : ZMod 2) = 1 := by decide

theorem psiGaussFun_of_norm_eq_one {z : ℤ[i]} (h : z.norm = 1) : psiGaussFun z = 1 := by
  obtain ⟨a, b⟩ := z
  rw [Zsqrtd.norm_def] at h
  simp only at h
  have ha1 : -1 ≤ a := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a - 1)]
  have hb1 : -1 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b + 1)]
  have hb2 : b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b - 1)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;>
    simp [psiGaussFun, gaussSign, signTable, toComplex_def', sq]

/-- **`ψ` is a Hecke character of `ℚ(i)` of modulus `(2)` and infinity type `z²`.** -/
noncomputable def psiGauss : HeckeCharacterPID ℤ[i] toComplex (Ideal.span {2}) 2 where
  toFun := psiGaussFun
  map_mul' := psiGaussFun_mul
  map_unit' u :=
    psiGaussFun_of_norm_eq_one ((Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit)
  map_one_mod' α h := by
    rw [psiGaussFun, gaussSign_of_sub_one_mem h, Int.cast_one, one_mul]
  map_not_coprime' α h := by
    rw [psiGaussFun]
    by_cases h0 : gaussSign α = 0
    · rw [h0, Int.cast_zero, zero_mul]
    · exact absurd (isCoprime_of_gaussSign_ne_zero h0) h

theorem psiGauss_apply (z : ℤ[i]) : psiGauss z = (gaussSign z : ℂ) * (z : ℂ) ^ 2 := rfl

/-- `ψ(ᾱ) = conj ψ(α)`. -/
theorem psiGauss_star (z : ℤ[i]) : psiGauss (star z) = conj (psiGauss z) := by
  rw [psiGauss_apply, psiGauss_apply, gaussSign_star, toComplex_star]
  simp

/-- **`ψ(π) + ψ(π̄) = 2(a² − b²)`** for `π = a + bi` with `a` odd and `b` even; this is `a_p` of
`η(4z)⁶` at the split prime `p = a² + b²`. -/
theorem psiGauss_add_star {a b : ℤ} (ha : Odd a) (hb : Even b) :
    psiGauss ⟨a, b⟩ + psiGauss (star ⟨a, b⟩) = 2 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
  have hs : gaussSign ⟨a, b⟩ = 1 := by
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    have h2 : (2 : ZMod 2) = 0 := by decide
    unfold gaussSign
    push_cast
    rw [h2, ← two_mul, h2]
    simp [signTable]
  rw [psiGauss_star, psiGauss_apply, hs, toComplex_def']
  apply Complex.ext <;> simp [sq] <;> ring

/-- **`ψ(n) = n²` for odd integers `n`** (`n ≡ 1 (mod 2)` in `ℤ[i]`). -/
theorem psiGauss_intCast_of_odd {n : ℤ} (hn : Odd n) : psiGauss (n : ℤ[i]) = (n : ℂ) ^ 2 := by
  obtain ⟨m, rfl⟩ := hn
  have hmem : (((2 * m + 1 : ℤ)) : ℤ[i]) - 1 ∈ Ideal.span {(2 : ℤ[i])} :=
    Ideal.mem_span_singleton'.mpr ⟨(m : ℤ[i]), by push_cast; ring⟩
  rw [psiGauss.map_one_mod hmem, map_intCast]

/-- An element prime to `2` has odd norm. -/
theorem odd_norm_of_gaussSign_ne_zero {α : ℤ[i]} (h : gaussSign α ≠ 0) : Odd α.norm := by
  have hodd : ((α.norm : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
    rw [Zsqrtd.norm_def, Int.cast_one]
    push_cast
    convert signTable_ne_zero _ _ h using 1
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hodd
  exact ⟨-k, by push_cast at hk; linarith⟩

/-- **`ψ(α) ψ(ᾱ) = N(α)²`** for `α` prime to `2`: `ψψ̄ = N²` on ideals prime to `2`. -/
theorem psiGauss_mul_star {α : ℤ[i]} (h : gaussSign α ≠ 0) :
    psiGauss α * psiGauss (star α) = ((α.norm : ℤ) : ℂ) ^ 2 := by
  rw [← HeckeCharacterPID.map_mul, ← Zsqrtd.norm_eq_mul_conj,
    psiGauss_intCast_of_odd (odd_norm_of_gaussSign_ne_zero h)]

/-! ## The coefficients of `L(ψ, s)` -/

/-- The pairs `(a, b) ∈ ℤ²` with `a² + b² = n` (all have `|a|, |b| ≤ n`). -/
def normPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 = n

/-- **The `n`-th coefficient of `L(ψ, s)`**: `(1/4) ∑_{N α = n} ψ(α)`, one term per ideal. -/
noncomputable def psiCoeff (n : ℕ) : ℂ := (1 / 4) * ∑ p ∈ normPairs n, psiGauss ⟨p.1, p.2⟩

/-- **`psiCoeff n = 0` unless `n ≡ 1 (mod 4)`**: for even `n` every term has `λ = 0`, and
`a² + b² ≢ 3 (mod 4)`. In particular `a_p = 0` at every inert prime. -/
theorem psiCoeff_eq_zero {n : ℕ} (hn : n % 4 ≠ 1) : psiCoeff n = 0 := by
  unfold psiCoeff
  rw [Finset.sum_eq_zero, mul_zero]
  intro p hp
  simp only [normPairs, Finset.mem_filter] at hp
  rcases Nat.even_or_odd n with he | ho
  · have h2 : (p.1 : ZMod 2) ^ 2 + (p.2 : ZMod 2) ^ 2 = 0 := by
      have := congrArg (fun x : ℤ ↦ (x : ZMod 2)) hp.2
      push_cast at this
      rw [this]
      exact ZMod.natCast_eq_zero_iff_even.mpr he
    rw [psiGauss_apply]
    have hs : gaussSign ⟨p.1, p.2⟩ = 0 := signTable_eq_zero_of_sq_add_sq _ _ h2
    rw [hs, Int.cast_zero, zero_mul]
  · exfalso
    have h3 : n % 4 = 3 := by
      obtain ⟨k, rfl⟩ := ho
      omega
    have := congrArg (fun x : ℤ ↦ (x : ZMod 4)) hp.2
    push_cast at this
    rw [← ZMod.natCast_mod, h3] at this
    exact sq_add_sq_ne_three _ _ this

end TauTrack.HeckeCharacters
