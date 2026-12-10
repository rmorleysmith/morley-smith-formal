module

public import TauTrack.PsiRankinSelberg.HeckeLadder
public import TauTrack.PsiRankinSelberg.HeckeSplit
public import TauTrack.LatticeLadder.AtIMultiplicativeInstance
public import TauTrack.LatticeLadder.AtRhoMultiplicative
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# The coefficients of `f₁` and `f₂` as Hecke sequences

S69 stage 1(c) (`docs/S69-RANKIN-SELBERG-P.md`). The two factors of the Hecke character of `P`
(`PsiRankinSelberg/HeckeSplit.lean`) are the weights

* `g₁(α) = ω₁(α) ᾱ` on `ℤ[i]` (`g1`), with `ω₁` the character of order 8 of `(ℤ[i]/3)^× = 𝔽₉^×`,
  `ω₁((1 + i)^k) = ζ₈^k = w^{3k}`;
* `g₂(β) = ω₂(β) β²` on `ℤ[ω]` (`g2`), with `ω₂` the character of `(ℤ[ω]/2)^× = 𝔽₄^×`,
  `ω₂(ω) = ω`.

Both are monoid homomorphisms into any commutative ring `R` with `w⁸ − w⁴ + 1 = 0` (`i = w⁶`,
`ω = w⁸`). The coefficients of the theta series are the lattice sums of `PsiRankinSelberg/HeckeLadder.lean` over the
primary elements:
- `aₙ = coeffA n = Σ g₁(α)` over `α ≡ 1 mod (2 + 2i)` of norm `n`, the coefficients of
  `f₁ ∈ S₂(Γ₀(144), χ₁₂)`;
- `bₙ = coeffB n = Σ g₂(β)` over `β ≡ 1 mod 3` of norm `n`, the coefficients of
  `f₂ = η(2z)³η(6z)³` at `n` prime to `3`.

Since `g₁`, `g₂` are unit-invariant (`Phi1_mul_I`, `Phi2_mul_rho`), these are the sums over the ideals
of norm `n`. On primary elements `g₁ = Φ₁` and `g₂ = Φ₂` of `HeckeSplit` (`g1_eq_Phi1`, `g2_eq_Phi2`).

**Results.**
- `coeffA_mul`, `coeffB_mul`: multiplicative on coprime arguments.
- `coeffA_prime_pow`: for every prime `p ≥ 5`, `a_{pᵉ} = heckeSeq a_p (χ₁₂(p)p) e`. This holds for
  split `p ≡ 1 (4)` (Satake roots `g₁(π)`, `g₁(π̄)` with `g₁(π)g₁(π̄) = ω₁(p)p = χ₋₃(p)p`) and for
  inert `p ≡ 3 (4)` (`a_p = 0`, `a_{p²} = −g₁(−p) = −χ₋₃(p)p`). Here `ω₁(−1)·(−1) = 1`, so
  `g₁(−p) = g₁(p)`.
- `coeffB_prime_pow`: for every prime `p ≥ 5`, `b_{pᵉ} = heckeSeq b_p (χ₋₃(p)p²) e`.
- `rankin_local_P`: **the local Rankin–Selberg identity for `f₁ ⊗ f₂` at every prime `p ≥ 5`**,
  `(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) Σ a_{pᵏ}b_{pᵏ}Tᵏ = 1 − χ₋₄(p)p³T²`. This is `LocalRankin`'s
  `rankin_local` with `PQ = χ₁₂(p)χ₋₃(p)p³ = χ₋₄(p)p³`: the Euler factor of `L(2s − 3, χ₋₄)`.

At `2` and `3`, `a_{pᵉ} = 0` for `e ≥ 1` (the conductor of `Φ₁` is `(2 + 2i)·3`), so `D(s)` has no
Euler factor there. The sums `coeffB` miss `b_3 = −3`, because primary means `≡ 1 mod 3`; this does
not affect `D(s)`.
-/

@[expose] public section

open Finset

namespace TauTrack.PsiRankinSelberg.ThetaCoeffs

open TauTrack.LatticeLadder TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.PsiRankinSelberg.HeckeSplit TauTrack.PsiRankinSelberg.HeckeLadder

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

variable {R : Type*} [CommRing R]

theorem ite_of_not {c : Prop} [Decidable c] (h : ¬c) (a b : R) : (if c then a else b) = b := by
  simp [h]

/-! ### The Gaussian weight `g₁(α) = ω₁(α) ᾱ` -/

/-- `α mod 3` in `𝔽₉ = 𝔽₃[i]`. -/
def resI (α : ℤ[i]) : ZMod 3 × ZMod 3 := ((α.re : ZMod 3), (α.im : ZMod 3))

/-- Multiplication in `𝔽₃[i]`. -/
def mul9 (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem resI_mul (α β : ℤ[i]) : resI (α * β) = mul9 (resI α) (resI β) := by
  refine Prod.ext ?_ ?_ <;> simp only [resI, mul9, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> push_cast <;> ring

/-- `ω₁ = w^{3 log₉}` is a character of `𝔽₉^×`. -/
theorem log9_mul : ∀ x y : ZMod 3 × ZMod 3, x ≠ 0 → y ≠ 0 →
    mul9 x y ≠ 0 ∧ (3 * logF9 (mul9 x y)) % 24 = (3 * logF9 x + 3 * logF9 y) % 24 := by
  decide +kernel

theorem mul9_zero_left (y : ZMod 3 × ZMod 3) : mul9 0 y = 0 := by simp [mul9]

theorem mul9_zero_right (x : ZMod 3 × ZMod 3) : mul9 x 0 = 0 := by simp [mul9]

/-- `ᾱ` in `R`, with `i = w⁶`. -/
def conjI (w : R) (α : ℤ[i]) : R := (α.re : R) - α.im * w ^ 6

theorem conjI_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (α β : ℤ[i]) :
    conjI w (α * β) = conjI w α * conjI w β := by
  simp only [conjI, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination (-(α.im : R) * β.im) * w12 w hw

/-- `ω₁(α) = w^{3 log₉(α mod 3)}`, and `0` when `3 ∣ α`. -/
noncomputable def omega1 (w : R) (α : ℤ[i]) : R :=
  if resI α = 0 then 0 else w ^ (3 * logF9 (resI α))

theorem omega1_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (α β : ℤ[i]) :
    omega1 w (α * β) = omega1 w α * omega1 w β := by
  unfold omega1
  rw [resI_mul]
  by_cases hα : resI α = 0
  · simp [hα, mul9_zero_left]
  by_cases hβ : resI β = 0
  · simp [hβ, mul9_zero_right]
  obtain ⟨h0, he⟩ := log9_mul _ _ hα hβ
  simp only [h0, hα, hβ, ↓reduceIte, ← pow_add]
  exact w_pow_congr w hw he

theorem resI_one : resI (1 : ℤ[i]) = (1, 0) := by simp [resI]

/-- **The Gaussian weight** `g₁(α) = ω₁(α) ᾱ`, a monoid homomorphism `ℤ[i] → R`. -/
noncomputable def g1 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : ℤ[i] →* R where
  toFun α := omega1 w α * conjI w α
  map_one' := by
    have h : logF9 (1, 0) = 0 := by decide
    simp [omega1, conjI, resI_one, h]
  map_mul' α β := by
    show omega1 w (α * β) * conjI w (α * β) = omega1 w α * conjI w α * (omega1 w β * conjI w β)
    rw [omega1_mul w hw, conjI_mul w hw]
    ring

theorem g1_apply (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (α : ℤ[i]) :
    g1 w hw α = omega1 w α * conjI w α := rfl

/-! ### The Eisenstein weight `g₂(β) = ω₂(β) β²` -/

/-- `β mod 2` in `𝔽₄ = 𝔽₂[ω]`. -/
def resR (β : Zω) : ZMod 2 × ZMod 2 := ((β.re : ZMod 2), (β.im : ZMod 2))

/-- Multiplication in `𝔽₂[ω]`, `ω² = −1 − ω`. -/
def mul4 (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

theorem resR_mul (β γ : Zω) : resR (β * γ) = mul4 (resR β) (resR γ) := by
  refine Prod.ext ?_ ?_ <;> simp only [resR, mul4] <;> qs <;> push_cast <;> ring

theorem log4_mul : ∀ x y : ZMod 2 × ZMod 2, x ≠ 0 → y ≠ 0 →
    mul4 x y ≠ 0 ∧ (8 * logF4 (mul4 x y)) % 24 = (8 * logF4 x + 8 * logF4 y) % 24 := by
  decide +kernel

theorem mul4_zero_left (y : ZMod 2 × ZMod 2) : mul4 0 y = 0 := by simp [mul4]

theorem mul4_zero_right (x : ZMod 2 × ZMod 2) : mul4 x 0 = 0 := by simp [mul4]

/-- `β` in `R`, with `ω = w⁸`. -/
def embR (w : R) (β : Zω) : R := (β.re : R) + β.im * w ^ 8

theorem embR_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (β γ : Zω) :
    embR w (β * γ) = embR w β * embR w γ := by
  simp only [embR]
  qs
  push_cast
  linear_combination (-(β.im : R) * γ.im * (w ^ 8 + w ^ 4 + 1)) * hw

/-- `ω₂(β) = w^{8 log₄(β mod 2)}`, and `0` when `2 ∣ β`. -/
noncomputable def omega2 (w : R) (β : Zω) : R :=
  if resR β = 0 then 0 else w ^ (8 * logF4 (resR β))

theorem omega2_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (β γ : Zω) :
    omega2 w (β * γ) = omega2 w β * omega2 w γ := by
  unfold omega2
  rw [resR_mul]
  by_cases hβ : resR β = 0
  · simp [hβ, mul4_zero_left]
  by_cases hγ : resR γ = 0
  · simp [hγ, mul4_zero_right]
  obtain ⟨h0, he⟩ := log4_mul _ _ hβ hγ
  simp only [h0, hβ, hγ, ↓reduceIte, ← pow_add]
  exact w_pow_congr w hw he

theorem resR_one : resR (1 : Zω) = (1, 0) := by
  simp only [resR]
  qs
  simp

/-- **The Eisenstein weight** `g₂(β) = ω₂(β) β²`, a monoid homomorphism `ℤ[ω] → R`. -/
noncomputable def g2 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : Zω →* R where
  toFun β := omega2 w β * embR w β ^ 2
  map_one' := by
    have h : logF4 (1, 0) = 0 := by decide
    simp only [omega2, resR_one, h, embR]
    qs
    simp
  map_mul' β γ := by
    show omega2 w (β * γ) * embR w (β * γ) ^ 2 = omega2 w β * embR w β ^ 2 * (omega2 w γ * embR w γ ^ 2)
    rw [omega2_mul w hw, embR_mul w hw]
    ring

theorem g2_apply (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (β : Zω) :
    g2 w hw β = omega2 w β * embR w β ^ 2 := rfl

/-! ### Agreement with `Φ₁`, `Φ₂` of `HeckeSplit` -/

/-- On primary `α` prime to `3`, `g₁(α) = Φ₁(α)`. -/
theorem g1_eq_Phi1 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {α : ℤ[i]} (hα : ladderGauss.Primary α)
    (h3 : resI α ≠ 0) : g1 w hw α = Phi1 w (α.re, α.im) := by
  obtain ⟨p1, p2⟩ := (ladderGauss_primary α).mp hα
  have heven : ((α.im : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  rw [g1_apply, omega1, ite_of_not h3, Phi1, conjI]
  simp only [heven, ZMod.val_zero, mul_zero, zero_add]
  rfl

/-- On `β` prime to `2`, `g₂(β) = Φ₂(β)`. -/
theorem g2_eq_Phi2 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {β : Zω} (h2 : resR β ≠ 0) :
    g2 w hw β = Phi2 w (β.re, β.im) := by
  rw [g2_apply, omega2, ite_of_not h2, Phi2, embR]
  rfl

/-! ### The coefficients -/

/-- `aₙ`: the coefficients of the Gaussian theta series `f₁`. -/
noncomputable def coeffA (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (N : ℤ) : R :=
  cW ladderGauss (g1 w hw) N

/-- `bₙ`: the coefficients of the Eisenstein theta series `f₂ = η(2z)³η(6z)³`, `3 ∤ n`. -/
noncomputable def coeffB (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (N : ℤ) : R :=
  cW ladderRho (g2 w hw) N



theorem coeffA_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {M N : ℤ} (hM : 0 < M)
    (hcop : IsCoprime M N) : coeffA w hw (M * N) = coeffA w hw M * coeffA w hw N :=
  cW_mul ladderGauss _ hM hcop

theorem coeffB_mul (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {M N : ℤ} (hM : 0 < M)
    (hcop : IsCoprime M N) : coeffB w hw (M * N) = coeffB w hw M * coeffB w hw N :=
  cW_mul ladderRho _ hM hcop

/-! ### The characters `χ₋₃`, `χ₋₄`, `χ₁₂` on primes -/

/-- `χ₋₃(n) = (n/3)`. -/
def chiM3 (n : ℕ) : ℤ := [0, 1, -1].getD (n % 3) 0

/-- `χ₋₄(n)`. -/
def chiM4 (n : ℕ) : ℤ := [0, 1, 0, -1].getD (n % 4) 0

/-- `χ₁₂(n) = χ₋₃(n) χ₋₄(n)`. -/
def chi12 (n : ℕ) : ℤ := [0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1].getD (n % 12) 0

theorem chi12_mul_chiM3 (n : ℕ) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    chi12 n * chiM3 n = chiM4 n := by
  have h12 : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
  have e3 : n % 3 = n % 12 % 3 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  have e4 : n % 4 = n % 12 % 4 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  simp only [chi12, chiM3, chiM4]
  rw [e3, e4]
  rcases h12 with h | h | h | h <;> rw [h] <;> rfl

/-! ### Values at rational integers -/

theorem natCast_mod3 (p : ℕ) (h3 : p % 3 ≠ 0) :
    ((p : ℤ) : ZMod 3) = 1 ∧ chiM3 p = 1 ∨ ((p : ℤ) : ZMod 3) = 2 ∧ chiM3 p = -1 := by
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h
  · left
    refine ⟨?_, by simp [chiM3, h]⟩
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h, Nat.cast_one]
  · right
    refine ⟨?_, by simp [chiM3, h]⟩
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h]
    rfl

/-- `g₁(p) = χ₋₃(p) p`: on `ℤ`, `ω₁` is `χ₋₃`. -/
theorem g1_natCast (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) (h3 : p % 3 ≠ 0) :
    g1 w hw (p : ℤ[i]) = (chiM3 p : R) * p := by
  rw [g1_apply, omega1, conjI]
  have hre : (p : ℤ[i]).re = p := Zsqrtd.re_natCast p
  have him : (p : ℤ[i]).im = 0 := Zsqrtd.im_natCast p
  simp only [resI, hre, him, Int.cast_zero, mul_zero, Int.cast_natCast]
  rcases natCast_mod3 p h3 with ⟨h, hc⟩ | ⟨h, hc⟩
  · rw [Int.cast_natCast] at h
    rw [h, hc, ite_of_not (show _ ≠ _ by decide), show logF9 (1, 0) = 0 by decide]
    simp
  · rw [Int.cast_natCast] at h
    rw [h, hc, ite_of_not (show _ ≠ _ by decide), show logF9 (2, 0) = 4 by decide, show 3 * 4 = 12 by rfl,
      w12 w hw]
    simp

/-- `g₁(−1) = ω₁(−1)·(−1) = 1`. -/
theorem g1_neg_one (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : g1 w hw (-1) = 1 := by
  rw [g1_apply, omega1, conjI]
  have hr : resI (-1 : ℤ[i]) = (2, 0) := by
    simp only [resI, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one]
    rfl
  rw [hr, ite_of_not (show _ ≠ _ by decide), show logF9 (2, 0) = 4 by decide, show 3 * 4 = 12 by rfl, w12 w hw]
  simp

/-- `g₂(p) = p²` for odd `p`. -/
theorem g2_natCast (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) (h2 : p % 2 = 1) :
    g2 w hw (p : Zω) = (p : R) ^ 2 := by
  rw [g2_apply, omega2, embR]
  have hr : resR (p : Zω) = (1, 0) := by
    simp only [resR]
    qs
    refine Prod.ext ?_ rfl
    show ((p : ℤ) : ZMod 2) = 1
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h2, Nat.cast_one]
  rw [hr, ite_of_not (show _ ≠ _ by decide), show logF4 (1, 0) = 0 by decide]
  qs
  simp

theorem g2_neg_one (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : g2 w hw (-1) = 1 := by
  rw [g2_apply, omega2, embR]
  have hr : resR (-1 : Zω) = (1, 0) := by
    simp only [resR]
    qs
    rfl
  rw [hr, ite_of_not (show _ ≠ _ by decide), show logF4 (1, 0) = 0 by decide]
  qs
  simp

/-! ### `f₁` at the primes `p ≥ 5` -/

/-- **`f₁` at every prime `p ≥ 5`**: `a_{pᵉ} = heckeSeq a_p (χ₁₂(p) p) e`. -/
theorem coeffA_prime_pow (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (e : ℕ) :
    coeffA w hw ((p : ℤ) ^ e) = heckeSeq (coeffA w hw p) ((chi12 p : R) * p) e := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · -- split
    obtain ⟨m, k, -, h, hm⟩ := gauss32 (F := ZMod p) (by rw [ZMod.card]; omega)
    rw [ZMod.card] at h
    obtain ⟨hπ, hprim, hprime, hnd⟩ := split_setup hp.out h hm
    have hprim' := (ladderGauss_primary _).mpr hprim
    have H := fun e ↦ cW_split_hecke ladderGauss (g1 w hw) hπ hprim' hprime hnd e
    have hP : g1 w hw (toG (m, k)) * g1 w hw (star (toG (m, k))) = (chi12 p : R) * p := by
      rw [← map_mul, hπ, g1_natCast w hw p h3]
      have : chi12 p = chiM3 p := by
        have e3 : p % 3 = p % 12 % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
        have h12 : p % 12 = 1 ∨ p % 12 = 5 := by omega
        simp only [chi12, chiM3]
        rw [e3]
        rcases h12 with h | h <;> rw [h] <;> rfl
      rw [this]
    have h1 : coeffA w hw p = g1 w hw (toG (m, k)) + g1 w hw (star (toG (m, k))) := by
      have := H 1
      rw [pow_one] at this
      exact this
    unfold coeffA
    rw [H e, ← hP]
    unfold coeffA at h1
    rw [h1]
  · -- inert
    have hpr : Prime (p : ℤ[i]) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
    have hq : ladderGauss.Primary (-(p : ℤ[i])) := by
      rw [ladderGauss_primary]
      unfold Primary
      simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast, neg_zero]
      constructor <;> omega
    have hε : (-1 : ℤ[i]) * star (-1 : ℤ[i]) = 1 := by
      rw [star_neg, star_one]
      ring
    have H := fun e ↦ cW_inert_hecke ladderGauss (g1 w hw) hpr hq
      (by ring : -(p : ℤ[i]) = -1 * (p : ℤ[i])) hε e
    have hgq : -g1 w hw (-(p : ℤ[i])) = (chi12 p : R) * p := by
      rw [show -(p : ℤ[i]) = -1 * (p : ℤ[i]) by ring, map_mul, g1_neg_one, one_mul,
        g1_natCast w hw p h3]
      have : chi12 p = -chiM3 p := by
        have e3 : p % 3 = p % 12 % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
        have h12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
        simp only [chi12, chiM3]
        rw [e3]
        rcases h12 with h | h <;> rw [h] <;> rfl
      rw [this]
      push_cast
      ring
    have h1 : coeffA w hw p = 0 := by
      have := H 1
      rw [pow_one] at this
      exact this
    unfold coeffA
    rw [H e, hgq]
    unfold coeffA at h1
    rw [h1]

/-! ### `f₂` at the primes `p ≥ 5` -/

/-- **`f₂` at every prime `p ≥ 5`**: `b_{pᵉ} = heckeSeq b_p (χ₋₃(p) p²) e`. -/
theorem coeffB_prime_pow (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) (e : ℕ) :
    coeffB w hw ((p : ℤ) ^ e) = heckeSeq (coeffB w hw p) ((chiM3 p : R) * p ^ 2) e := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3' with h3' | h3'
  · -- split
    obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [ZMod.card]; omega)
    rw [ZMod.card] at hd
    set a := (curve27 (ZMod p)).frobeniusTrace with ha_def
    have hmem : ((a, d) : ℤ × ℤ) ∈ heckeFibre (p : ℤ) :=
      ⟨hd.symm, by
        show a % 3 = 2
        omega⟩
    obtain ⟨hfib, -⟩ := toE_mem hmem
    obtain ⟨hπ, hprim⟩ := ladderRho.mem_fib.mp hfib
    rw [Int.cast_natCast] at hπ
    have hd0 := (heckeFibre_prime hp.out hd ha).2
    have hnrm : ladderRho.nrm (toE (a, d)) = p :=
      ladderRho.nrm_eq (by rw [hπ]; norm_cast)
    have hprime : Prime (toE (a, d)) :=
      ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnrm)
    have hne : star (toE (a, d)) ≠ toE (a, d) := by
      intro h
      have := congrArg QuadraticAlgebra.im h
      qs at this
      change -(3 * d) = 3 * d at this
      exact hd0 (by omega)
    have hnd := ladderRho.not_dvd_star (p := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
      (by rw [hπ]; norm_cast) hprim hne
    have H := fun e ↦ cW_split_hecke ladderRho (g2 w hw) hπ hprim hprime hnd e
    have hP : g2 w hw (toE (a, d)) * g2 w hw (star (toE (a, d))) = (chiM3 p : R) * p ^ 2 := by
      rw [← map_mul, hπ, g2_natCast w hw p h2]
      simp [chiM3, h3']
    have h1 : coeffB w hw p = g2 w hw (toE (a, d)) + g2 w hw (star (toE (a, d))) := by
      have := H 1
      rw [pow_one] at this
      exact this
    unfold coeffB
    rw [H e, ← hP]
    unfold coeffB at h1
    rw [h1]
  · -- inert
    have hpr := prime_natCast_of_mod_three p h3'
    have hq : ladderRho.Primary (-(p : Zω)) := by
      show (3 : Zω) ∣ -(p : Zω) - 1
      refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
      · qs
        omega
      · qs
        norm_num
    have hε : (-1 : Zω) * star (-1 : Zω) = 1 := by
      rw [star_neg, star_one]
      ring
    have H := fun e ↦ cW_inert_hecke ladderRho (g2 w hw) hpr hq
      (by ring : -(p : Zω) = -1 * (p : Zω)) hε e
    have hgq : -g2 w hw (-(p : Zω)) = (chiM3 p : R) * p ^ 2 := by
      rw [show -(p : Zω) = -1 * (p : Zω) by ring, map_mul, g2_neg_one, one_mul,
        g2_natCast w hw p h2]
      simp [chiM3, h3']
    have h1 : coeffB w hw p = 0 := by
      have := H 1
      rw [pow_one] at this
      exact this
    unfold coeffB
    rw [H e, hgq]
    unfold coeffB at h1
    rw [h1]

/-! ### The local Rankin–Selberg identity for `f₁ ⊗ f₂` -/

/-- **The Euler factor of `D(s) = Σ aₙbₙn^{−s}` at every prime `p ≥ 5`**:
`(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) · Σ_k a_{pᵏ}b_{pᵏ}Tᵏ = 1 − χ₋₄(p)p³T²`, the Euler factor of
`L(2s − 3, χ₋₄)` on the right. -/
theorem rankin_local_P (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (p : ℕ) [hp : Fact p.Prime]
    (h5 : 5 ≤ p) :
    let s := coeffA w hw p
    let P := (chi12 p : R) * p
    let σ := coeffB w hw p
    let Q := (chiM3 p : R) * p ^ 2
    (1 - PowerSeries.C (e₁ s σ) * PowerSeries.X + PowerSeries.C (e₂ s P σ Q) * PowerSeries.X ^ 2 -
        PowerSeries.C (e₃ s P σ Q) * PowerSeries.X ^ 3 + PowerSeries.C (e₄ P Q) * PowerSeries.X ^ 4) *
        PowerSeries.mk (fun k ↦ coeffA w hw ((p : ℤ) ^ k) * coeffB w hw ((p : ℤ) ^ k)) =
      (1 - PowerSeries.C ((chiM4 p : R) * p ^ 3) * PowerSeries.X ^ 2 : PowerSeries R) := by
  intro s P σ Q
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hseq : (fun k ↦ coeffA w hw ((p : ℤ) ^ k) * coeffB w hw ((p : ℤ) ^ k)) = rsSeq s P σ Q := by
    funext k
    rw [rsSeq, coeffA_prime_pow w hw p h5, coeffB_prime_pow w hw p h5]
  have hPQ : P * Q = (chiM4 p : R) * p ^ 3 := by
    simp only [P, Q]
    rw [← chi12_mul_chiM3 p h2 h3]
    push_cast
    ring
  rw [hseq, ← hPQ]
  exact rankin_local s P σ Q

end TauTrack.PsiRankinSelberg.ThetaCoeffs
