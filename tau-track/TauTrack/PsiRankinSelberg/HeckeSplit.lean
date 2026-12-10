module

public import Mathlib
public import TauTrack.Zeta12.JacobiHecke

/-!
# The Hecke character of `P` splits over `ℚ(i)` and `ℚ(ρ)`

S69 stage 1(b) (`docs/S69-RANKIN-SELBERG-P.md`). Let `K = ℚ(ζ₁₂)` with `ζ = w²`, `w = ζ₂₄`, so that
`i = w⁶` and `ρ = w⁸`. The Hecke character of `P` is `ψ((π)) = χ_f(π) σ₁(π)²σ₇(π)³σ₁₁(π)`, where
`χ_f = w^{chiExp}` comes from the tables of `RootNumberLocal`. `JacobiHecke` shows that this is the
product of Jacobi sums `α₁α₂α₉` at twelve primes. We prove, for every `π ∈ O_K` prime to `6`,

  `ψ((π)) = Φ₁(N_{K/ℚ(i)} π) · Φ₂(N_{K/ℚ(ρ)} π)`   (`psi_split`).

The two characters are:
- `Φ₁(α) = w^{12 b + 3 log₉ α} · ᾱ` for `α = a + bi ∈ ℤ[i]` prime to `6`. Here `log₉ α` is the
  exponent `k` with `α ≡ (1 + i)^k mod 3`, so `w^{3 log₉}` is the character `ω₁` of `𝔽₉^×` of order
  `8` with `ω₁(1 + i) = ζ₈`. For primary `α` (`b` even) this is Hecke's `ω₁(α)ᾱ` (`Phi1_of_even`).
  In general the factor `w^{12b} = (−1)^b` makes `Φ₁` invariant under the units (`Phi1_mul_I`), so
  `Φ₁` is a function on ideals; this replaces the choice of a primary generator.
- `Φ₂(β) = ω₂(β) β²` for `β = c + dρ ∈ ℤ[ρ]` prime to `2`, where `ω₂ = w^{8 log₄}` is the character
  of `𝔽₄^×` with `ω₂(ρ) = ρ`. It is unit-invariant because `ω₂(u)u² = 1` (`Phi2_mul_rho`,
  `Phi2_neg`).

The infinity types match because `σ₇σ₁₁` restricts to complex conjugation on `ℚ(i)`:
`\overline{N₁π} = σ₁₁(π)σ₇(π)` and `N₂π = πσ₇(π)` (`normI_conj`, `normRho_spec`). So
`\overline{N₁π} · (N₂π)² = σ₁²σ₇³σ₁₁`. The finite parts match by a check of residues
(`part_two`, `part_three`):
- at `2`: `χ₂(π mod 2) = (−1)^{b(N₁π)} · ω₂(N₂π)`, checked on the `12` units of `O/2`;
- at `3`: `χ₃(π mod 𝔭₃) = ω₁(N₁π)`, checked on the `72` units of `O/3` (`N₁π ≡ π² mod 𝔭₃`, so only
  `ω₁²`, of order `4`, is seen).

The factorisation of `ψ` through the two norm maps is what makes `L(P, s)` the Rankin–Selberg
L-function `L(f₁ ⊗ f₂, s)` of the theta series of `Φ₁` (weight 2, level 144) and `Φ₂`
(`= η(2z)³η(6z)³`, weight 3, level 12), by Mackey's formula for induced representations. The
corollaries `jacobi_split_*` join this to the Jacobi sums of `JacobiHecke`: for instance at `p = 13`,
`α₁α₂α₉ = Φ₁(N₁π₁₃) Φ₂(N₂π₁₃)`. The other twist `ω₁⁵ = ω₁ · (χ₋₃ ∘ N)` also works; it gives the same
L-function because `f₂` has CM by `ℚ(√−3)` (`scripts/numerics/zeta12_rankin_split.py`).
-/

@[expose] public section

namespace TauTrack.PsiRankinSelberg.HeckeSplit

open TauTrack.Zeta12.RootNumberLocal TauTrack.Zeta12.JacobiHecke

variable {R : Type*} [CommRing R]

/-! ### The two norm maps in coordinates -/

/-- `N_{K/ℚ(i)} π = π · σ₅(π) = a + b i`, for `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`. -/
def normI (π : Fin 4 → ℤ) : ℤ × ℤ :=
  (π 0 ^ 2 + π 0 * π 2 - π 1 ^ 2 - π 1 * π 3 + π 2 ^ 2 - π 3 ^ 2,
    π 0 * π 1 + 2 * π 0 * π 3 - π 1 * π 2 + π 2 * π 3)

/-- `N_{K/ℚ(ρ)} π = π · σ₇(π) = c + d ρ`. -/
def normRho (π : Fin 4 → ℤ) : ℤ × ℤ :=
  (π 0 ^ 2 + 2 * π 1 * π 3 - π 2 ^ 2 + π 3 ^ 2 + (2 * π 0 * π 2 - π 1 ^ 2 - 2 * π 1 * π 3 + π 2 ^ 2),
    2 * π 0 * π 2 - π 1 ^ 2 - 2 * π 1 * π 3 + π 2 ^ 2)

theorem normI_spec (π : Fin 4 → ℤ) (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    ((normI π).1 : R) + (normI π).2 * w ^ 6 = sig π w 1 * sig π w 5 := by
  simp only [normI, sig, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination (-(π 0)*(π 1)*w ^ 2 - (π 0)*(π 2)*w ^ 12 - (π 0)*(π 2)*w ^ 8 + (π 0)*(π 2) - (π 1) ^ 2*w ^ 4 - (π 1) ^ 2 - (π 1)*(π 2)*w ^ 14 - (π 1)*(π 2)*w ^ 10 - (π 1)*(π 2)*w ^ 6 - (π 1)*(π 3)*w ^ 8 - (π 1)*(π 3)*w ^ 4 - (π 1)*(π 3) - (π 2) ^ 2*w ^ 16 - (π 2) ^ 2*w ^ 12 + (π 2) ^ 2*w ^ 4 + (π 2) ^ 2 - (π 2)*(π 3)*w ^ 18 - (π 2)*(π 3)*w ^ 14 + (π 2)*(π 3)*w ^ 6 - (π 3) ^ 2*w ^ 4 - (π 3) ^ 2 : R) * hw

/-- Complex conjugation on `ℚ(i)` is the restriction of `σ₁₁` (and of `σ₇`):
`\overline{N₁π} = σ₁₁(π) σ₇(π)`. -/
theorem normI_conj (π : Fin 4 → ℤ) (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    ((normI π).1 : R) - (normI π).2 * w ^ 6 = sig π w 11 * sig π w 7 := by
  simp only [normI, sig, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination (-(π 0)*(π 1)*w ^ 14 - (π 0)*(π 1)*w ^ 10 - (π 0)*(π 1)*w ^ 6 - (π 0)*(π 2)*w ^ 12 - (π 0)*(π 2)*w ^ 8 + (π 0)*(π 2) - 2*(π 0)*(π 3)*w ^ 10 - 2*(π 0)*(π 3)*w ^ 6 - (π 1) ^ 2*w ^ 28 - (π 1) ^ 2*w ^ 24 + (π 1) ^ 2*w ^ 16 + (π 1) ^ 2*w ^ 12 - (π 1) ^ 2*w ^ 4 - (π 1) ^ 2 - (π 1)*(π 2)*w ^ 26 - (π 1)*(π 2)*w ^ 22 - (π 1)*(π 2)*w ^ 18 + (π 1)*(π 2)*w ^ 10 + (π 1)*(π 2)*w ^ 6 - (π 1)*(π 3)*w ^ 32 - (π 1)*(π 3)*w ^ 28 - (π 1)*(π 3)*w ^ 24 + (π 1)*(π 3)*w ^ 16 + (π 1)*(π 3)*w ^ 12 - (π 1)*(π 3)*w ^ 4 - (π 1)*(π 3) - (π 2) ^ 2*w ^ 16 - (π 2) ^ 2*w ^ 12 + (π 2) ^ 2*w ^ 4 + (π 2) ^ 2 - (π 2)*(π 3)*w ^ 30 - (π 2)*(π 3)*w ^ 26 + (π 2)*(π 3)*w ^ 18 - (π 2)*(π 3)*w ^ 10 - (π 2)*(π 3)*w ^ 6 - (π 3) ^ 2*w ^ 28 - (π 3) ^ 2*w ^ 24 + (π 3) ^ 2*w ^ 16 + (π 3) ^ 2*w ^ 12 - (π 3) ^ 2*w ^ 4 - (π 3) ^ 2 : R) * hw

theorem normRho_spec (π : Fin 4 → ℤ) (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    ((normRho π).1 : R) + (normRho π).2 * w ^ 8 = sig π w 1 * sig π w 7 := by
  simp only [normRho, sig, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination (-(π 0)*(π 1)*w ^ 6 - (π 0)*(π 1)*w ^ 2 + 2*(π 0)*(π 2) - (π 0)*(π 3)*w ^ 10 - (π 0)*(π 3)*w ^ 6 - (π 1) ^ 2*w ^ 8 - (π 1) ^ 2*w ^ 4 - (π 1) ^ 2 - (π 1)*(π 2)*w ^ 10 - (π 1)*(π 2)*w ^ 6 - 2*(π 1)*(π 3)*w ^ 12 - 2*(π 1)*(π 3)*w ^ 8 - (π 2)*(π 3)*w ^ 14 - (π 2)*(π 3)*w ^ 10 - (π 3) ^ 2*w ^ 16 - (π 3) ^ 2*w ^ 12 + (π 3) ^ 2*w ^ 4 + (π 3) ^ 2 : R) * hw

/-! ### The characters `Φ₁` and `Φ₂` -/

/-- `log₉`: the `k` with `a + bi ≡ (1 + i)^k mod 3`, indexed by `a + 3b` (value `0` at `0`). -/
def logF9 (x : ZMod 3 × ZMod 3) : ℕ := [0, 0, 4, 6, 1, 7, 2, 3, 5].getD (x.1.val + 3 * x.2.val) 0

/-- `log₄`: the `k` with `c + dρ ≡ ρ^k mod 2`, indexed by `c + 2d` (value `0` at `0`). -/
def logF4 (x : ZMod 2 × ZMod 2) : ℕ := [0, 0, 1, 2].getD (x.1.val + 2 * x.2.val) 0

theorem logF9_spec : ∀ k < 8, ∀ x y : ZMod 3, (x, y) = (Nat.iterate (fun p : ZMod 3 × ZMod 3 ↦
    (p.1 - p.2, p.1 + p.2)) k (1, 0)) → logF9 (x, y) = k := by decide +kernel

/-- The Gaussian character: `Φ₁(a + bi) = (−1)^b ω₁(a + bi) (a − bi)`, with `ω₁((1 + i)^k) = ζ₈^k`. -/
def Phi1 (w : R) (α : ℤ × ℤ) : R :=
  w ^ (12 * (α.2 : ZMod 2).val + 3 * logF9 ((α.1 : ZMod 3), (α.2 : ZMod 3))) * (α.1 - α.2 * w ^ 6)

/-- The Eisenstein character: `Φ₂(c + dρ) = ω₂(c + dρ) (c + dρ)²`, with `ω₂(ρ) = ρ`. -/
def Phi2 (w : R) (β : ℤ × ℤ) : R :=
  w ^ (8 * logF4 ((β.1 : ZMod 2), (β.2 : ZMod 2))) * (β.1 + β.2 * w ^ 8) ^ 2

/-- For a primary `α` (`b` even, the normalisation `α ≡ 1 mod (2 + 2i)` up to sign), `Φ₁(α)` is
Hecke's `ω₁(α) ᾱ`. -/
theorem Phi1_of_even (w : R) (α : ℤ × ℤ) (h : (α.2 : ZMod 2) = 0) :
    Phi1 w α = w ^ (3 * logF9 ((α.1 : ZMod 3), (α.2 : ZMod 3))) * (α.1 - α.2 * w ^ 6) := by
  simp [Phi1, h]

theorem exp_I : ∀ a2 b2 : ZMod 2, ∀ a3 b3 : ZMod 3, a2 + b2 = 1 → (a3, b3) ≠ (0, 0) →
    (12 * a2.val + 3 * logF9 (-b3, a3) + 18) % 24 = (12 * b2.val + 3 * logF9 (a3, b3)) % 24 := by
  decide +kernel

theorem exp_neg : ∀ b2 : ZMod 2, ∀ a3 b3 : ZMod 3, (a3, b3) ≠ (0, 0) →
    (12 * (-b2).val + 3 * logF9 (-a3, -b3) + 12) % 24 = (12 * b2.val + 3 * logF9 (a3, b3)) % 24 := by
  decide +kernel

theorem exp_rho : ∀ c d : ZMod 2, (c, d) ≠ (0, 0) →
    (8 * logF4 (-d, c - d) + 16) % 24 = (8 * logF4 (c, d)) % 24 := by decide +kernel

theorem exp_negRho : ∀ c d : ZMod 2, logF4 (-c, -d) = logF4 (c, d) := by decide +kernel

theorem w_pow_congr (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) {a b : ℕ} (h : a % 24 = b % 24) :
    w ^ a = w ^ b := by
  rw [pow_eq_pow_mod a (pow24 w hw), pow_eq_pow_mod b (pow24 w hw), h]

theorem w12 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : w ^ 12 = -1 := by
  linear_combination (w ^ 4 + 1) * hw

/-- `Φ₁(iα) = Φ₁(α)` for `α` prime to `6`: `Φ₁` is a function of the ideal `(α)`. -/
theorem Phi1_mul_I (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (a b : ℤ)
    (h2 : ((a : ZMod 2) + (b : ZMod 2)) = 1) (h3 : ((a : ZMod 3), (b : ZMod 3)) ≠ (0, 0)) :
    Phi1 w (-b, a) = Phi1 w (a, b) := by
  have he := exp_I _ _ _ _ h2 h3
  have hc : ((-b : ℤ) : R) - (a : ℤ) * w ^ 6 = w ^ 18 * ((a : R) - b * w ^ 6) := by
    push_cast; linear_combination (-(a : R)*w ^ 10 - a*w ^ 6 + b*w ^ 16 + b*w ^ 12 - b*w ^ 4 - b) * hw
  simp only [Phi1]
  rw [hc, ← mul_assoc, ← pow_add]
  congr 1
  apply w_pow_congr w hw
  push_cast
  omega

theorem Phi1_neg (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (a b : ℤ)
    (h3 : ((a : ZMod 3), (b : ZMod 3)) ≠ (0, 0)) :
    Phi1 w (-a, -b) = Phi1 w (a, b) := by
  have he := exp_neg (b : ZMod 2) _ _ h3
  have hc : ((-a : ℤ) : R) - (-b : ℤ) * w ^ 6 = w ^ 12 * ((a : R) - b * w ^ 6) := by
    rw [w12 w hw]; push_cast; ring
  simp only [Phi1]
  rw [hc, ← mul_assoc, ← pow_add]
  congr 1
  apply w_pow_congr w hw
  push_cast
  omega

/-- `Φ₂(ρβ) = Φ₂(β)` for `β` prime to `2` (`ρ(c + dρ) = −d + (c − d)ρ`). -/
theorem Phi2_mul_rho (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) (c d : ℤ)
    (h : ((c : ZMod 2), (d : ZMod 2)) ≠ (0, 0)) :
    Phi2 w (-d, c - d) = Phi2 w (c, d) := by
  have he := exp_rho _ _ h
  have hc : (((-d : ℤ) : R) + (c - d : ℤ) * w ^ 8) ^ 2 = w ^ 16 * ((c : R) + d * w ^ 8) ^ 2 := by
    push_cast
    linear_combination (-2*(c : R)*d*w ^ 16 - d ^ 2*w ^ 24 - d ^ 2*w ^ 20 + d ^ 2*w ^ 4 + d ^ 2 + w ^ 12*(-2*c*d + d ^ 2) + w ^ 8*(-2*c*d + 2*d ^ 2)) * hw
  simp only [Phi2]
  push_cast at hc ⊢
  rw [hc, ← mul_assoc, ← pow_add]
  congr 1
  apply w_pow_congr w hw
  omega

theorem Phi2_neg (w : R) (c d : ℤ) : Phi2 w (-c, -d) = Phi2 w (c, d) := by
  simp only [Phi2]
  push_cast
  rw [exp_negRho]
  ring

/-! ### The residue check -/

/-- `π mod 2` in the encoding of `RootNumberLocal`, from the residues of the coordinates. -/
def red2Z (x : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨((x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- `π mod 𝔭₃` in the encoding of `RootNumberLocal`. -/
def red3Z (y : Fin 4 → ZMod 3) : Fin 9 :=
  ⟨((y 0 - y 2).val + 3 * (y 1 - y 3).val) % 9, Nat.mod_lt _ (by norm_num)⟩

/-- The `i`-coordinate of `N₁π` mod 2. -/
def nI2 (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 1 + 2 * x 0 * x 3 - x 1 * x 2 + x 2 * x 3

/-- `N₁π mod 3`. -/
def nI3 (y : Fin 4 → ZMod 3) : ZMod 3 × ZMod 3 :=
  (y 0 ^ 2 + y 0 * y 2 - y 1 ^ 2 - y 1 * y 3 + y 2 ^ 2 - y 3 ^ 2,
    y 0 * y 1 + 2 * y 0 * y 3 - y 1 * y 2 + y 2 * y 3)

/-- `N₂π mod 2`. -/
def nR2 (x : Fin 4 → ZMod 2) : ZMod 2 × ZMod 2 :=
  (x 0 ^ 2 + 2 * x 1 * x 3 - x 2 ^ 2 + x 3 ^ 2 + (2 * x 0 * x 2 - x 1 ^ 2 - 2 * x 1 * x 3 + x 2 ^ 2),
    2 * x 0 * x 2 - x 1 ^ 2 - 2 * x 1 * x 3 + x 2 ^ 2)

/-- At `2`: `χ₂(π) = (−1)^{b(N₁π)} ω₂(N₂π)` on `(O/2)^×`. -/
theorem part_two : ∀ x : Fin 4 → ZMod 2, red2Z x ∈ U2 →
    chi2 (red2Z x) % 24 = (12 * (nI2 x).val + 8 * logF4 (nR2 x)) % 24 := by decide +kernel

/-- At `3`: `χ₃(π) = ω₁(N₁π)` on `(O/𝔭₃)^×`, checked on the units of `O/3`. -/
theorem part_three : ∀ y : Fin 4 → ZMod 3, red3Z y ∈ U3 →
    chi3 (red3Z y) % 24 = (3 * logF9 (nI3 y)) % 24 := by decide +kernel

theorem intCast_val_toNat {n : ℕ} [NeZero n] (a : ℤ) : (a % n).toNat = (a : ZMod n).val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]

theorem red2_eq (π : Fin 4 → ℤ) : red2 π = red2Z (fun j ↦ (π j : ZMod 2)) := by
  ext
  simp only [red2, red2Z]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, intCast_val_toNat, intCast_val_toNat,
    intCast_val_toNat, intCast_val_toNat]

theorem red3_eq (π : Fin 4 → ℤ) : red3 π = red3Z (fun j ↦ (π j : ZMod 3)) := by
  ext
  simp only [red3, red3Z]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, intCast_val_toNat, intCast_val_toNat]
  push_cast
  rfl

theorem normI_mod2 (π : Fin 4 → ℤ) : ((normI π).2 : ZMod 2) = nI2 (fun j ↦ (π j : ZMod 2)) := by
  simp only [normI, nI2]; push_cast; ring

theorem normI_mod3 (π : Fin 4 → ℤ) :
    (((normI π).1 : ZMod 3), ((normI π).2 : ZMod 3)) = nI3 (fun j ↦ (π j : ZMod 3)) := by
  simp only [normI, nI3]; push_cast; ring_nf

theorem normRho_mod2 (π : Fin 4 → ℤ) :
    (((normRho π).1 : ZMod 2), ((normRho π).2 : ZMod 2)) = nR2 (fun j ↦ (π j : ZMod 2)) := by
  simp only [normRho, nR2]; push_cast; ring_nf

/-! ### The split -/

/-- **The split.** For every `π ∈ O_K` prime to `6`,
`χ_f(π) σ₁(π)² σ₇(π)³ σ₁₁(π) = Φ₁(N_{K/ℚ(i)} π) · Φ₂(N_{K/ℚ(ρ)} π)`. -/
theorem psi_split (π : Fin 4 → ℤ) (h2 : red2 π ∈ U2) (h3 : red3 π ∈ U3) (w : R)
    (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    w ^ chiExp π * sig π w 1 ^ 2 * sig π w 7 ^ 3 * sig π w 11 =
      Phi1 w (normI π) * Phi2 w (normRho π) := by
  have e2 := part_two _ (red2_eq π ▸ h2)
  have e3 := part_three _ (red3_eq π ▸ h3)
  rw [← red2_eq] at e2
  rw [← red3_eq] at e3
  rw [← normI_mod2] at e2
  rw [← normRho_mod2] at e2
  rw [← normI_mod3] at e3
  simp only [Phi1, Phi2]
  rw [normI_conj π w hw, normRho_spec π w hw]
  have hexp : w ^ chiExp π = w ^ (12 * ((normI π).2 : ZMod 2).val +
      3 * logF9 (((normI π).1 : ZMod 3), ((normI π).2 : ZMod 3))) *
      w ^ (8 * logF4 (((normRho π).1 : ZMod 2), ((normRho π).2 : ZMod 2))) := by
    rw [← pow_add]
    apply w_pow_congr w hw
    simp only [chiExp]
    omega
  rw [hexp]
  ring

/-! ### The Jacobi sums of `JacobiHecke` factor -/

theorem jacobi_split_13 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi13 w (pow24 w hw)) 1 * alpha (chi13 w (pow24 w hw)) 2 *
        alpha (chi13 w (pow24 w hw)) 9 =
      Phi1 w (normI pi13) * Phi2 w (normRho pi13) :=
  (psi13 w hw).trans (psi_split pi13 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_37 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi37 w (pow24 w hw)) 1 * alpha (chi37 w (pow24 w hw)) 2 *
        alpha (chi37 w (pow24 w hw)) 9 =
      Phi1 w (normI pi37) * Phi2 w (normRho pi37) :=
  (psi37 w hw).trans (psi_split pi37 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_61 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi61 w (pow24 w hw)) 1 * alpha (chi61 w (pow24 w hw)) 2 *
        alpha (chi61 w (pow24 w hw)) 9 =
      Phi1 w (normI pi61) * Phi2 w (normRho pi61) :=
  (psi61 w hw).trans (psi_split pi61 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_73 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi73 w (pow24 w hw)) 1 * alpha (chi73 w (pow24 w hw)) 2 *
        alpha (chi73 w (pow24 w hw)) 9 =
      Phi1 w (normI pi73) * Phi2 w (normRho pi73) :=
  (psi73 w hw).trans (psi_split pi73 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_97 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi97 w (pow24 w hw)) 1 * alpha (chi97 w (pow24 w hw)) 2 *
        alpha (chi97 w (pow24 w hw)) 9 =
      Phi1 w (normI pi97) * Phi2 w (normRho pi97) :=
  (psi97 w hw).trans (psi_split pi97 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_109 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi109 w (pow24 w hw)) 1 * alpha (chi109 w (pow24 w hw)) 2 *
        alpha (chi109 w (pow24 w hw)) 9 =
      Phi1 w (normI pi109) * Phi2 w (normRho pi109) :=
  (psi109 w hw).trans (psi_split pi109 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_157 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi157 w (pow24 w hw)) 1 * alpha (chi157 w (pow24 w hw)) 2 *
        alpha (chi157 w (pow24 w hw)) 9 =
      Phi1 w (normI pi157) * Phi2 w (normRho pi157) :=
  (psi157 w hw).trans (psi_split pi157 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_181 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi181 w (pow24 w hw)) 1 * alpha (chi181 w (pow24 w hw)) 2 *
        alpha (chi181 w (pow24 w hw)) 9 =
      Phi1 w (normI pi181) * Phi2 w (normRho pi181) :=
  (psi181 w hw).trans (psi_split pi181 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_193 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi193 w (pow24 w hw)) 1 * alpha (chi193 w (pow24 w hw)) 2 *
        alpha (chi193 w (pow24 w hw)) 9 =
      Phi1 w (normI pi193) * Phi2 w (normRho pi193) :=
  (psi193 w hw).trans (psi_split pi193 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_229 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi229 w (pow24 w hw)) 1 * alpha (chi229 w (pow24 w hw)) 2 *
        alpha (chi229 w (pow24 w hw)) 9 =
      Phi1 w (normI pi229) * Phi2 w (normRho pi229) :=
  (psi229 w hw).trans (psi_split pi229 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_241 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi241 w (pow24 w hw)) 1 * alpha (chi241 w (pow24 w hw)) 2 *
        alpha (chi241 w (pow24 w hw)) 9 =
      Phi1 w (normI pi241) * Phi2 w (normRho pi241) :=
  (psi241 w hw).trans (psi_split pi241 (by decide +kernel) (by decide +kernel) w hw)

theorem jacobi_split_277 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi277 w (pow24 w hw)) 1 * alpha (chi277 w (pow24 w hw)) 2 *
        alpha (chi277 w (pow24 w hw)) 9 =
      Phi1 w (normI pi277) * Phi2 w (normRho pi277) :=
  (psi277 w hw).trans (psi_split pi277 (by decide +kernel) (by decide +kernel) w hw)

end TauTrack.PsiRankinSelberg.HeckeSplit
