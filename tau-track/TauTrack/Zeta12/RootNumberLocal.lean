module

public import Mathlib

/-!
# The root number of `P` on `y¹² = x(1 − x)²`: the local Gauss sums

S68, construction sheet `docs/CS-GKS-TRIPLE.md`, step C2d; numerics and the fit of the character in
`scripts/numerics/zeta12_root_number_local.py`.

The piece `P` of `∧³H¹` of `C₁₂ : y¹² = x(1 − x)²` has `L(P, s) = L(ψ, s)` for a Hecke character
`ψ` of `K = ℚ(ζ₁₂)` (class number 1). From our Jacobi sums `ψ(𝔭) = α₁α₂α₉`:
- `ψ` has infinity type `(m₁, m₅, m₇, m₁₁) = (2, 0, 3, 1)`;
- `ψ` has conductor `𝔣 = 𝔭₂²𝔭₃ = (2)𝔭₃`.

By the Chinese remainder theorem, `(O/𝔣)^× = (O/2)^× × (O/𝔭₃)^×`, and
- `O/2 = 𝔽₂[t]/(t⁴ + t² + 1)`, with `ζ ↦ t` (here `t⁴ + t² + 1 = (t² + t + 1)²`, since
  `Φ₁₂ ≡ (t² + t + 1)² mod 2`);
- `O/𝔭₃ = 𝔽₃[i] = 𝔽₉`, with `ζ ↦ i` (since `Φ₁₂ ≡ (t² + 1)² mod 3`).

We encode `c₀ + c₁t + c₂t² + c₃t³` as `c₀ + 2c₁ + 4c₂ + 8c₃ : Fin 16` and `a + bi` as
`a + 3b : Fin 9`. Characters take values in `μ₂₄`; we record their exponents in `ℤ/24`.

**The character** (`chi_unique`). The finite part `χ_f` of `ψ` is a character of
`(O/2)^× × 𝔽₉^×`. On units `ε ∈ O^×` it is forced by the infinity type,
`χ_f(ε) = ∏ σ_t(ε)^{−m_t}`. That gives `χ_f(ζ) = ζ₁₂²` and `χ_f(ζ − 1) = ζ₁₂`
(`unit_zeta`, `unit_zeta_sub_one`), i.e. exponents `4` and `2` in `ℤ/24`.
- The units generate a subgroup of index 2, so two characters take these values.
- Exactly one of them is non-trivial on `1 + 𝔭₂`, i.e. has conductor `𝔭₂²` at 2.
- So `χ_f` is determined by the infinity type and the conductor alone, and it is `chi2 ⊗ chi3`.

**The Gauss sums** (`gauss2_eq`, `gauss3_eq`, `gauss_eq`). With `(γ) = 𝔣𝔡 = (12)` and the
idempotents `3, −2` of `O/𝔣`, the additive character `x ↦ e(Tr(x/12))` splits as follows.
- At 2 it is `ψ₂(x) = e(Tr(x)/4) = (−1)^{c₂}`.
- At 3 it is `ψ₃(a + bi) = e(a/3)`.
- In a ring with a primitive 24th root of unity `z` (`z⁸ − z⁴ + 1 = 0`):
  - `τ₂ = ∑ χ₂(x)ψ₂(x) = 4`;
  - `τ₃ = ∑ χ₃(y)ψ₃(y) = −3`;
  - `τ = τ₂τ₃ = −12`.
- The same values hold for `χ̄` (`gauss2_bar_eq`, `gauss3_bar_eq`).
- So `W(P) = W_∞ · τ/√144 = −1`, with `W_∞ = i^{±(1 + 3)} = 1`. Locally `W₂ = +1` and `W₃ = −1`.
  The value `τ₃ = −3` is Stickelberger's pure Gauss sum for a quartic character of `𝔽₉`.
-/

@[expose] public section

namespace TauTrack.Zeta12.RootNumberLocal

/-! ### The residue rings -/

/-- Bit `i` of `n`. -/
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- Multiplication in `O/2 = 𝔽₂[t]/(t⁴ + t² + 1)`: `t⁴ = t² + 1`, `t⁵ = t³ + t`, `t⁶ = 1`. -/
def mul2 (x y : Fin 16) : Fin 16 :=
  let a := bit x.val
  let b := bit y.val
  let r0 := a 0 * b 0
  let r1 := a 0 * b 1 + a 1 * b 0
  let r2 := a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  let r3 := a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  let r4 := a 1 * b 3 + a 2 * b 2 + a 3 * b 1
  let r5 := a 2 * b 3 + a 3 * b 2
  let r6 := a 3 * b 3
  ⟨((r0 + r4 + r6) % 2 + 2 * ((r1 + r5) % 2) + 4 * ((r2 + r4) % 2) + 8 * ((r3 + r5) % 2)) % 16,
    Nat.mod_lt _ (by norm_num)⟩

/-- Multiplication in `O/𝔭₃ = 𝔽₉ = 𝔽₃[i]`, `a + bi ↦ a + 3b`. -/
def mul3 (x y : Fin 9) : Fin 9 :=
  let a := x.val % 3
  let b := x.val / 3
  let c := y.val % 3
  let d := y.val / 3
  ⟨((a * c + 2 * b * d) % 3 + 3 * ((a * d + b * c) % 3)) % 9, Nat.mod_lt _ (by norm_num)⟩

/-- `(O/𝔣)^× = (O/2)^× × 𝔽₉^×` (Chinese remainder theorem). -/
abbrev G := Fin 16 × Fin 9

def mulG (g h : G) : G := (mul2 g.1 h.1, mul3 g.2 h.2)

def oneG : G := (1, 1)

/-- The units of `O/2`. -/
def U2 : Finset (Fin 16) := {1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15}

/-- The units of `𝔽₉`. -/
def U3 : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7, 8}

theorem mem_U2 : ∀ x, x ∈ U2 ↔ ∃ y, mul2 x y = 1 := by decide +kernel

theorem mem_U3 : ∀ x, x ∈ U3 ↔ ∃ y, mul3 x y = 1 := by decide +kernel

/-- The subgroup `1 + 𝔭₂` of `(O/2)^×`: `x ≡ 1 mod t² + t + 1` (reduce with `t² = t + 1`,
`t³ = 1`). -/
def K2 : Finset (Fin 16) := {1, 6, 8, 15}

theorem mem_K2 : ∀ x, x ∈ K2 ↔
    x ∈ U2 ∧ bit x.val 1 = bit x.val 2 ∧ (bit x.val 0 + bit x.val 2 + bit x.val 3) % 2 = 1 := by
  decide +kernel

/-- `ζ`, `ζ − 1` and an element `h` outside the subgroup they generate, in `(O/2)^× × 𝔽₉^×`:
`ζ ↦ (t, i)`, `ζ − 1 ↦ (1 + t, −1 + i)`, `h = (t³, 1 + i)`. -/
def zetaG : G := (2, 3)
def epsG : G := (3, 5)
def hG : G := (8, 4)

/-! ### The character -/

/-- `χ₂` on `(O/2)^×`, exponents in `ℤ/24` (order 6). -/
def chi2 : Fin 16 → ℕ := ![0, 0, 16, 20, 8, 16, 12, 0, 0, 0, 8, 4, 4, 20, 0, 12]

/-- `χ₃` on `𝔽₉^×`, exponents in `ℤ/24` (order 4, trivial on `𝔽₃^×`). -/
def chi3 : Fin 9 → ℕ := ![0, 0, 0, 12, 18, 6, 12, 6, 18]

theorem chi2_mul : ∀ x ∈ U2, ∀ y ∈ U2, chi2 (mul2 x y) % 24 = (chi2 x + chi2 y) % 24 := by
  decide +kernel

theorem chi3_mul : ∀ x ∈ U3, ∀ y ∈ U3, chi3 (mul3 x y) % 24 = (chi3 x + chi3 y) % 24 := by
  decide +kernel

/-- `χ₃` is quartic and trivial on `𝔽₃^× = {±1}`; `χ₂` has order 6. -/
theorem chi_orders :
    (∀ y ∈ U3, 4 * chi3 y % 24 = 0) ∧ chi3 2 = 0 ∧ chi3 3 = 12 ∧
      (∀ x ∈ U2, 6 * chi2 x % 24 = 0) ∧ chi2 11 = 4 := by
  decide +kernel

/-- Conductor exactly `𝔭₂²𝔭₃`: `χ₂` is non-trivial on `1 + 𝔭₂` and `χ₃` is non-trivial. -/
theorem chi_conductor : chi2 6 = 12 ∧ (6 : Fin 16) ∈ K2 ∧ chi3 4 = 18 := by decide +kernel

/-- The values on the units `ζ`, `ζ − 1` are those forced by the infinity type. -/
theorem chi_units : (chi2 zetaG.1 + chi3 zetaG.2) % 24 = 4 ∧ (chi2 epsG.1 + chi3 epsG.2) % 24 = 2 := by
  decide +kernel

/-- **The forced unit values.** In `ℤ[ζ₁₂]` (any commutative ring with `w⁴ − w² + 1 = 0`),
`∏ σ_t(ζ)^{m_t} = ζ^{2 + 21 + 11} = ζ^{10}`, so `χ_f(ζ) = ζ^{−10} = ζ²`. -/
theorem unit_zeta {R : Type*} [CommRing R] (w : R) (hw : w ^ 4 - w ^ 2 + 1 = 0) :
    w ^ (2 * 1 + 0 * 5 + 3 * 7 + 1 * 11) = w ^ 10 := by
  linear_combination (w ^ 30 + w ^ 28 - w ^ 24 - w ^ 22 + w ^ 18 + w ^ 16 - w ^ 12 - w ^ 10) * hw

/-- `∏ σ_t(ζ − 1)^{m_t} = (ζ − 1)²(ζ⁷ − 1)³(ζ¹¹ − 1) = ζ¹¹ = ζ^{−1}`, so `χ_f(ζ − 1) = ζ`. -/
theorem unit_zeta_sub_one {R : Type*} [CommRing R] (w : R) (hw : w ^ 4 - w ^ 2 + 1 = 0) :
    (w - 1) ^ 2 * (w ^ 7 - 1) ^ 3 * (w ^ 11 - 1) = w ^ 11 := by
  linear_combination (w ^ 30 - 2 * w ^ 29 + 2 * w ^ 28 - 2 * w ^ 27 + w ^ 26 - w ^ 24 - w ^ 23
    + 4 * w ^ 22 - 4 * w ^ 21 + 5 * w ^ 20 - 4 * w ^ 19 + 3 * w ^ 18 - w ^ 17 + w ^ 16
    - 3 * w ^ 15 + w ^ 14 - 2 * w ^ 13 + 3 * w ^ 12 - 5 * w ^ 11 + 5 * w ^ 10 - 4 * w ^ 9
    + 4 * w ^ 8 - w ^ 7 - w ^ 6 + w ^ 4 - 2 * w ^ 3 + 2 * w ^ 2 - 2 * w + 1) * hw

/-! ### Uniqueness: the infinity type and the conductor determine `χ_f` -/

/-- `x · gⁿ`. -/
def mulPow (g : G) : G → ℕ → G
  | x, 0 => x
  | x, n + 1 => mulG (mulPow g x n) g

/-- Every unit as `ζᵃ(ζ − 1)ᵇhᶜ`. -/
def words : List (G × (ℕ × ℕ × ℕ)) := [
    ((1, 1), (0, 0, 0)), ((1, 2), (0, 12, 0)), ((1, 3), (0, 18, 0)), ((1, 4), (1, 22, 1)),
    ((1, 5), (1, 16, 1)), ((1, 6), (0, 6, 0)), ((1, 7), (1, 4, 1)), ((1, 8), (1, 10, 1)),
    ((2, 1), (1, 6, 0)), ((2, 2), (1, 18, 0)), ((2, 3), (1, 0, 0)), ((2, 4), (0, 8, 1)),
    ((2, 5), (0, 2, 1)), ((2, 6), (1, 12, 0)), ((2, 7), (0, 14, 1)), ((2, 8), (0, 20, 1)),
    ((3, 1), (1, 23, 1)), ((3, 2), (1, 11, 1)), ((3, 3), (1, 17, 1)), ((3, 4), (0, 7, 0)),
    ((3, 5), (0, 1, 0)), ((3, 6), (1, 5, 1)), ((3, 7), (0, 13, 0)), ((3, 8), (0, 19, 0)),
    ((4, 1), (0, 16, 0)), ((4, 2), (0, 4, 0)), ((4, 3), (0, 10, 0)), ((4, 4), (1, 14, 1)),
    ((4, 5), (1, 8, 1)), ((4, 6), (0, 22, 0)), ((4, 7), (1, 20, 1)), ((4, 8), (1, 2, 1)),
    ((5, 1), (0, 8, 0)), ((5, 2), (0, 20, 0)), ((5, 3), (0, 2, 0)), ((5, 4), (1, 6, 1)),
    ((5, 5), (1, 0, 1)), ((5, 6), (0, 14, 0)), ((5, 7), (1, 12, 1)), ((5, 8), (1, 18, 1)),
    ((6, 1), (0, 9, 1)), ((6, 2), (0, 21, 1)), ((6, 3), (0, 3, 1)), ((6, 4), (1, 13, 0)),
    ((6, 5), (1, 7, 0)), ((6, 6), (0, 15, 1)), ((6, 7), (1, 19, 0)), ((6, 8), (1, 1, 0)),
    ((8, 1), (1, 22, 0)), ((8, 2), (1, 10, 0)), ((8, 3), (1, 16, 0)), ((8, 4), (0, 0, 1)),
    ((8, 5), (0, 18, 1)), ((8, 6), (1, 4, 0)), ((8, 7), (0, 6, 1)), ((8, 8), (0, 12, 1)),
    ((10, 1), (1, 14, 0)), ((10, 2), (1, 2, 0)), ((10, 3), (1, 8, 0)), ((10, 4), (0, 16, 1)),
    ((10, 5), (0, 10, 1)), ((10, 6), (1, 20, 0)), ((10, 7), (0, 22, 1)), ((10, 8), (0, 4, 1)),
    ((11, 1), (0, 17, 1)), ((11, 2), (0, 5, 1)), ((11, 3), (0, 11, 1)), ((11, 4), (1, 21, 0)),
    ((11, 5), (1, 15, 0)), ((11, 6), (0, 23, 1)), ((11, 7), (1, 3, 0)), ((11, 8), (1, 9, 0)),
    ((12, 1), (1, 15, 1)), ((12, 2), (1, 3, 1)), ((12, 3), (1, 9, 1)), ((12, 4), (0, 23, 0)),
    ((12, 5), (0, 17, 0)), ((12, 6), (1, 21, 1)), ((12, 7), (0, 5, 0)), ((12, 8), (0, 11, 0)),
    ((13, 1), (0, 1, 1)), ((13, 2), (0, 13, 1)), ((13, 3), (0, 19, 1)), ((13, 4), (1, 5, 0)),
    ((13, 5), (1, 23, 0)), ((13, 6), (0, 7, 1)), ((13, 7), (1, 11, 0)), ((13, 8), (1, 17, 0)),
    ((15, 1), (1, 7, 1)), ((15, 2), (1, 19, 1)), ((15, 3), (1, 1, 1)), ((15, 4), (0, 15, 0)),
    ((15, 5), (0, 9, 0)), ((15, 6), (1, 13, 1)), ((15, 7), (0, 21, 0)), ((15, 8), (0, 3, 0))]

def evalWord (w : ℕ × ℕ × ℕ) : G := mulPow hG (mulPow epsG (mulPow zetaG oneG w.1) w.2.1) w.2.2

theorem words_eval : ∀ w ∈ words, w.1 = evalWord w.2 := by decide +kernel

theorem words_cover : ∀ x ∈ U2, ∀ y ∈ U3, ∃ w ∈ words, w.1 = (x, y) := by decide +kernel

theorem words_mem : ∀ w ∈ words, w.1.1 ∈ U2 ∧ w.1.2 ∈ U3 := by decide +kernel

theorem closed : ∀ x ∈ U2, ∀ y ∈ U3,
    (mul2 x zetaG.1 ∈ U2 ∧ mul3 y zetaG.2 ∈ U3) ∧ (mul2 x epsG.1 ∈ U2 ∧ mul3 y epsG.2 ∈ U3) ∧
      (mul2 x hG.1 ∈ U2 ∧ mul3 y hG.2 ∈ U3) := by decide +kernel

theorem hG_sq : mulG hG hG = mulPow epsG oneG 6 := by decide +kernel

/-- On `1 + 𝔭₂`, the word values with `F(h) = 6` vanish, and with `F(h) = 18` they are `χ₂`. -/
theorem words_K2 : ∀ w ∈ words, w.1.1 ∈ K2 → w.1.2 = 1 →
    (4 * w.2.1 + 2 * w.2.2.1 + 6 * w.2.2.2) % 24 = 0 := by decide +kernel

theorem words_chi : ∀ w ∈ words,
    (4 * w.2.1 + 2 * w.2.2.1 + 18 * w.2.2.2) % 24 = (chi2 w.1.1 + chi3 w.1.2) % 24 := by
  decide +kernel

section Unique

variable (F : G → ZMod 24)
  (hF : ∀ g h : G, g.1 ∈ U2 → g.2 ∈ U3 → h.1 ∈ U2 → h.2 ∈ U3 → F (mulG g h) = F g + F h)
include hF

theorem F_one : F oneG = 0 := by
  have h := hF oneG oneG (by decide) (by decide) (by decide) (by decide)
  have e : mulG oneG oneG = oneG := by decide +kernel
  rw [e] at h
  have : F oneG + F oneG = F oneG + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

theorem F_mulPow (g : G) (hg1 : g.1 ∈ U2) (hg2 : g.2 ∈ U3)
    (hcl : ∀ x ∈ U2, ∀ y ∈ U3, mul2 x g.1 ∈ U2 ∧ mul3 y g.2 ∈ U3) :
    ∀ (x : G), x.1 ∈ U2 → x.2 ∈ U3 → ∀ n : ℕ,
      ((mulPow g x n).1 ∈ U2 ∧ (mulPow g x n).2 ∈ U3) ∧ F (mulPow g x n) = F x + n * F g := by
  intro x hx1 hx2 n
  induction n with
  | zero => exact ⟨⟨hx1, hx2⟩, by simp [mulPow]⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, hv⟩ := ih
    refine ⟨hcl _ h1 _ h2, ?_⟩
    simp only [mulPow]
    rw [hF _ _ h1 h2 hg1 hg2, hv]
    push_cast
    ring

/-- **Uniqueness.** A character of `(O/2)^× × 𝔽₉^×` with the unit values forced by the infinity
type (`F(ζ) = 4`, `F(ζ − 1) = 2` in `ℤ/24`) and non-trivial on `1 + 𝔭₂` (conductor `𝔭₂²` at 2)
is `χ₂ ⊗ χ₃`. -/
theorem chi_unique (hζ : F zetaG = 4) (hε : F epsG = 2)
    (hcond : ∃ x ∈ K2, F (x, 1) ≠ 0) :
    ∀ x ∈ U2, ∀ y ∈ U3, F (x, y) = ((chi2 x + chi3 y : ℕ) : ZMod 24) := by
  have cl := closed
  have pz := F_mulPow F hF zetaG (by decide) (by decide) (fun x hx y hy ↦ (cl x hx y hy).1)
  have pe := F_mulPow F hF epsG (by decide) (by decide) (fun x hx y hy ↦ (cl x hx y hy).2.1)
  have ph := F_mulPow F hF hG (by decide) (by decide) (fun x hx y hy ↦ (cl x hx y hy).2.2)
  have hone := F_one F hF
  -- the value of a word
  have hw : ∀ w ∈ words, F w.1 = (w.2.1 : ZMod 24) * 4 + (w.2.2.1 : ZMod 24) * 2 +
      (w.2.2.2 : ZMod 24) * F hG := by
    intro w hwm
    rw [words_eval w hwm, evalWord]
    obtain ⟨⟨a1, a2⟩, ha⟩ := pz oneG (by decide) (by decide) w.2.1
    obtain ⟨⟨b1, b2⟩, hb⟩ := pe _ a1 a2 w.2.2.1
    obtain ⟨_, hc⟩ := ph _ b1 b2 w.2.2.2
    rw [hc, hb, ha, hone, hζ, hε]
    ring
  -- F(h) ∈ {6, 18}
  have hh : F hG + F hG = 12 := by
    rw [← hF hG hG (by decide) (by decide) (by decide) (by decide), hG_sq,
      (pe oneG (by decide) (by decide) 6).2, hone, hε]
    decide
  have h618 : F hG = 6 ∨ F hG = 18 := by
    generalize F hG = a at hh
    revert a
    decide
  have h18 : F hG = 18 := by
    rcases h618 with h6 | h18
    · exfalso
      obtain ⟨x, hxK, hx⟩ := hcond
      have hxU : x ∈ U2 := ((mem_K2 x).1 hxK).1
      obtain ⟨w, hwm, hwx⟩ := words_cover x hxU 1 (by decide)
      apply hx
      rw [← hwx, hw w hwm, h6]
      have := words_K2 w hwm (by rw [hwx]; exact hxK) (by rw [hwx])
      have e : ((4 * w.2.1 + 2 * w.2.2.1 + 6 * w.2.2.2 : ℕ) : ZMod 24) = ((0 : ℕ) : ZMod 24) :=
        (ZMod.natCast_eq_natCast_iff' _ _ 24).2 (by simpa using this)
      push_cast at e
      linear_combination e
    · exact h18
  intro x hx y hy
  obtain ⟨w, hwm, hwx⟩ := words_cover x hx y hy
  have e := (ZMod.natCast_eq_natCast_iff' _ _ 24).2 (words_chi w hwm)
  rw [hwx] at e
  rw [← hwx, hw w hwm, h18]
  push_cast at e ⊢
  linear_combination e

end Unique

/-- `χ₂ ⊗ χ₃` itself is a character with these properties (so the uniqueness is not vacuous). -/
theorem chi_is_character : ∀ g h : G, g.1 ∈ U2 → g.2 ∈ U3 → h.1 ∈ U2 → h.2 ∈ U3 →
    (chi2 (mulG g h).1 + chi3 (mulG g h).2) % 24 =
      ((chi2 g.1 + chi3 g.2) + (chi2 h.1 + chi3 h.2)) % 24 := by
  intro g h g1 g2 h1 h2
  have a := chi2_mul g.1 g1 h.1 h1
  have b := chi3_mul g.2 g2 h.2 h2
  simp only [mulG]
  omega

/-! ### The Gauss sums -/

/-- `ψ₂(x) = e(Tr(x)/4) = (−1)^{c₂}`, as an exponent of `ζ₂₄`. -/
def add2 (x : Fin 16) : ℕ := 12 * bit x.val 2

/-- `ψ₃(a + bi) = e(a/3)`, as an exponent of `ζ₂₄`. -/
def add3 (y : Fin 9) : ℕ := 8 * (y.val % 3)

variable {R : Type*} [CommRing R]

def gauss2 (z : R) : R := ∑ x ∈ U2, z ^ (chi2 x + add2 x)

def gauss3 (z : R) : R := ∑ y ∈ U3, z ^ (chi3 y + add3 y)

/-- The global Gauss sum over `(O/𝔣)^×` with `e(Tr(x/12))`. -/
def gauss (z : R) : R := ∑ g ∈ U2 ×ˢ U3, z ^ (chi2 g.1 + add2 g.1 + (chi3 g.2 + add3 g.2))

/-- **At 2:** `τ₂ = 4`, so `W₂ = τ₂/4 = +1`. -/
theorem gauss2_eq (z : R) (hz : z ^ 8 - z ^ 4 + 1 = 0) : gauss2 z = 4 := by
  simp [gauss2, U2, chi2, add2, bit]
  linear_combination (z ^ 24 + 2 * z ^ 20 + 3 * z ^ 16 + 3 * z ^ 12 + 2 * z ^ 8 - z ^ 4 - 2) * hz

/-- **At 3:** `τ₃ = −3`, so `W₃ = τ₃/3 = −1` (Stickelberger's pure quartic Gauss sum over `𝔽₉`). -/
theorem gauss3_eq (z : R) (hz : z ^ 8 - z ^ 4 + 1 = 0) : gauss3 z = -3 := by
  simp [gauss3, U3, chi3, add3]
  linear_combination (z ^ 26 + z ^ 22 + z ^ 18 + z ^ 14 + z ^ 8 + 3 * z ^ 4 + 3) * hz

theorem gauss_eq_mul (z : R) : gauss z = gauss2 z * gauss3 z := by
  rw [gauss, gauss2, gauss3, Finset.sum_mul_sum, Finset.sum_product]
  simp only [pow_add]

/-- **The global Gauss sum** `τ = −12`: `W(P) = W_∞ · τ/√144 = −1`. -/
theorem gauss_eq (z : R) (hz : z ^ 8 - z ^ 4 + 1 = 0) : gauss z = -12 := by
  rw [gauss_eq_mul, gauss2_eq z hz, gauss3_eq z hz]
  norm_num

/-- With `χ̄` in place of `χ` the local sums are the same, so the sign does not depend on the
convention. -/
theorem gauss2_bar_eq (z : R) (hz : z ^ 8 - z ^ 4 + 1 = 0) :
    ∑ x ∈ U2, z ^ ((24 - chi2 x) % 24 + add2 x) = 4 := by
  simp [U2, chi2, add2, bit]
  linear_combination (z ^ 24 + 2 * z ^ 20 + 3 * z ^ 16 + 3 * z ^ 12 + 2 * z ^ 8 - z ^ 4 - 2) * hz

theorem gauss3_bar_eq (z : R) (hz : z ^ 8 - z ^ 4 + 1 = 0) :
    ∑ y ∈ U3, z ^ ((24 - chi3 y) % 24 + add3 y) = -3 := by
  simp [U3, chi3, add3]
  linear_combination (z ^ 26 + z ^ 22 + z ^ 18 + z ^ 14 + z ^ 8 + 3 * z ^ 4 + 3) * hz

end TauTrack.Zeta12.RootNumberLocal

