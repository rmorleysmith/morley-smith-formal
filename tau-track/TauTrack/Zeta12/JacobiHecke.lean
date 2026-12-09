module

public import Mathlib
public import TauTrack.Zeta12.RootNumberLocal

/-!
# The Jacobi sums of `y¹² = x(1 − x)²` are the Hecke character `χ_f · (2, 0, 3, 1)`

S68, construction sheet `docs/CS-GKS-TRIPLE.md`, step C2d. Numerics and the data below:
`scripts/numerics/zeta12_jacobi_hecke.py`.

On `C₁₂ : y¹² = x(1 − x)²`, take a prime `p ≡ 1 mod 12`, an element `r ∈ 𝔽_p` of order `12`, and
`𝔭 = (p, ζ − r)` in `O = ℤ[ζ₁₂]`.
- The Frobenius eigenvalue on the `u`-eigenline of `H¹` is the Jacobi sum `α_u = −J(χᵘ, χ^{2u})`.
  Here `χ = (·/𝔭)₁₂` is the `12`th power residue symbol (Weil).
- The piece `P` of `∧³H¹` has `ψ(𝔭) = α₁α₂α₉`.

**The residue symbol** (`resChar`). The symbol `χ(x) = ζ₁₂^{ind x}` with `x^{(p−1)/12} = r^{ind x}` is
a Mathlib `MulChar (ZMod p) R` for any commutative ring `R` with `w²⁴ = 1` (`ζ₁₂ = w²`). `alpha` is
built from Mathlib's `jacobiSum`.

**The Hecke character** (`psi13`, …, `psi277`). At each of the twelve split primes `p < 300`:

  `α₁α₂α₉ = χ_f(π) · σ₁(π)² σ₇(π)³ σ₁₁(π)`.

In this formula:
- `π` generates `𝔭`: `π(r) = 0` in `𝔽_p` (`piP_mem`) and `N(π) = p` (`normP`).
- `σ_t : ζ ↦ ζᵗ`.
- `χ_f(π) = w^{chi2(π mod 2) + chi3(π mod 𝔭₃)}` is the finite part, from the tables of
  `RootNumberLocal`.

So on these primes the Jacobi sums are the algebraic Hecke character with finite part `χ_f` and
infinity type `(m₁, m₅, m₇, m₁₁) = (2, 0, 3, 1)`. The exponents `m_t` are the exponents with which the
conjugate primes `σ_t(𝔭)` divide `ψ(𝔭)`: Stickelberger's factorisation of Jacobi sums, read off.

The general statement, at every prime, is Weil's theorem that Jacobi sums are Hecke characters
(1952), and it is not formalised here. Each case is proved by sorting the `p − 2` terms of each
Jacobi sum by exponent (`decide`), followed by one polynomial identity modulo `Φ₂₄`.
-/

@[expose] public section

namespace TauTrack.Zeta12.JacobiHecke

open TauTrack.Zeta12.RootNumberLocal Finset

variable {R : Type*} [CommRing R]

theorem pow24 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) : w ^ 24 = 1 := by
  linear_combination (w ^ 16 + w ^ 12 - w ^ 4 - 1) * hw

/-! ### The residue symbol and its Jacobi sums -/

section Residue

variable {p : ℕ} [Fact p.Prime]

instance neZeroOfFactPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

theorem two_mul_congr {w : R} (hw : w ^ 24 = 1) {a b : ℕ} (h : a ≡ b [MOD 12]) :
    w ^ (2 * a) = w ^ (2 * b) := by
  rw [pow_eq_pow_mod (2 * a) hw, pow_eq_pow_mod (2 * b) hw]
  exact congrArg _ (Nat.ModEq.mul_left' 2 h)

/-- The `12`th power residue symbol at `𝔭 = (p, ζ − r)`: `χ(x) = ζ₁₂^{ind x} = w^{2 ind x}`, where
`x^e = r^{ind x}` and `r` has order `12`. -/
def resChar (e : ℕ) (r : ZMod p) (ind : ZMod p → ℕ)
    (hind : ∀ x : ZMod p, x ≠ 0 → x ^ e = r ^ ind x) (hr : orderOf r = 12)
    (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod p) R where
  toFun x := if x = 0 then 0 else w ^ (2 * ind x)
  map_one' := by
    have h : r ^ 0 = r ^ ind 1 := by rw [pow_zero, ← hind 1 one_ne_zero, one_pow]
    rw [(orderOf_pos_iff.1 (by rw [hr]; norm_num)).pow_eq_pow_iff_modEq, hr] at h
    simp only [one_ne_zero, ite_false]
    rw [two_mul_congr hw h.symm, mul_zero, pow_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hxy := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ite_false]
    rw [← pow_add, ← mul_add]
    apply two_mul_congr hw
    have h := hind (x * y) hxy
    rw [mul_pow, hind x hx, hind y hy, ← pow_add,
      (orderOf_pos_iff.1 (by rw [hr]; norm_num)).pow_eq_pow_iff_modEq, hr] at h
    exact h.symm
  map_nonunit' x hx := by
    have : x = 0 := not_not.1 (mt isUnit_iff_ne_zero.2 hx)
    simp [this]

variable (e : ℕ) (r : ZMod p) (ind : ZMod p → ℕ)
  (hind : ∀ x : ZMod p, x ≠ 0 → x ^ e = r ^ ind x) (hr : orderOf r = 12) (w : R) (hw : w ^ 24 = 1)

theorem resChar_apply (x : ZMod p) :
    resChar e r ind hind hr w hw x = if x = 0 then 0 else w ^ (2 * ind x) := rfl

/-- `𝔽_p ∖ {0, 1}`. -/
def S (p : ℕ) [NeZero p] : Finset (ZMod p) := univ.filter fun x ↦ x ≠ 0 ∧ 1 - x ≠ 0

theorem jacobiSum_resChar (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    jacobiSum (resChar e r ind hind hr w hw ^ a) (resChar e r ind hind hr w hw ^ b) =
      ∑ x ∈ S p, w ^ (2 * a * ind x + 2 * b * ind (1 - x)) := by
  rw [jacobiSum, S, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [MulChar.pow_apply' _ ha, MulChar.pow_apply' _ hb, resChar_apply, resChar_apply]
  by_cases hx : x = 0
  · simp [hx, ha]
  by_cases h1 : 1 - x = 0
  · simp [h1, hb]
  simp only [hx, h1, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  ring_nf

end Residue

/-- Sorting a sum of powers of `v` (with `vⁿ = 1`) by exponent mod `n`. -/
theorem sum_pow_counts {X : Type*} (s : Finset X) (f : X → ℕ) {n : ℕ} (hn : 0 < n) {v : R}
    (hv : v ^ n = 1) :
    ∑ x ∈ s, v ^ f x = ∑ k ∈ range n, (#{x ∈ s | f x % n = k} : R) * v ^ k := by
  rw [← sum_fiberwise_of_maps_to (g := fun x ↦ f x % n) (t := range n)
    (fun x _ ↦ mem_range.2 (Nat.mod_lt _ hn))]
  refine sum_congr rfl fun k _ ↦ ?_
  have : ∀ x ∈ s.filter (fun x ↦ f x % n = k), v ^ f x = v ^ k := fun x hx ↦ by
    rw [pow_eq_pow_mod (f x) hv, (mem_filter.1 hx).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

/-- Horner evaluation of a list of coefficients: `∑ Lₖ wᵏ`. -/
def horner (L : List ℕ) (w : R) : R := L.foldr (fun (a : ℕ) (acc : R) ↦ (a : R) + w * acc) 0

theorem sum_getD_eq_horner (L : List ℕ) (w : R) :
    ∑ k ∈ range L.length, (L.getD k 0 : R) * w ^ k = horner L w := by
  induction L with
  | nil => simp [horner]
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', horner, List.foldr_cons, ← horner, ← ih, mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    ring

/-- `α_u = −J(χᵘ, χ^{2u})`, the eigenvalue of Frobenius on the `u`-eigenline of `H¹` of
`y¹² = x(1 − x)²`. -/
noncomputable def alpha {F : Type*} [CommRing F] [Fintype F] (χ : MulChar F R) (u : ℕ) : R :=
  -jacobiSum (χ ^ u) (χ ^ (2 * u))

theorem alpha_eq_horner {p : ℕ} [Fact p.Prime] (e : ℕ) (r : ZMod p) (ind : ZMod p → ℕ)
    (hind : ∀ x : ZMod p, x ≠ 0 → x ^ e = r ^ ind x) (hr : orderOf r = 12) (w : R)
    (hw : w ^ 24 = 1) (u : ℕ) (hu : u ≠ 0) (L : List ℕ) (hL : L.length = 24)
    (hc : ∀ k < 24, #{x ∈ S p | (2 * u * ind x + 2 * (2 * u) * ind (1 - x)) % 24 = k} =
      L.getD k 0) :
    alpha (resChar e r ind hind hr w hw) u = -horner L w := by
  rw [alpha, jacobiSum_resChar e r ind hind hr w hw u (2 * u) hu (by omega),
    sum_pow_counts _ _ (by norm_num) hw, ← sum_getD_eq_horner, hL]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hc k (mem_range.1 hk)]

/-! ### `π` mod `𝔣` and its conjugates -/

/-- `π mod 2` in the encoding `c₀ + 2c₁ + 4c₂ + 8c₃ : Fin 16` of `RootNumberLocal`. -/
def red2 (π : Fin 4 → ℤ) : Fin 16 :=
  ⟨(((π 0) % 2).toNat + 2 * ((π 1) % 2).toNat + 4 * ((π 2) % 2).toNat +
    8 * ((π 3) % 2).toNat) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- `π mod 𝔭₃ = (c₀ − c₂) + (c₁ − c₃)i` in the encoding `a + 3b : Fin 9`. -/
def red3 (π : Fin 4 → ℤ) : Fin 9 :=
  ⟨(((π 0 - π 2) % 3).toNat + 3 * ((π 1 - π 3) % 3).toNat) % 9, Nat.mod_lt _ (by norm_num)⟩

/-- The exponent of `χ_f(π)` in `μ₂₄`, from the tables of `RootNumberLocal`. -/
def chiExp (π : Fin 4 → ℤ) : ℕ := chi2 (red2 π) + chi3 (red3 π)

/-- `σ_t(π)` for `σ_t : ζ ↦ ζᵗ`, with `ζ = w²`. -/
def sig (π : Fin 4 → ℤ) (w : R) (t : ℕ) : R :=
  π 0 + π 1 * w ^ (2 * t % 24) + π 2 * w ^ (4 * t % 24) + π 3 * w ^ (6 * t % 24)

/-! ### The primes -/

/-! #### `p = 13`: `r = 2`, `π = [1, 0, 1, 1]` -/

instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- `ind x` with `x^1 = 2^(ind x)` in `𝔽_13`. -/
def ind13 (x : ZMod 13) : ℕ := [0, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6].getD x.val 0

theorem ind13_spec : ∀ x : ZMod 13, x ≠ 0 → x ^ 1 = (2 : ZMod 13) ^ ind13 x := by
  decide +kernel

theorem orderOf_13 : orderOf (2 : ZMod 13) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (13, ζ − 2)`. -/
noncomputable abbrev chi13 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 13) R :=
  resChar 1 (2 : ZMod 13) ind13 ind13_spec orderOf_13 w hw

def pi13 : Fin 4 → ℤ := ![1, 0, 1, 1]

/-- `π` lies in `𝔭`. -/
theorem pi13_mem : (∑ j : Fin 4, ((pi13 j : ℤ) : ZMod 13) * (2 : ZMod 13) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 13`, so `(π) = 𝔭`. -/
theorem norm13 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi13 w 1 * sig pi13 w 5 * sig pi13 w 7 * sig pi13 w 11 = 13 := by
  simp only [sig, pi13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((1) * w ^ 56 + (2) * w ^ 54 + (2) * w ^ 52 + (3) * w ^ 50 + (2) * w ^ 48 + (1) * w ^ 46 + (2) * w ^ 40 + (2) * w ^ 38 + (8) * w ^ 36 + (8) * w ^ 34 + (8) * w ^ 32 + (9) * w ^ 30 + (2) * w ^ 28 + (3) * w ^ 26 + (-4) * w ^ 24 + (1) * w ^ 18 + (12) * w ^ 16 + (4) * w ^ 14 + (14) * w ^ 12 + (5) * w ^ 10 + (3) * w ^ 8 + (2) * w ^ 6 + (-10) * w ^ 4 + (-12) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 13`.** -/
theorem psi13 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi13 w (pow24 w hw)) 1 * alpha (chi13 w (pow24 w hw)) 2 *
        alpha (chi13 w (pow24 w hw)) 9 =
      w ^ chiExp pi13 * sig pi13 w 1 ^ 2 * sig pi13 w 7 ^ 3 * sig pi13 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [1, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi13 = 32 by decide +kernel]
  simp only [horner, sig, pi13, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-1) * w ^ 110 + (-3) * w ^ 108 + (-4) * w ^ 106 + (-6) * w ^ 104 + (-7) * w ^ 102 + (-5) * w ^ 100 + (-4) * w ^ 98 + (-3) * w ^ 96 + (-6) * w ^ 94 + (-10) * w ^ 92 + (-21) * w ^ 90 + (-30) * w ^ 88 + (-31) * w ^ 86 + (-37) * w ^ 84 + (-24) * w ^ 82 + (-19) * w ^ 80 + (-12) * w ^ 78 + (-12) * w ^ 76 + (-27) * w ^ 74 + (-32) * w ^ 72 + (-63) * w ^ 70 + (-54) * w ^ 68 + (-63) * w ^ 66 + (-49) * w ^ 64 + (-18) * w ^ 62 + (-23) * w ^ 60 + (16) * w ^ 58 + (-15) * w ^ 56 + (-32) * w ^ 52 + (-50) * w ^ 50 + (-39) * w ^ 48 + (-81) * w ^ 46 + (-28) * w ^ 44 + (-67) * w ^ 42 + (-27) * w ^ 40 + (-36) * w ^ 38 + (-58) * w ^ 36 + (-42) * w ^ 34 + (-104) * w ^ 32 + (-82) * w ^ 30 + (-127) * w ^ 28 + (-119) * w ^ 26 + (-114) * w ^ 24 + (-114) * w ^ 22 + (-89) * w ^ 20 + (-80) * w ^ 18 + (-65) * w ^ 16 + (-46) * w ^ 14 + (-39) * w ^ 12 + (-26) * w ^ 10 + (-14) * w ^ 8 + (-13) * w ^ 6 + (-2) * w ^ 4 + (-3) * w ^ 2) * hw

/-! #### `p = 37`: `r = 8`, `π = [-2, 1, 0, 1]` -/

instance fact_prime_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- `ind x` with `x^3 = 8^(ind x)` in `𝔽_37`. -/
def ind37 (x : ZMod 37) : ℕ := [0, 0, 1, 2, 2, 11, 3, 8, 3, 4, 0, 6, 4, 11, 9, 1, 4, 7, 5, 11, 1, 10, 7, 3, 5, 10, 0, 6, 10, 9, 2, 9, 5, 8, 8, 7, 6].getD x.val 0

theorem ind37_spec : ∀ x : ZMod 37, x ≠ 0 → x ^ 3 = (8 : ZMod 37) ^ ind37 x := by
  decide +kernel

theorem orderOf_37 : orderOf (8 : ZMod 37) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (37, ζ − 8)`. -/
noncomputable abbrev chi37 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 37) R :=
  resChar 3 (8 : ZMod 37) ind37 ind37_spec orderOf_37 w hw

def pi37 : Fin 4 → ℤ := ![-2, 1, 0, 1]

/-- `π` lies in `𝔭`. -/
theorem pi37_mem : (∑ j : Fin 4, ((pi37 j : ℤ) : ZMod 37) * (8 : ZMod 37) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 37`, so `(π) = 𝔭`. -/
theorem norm37 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi37 w 1 * sig pi37 w 5 * sig pi37 w 7 * sig pi37 w 11 = 37 := by
  simp only [sig, pi37, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((1) * w ^ 48 + (5) * w ^ 44 + (-2) * w ^ 42 + (10) * w ^ 40 + (-10) * w ^ 38 + (9) * w ^ 36 + (-20) * w ^ 34 + (4) * w ^ 32 + (-20) * w ^ 30 + (3) * w ^ 28 + (-10) * w ^ 26 + (7) * w ^ 24 + (-2) * w ^ 22 + (20) * w ^ 20 + (37) * w ^ 16 + (-8) * w ^ 14 + (33) * w ^ 12 + (-24) * w ^ 10 + (4) * w ^ 8 + (-24) * w ^ 6 + (-21) * w ^ 4 + (-8) * w ^ 2 + (-21) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 37`.** -/
theorem psi37 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi37 w (pow24 w hw)) 1 * alpha (chi37 w (pow24 w hw)) 2 *
        alpha (chi37 w (pow24 w hw)) 9 =
      w ^ chiExp pi37 * sig pi37 w 1 ^ 2 * sig pi37 w 7 ^ 3 * sig pi37 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 2, 0, 5, 0, 5, 0, 5, 0, 1, 0, 2, 0, 4, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [7, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [9, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi37 = 8 by decide +kernel]
  simp only [horner, sig, pi37, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-1) * w ^ 88 + (-7) * w ^ 84 + (4) * w ^ 82 + (-21) * w ^ 80 + (24) * w ^ 78 + (-38) * w ^ 76 + (60) * w ^ 74 + (-48) * w ^ 72 + (82) * w ^ 70 + (-40) * w ^ 68 + (74) * w ^ 66 + (-33) * w ^ 64 + (66) * w ^ 62 + (-101) * w ^ 60 + (96) * w ^ 58 + (-244) * w ^ 56 + (160) * w ^ 54 + (-443) * w ^ 52 + (104) * w ^ 50 + (-447) * w ^ 48 + (-378) * w ^ 46 + (-528) * w ^ 44 + (-806) * w ^ 42 + (-1201) * w ^ 40 + (-1068) * w ^ 38 + (-2109) * w ^ 36 + (-1694) * w ^ 34 + (-2908) * w ^ 32 + (-2744) * w ^ 30 + (-3079) * w ^ 28 + (-3598) * w ^ 26 + (-3211) * w ^ 24 + (-3296) * w ^ 22 + (-3308) * w ^ 20 + (-2450) * w ^ 18 + (-2699) * w ^ 16 + (-1768) * w ^ 14 + (-1749) * w ^ 12 + (-1289) * w ^ 10 + (-829) * w ^ 8 + (-762) * w ^ 6 + (-333) * w ^ 4 + (-189) * w ^ 2 + (-126) * w ^ 0) * hw

/-! #### `p = 61`: `r = 32`, `π = [-1, -1, 0, 3]` -/

instance fact_prime_61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩

/-- `ind x` with `x^5 = 32^(ind x)` in `𝔽_61`. -/
def ind61 (x : ZMod 61) : ℕ := [0, 0, 1, 6, 2, 10, 7, 1, 3, 0, 11, 3, 8, 4, 2, 4, 4, 11, 1, 2, 0, 7, 4, 9, 9, 8, 5, 6, 3, 11, 5, 11, 5, 9, 0, 11, 2, 3, 3, 10, 1, 6, 8, 7, 5, 10, 10, 8, 10, 2, 9, 5, 6, 9, 7, 1, 4, 8, 0, 7, 6].getD x.val 0

theorem ind61_spec : ∀ x : ZMod 61, x ≠ 0 → x ^ 5 = (32 : ZMod 61) ^ ind61 x := by
  decide +kernel

theorem orderOf_61 : orderOf (32 : ZMod 61) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (61, ζ − 32)`. -/
noncomputable abbrev chi61 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 61) R :=
  resChar 5 (32 : ZMod 61) ind61 ind61_spec orderOf_61 w hw

def pi61 : Fin 4 → ℤ := ![-1, -1, 0, 3]

/-- `π` lies in `𝔭`. -/
theorem pi61_mem : (∑ j : Fin 4, ((pi61 j : ℤ) : ZMod 61) * (32 : ZMod 61) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 61`, so `(π) = 𝔭`. -/
theorem norm61 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi61 w 1 * sig pi61 w 5 * sig pi61 w 7 * sig pi61 w 11 = 61 := by
  simp only [sig, pi61, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((9) * w ^ 48 + (-51) * w ^ 44 + (-3) * w ^ 42 + (58) * w ^ 40 + (25) * w ^ 38 + (49) * w ^ 36 + (-38) * w ^ 34 + (-3) * w ^ 32 + (-38) * w ^ 30 + (-42) * w ^ 28 + (25) * w ^ 26 + (-41) * w ^ 24 + (-3) * w ^ 22 + (-11) * w ^ 20 + (68) * w ^ 16 + (1) * w ^ 14 + (67) * w ^ 12 + (-5) * w ^ 10 + (-3) * w ^ 8 + (-5) * w ^ 6 + (-60) * w ^ 4 + (1) * w ^ 2 + (-60) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 61`.** -/
theorem psi61 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi61 w (pow24 w hw)) 1 * alpha (chi61 w (pow24 w hw)) 2 *
        alpha (chi61 w (pow24 w hw)) 9 =
      w ^ chiExp pi61 * sig pi61 w 1 ^ 2 * sig pi61 w 7 ^ 3 * sig pi61 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [2, 0, 4, 0, 5, 0, 7, 0, 8, 0, 3, 0, 5, 0, 6, 0, 7, 0, 5, 0, 2, 0, 5, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [7, 0, 0, 0, 10, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 10, 0, 0, 0, 8, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [17, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi61 = 22 by decide +kernel]
  simp only [horner, sig, pi61, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((243) * w ^ 102 + (-891) * w ^ 98 + (-162) * w ^ 96 + (351) * w ^ 94 + (540) * w ^ 92 + (369) * w ^ 90 + (-54) * w ^ 88 + (195) * w ^ 86 + (-489) * w ^ 84 + (-130) * w ^ 82 + (787) * w ^ 80 + (-188) * w ^ 78 + (-257) * w ^ 76 + (-865) * w ^ 74 + (-279) * w ^ 72 + (79) * w ^ 70 + (-97) * w ^ 68 + (749) * w ^ 66 + (122) * w ^ 64 + (145) * w ^ 62 + (182) * w ^ 60 + (-12) * w ^ 58 + (419) * w ^ 56 + (-394) * w ^ 54 + (-519) * w ^ 52 + (-586) * w ^ 50 + (-1955) * w ^ 48 + (-1560) * w ^ 46 + (-3416) * w ^ 44 + (-3659) * w ^ 42 + (-5641) * w ^ 40 + (-7021) * w ^ 38 + (-8640) * w ^ 36 + (-11224) * w ^ 34 + (-12310) * w ^ 32 + (-15039) * w ^ 30 + (-15105) * w ^ 28 + (-17346) * w ^ 26 + (-16017) * w ^ 24 + (-16329) * w ^ 22 + (-14958) * w ^ 20 + (-13056) * w ^ 18 + (-11817) * w ^ 16 + (-9021) * w ^ 14 + (-7629) * w ^ 12 + (-5118) * w ^ 10 + (-3649) * w ^ 8 + (-2241) * w ^ 6 + (-1173) * w ^ 4 + (-476) * w ^ 2 + (-238) * w ^ 0) * hw

/-! #### `p = 73`: `r = 3`, `π = [-3, 1, 0, 0]` -/

instance fact_prime_73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩

/-- `ind x` with `x^6 = 3^(ind x)` in `𝔽_73`. -/
def ind73 (x : ZMod 73) : ℕ := [0, 0, 8, 6, 4, 1, 2, 9, 0, 0, 9, 7, 10, 11, 5, 7, 8, 9, 8, 2, 5, 3, 3, 10, 6, 2, 7, 6, 1, 11, 3, 11, 4, 1, 5, 10, 4, 4, 10, 5, 1, 4, 11, 3, 11, 1, 6, 7, 2, 6, 10, 3, 3, 5, 2, 8, 9, 8, 7, 5, 11, 10, 7, 9, 0, 0, 9, 2, 1, 4, 6, 8, 0].getD x.val 0

theorem ind73_spec : ∀ x : ZMod 73, x ≠ 0 → x ^ 6 = (3 : ZMod 73) ^ ind73 x := by
  decide +kernel

theorem orderOf_73 : orderOf (3 : ZMod 73) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (73, ζ − 3)`. -/
noncomputable abbrev chi73 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 73) R :=
  resChar 6 (3 : ZMod 73) ind73 ind73_spec orderOf_73 w hw

def pi73 : Fin 4 → ℤ := ![-3, 1, 0, 0]

/-- `π` lies in `𝔭`. -/
theorem pi73_mem : (∑ j : Fin 4, ((pi73 j : ℤ) : ZMod 73) * (3 : ZMod 73) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 73`, so `(π) = 𝔭`. -/
theorem norm73 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi73 w 1 * sig pi73 w 5 * sig pi73 w 7 * sig pi73 w 11 = 73 := by
  simp only [sig, pi73, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((1) * w ^ 40 + (-3) * w ^ 38 + (1) * w ^ 36 + (-3) * w ^ 34 + (-3) * w ^ 30 + (8) * w ^ 28 + (-3) * w ^ 26 + (17) * w ^ 24 + (9) * w ^ 20 + (10) * w ^ 16 + (-27) * w ^ 14 + (1) * w ^ 12 + (-27) * w ^ 10 + (-27) * w ^ 6 + (8) * w ^ 4 + (-27) * w ^ 2 + (8) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 73`.** -/
theorem psi73 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi73 w (pow24 w hw)) 1 * alpha (chi73 w (pow24 w hw)) 2 *
        alpha (chi73 w (pow24 w hw)) 9 =
      w ^ chiExp pi73 * sig pi73 w 1 ^ 2 * sig pi73 w 7 ^ 3 * sig pi73 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [7, 0, 10, 0, 6, 0, 2, 0, 5, 0, 4, 0, 6, 0, 5, 0, 7, 0, 8, 0, 4, 0, 7, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [13, 0, 0, 0, 15, 0, 0, 0, 13, 0, 0, 0, 10, 0, 0, 0, 9, 0, 0, 0, 11, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [19, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi73 = 32 by decide +kernel]
  simp only [horner, sig, pi73, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-1) * w ^ 92 + (6) * w ^ 90 + (-10) * w ^ 88 + (6) * w ^ 86 + (-9) * w ^ 84 + (1) * w ^ 80 + (3) * w ^ 78 + (-44) * w ^ 76 + (84) * w ^ 74 + (-45) * w ^ 72 + (84) * w ^ 70 + (-19) * w ^ 68 + (27) * w ^ 66 + (-1) * w ^ 64 + (105) * w ^ 62 + (-225) * w ^ 60 + (78) * w ^ 58 + (-251) * w ^ 56 + (135) * w ^ 54 + (-1963) * w ^ 52 + (-884) * w ^ 50 + (-5196) * w ^ 48 + (-4494) * w ^ 46 + (-8271) * w ^ 44 + (-9663) * w ^ 42 + (-12167) * w ^ 40 + (-13290) * w ^ 38 + (-15688) * w ^ 36 + (-17916) * w ^ 34 + (-20579) * w ^ 32 + (-24085) * w ^ 30 + (-23413) * w ^ 28 + (-27882) * w ^ 26 + (-23390) * w ^ 24 + (-25323) * w ^ 22 + (-21150) * w ^ 20 + (-18716) * w ^ 18 + (-17340) * w ^ 16 + (-14413) * w ^ 14 + (-14404) * w ^ 12 + (-11208) * w ^ 10 + (-9971) * w ^ 8 + (-7088) * w ^ 6 + (-5206) * w ^ 4 + (-2470) * w ^ 2 + (-1729) * w ^ 0) * hw

/-! #### `p = 97`: `r = 6`, `π = [-1, 1, -1, -3]` -/

instance fact_prime_97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-- `ind x` with `x^8 = 6^(ind x)` in `𝔽_97`. -/
def ind97 (x : ZMod 97) : ℕ := [0, 0, 10, 10, 8, 1, 8, 7, 6, 8, 11, 2, 6, 1, 5, 11, 4, 5, 6, 9, 9, 5, 0, 5, 4, 2, 11, 6, 3, 1, 9, 10, 2, 0, 3, 8, 4, 7, 7, 11, 7, 1, 3, 4, 10, 9, 3, 0, 2, 2, 0, 3, 9, 10, 4, 3, 1, 7, 11, 7, 7, 4, 8, 3, 0, 2, 10, 9, 1, 3, 6, 11, 2, 4, 5, 0, 5, 9, 9, 6, 5, 4, 11, 5, 1, 6, 2, 11, 8, 6, 7, 8, 1, 8, 10, 10, 0].getD x.val 0

theorem ind97_spec : ∀ x : ZMod 97, x ≠ 0 → x ^ 8 = (6 : ZMod 97) ^ ind97 x := by
  decide +kernel

theorem orderOf_97 : orderOf (6 : ZMod 97) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (97, ζ − 6)`. -/
noncomputable abbrev chi97 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 97) R :=
  resChar 8 (6 : ZMod 97) ind97 ind97_spec orderOf_97 w hw

def pi97 : Fin 4 → ℤ := ![-1, 1, -1, -3]

/-- `π` lies in `𝔭`. -/
theorem pi97_mem : (∑ j : Fin 4, ((pi97 j : ℤ) : ZMod 97) * (6 : ZMod 97) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 97`, so `(π) = 𝔭`. -/
theorem norm97 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi97 w 1 * sig pi97 w 5 * sig pi97 w 7 * sig pi97 w 11 = 97 := by
  simp only [sig, pi97, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-9) * w ^ 58 + (6) * w ^ 56 + (27) * w ^ 54 + (7) * w ^ 52 + (19) * w ^ 50 + (18) * w ^ 48 + (-12) * w ^ 46 + (-58) * w ^ 44 + (-12) * w ^ 42 + (57) * w ^ 40 + (-11) * w ^ 38 + (86) * w ^ 36 + (74) * w ^ 34 + (26) * w ^ 32 + (47) * w ^ 30 + (-48) * w ^ 28 + (-20) * w ^ 26 + (-78) * w ^ 24 + (-5) * w ^ 20 + (109) * w ^ 16 + (9) * w ^ 14 + (101) * w ^ 12 + (13) * w ^ 10 + (4) * w ^ 6 + (-94) * w ^ 4 + (-1) * w ^ 2 + (-96) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 97`.** -/
theorem psi97 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi97 w (pow24 w hw)) 1 * alpha (chi97 w (pow24 w hw)) 2 *
        alpha (chi97 w (pow24 w hw)) 9 =
      w ^ chiExp pi97 * sig pi97 w 1 ^ 2 * sig pi97 w 7 ^ 3 * sig pi97 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [5, 0, 5, 0, 9, 0, 12, 0, 8, 0, 11, 0, 8, 0, 8, 0, 6, 0, 6, 0, 11, 0, 6, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [13, 0, 0, 0, 13, 0, 0, 0, 15, 0, 0, 0, 18, 0, 0, 0, 19, 0, 0, 0, 17, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [19, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi97 = 24 by decide +kernel]
  simp only [horner, sig, pi97, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((243) * w ^ 104 + (-81) * w ^ 102 + (-1026) * w ^ 100 + (-243) * w ^ 98 + (216) * w ^ 96 + (-405) * w ^ 94 + (351) * w ^ 92 + (597) * w ^ 90 + (299) * w ^ 88 + (-222) * w ^ 86 + (-309) * w ^ 84 + (-1099) * w ^ 82 + (-1286) * w ^ 80 + (57) * w ^ 78 + (-731) * w ^ 76 + (373) * w ^ 74 + (729) * w ^ 72 + (403) * w ^ 70 + (590) * w ^ 68 + (-407) * w ^ 66 + (-33) * w ^ 64 + (-1206) * w ^ 62 + (-490) * w ^ 60 + (-650) * w ^ 58 + (-736) * w ^ 56 + (528) * w ^ 54 + (-2537) * w ^ 52 + (-3152) * w ^ 50 + (-6740) * w ^ 48 + (-13368) * w ^ 46 + (-17423) * w ^ 44 + (-26145) * w ^ 42 + (-33832) * w ^ 40 + (-40065) * w ^ 38 + (-50518) * w ^ 36 + (-54003) * w ^ 34 + (-62590) * w ^ 32 + (-66317) * w ^ 30 + (-65519) * w ^ 28 + (-68048) * w ^ 26 + (-62420) * w ^ 24 + (-57614) * w ^ 22 + (-51908) * w ^ 20 + (-43593) * w ^ 18 + (-36541) * w ^ 16 + (-29942) * w ^ 14 + (-21872) * w ^ 12 + (-17727) * w ^ 10 + (-10772) * w ^ 8 + (-7124) * w ^ 6 + (-4693) * w ^ 4 + (-1235) * w ^ 2 + (-1235) * w ^ 0) * hw

/-! #### `p = 109`: `r = 101`, `π = [2, -1, 0, 3]` -/

instance fact_prime_109 : Fact (Nat.Prime 109) := ⟨by norm_num⟩

/-- `ind x` with `x^9 = 101^(ind x)` in `𝔽_109`. -/
def ind109 (x : ZMod 109) : ℕ := [0, 0, 9, 4, 6, 4, 1, 4, 3, 8, 1, 11, 10, 7, 1, 8, 0, 9, 5, 3, 10, 8, 8, 9, 7, 8, 4, 0, 10, 10, 5, 2, 9, 3, 6, 8, 2, 5, 0, 11, 7, 9, 5, 6, 5, 0, 6, 5, 4, 8, 5, 1, 1, 1, 9, 3, 7, 7, 7, 11, 2, 10, 11, 0, 6, 11, 0, 11, 3, 1, 5, 6, 11, 8, 2, 0, 9, 3, 8, 11, 4, 4, 6, 10, 2, 1, 3, 2, 2, 4, 9, 11, 3, 6, 2, 7, 1, 4, 5, 7, 2, 9, 10, 7, 10, 0, 10, 3, 6].getD x.val 0

theorem ind109_spec : ∀ x : ZMod 109, x ≠ 0 → x ^ 9 = (101 : ZMod 109) ^ ind109 x := by
  decide +kernel

theorem orderOf_109 : orderOf (101 : ZMod 109) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (109, ζ − 101)`. -/
noncomputable abbrev chi109 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 109) R :=
  resChar 9 (101 : ZMod 109) ind109 ind109_spec orderOf_109 w hw

def pi109 : Fin 4 → ℤ := ![2, -1, 0, 3]

/-- `π` lies in `𝔭`. -/
theorem pi109_mem : (∑ j : Fin 4, ((pi109 j : ℤ) : ZMod 109) * (101 : ZMod 109) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 109`, so `(π) = 𝔭`. -/
theorem norm109 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi109 w 1 * sig pi109 w 5 * sig pi109 w 7 * sig pi109 w 11 = 109 := by
  simp only [sig, pi109, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((9) * w ^ 48 + (-51) * w ^ 44 + (6) * w ^ 42 + (58) * w ^ 40 + (-50) * w ^ 38 + (49) * w ^ 36 + (76) * w ^ 34 + (-12) * w ^ 32 + (76) * w ^ 30 + (-21) * w ^ 28 + (-50) * w ^ 26 + (-17) * w ^ 24 + (6) * w ^ 22 + (-44) * w ^ 20 + (125) * w ^ 16 + (-8) * w ^ 14 + (121) * w ^ 12 + (40) * w ^ 10 + (-12) * w ^ 8 + (40) * w ^ 6 + (-93) * w ^ 4 + (-8) * w ^ 2 + (-93) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 109`.** -/
theorem psi109 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi109 w (pow24 w hw)) 1 * alpha (chi109 w (pow24 w hw)) 2 *
        alpha (chi109 w (pow24 w hw)) 9 =
      w ^ chiExp pi109 * sig pi109 w 1 ^ 2 * sig pi109 w 7 ^ 3 * sig pi109 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [8, 0, 12, 0, 8, 0, 7, 0, 10, 0, 9, 0, 9, 0, 3, 0, 7, 0, 11, 0, 11, 0, 12, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [17, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 18, 0, 0, 0, 21, 0, 0, 0, 21, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [25, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi109 = 26 by decide +kernel]
  simp only [horner, sig, pi109, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((243) * w ^ 106 + (-891) * w ^ 102 + (324) * w ^ 100 + (351) * w ^ 98 + (-1080) * w ^ 96 + (450) * w ^ 94 + (108) * w ^ 92 + (-48) * w ^ 90 + (978) * w ^ 88 + (-184) * w ^ 86 + (-1574) * w ^ 84 + (403) * w ^ 82 + (514) * w ^ 80 + (-2641) * w ^ 78 + (720) * w ^ 76 + (-20) * w ^ 74 + (-400) * w ^ 72 + (1841) * w ^ 70 + (-496) * w ^ 68 + (-239) * w ^ 66 + (194) * w ^ 64 + (288) * w ^ 62 + (-2182) * w ^ 60 + (-313) * w ^ 58 + (-168) * w ^ 56 + (-1333) * w ^ 54 + (-6554) * w ^ 52 + (-7992) * w ^ 50 + (-22706) * w ^ 48 + (-25763) * w ^ 46 + (-38140) * w ^ 44 + (-49567) * w ^ 42 + (-51930) * w ^ 40 + (-64574) * w ^ 38 + (-63248) * w ^ 36 + (-73279) * w ^ 34 + (-78737) * w ^ 32 + (-83428) * w ^ 30 + (-85319) * w ^ 28 + (-88195) * w ^ 26 + (-78922) * w ^ 24 + (-77357) * w ^ 22 + (-66303) * w ^ 20 + (-55663) * w ^ 18 + (-49465) * w ^ 16 + (-38889) * w ^ 14 + (-35899) * w ^ 12 + (-27049) * w ^ 10 + (-21138) * w ^ 8 + (-15567) * w ^ 6 + (-9800) * w ^ 4 + (-5100) * w ^ 2 + (-3400) * w ^ 0) * hw

/-! #### `p = 157`: `r = 22`, `π = [-1, -2, 0, 4]` -/

instance fact_prime_157 : Fact (Nat.Prime 157) := ⟨by norm_num⟩

/-- `ind x` with `x^13 = 22^(ind x)` in `𝔽_157`. -/
def ind157 (x : ZMod 157) : ℕ := [0, 0, 9, 10, 6, 1, 7, 3, 3, 8, 10, 4, 4, 2, 0, 11, 0, 4, 5, 4, 7, 1, 1, 3, 1, 2, 11, 6, 9, 9, 8, 2, 9, 2, 1, 4, 2, 8, 1, 0, 4, 9, 10, 5, 10, 9, 0, 8, 10, 6, 11, 2, 8, 11, 3, 5, 6, 2, 6, 9, 5, 1, 11, 11, 6, 3, 11, 0, 10, 1, 1, 8, 11, 1, 5, 0, 10, 7, 9, 3, 1, 4, 6, 11, 7, 5, 2, 7, 7, 4, 6, 5, 9, 0, 5, 5, 7, 11, 3, 0, 8, 0, 11, 9, 5, 2, 8, 5, 0, 4, 2, 6, 3, 4, 11, 4, 3, 10, 6, 7, 2, 8, 10, 7, 8, 3, 8, 2, 3, 3, 0, 5, 8, 7, 9, 7, 7, 1, 10, 11, 10, 6, 5, 6, 8, 10, 10, 4, 2, 9, 9, 1, 7, 0, 4, 3, 6].getD x.val 0

theorem ind157_spec : ∀ x : ZMod 157, x ≠ 0 → x ^ 13 = (22 : ZMod 157) ^ ind157 x := by
  decide +kernel

theorem orderOf_157 : orderOf (22 : ZMod 157) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (157, ζ − 22)`. -/
noncomputable abbrev chi157 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 157) R :=
  resChar 13 (22 : ZMod 157) ind157 ind157_spec orderOf_157 w hw

def pi157 : Fin 4 → ℤ := ![-1, -2, 0, 4]

/-- `π` lies in `𝔭`. -/
theorem pi157_mem : (∑ j : Fin 4, ((pi157 j : ℤ) : ZMod 157) * (22 : ZMod 157) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 157`, so `(π) = 𝔭`. -/
theorem norm157 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi157 w 1 * sig pi157 w 5 * sig pi157 w 7 * sig pi157 w 11 = 157 := by
  simp only [sig, pi157, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((64) * w ^ 48 + (-256) * w ^ 44 + (-16) * w ^ 42 + (208) * w ^ 40 + (88) * w ^ 38 + (144) * w ^ 36 + (-88) * w ^ 34 + (-8) * w ^ 32 + (-88) * w ^ 30 + (-132) * w ^ 28 + (88) * w ^ 26 + (-128) * w ^ 24 + (-16) * w ^ 22 + (-28) * w ^ 20 + (172) * w ^ 16 + (2) * w ^ 14 + (168) * w ^ 12 + (-6) * w ^ 10 + (-8) * w ^ 8 + (-6) * w ^ 6 + (-156) * w ^ 4 + (2) * w ^ 2 + (-156) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 157`.** -/
theorem psi157 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi157 w (pow24 w hw)) 1 * alpha (chi157 w (pow24 w hw)) 2 *
        alpha (chi157 w (pow24 w hw)) 9 =
      w ^ chiExp pi157 * sig pi157 w 1 ^ 2 * sig pi157 w 7 ^ 3 * sig pi157 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [12, 0, 10, 0, 18, 0, 15, 0, 15, 0, 13, 0, 11, 0, 12, 0, 6, 0, 13, 0, 15, 0, 15, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [23, 0, 0, 0, 22, 0, 0, 0, 24, 0, 0, 0, 28, 0, 0, 0, 30, 0, 0, 0, 28, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [33, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi157 = 0 by decide +kernel]
  simp only [horner, sig, pi157, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((2048) * w ^ 80 + (-7168) * w ^ 76 + (-1024) * w ^ 74 + (6144) * w ^ 72 + (3072) * w ^ 70 + (640) * w ^ 68 + (-1536) * w ^ 66 + (-192) * w ^ 64 + (-2560) * w ^ 62 + (-1696) * w ^ 60 + (5056) * w ^ 58 + (-816) * w ^ 56 + (-3264) * w ^ 54 + (-17408) * w ^ 52 + (-15600) * w ^ 50 + (-41992) * w ^ 48 + (-55624) * w ^ 46 + (-85952) * w ^ 44 + (-108328) * w ^ 42 + (-142584) * w ^ 40 + (-166904) * w ^ 38 + (-192196) * w ^ 36 + (-223648) * w ^ 34 + (-242056) * w ^ 32 + (-274754) * w ^ 30 + (-264502) * w ^ 28 + (-288564) * w ^ 26 + (-260382) * w ^ 24 + (-253082) * w ^ 22 + (-224456) * w ^ 20 + (-199368) * w ^ 18 + (-168272) * w ^ 16 + (-142569) * w ^ 14 + (-114965) * w ^ 12 + (-87382) * w ^ 10 + (-65979) * w ^ 8 + (-37823) * w ^ 6 + (-31487) * w ^ 4 + (-7594) * w ^ 2 + (-9109) * w ^ 0) * hw

/-! #### `p = 181`: `r = 7`, `π = [4, 1, -1, -2]` -/

instance fact_prime_181 : Fact (Nat.Prime 181) := ⟨by norm_num⟩

/-- `ind x` with `x^15 = 7^(ind x)` in `𝔽_181`. -/
def ind181 (x : ZMod 181) : ℕ := [0, 0, 1, 8, 2, 0, 9, 3, 3, 4, 1, 2, 10, 8, 4, 8, 4, 7, 5, 3, 2, 11, 3, 5, 11, 0, 9, 0, 5, 0, 9, 3, 5, 10, 8, 3, 6, 2, 4, 4, 3, 11, 0, 8, 4, 4, 6, 1, 0, 6, 1, 3, 10, 1, 1, 2, 6, 11, 1, 0, 10, 5, 4, 7, 6, 8, 11, 6, 9, 1, 4, 9, 7, 8, 3, 8, 5, 5, 5, 10, 4, 8, 0, 1, 1, 7, 9, 8, 5, 1, 5, 11, 7, 11, 2, 3, 1, 7, 7, 6, 2, 10, 4, 11, 11, 11, 2, 9, 2, 1, 3, 10, 7, 3, 0, 5, 2, 0, 1, 10, 11, 4, 6, 7, 5, 0, 8, 7, 7, 4, 9, 7, 0, 6, 7, 0, 10, 10, 2, 6, 5, 9, 10, 10, 8, 0, 9, 2, 4, 11, 9, 3, 6, 11, 6, 3, 6, 5, 11, 9, 5, 8, 9, 11, 1, 10, 2, 10, 2, 4, 8, 7, 10, 9, 9, 3, 6, 8, 2, 7, 6].getD x.val 0

theorem ind181_spec : ∀ x : ZMod 181, x ≠ 0 → x ^ 15 = (7 : ZMod 181) ^ ind181 x := by
  decide +kernel

theorem orderOf_181 : orderOf (7 : ZMod 181) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (181, ζ − 7)`. -/
noncomputable abbrev chi181 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 181) R :=
  resChar 15 (7 : ZMod 181) ind181 ind181_spec orderOf_181 w hw

def pi181 : Fin 4 → ℤ := ![4, 1, -1, -2]

/-- `π` lies in `𝔭`. -/
theorem pi181_mem : (∑ j : Fin 4, ((pi181 j : ℤ) : ZMod 181) * (7 : ZMod 181) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 181`, so `(π) = 𝔭`. -/
theorem norm181 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi181 w 1 * sig pi181 w 5 * sig pi181 w 7 * sig pi181 w 11 = 181 := by
  simp only [sig, pi181, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-4) * w ^ 58 + (2) * w ^ 56 + (10) * w ^ 54 + (11) * w ^ 52 + (-4) * w ^ 50 + (-8) * w ^ 48 + (-10) * w ^ 46 + (-35) * w ^ 44 + (-10) * w ^ 42 + (33) * w ^ 40 + (56) * w ^ 38 + (-28) * w ^ 36 + (-74) * w ^ 34 + (-46) * w ^ 32 + (8) * w ^ 30 + (63) * w ^ 28 + (116) * w ^ 26 + (123) * w ^ 24 + (-36) * w ^ 22 + (-140) * w ^ 20 + (-36) * w ^ 18 + (105) * w ^ 16 + (120) * w ^ 14 + (-3) * w ^ 12 + (-112) * w ^ 10 + (-144) * w ^ 8 + (-208) * w ^ 6 + (-53) * w ^ 4 + (64) * w ^ 2 + (75) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 181`.** -/
theorem psi181 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi181 w (pow24 w hw)) 1 * alpha (chi181 w (pow24 w hw)) 2 *
        alpha (chi181 w (pow24 w hw)) 9 =
      w ^ chiExp pi181 * sig pi181 w 1 ^ 2 * sig pi181 w 7 ^ 3 * sig pi181 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [14, 0, 13, 0, 15, 0, 11, 0, 17, 0, 14, 0, 11, 0, 16, 0, 18, 0, 23, 0, 14, 0, 13, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [25, 0, 0, 0, 29, 0, 0, 0, 33, 0, 0, 0, 34, 0, 0, 0, 31, 0, 0, 0, 27, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [49, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi181 = 12 by decide +kernel]
  simp only [horner, sig, pi181, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((32) * w ^ 92 + (-136) * w ^ 88 + (-184) * w ^ 86 + (172) * w ^ 84 + (500) * w ^ 82 + (186) * w ^ 80 + (-274) * w ^ 78 + (-389) * w ^ 76 + (-481) * w ^ 74 + (-352) * w ^ 72 + (986) * w ^ 70 + (1943) * w ^ 68 + (-358) * w ^ 66 + (-3034) * w ^ 64 + (-1985) * w ^ 62 + (742) * w ^ 60 + (1833) * w ^ 58 + (2239) * w ^ 56 + (2669) * w ^ 54 + (-19236) * w ^ 52 + (-24641) * w ^ 50 + (-70061) * w ^ 48 + (-73101) * w ^ 46 + (-140218) * w ^ 44 + (-167557) * w ^ 42 + (-234844) * w ^ 40 + (-264770) * w ^ 38 + (-307236) * w ^ 36 + (-346452) * w ^ 34 + (-354434) * w ^ 32 + (-414382) * w ^ 30 + (-397642) * w ^ 28 + (-450849) * w ^ 26 + (-382517) * w ^ 24 + (-398134) * w ^ 22 + (-330733) * w ^ 20 + (-303612) * w ^ 18 + (-255690) * w ^ 16 + (-215984) * w ^ 14 + (-190015) * w ^ 12 + (-130990) * w ^ 10 + (-116047) * w ^ 8 + (-61873) * w ^ 6 + (-55419) * w ^ 4 + (-15925) * w ^ 2 + (-17150) * w ^ 0) * hw

/-! #### `p = 193`: `r = 49`, `π = [-1, -1, 0, -3]` -/

instance fact_prime_193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩

/-- `ind x` with `x^16 = 49^(ind x)` in `𝔽_193`. -/
def ind193 (x : ZMod 193) : ℕ := [0, 0, 10, 0, 8, 1, 10, 8, 6, 0, 11, 3, 8, 9, 6, 1, 4, 7, 10, 1, 9, 8, 1, 6, 6, 2, 7, 0, 4, 3, 11, 10, 2, 3, 5, 9, 8, 5, 11, 9, 7, 7, 6, 0, 11, 1, 4, 5, 4, 4, 0, 7, 5, 5, 10, 4, 2, 1, 1, 4, 9, 11, 8, 8, 0, 10, 1, 6, 3, 6, 7, 9, 6, 7, 3, 2, 9, 11, 7, 11, 5, 0, 5, 2, 4, 8, 10, 3, 9, 3, 11, 5, 2, 10, 3, 2, 2, 2, 2, 3, 10, 2, 5, 11, 3, 9, 3, 10, 8, 4, 2, 5, 0, 5, 11, 7, 11, 9, 2, 3, 7, 6, 9, 7, 6, 3, 6, 1, 10, 0, 8, 8, 11, 9, 4, 1, 1, 2, 4, 10, 5, 5, 7, 0, 4, 4, 5, 4, 1, 11, 0, 6, 7, 7, 9, 11, 5, 8, 9, 5, 3, 2, 10, 11, 3, 4, 0, 7, 2, 6, 6, 1, 8, 9, 1, 10, 7, 4, 1, 6, 9, 8, 3, 11, 0, 6, 8, 10, 1, 8, 0, 10, 0].getD x.val 0

theorem ind193_spec : ∀ x : ZMod 193, x ≠ 0 → x ^ 16 = (49 : ZMod 193) ^ ind193 x := by
  decide +kernel

theorem orderOf_193 : orderOf (49 : ZMod 193) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (193, ζ − 49)`. -/
noncomputable abbrev chi193 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 193) R :=
  resChar 16 (49 : ZMod 193) ind193 ind193_spec orderOf_193 w hw

def pi193 : Fin 4 → ℤ := ![-1, -1, 0, -3]

/-- `π` lies in `𝔭`. -/
theorem pi193_mem : (∑ j : Fin 4, ((pi193 j : ℤ) : ZMod 193) * (49 : ZMod 193) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 193`, so `(π) = 𝔭`. -/
theorem norm193 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi193 w 1 * sig pi193 w 5 * sig pi193 w 7 * sig pi193 w 11 = 193 := by
  simp only [sig, pi193, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((9) * w ^ 48 + (69) * w ^ 44 + (3) * w ^ 42 + (178) * w ^ 40 + (31) * w ^ 38 + (169) * w ^ 36 + (94) * w ^ 34 + (3) * w ^ 32 + (94) * w ^ 30 + (-156) * w ^ 28 + (31) * w ^ 26 + (-155) * w ^ 24 + (3) * w ^ 22 + (13) * w ^ 20 + (206) * w ^ 16 + (1) * w ^ 14 + (205) * w ^ 12 + (7) * w ^ 10 + (3) * w ^ 8 + (7) * w ^ 6 + (-192) * w ^ 4 + (1) * w ^ 2 + (-192) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 193`.** -/
theorem psi193 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi193 w (pow24 w hw)) 1 * alpha (chi193 w (pow24 w hw)) 2 *
        alpha (chi193 w (pow24 w hw)) 9 =
      w ^ chiExp pi193 * sig pi193 w 1 ^ 2 * sig pi193 w 7 ^ 3 * sig pi193 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [17, 0, 20, 0, 13, 0, 14, 0, 11, 0, 16, 0, 14, 0, 16, 0, 23, 0, 18, 0, 17, 0, 12, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [31, 0, 0, 0, 36, 0, 0, 0, 36, 0, 0, 0, 32, 0, 0, 0, 28, 0, 0, 0, 28, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [51, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi193 = 22 by decide +kernel]
  simp only [horner, sig, pi193, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-243) * w ^ 102 + (-1377) * w ^ 98 + (-162) * w ^ 96 + (-2619) * w ^ 94 + (-864) * w ^ 92 + (-2169) * w ^ 90 + (-1458) * w ^ 88 + (57) * w ^ 86 + (-1185) * w ^ 84 + (2090) * w ^ 82 + (-1097) * w ^ 80 + (1840) * w ^ 78 + (-1457) * w ^ 76 + (-1063) * w ^ 74 + (-1179) * w ^ 72 + (-3659) * w ^ 70 + (-49) * w ^ 68 + (-2953) * w ^ 66 + (1022) * w ^ 64 + (97) * w ^ 62 + (998) * w ^ 60 + (2454) * w ^ 58 + (-385) * w ^ 56 + (2102) * w ^ 54 + (-19803) * w ^ 52 + (-26158) * w ^ 50 + (-64859) * w ^ 48 + (-103554) * w ^ 46 + (-138264) * w ^ 44 + (-199685) * w ^ 42 + (-239713) * w ^ 40 + (-285573) * w ^ 38 + (-337608) * w ^ 36 + (-372122) * w ^ 34 + (-433650) * w ^ 32 + (-467517) * w ^ 30 + (-492545) * w ^ 28 + (-519466) * w ^ 26 + (-495527) * w ^ 24 + (-475639) * w ^ 22 + (-439056) * w ^ 20 + (-382586) * w ^ 18 + (-331611) * w ^ 16 + (-298708) * w ^ 14 + (-237232) * w ^ 12 + (-211338) * w ^ 10 + (-150276) * w ^ 8 + (-112608) * w ^ 6 + (-78642) * w ^ 4 + (-31620) * w ^ 2 + (-26877) * w ^ 0) * hw

/-! #### `p = 229`: `r = 140`, `π = [3, -1, 0, 3]` -/

instance fact_prime_229 : Fact (Nat.Prime 229) := ⟨by norm_num⟩

/-- `ind x` with `x^19 = 140^(ind x)` in `𝔽_229`. -/
def ind229 (x : ZMod 229) : ℕ := [0, 0, 9, 4, 6, 2, 1, 11, 3, 8, 11, 6, 10, 9, 8, 6, 0, 0, 5, 8, 8, 3, 3, 1, 7, 4, 6, 0, 5, 1, 3, 5, 9, 10, 9, 1, 2, 4, 5, 1, 5, 11, 0, 0, 0, 10, 10, 11, 4, 10, 1, 4, 3, 0, 9, 8, 2, 0, 10, 5, 0, 0, 2, 7, 6, 11, 7, 7, 6, 5, 10, 2, 11, 1, 1, 8, 2, 5, 10, 11, 2, 4, 8, 4, 9, 2, 9, 5, 9, 1, 7, 8, 7, 9, 8, 10, 1, 10, 7, 2, 10, 9, 1, 10, 0, 5, 9, 3, 6, 3, 5, 8, 11, 1, 9, 3, 7, 5, 2, 11, 9, 0, 9, 3, 11, 6, 4, 7, 3, 4, 8, 1, 4, 7, 4, 2, 3, 1, 2, 1, 7, 3, 11, 3, 8, 3, 10, 2, 10, 8, 5, 4, 11, 8, 2, 7, 7, 5, 8, 4, 11, 0, 1, 1, 5, 0, 1, 8, 6, 6, 11, 4, 6, 8, 2, 3, 6, 9, 10, 7, 4, 10, 5, 4, 4, 6, 6, 6, 5, 11, 7, 11, 10, 8, 7, 3, 4, 3, 11, 9, 7, 11, 6, 0, 10, 1, 7, 9, 9, 2, 2, 11, 6, 6, 0, 2, 3, 4, 0, 5, 2, 9, 5, 7, 8, 0, 10, 3, 6].getD x.val 0

theorem ind229_spec : ∀ x : ZMod 229, x ≠ 0 → x ^ 19 = (140 : ZMod 229) ^ ind229 x := by
  decide +kernel

theorem orderOf_229 : orderOf (140 : ZMod 229) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (229, ζ − 140)`. -/
noncomputable abbrev chi229 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 229) R :=
  resChar 19 (140 : ZMod 229) ind229 ind229_spec orderOf_229 w hw

def pi229 : Fin 4 → ℤ := ![3, -1, 0, 3]

/-- `π` lies in `𝔭`. -/
theorem pi229_mem : (∑ j : Fin 4, ((pi229 j : ℤ) : ZMod 229) * (140 : ZMod 229) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 229`, so `(π) = 𝔭`. -/
theorem norm229 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi229 w 1 * sig pi229 w 5 * sig pi229 w 7 * sig pi229 w 11 = 229 := by
  simp only [sig, pi229, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((9) * w ^ 48 + (-51) * w ^ 44 + (9) * w ^ 42 + (58) * w ^ 40 + (-75) * w ^ 38 + (49) * w ^ 36 + (114) * w ^ 34 + (-27) * w ^ 32 + (114) * w ^ 30 + (14) * w ^ 28 + (-75) * w ^ 26 + (23) * w ^ 24 + (9) * w ^ 22 + (-99) * w ^ 20 + (220) * w ^ 16 + (-27) * w ^ 14 + (211) * w ^ 12 + (135) * w ^ 10 + (-27) * w ^ 8 + (135) * w ^ 6 + (-148) * w ^ 4 + (-27) * w ^ 2 + (-148) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 229`.** -/
theorem psi229 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi229 w (pow24 w hw)) 1 * alpha (chi229 w (pow24 w hw)) 2 *
        alpha (chi229 w (pow24 w hw)) 9 =
      w ^ chiExp pi229 * sig pi229 w 1 ^ 2 * sig pi229 w 7 ^ 3 * sig pi229 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [18, 0, 14, 0, 19, 0, 13, 0, 17, 0, 23, 0, 23, 0, 23, 0, 14, 0, 21, 0, 22, 0, 20, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [41, 0, 0, 0, 37, 0, 0, 0, 33, 0, 0, 0, 34, 0, 0, 0, 39, 0, 0, 0, 43, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [49, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi229 = 16 by decide +kernel]
  simp only [horner, sig, pi229, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((243) * w ^ 96 + (-891) * w ^ 92 + (486) * w ^ 90 + (351) * w ^ 88 + (-1620) * w ^ 86 + (585) * w ^ 84 + (162) * w ^ 82 + (-453) * w ^ 80 + (1467) * w ^ 78 + (-274) * w ^ 76 + (-2361) * w ^ 74 + (1388) * w ^ 72 + (771) * w ^ 70 + (-5601) * w ^ 68 + (1485) * w ^ 66 + (-185) * w ^ 64 + (-2085) * w ^ 62 + (3661) * w ^ 60 + (-1374) * w ^ 58 + (-879) * w ^ 56 + (1686) * w ^ 54 + (-49092) * w ^ 52 + (-61501) * w ^ 50 + (-147312) * w ^ 48 + (-195455) * w ^ 46 + (-307280) * w ^ 44 + (-375781) * w ^ 42 + (-488488) * w ^ 40 + (-559590) * w ^ 38 + (-634243) * w ^ 36 + (-718853) * w ^ 34 + (-764877) * w ^ 32 + (-852865) * w ^ 30 + (-808386) * w ^ 28 + (-882419) * w ^ 26 + (-791388) * w ^ 24 + (-771107) * w ^ 22 + (-682997) * w ^ 20 + (-596187) * w ^ 18 + (-499051) * w ^ 16 + (-425859) * w ^ 14 + (-337515) * w ^ 12 + (-266161) * w ^ 10 + (-200655) * w ^ 8 + (-120953) * w ^ 6 + (-106967) * w ^ 4 + (-28126) * w ^ 2 + (-36162) * w ^ 0) * hw

/-! #### `p = 241`: `r = 237`, `π = [4, 1, 0, 0]` -/

instance fact_prime_241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩

/-- `ind x` with `x^20 = 237^(ind x)` in `𝔽_241`. -/
def ind241 (x : ZMod 241) : ℕ := [0, 0, 10, 2, 8, 6, 0, 1, 6, 4, 4, 1, 10, 11, 11, 8, 4, 3, 2, 1, 2, 3, 11, 9, 8, 0, 9, 6, 9, 10, 6, 7, 2, 3, 1, 7, 0, 1, 11, 1, 0, 6, 1, 3, 9, 10, 7, 6, 6, 2, 10, 5, 7, 2, 4, 7, 7, 3, 8, 10, 4, 6, 5, 5, 0, 5, 1, 10, 11, 11, 5, 7, 10, 9, 11, 2, 9, 2, 11, 6, 10, 8, 4, 4, 11, 9, 1, 0, 7, 7, 8, 0, 5, 9, 4, 7, 4, 8, 0, 5, 8, 3, 3, 9, 5, 9, 0, 8, 2, 11, 5, 3, 5, 10, 1, 3, 6, 3, 8, 4, 2, 2, 4, 8, 3, 6, 3, 1, 10, 5, 3, 5, 11, 2, 8, 0, 9, 5, 9, 3, 3, 8, 5, 0, 8, 4, 7, 4, 9, 5, 0, 8, 7, 7, 0, 1, 9, 11, 4, 4, 8, 10, 6, 11, 2, 9, 2, 11, 9, 10, 7, 5, 11, 11, 10, 1, 5, 0, 5, 5, 6, 4, 10, 8, 3, 7, 7, 4, 2, 7, 5, 10, 2, 6, 6, 7, 10, 9, 3, 1, 6, 0, 1, 11, 1, 0, 7, 1, 3, 2, 7, 6, 10, 9, 6, 9, 0, 8, 9, 11, 3, 2, 1, 2, 3, 4, 8, 11, 11, 10, 1, 4, 4, 6, 1, 0, 6, 8, 2, 10, 0].getD x.val 0

theorem ind241_spec : ∀ x : ZMod 241, x ≠ 0 → x ^ 20 = (237 : ZMod 241) ^ ind241 x := by
  decide +kernel

theorem orderOf_241 : orderOf (237 : ZMod 241) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (241, ζ − 237)`. -/
noncomputable abbrev chi241 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 241) R :=
  resChar 20 (237 : ZMod 241) ind241 ind241_spec orderOf_241 w hw

def pi241 : Fin 4 → ℤ := ![4, 1, 0, 0]

/-- `π` lies in `𝔭`. -/
theorem pi241_mem : (∑ j : Fin 4, ((pi241 j : ℤ) : ZMod 241) * (237 : ZMod 241) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 241`, so `(π) = 𝔭`. -/
theorem norm241 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi241 w 1 * sig pi241 w 5 * sig pi241 w 7 * sig pi241 w 11 = 241 := by
  simp only [sig, pi241, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((1) * w ^ 40 + (4) * w ^ 38 + (1) * w ^ 36 + (4) * w ^ 34 + (4) * w ^ 30 + (15) * w ^ 28 + (4) * w ^ 26 + (31) * w ^ 24 + (16) * w ^ 20 + (17) * w ^ 16 + (64) * w ^ 14 + (1) * w ^ 12 + (64) * w ^ 10 + (64) * w ^ 6 + (15) * w ^ 4 + (64) * w ^ 2 + (15) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 241`.** -/
theorem psi241 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi241 w (pow24 w hw)) 1 * alpha (chi241 w (pow24 w hw)) 2 *
        alpha (chi241 w (pow24 w hw)) 9 =
      w ^ chiExp pi241 * sig pi241 w 1 ^ 2 * sig pi241 w 7 ^ 3 * sig pi241 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [21, 0, 17, 0, 20, 0, 18, 0, 21, 0, 21, 0, 16, 0, 26, 0, 25, 0, 24, 0, 16, 0, 14, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [37, 0, 0, 0, 43, 0, 0, 0, 45, 0, 0, 0, 42, 0, 0, 0, 37, 0, 0, 0, 35, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [67, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi241 = 34 by decide +kernel]
  simp only [horner, sig, pi241, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((-1) * w ^ 94 + (-8) * w ^ 92 + (-17) * w ^ 90 + (-8) * w ^ 88 + (-16) * w ^ 86 + (1) * w ^ 82 + (-4) * w ^ 80 + (-79) * w ^ 78 + (-196) * w ^ 76 + (-80) * w ^ 74 + (-196) * w ^ 72 + (-33) * w ^ 70 + (-64) * w ^ 68 + (-1) * w ^ 66 + (-252) * w ^ 64 + (-736) * w ^ 62 + (-188) * w ^ 60 + (-783) * w ^ 58 + (-320) * w ^ 56 + (-815) * w ^ 54 + (-30576) * w ^ 52 + (-35264) * w ^ 50 + (-115476) * w ^ 48 + (-150883) * w ^ 46 + (-262144) * w ^ 44 + (-321505) * w ^ 42 + (-461214) * w ^ 40 + (-519188) * w ^ 38 + (-649220) * w ^ 36 + (-734663) * w ^ 34 + (-826464) * w ^ 32 + (-943363) * w ^ 30 + (-945867) * w ^ 28 + (-1064010) * w ^ 26 + (-963226) * w ^ 24 + (-1002534) * w ^ 22 + (-867604) * w ^ 20 + (-830115) * w ^ 18 + (-678338) * w ^ 16 + (-617850) * w ^ 14 + (-498406) * w ^ 12 + (-389131) * w ^ 10 + (-319557) * w ^ 8 + (-180808) * w ^ 6 + (-162140) * w ^ 4 + (-42143) * w ^ 2 + (-52059) * w ^ 0) * hw

/-! #### `p = 277`: `r = 35`, `π = [2, 1, 0, -4]` -/

instance fact_prime_277 : Fact (Nat.Prime 277) := ⟨by norm_num⟩

/-- `ind x` with `x^23 = 35^(ind x)` in `𝔽_277`. -/
def ind277 (x : ZMod 277) : ℕ := [0, 0, 3, 8, 6, 1, 11, 10, 9, 4, 4, 7, 2, 6, 1, 9, 0, 7, 7, 0, 7, 6, 10, 4, 5, 2, 9, 0, 4, 2, 0, 11, 3, 3, 10, 11, 10, 3, 3, 2, 10, 6, 9, 7, 1, 5, 7, 2, 8, 8, 5, 3, 0, 7, 3, 8, 7, 8, 5, 6, 3, 3, 2, 2, 6, 7, 6, 4, 1, 0, 2, 4, 1, 3, 6, 10, 6, 5, 5, 8, 1, 8, 9, 2, 0, 8, 10, 10, 4, 2, 8, 4, 10, 7, 5, 1, 11, 5, 11, 11, 8, 1, 6, 7, 3, 7, 10, 5, 6, 9, 11, 11, 10, 6, 11, 5, 8, 10, 9, 5, 6, 2, 6, 2, 5, 3, 5, 7, 9, 3, 10, 0, 9, 10, 7, 1, 4, 11, 3, 9, 5, 10, 7, 1, 4, 3, 6, 4, 9, 3, 1, 11, 9, 11, 8, 0, 8, 0, 11, 3, 4, 2, 11, 5, 0, 4, 5, 5, 3, 0, 11, 4, 1, 9, 1, 0, 7, 2, 5, 5, 11, 5, 7, 11, 1, 4, 10, 2, 8, 10, 4, 4, 2, 6, 8, 3, 2, 7, 2, 11, 11, 0, 4, 0, 9, 7, 10, 8, 6, 7, 10, 0, 1, 0, 8, 8, 9, 9, 0, 11, 2, 1, 2, 9, 1, 6, 9, 11, 2, 2, 8, 1, 11, 7, 1, 3, 0, 4, 8, 9, 9, 4, 5, 4, 9, 9, 5, 6, 8, 10, 6, 3, 8, 11, 10, 4, 0, 1, 6, 1, 1, 6, 3, 7, 0, 8, 1, 10, 10, 3, 4, 5, 7, 0, 2, 9, 6].getD x.val 0

theorem ind277_spec : ∀ x : ZMod 277, x ≠ 0 → x ^ 23 = (35 : ZMod 277) ^ ind277 x := by
  decide +kernel

theorem orderOf_277 : orderOf (35 : ZMod 277) = 12 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)

/-- The residue symbol `(·/𝔭)₁₂` at `𝔭 = (277, ζ − 35)`. -/
noncomputable abbrev chi277 (w : R) (hw : w ^ 24 = 1) : MulChar (ZMod 277) R :=
  resChar 23 (35 : ZMod 277) ind277 ind277_spec orderOf_277 w hw

def pi277 : Fin 4 → ℤ := ![2, 1, 0, -4]

/-- `π` lies in `𝔭`. -/
theorem pi277_mem : (∑ j : Fin 4, ((pi277 j : ℤ) : ZMod 277) * (35 : ZMod 277) ^ j.val) = 0 := by
  decide +kernel

/-- `N(π) = 277`, so `(π) = 𝔭`. -/
theorem norm277 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    sig pi277 w 1 * sig pi277 w 5 * sig pi277 w 7 * sig pi277 w 11 = 277 := by
  simp only [sig, pi277, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((16) * w ^ 48 + (-120) * w ^ 44 + (-8) * w ^ 42 + (185) * w ^ 40 + (90) * w ^ 38 + (169) * w ^ 36 + (-190) * w ^ 34 + (-16) * w ^ 32 + (-190) * w ^ 30 + (-117) * w ^ 28 + (90) * w ^ 26 + (-113) * w ^ 24 + (-8) * w ^ 22 + (-60) * w ^ 20 + (317) * w ^ 16 + (8) * w ^ 14 + (313) * w ^ 12 + (-56) * w ^ 10 + (-16) * w ^ 8 + (-56) * w ^ 6 + (-261) * w ^ 4 + (8) * w ^ 2 + (-261) * w ^ 0) * hw

/-- **`ψ(𝔭) = χ_f(π) π^T` at `p = 277`.** -/
theorem psi277 (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0) :
    alpha (chi277 w (pow24 w hw)) 1 * alpha (chi277 w (pow24 w hw)) 2 *
        alpha (chi277 w (pow24 w hw)) 9 =
      w ^ chiExp pi277 * sig pi277 w 1 ^ 2 * sig pi277 w 7 ^ 3 * sig pi277 w 11 := by
  rw [alpha_eq_horner _ _ _ _ _ _ _ 1 one_ne_zero [22, 0, 31, 0, 24, 0, 27, 0, 24, 0, 22, 0, 19, 0, 16, 0, 27, 0, 23, 0, 21, 0, 19, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 2 two_ne_zero [41, 0, 0, 0, 47, 0, 0, 0, 51, 0, 0, 0, 50, 0, 0, 0, 45, 0, 0, 0, 41, 0, 0, 0] rfl (by decide +kernel),
    alpha_eq_horner _ _ _ _ _ _ _ 9 (by norm_num) [73, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0] rfl (by decide +kernel),
    show chiExp pi277 = 34 by decide +kernel]
  simp only [horner, sig, pi277, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.reduceMul, Nat.reduceMod]
  push_cast
  linear_combination ((1024) * w ^ 114 + (-4352) * w ^ 110 + (-1024) * w ^ 108 + (384) * w ^ 106 + (4096) * w ^ 104 + (2272) * w ^ 102 + (640) * w ^ 100 + (1332) * w ^ 98 + (-3392) * w ^ 96 + (-205) * w ^ 94 + (5436) * w ^ 92 + (-193) * w ^ 90 + (-436) * w ^ 88 + (-9316) * w ^ 86 + (-2576) * w ^ 84 + (-2179) * w ^ 82 + (-610) * w ^ 80 + (5961) * w ^ 78 + (854) * w ^ 76 + (1644) * w ^ 74 + (886) * w ^ 72 + (1195) * w ^ 70 + (6552) * w ^ 68 + (-1997) * w ^ 66 + (1778) * w ^ 64 + (-4536) * w ^ 62 + (-4134) * w ^ 60 + (-1975) * w ^ 58 + (-3848) * w ^ 56 + (2641) * w ^ 54 + (-60334) * w ^ 52 + (-62900) * w ^ 50 + (-192846) * w ^ 48 + (-270453) * w ^ 46 + (-387844) * w ^ 44 + (-554065) * w ^ 42 + (-659036) * w ^ 40 + (-830034) * w ^ 38 + (-954672) * w ^ 36 + (-1108084) * w ^ 34 + (-1270527) * w ^ 32 + (-1393036) * w ^ 30 + (-1464561) * w ^ 28 + (-1554161) * w ^ 26 + (-1476828) * w ^ 24 + (-1445178) * w ^ 22 + (-1343139) * w ^ 20 + (-1184010) * w ^ 18 + (-1069397) * w ^ 16 + (-925122) * w ^ 14 + (-774597) * w ^ 12 + (-642108) * w ^ 10 + (-462198) * w ^ 8 + (-335879) * w ^ 6 + (-213160) * w ^ 4 + (-92783) * w ^ 2 + (-65846) * w ^ 0) * hw

end TauTrack.Zeta12.JacobiHecke
