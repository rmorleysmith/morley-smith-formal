module

public import TauTrack.PsiRankinSelberg.EisensteinDual
public import TauTrack.PsiRankinSelberg.ShimuraContinuation

/-!
# The dual weight of `φ_η`: a Gauss sum supported on `12 ∣ c`

S69 stage 5(c) (`docs/S69-RANKIN-SELBERG-P.md`). The functional equation of stage 5(b),
`Λ_I(φ_η, 2 − s) = 144^{−1} Λ_I(φ_η', s)` (`shimuraΛ_two_sub`), has on its right the symplectic
Fourier transform `φ_η'` of `φ_η(c, d) = η(d)`. Here it is made explicit.

* **The transform** (`symplFT_etaWeight`): `φ_η'(c, d) = 144 [d = 0] G(c)`, with the Gauss sum
  `G(c) = Σ_{r mod 144} η(r) e(rc/144)` (`gaussEta`).
* **The support** (`gaussEta_intCast`): `η` has period 12, so `G(c) = e(12c/144) G(c)` and `G(c)`
  vanishes unless `12 ∣ c`; then `G(12K) = 12 Σ_{a < 12} η(a) e(aK/12)`.
* **The values** (`gaussEta_twelve_mul`): `G(12K) = 24 i χ₋₄(K) (1 − 3 [3 ∣ K])`.

So the dual series `Σ φ_η'(c, d) P Q^{−s}` runs over `144 ∣ d` and `12 ∣ c`, with the weight
`24 i χ₋₄(c/12)(1 − 3[36 ∣ c])` on `c`. Standard axioms only.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.PsiRankinSelberg.DualWeight

open TwistTheta ShimuraInputs EisensteinDual ShimuraContinuation

/-- **The Gauss sum of `η`**: `G(c) = Σ_{r mod 144} η(r) e(rc/144)`. -/
noncomputable def gaussEta (c : ZMod 144) : ℂ :=
  ∑ r : ZMod 144, etaShimura r * ZMod.stdAddChar (r * c)

/-- **The symplectic Fourier transform of `φ_η`**: `φ_η'(c, d) = 144 [d = 0] G(c)`. -/
theorem symplFT_etaWeight (w : ZMod 144 × ZMod 144) :
    symplFT etaWeight w = (if w.2 = 0 then 144 else 0) * gaussEta w.1 := by
  have h1 : ∑ a : ZMod 144, ZMod.stdAddChar (a * -w.2) =
      ((if -w.2 = 0 then Fintype.card (ZMod 144) else 0 : ℕ) : ℂ) :=
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 144)
  have e : symplFT etaWeight w = (∑ a : ZMod 144, ZMod.stdAddChar (a * -w.2)) * gaussEta w.1 := by
    rw [symplFT, Fintype.sum_prod_type, gaussEta, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [etaWeight, sub_eq_add_neg, AddChar.map_add_eq_mul, ← mul_neg]
    ring
  rw [e, h1]
  simp only [neg_eq_zero]
  split_ifs <;> simp [ZMod.card]

/-! ### The support: `12 ∣ c` -/

/-- `η` has period 12. -/
theorem etaShimura_twelve_mul_add (a b : ℕ) :
    etaShimura ((12 * b + a : ℕ) : ZMod 144) = etaShimura (a : ZMod 144) := by
  rw [show ((12 * b + a : ℕ) : ZMod 144) = (((12 * b + a : ℕ) : ℤ) : ZMod 144) by simp,
    show ((a : ℕ) : ZMod 144) = (((a : ℕ) : ℤ) : ZMod 144) by simp,
    etaShimura_intCast, etaShimura_intCast, chiFour_intCast_eq, chiFour_intCast_eq]
  have h3 : (3 : ℤ) ∣ ((12 * b + a : ℕ) : ℤ) ↔ (3 : ℤ) ∣ ((a : ℕ) : ℤ) := by omega
  have h2 : ((12 * b + a : ℕ) : ℤ) % 2 = ((a : ℕ) : ℤ) % 2 := by omega
  have h4 : ((12 * b + a : ℕ) : ℤ) % 4 = ((a : ℕ) : ℤ) % 4 := by omega
  simp only [h3, h2, h4]

/-- A sum over `n < 12m` splits as `n = 12b + a`. -/
theorem sum_range_twelve_mul (f : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ Finset.range (12 * m), f n = ∑ b ∈ Finset.range m, ∑ a ∈ Finset.range 12, f (12 * b + a) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Nat.mul_succ, Finset.sum_range_add, hm]
    exact (Finset.sum_range_succ (fun b ↦ ∑ a ∈ Finset.range 12, f (12 * b + a)) m).symm

/-- The geometric sum of `e(bC/12)` over `b < 12`. -/
theorem sum_exp_twelve (C : ℤ) :
    ∑ b ∈ Finset.range 12, cexp (2 * π * I * b * C / 12) = if (12 : ℤ) ∣ C then 12 else 0 := by
  set x := cexp (2 * π * I * C / 12) with hx
  have hpow : ∀ b : ℕ, cexp (2 * π * I * b * C / 12) = x ^ b := by
    intro b
    rw [hx, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : x = 1 := by
      rw [hx, Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    simp [this]
  · have hx1 : x ≠ 1 := by
      intro h1
      rw [hx, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hk' : (C : ℂ) = 12 * k := by
        have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        apply mul_left_cancel₀ h2
        linear_combination 12 * hk
      exact h ⟨k, by exact_mod_cast hk'⟩
    have hx12 : x ^ 12 = 1 := by
      rw [hx, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      exact ⟨C, by push_cast; ring⟩
    rw [geom_sum_eq hx1, hx12, sub_self, zero_div]

/-- **`G(c)` is supported on `12 ∣ c`**: `G(C) = [12 ∣ C] · 12 Σ_{a < 12} η(a) e(aC/144)`. -/
theorem gaussEta_intCast (C : ℤ) :
    gaussEta (C : ZMod 144) = (if (12 : ℤ) ∣ C then 12 else 0) *
      ∑ a ∈ Finset.range 12, etaShimura (a : ZMod 144) * cexp (2 * π * I * a * C / 144) := by
  have h0 : gaussEta (C : ZMod 144) = ∑ n ∈ Finset.range 144,
      etaShimura (n : ZMod 144) * cexp (2 * π * I * n * C / 144) := by
    rw [gaussEta, Finset.sum_range]
    show ∑ r : Fin 144, _ = ∑ i : Fin 144, _
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    have hr : ((r.val : ℕ) : ZMod 144) = r := ZMod.natCast_zmod_val (n := 144) r
    conv_lhs => rw [← hr]
    have : ((r.val : ℕ) : ZMod 144) * (C : ZMod 144) = (((r.val : ℤ) * C : ℤ) : ZMod 144) := by
      push_cast; ring
    rw [this, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  rw [h0, show Finset.range 144 = Finset.range (12 * 12) from rfl, sum_range_twelve_mul,
    ← sum_exp_twelve C, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [etaShimura_twelve_mul_add,
    show ∀ x y z : ℂ, x * (y * z) = y * (x * z) from fun x y z ↦ by ring, ← Complex.exp_add]
  refine congrArg _ (congrArg cexp ?_)
  push_cast
  ring

/-! ### The values -/

/-- `ζ = e(1/12) = (√3 + i)/2`. -/
theorem exp_two_pi_div_twelve : cexp (2 * π * I / 12) = ((Real.sqrt 3 : ℂ) + I) / 2 := by
  have : 2 * π * I / 12 = ((π / 6 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  push_cast
  ring

/-- `e(m/12) = ζ^{m mod 12}`. -/
theorem exp_two_pi_mul_div_twelve (m : ℕ) :
    cexp (2 * π * I * m / 12) = (((Real.sqrt 3 : ℂ) + I) / 2) ^ (m % 12) := by
  have h12 : cexp (2 * π * I / 12) ^ 12 = 1 := by
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩
  rw [← exp_two_pi_div_twelve, ← Complex.exp_natCast_mul]
  conv_lhs => rw [← Nat.div_add_mod m 12]
  rw [show 2 * π * I * ((12 * (m / 12) + m % 12 : ℕ) : ℂ) / 12 =
      ((m / 12 : ℕ) * 12 : ℕ) * (2 * π * I / 12) + ((m % 12 : ℕ) : ℂ) * (2 * π * I / 12) by
    push_cast; ring, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul, pow_mul', h12, one_pow,
    one_mul]

/-- The value table of `η(a)` for `a < 12`. -/
theorem etaShimura_small (a : ℕ) (ha : a < 12) :
    etaShimura (a : ZMod 144) =
      if a = 1 ∨ a = 5 then 1 else if a = 7 ∨ a = 11 then -1 else 0 := by
  rw [show ((a : ℕ) : ZMod 144) = (((a : ℕ) : ℤ) : ZMod 144) by simp, etaShimura_intCast,
    chiFour_intCast_eq]
  interval_cases a <;> norm_num

/-! #### The powers of `ζ = (√3 + i)/2` -/

section Table

local notation "ζ" => ((Real.sqrt 3 : ℂ) + I) / 2
local notation "x" => (Real.sqrt 3 : ℂ)

theorem sqrt_three_sq_complex : x ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem zeta_pow_zero : ζ ^ 0 = 1 := pow_zero _
theorem zeta_pow_one : ζ ^ 1 = (x + I) / 2 := pow_one _
theorem zeta_pow_two : ζ ^ 2 = (1 + x * I) / 2 := by
  rw [pow_succ, zeta_pow_one]
  linear_combination (1 / 4 : ℂ) * sqrt_three_sq_complex + (1 / 4 : ℂ) * I_sq
theorem zeta_pow_three : ζ ^ 3 = I := by
  rw [pow_succ, zeta_pow_two]
  linear_combination (I / 4) * sqrt_three_sq_complex + (x / 4) * I_sq
theorem zeta_pow_four : ζ ^ 4 = (x * I - 1) / 2 := by
  rw [pow_succ, zeta_pow_three]
  linear_combination (1 / 2 : ℂ) * I_sq
theorem zeta_pow_five : ζ ^ 5 = (-x + I) / 2 := by
  rw [pow_succ, zeta_pow_four]
  linear_combination (I / 4) * sqrt_three_sq_complex + (x / 4) * I_sq
theorem zeta_pow_six : ζ ^ 6 = -1 := by
  rw [pow_succ, zeta_pow_five]
  linear_combination (-1 / 4 : ℂ) * sqrt_three_sq_complex + (1 / 4 : ℂ) * I_sq
theorem zeta_pow_seven : ζ ^ 7 = -(x + I) / 2 := by
  rw [pow_succ, zeta_pow_six]; ring
theorem zeta_pow_eight : ζ ^ 8 = -(1 + x * I) / 2 := by
  rw [pow_succ, zeta_pow_seven]
  linear_combination (-1 / 4 : ℂ) * sqrt_three_sq_complex + (-1 / 4 : ℂ) * I_sq
theorem zeta_pow_nine : ζ ^ 9 = -I := by
  rw [pow_succ, zeta_pow_eight]
  linear_combination (-I / 4) * sqrt_three_sq_complex + (-x / 4) * I_sq
theorem zeta_pow_ten : ζ ^ 10 = (1 - x * I) / 2 := by
  rw [pow_succ, zeta_pow_nine]
  linear_combination (-1 / 2 : ℂ) * I_sq
theorem zeta_pow_eleven : ζ ^ 11 = (x - I) / 2 := by
  rw [pow_succ, zeta_pow_ten]
  linear_combination (-I / 4) * sqrt_three_sq_complex + (-x / 4) * I_sq

end Table

/-- `χ₋₄` at a natural number. -/
theorem chiFour_natCast_eq (k : ℕ) :
    chiFour (k : ZMod 4) = if k % 2 = 0 then 0 else if k % 4 = 1 then 1 else -1 := by
  rw [show ((k : ℕ) : ZMod 4) = (((k : ℕ) : ℤ) : ZMod 4) by simp, chiFour_intCast_eq]
  have h2 : ((k : ℤ) % 2 = 0) ↔ k % 2 = 0 := by omega
  have h4 : ((k : ℤ) % 4 = 1) ↔ k % 4 = 1 := by omega
  simp only [h2, h4]

/-- `χ₋₄(K)(1 − 3[3 ∣ K])` for `K < 12`, as a table. -/
noncomputable def gaussTab (K : ℕ) : ℂ :=
  chiFour (K : ZMod 4) * (if 3 ∣ K then -2 else 1)

/-- **The values of `G`**: `G(12K) = 24 i χ₋₄(K)(1 − 3[3 ∣ K])`. -/
theorem gaussEta_twelve_mul (K : ℕ) :
    gaussEta ((12 * K : ℕ) : ZMod 144) = 24 * I * gaussTab (K % 12) := by
  have e := gaussEta_intCast ((12 * K : ℕ) : ℤ)
  simp only [Int.cast_natCast] at e
  have h12 : (12 : ℤ) ∣ ((12 * K : ℕ) : ℤ) := by push_cast; exact Dvd.intro _ rfl
  rw [e, ite_eq_left_of_eq_true _ _ (eq_true h12)]
  have hsum : ∑ a ∈ Finset.range 12, etaShimura (a : ZMod 144) *
      cexp (2 * π * I * a * ((12 * K : ℕ) : ℂ) / 144) =
      ∑ a ∈ Finset.range 12, etaShimura (a : ZMod 144) *
        (((Real.sqrt 3 : ℂ) + I) / 2) ^ ((a * (K % 12)) % 12) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [show 2 * π * I * (a : ℂ) * ((12 * K : ℕ) : ℂ) / 144 = 2 * π * I * ((a * K : ℕ) : ℂ) / 12 by
      push_cast; ring, exp_two_pi_mul_div_twelve]
    congr 1
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    rw [Nat.mul_mod]
  rw [hsum]
  have hK : K % 12 < 12 := Nat.mod_lt _ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gaussTab]
  simp only [etaShimura_small _ (by norm_num : (0 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (1 : ℕ) < 12), etaShimura_small _ (by norm_num : (2 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (3 : ℕ) < 12), etaShimura_small _ (by norm_num : (4 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (5 : ℕ) < 12), etaShimura_small _ (by norm_num : (6 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (7 : ℕ) < 12), etaShimura_small _ (by norm_num : (8 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (9 : ℕ) < 12), etaShimura_small _ (by norm_num : (10 : ℕ) < 12),
    etaShimura_small _ (by norm_num : (11 : ℕ) < 12)]
  rw [chiFour_natCast_eq]
  generalize K % 12 = k at hK ⊢
  interval_cases k <;>
    simp only [Nat.reduceMul, Nat.reduceMod, zeta_pow_zero, zeta_pow_one, zeta_pow_two,
      zeta_pow_three, zeta_pow_four, zeta_pow_five, zeta_pow_six, zeta_pow_seven, zeta_pow_eight,
      zeta_pow_nine, zeta_pow_ten, zeta_pow_eleven] <;>
    norm_num <;> ring

end TauTrack.PsiRankinSelberg.DualWeight
