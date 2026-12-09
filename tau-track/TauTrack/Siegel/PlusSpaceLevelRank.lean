module

public import TauTrack.Siegel.PlusSpaceLevelConverse

/-!
# Phases mod `4N`, Gauss sums, and the rank lemma

Algebra for the image of `J_{k,N} → M_{k−½}(Γ₀(4N))` at odd prime `N`
(`PlusSpaceLevelImage.lean`).

* `phase4N N x = e(x/4N)` for `x ∈ ℤ`; it depends on `x mod 4N`, and `μ² mod 4N` depends on
  `μ mod 2N` (`phase4N_sq_congr`).
* `gauss4N N t = Σ_{μ mod 2N} e(tμ²/4N)`. **Completing the square** (`sum_phase4N_complete`): if
  `uv ≡ 1 (4N)` then `Σ_μ e((−uμ² + 2μν)/4N) = e(vν²/4N) · gauss4N(−u)`; and
  `gauss4N(−d) = gauss4N(−a)` when `ad ≡ 1 (4N)` (`gauss4N_neg_eq`).
* **The rank lemma** (`eq_zero_of_sum_phase4N`): for `N` an odd prime, an even `X` on `ℤ/2N` with
  `Σ_μ e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N` is zero. The proof splits `X` by the parity
  of `μ` (the relations at `a` and `a + 2N`), then sums the relations at `a = 4t + 1` against
  `e(ts/N)` over `t mod N`: one value of `t` is missing (`4t + 1 ≡ 0 (N)`), and a non-square `s` mod
  `N` shows that the missing relation holds too. So `Σ_{μ² ≡ s (N)} e(−μ²/4N) X(μ) = 0` for every
  `s`; on one parity class the roots of `μ² ≡ β² (N)` are `±β` mod `2N`.

The same counting is in Cho–Choie (arXiv:1002.1528, Lemma 4, after C. H. Kim 2006), where it is done
with Ramanujan sums over `(ℤ/4N)ˣ`. For `N = 2` the lemma is false: `e(−4a/8) = −1` for every odd
`a`, so `μ = 0` and `μ = 2` are not separated.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel.PlusSpace

variable (N : ℕ)

/-! ## The phase `e(x/4N)` -/

/-- `e(x/4N) = exp(2πi x/4N)` for `x ∈ ℤ`. -/
noncomputable def phase4N (x : ℤ) : ℂ := cexp (2 * π * I * x / (4 * N))

theorem phase4N_add (x y : ℤ) : phase4N N (x + y) = phase4N N x * phase4N N y := by
  unfold phase4N
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase4N_zero : phase4N N 0 = 1 := by simp [phase4N]

theorem phase4N_ne_zero (x : ℤ) : phase4N N x ≠ 0 := Complex.exp_ne_zero _

theorem four_mul_natCast_ne_zero [NeZero N] : (4 * (N : ℂ)) ≠ 0 := by
  have := NeZero.ne N
  exact mul_ne_zero (by norm_num) (by exact_mod_cast this)

/-- `e(x/4N)` depends only on `x mod 4N`. -/
theorem phase4N_congr [NeZero N] {x y : ℤ} (h : (4 * N : ℤ) ∣ x - y) : phase4N N x = phase4N N y := by
  obtain ⟨l, hl⟩ := h
  have hx : x = y + 4 * N * l := by linarith
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold phase4N
  rw [hx, show 2 * π * I * (((y + 4 * N * l : ℤ)) : ℂ) / (4 * N) =
      2 * π * I * y / (4 * N) + (l : ℂ) * (2 * π * I) by
    push_cast
    field_simp [four_mul_natCast_ne_zero N], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

/-- `e(−2Nx/4N) = (−1)^x`. -/
theorem phase4N_neg_two_mul [NeZero N] (x : ℤ) : phase4N N (-(2 * N * x)) = (-1) ^ x := by
  unfold phase4N
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show 2 * π * I * ((-(2 * N * x) : ℤ) : ℂ) / (4 * N) = (x : ℂ) * (-(π * I)) by
    push_cast
    field_simp
    ring, Complex.exp_intCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [show ((-1 : ℂ))⁻¹ = -1 by norm_num]

/-- If `x ≡ y (2N)` then `x² ≡ y² (4N)`. -/
theorem four_mul_dvd_sq_sub_sq {x y : ℤ} (h : (2 * N : ℤ) ∣ x - y) :
    (4 * N : ℤ) ∣ x ^ 2 - y ^ 2 := by
  obtain ⟨l, hl⟩ := h
  have hx : x = y + 2 * N * l := by linarith
  exact ⟨l * (y + N * l), by rw [hx]; ring⟩

theorem two_mul_dvd_val_sub [NeZero N] {μ : ZMod (2 * N)} {x : ℤ} (h : (x : ZMod (2 * N)) = μ) :
    (2 * N : ℤ) ∣ (μ.val : ℤ) - x := by
  have h' : ((μ.val : ℤ) : ZMod (2 * N)) = (x : ZMod (2 * N)) := by rw [h]; simp
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
  rw [show ((2 * N : ℕ) : ℤ) = 2 * N by push_cast; ring] at this
  exact (dvd_neg.mpr this).trans (by rw [neg_sub])

/-- `e(tμ²/4N)` depends only on `μ mod 2N`. -/
theorem phase4N_sq_congr [NeZero N] (t : ℤ) {μ : ZMod (2 * N)} {x : ℤ}
    (h : (x : ZMod (2 * N)) = μ) : phase4N N (t * (μ.val : ℤ) ^ 2) = phase4N N (t * x ^ 2) := by
  apply phase4N_congr
  rw [← mul_sub]
  exact (four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N h)).mul_left t

theorem neg_val_cast [NeZero N] (μ : ZMod (2 * N)) : (((-(μ.val : ℤ)) : ℤ) : ZMod (2 * N)) = -μ := by
  push_cast; simp

/-! ## Gauss sums mod `4N` -/

/-- `gauss4N N t = Σ_{μ mod 2N} e(tμ²/4N)`. -/
noncomputable def gauss4N [NeZero N] (t : ℤ) : ℂ := ∑ μ : ZMod (2 * N), phase4N N (t * (μ.val : ℤ) ^ 2)

/-- **Completing the square**: if `uv ≡ 1 (4N)`, then
`Σ_{μ mod 2N} e((−uμ² + 2μν)/4N) = e(vν²/4N) · Σ_μ e(−uμ²/4N)`. -/
theorem sum_phase4N_complete [NeZero N] {u v : ℤ} (huv : (4 * N : ℤ) ∣ u * v - 1) (ν : ℤ) :
    ∑ μ : ZMod (2 * N), phase4N N (-u * (μ.val : ℤ) ^ 2 + 2 * μ.val * ν) =
      phase4N N (v * ν ^ 2) * gauss4N N (-u) := by
  have hterm : ∀ μ : ZMod (2 * N), phase4N N (-u * (μ.val : ℤ) ^ 2 + 2 * μ.val * ν) =
      phase4N N (v * ν ^ 2) * phase4N N (-u * ((μ - (v * ν : ℤ)).val : ℤ) ^ 2) := by
    intro μ
    have hc : (((μ.val : ℤ) - v * ν : ℤ) : ZMod (2 * N)) = μ - ((v * ν : ℤ) : ZMod (2 * N)) := by
      push_cast; simp
    rw [phase4N_sq_congr N (-u) hc, ← phase4N_add]
    apply phase4N_congr
    obtain ⟨l, hl⟩ := huv
    exact ⟨l * (v * ν ^ 2 - 2 * μ.val * ν), by linear_combination (v * ν ^ 2 - 2 * μ.val * ν) * hl⟩
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.mul_sum, gauss4N]
  exact congrArg _ (Equiv.sum_comp (Equiv.subRight ((v * ν : ℤ) : ZMod (2 * N)))
    (fun μ ↦ phase4N N (-u * (μ.val : ℤ) ^ 2)))

/-- **`gauss4N(−d) = gauss4N(−a)` when `ad ≡ 1 (4N)`**: substitute `μ ↦ aμ`. -/
theorem gauss4N_neg_eq [NeZero N] {a d : ℤ} (had : (4 * N : ℤ) ∣ a * d - 1) :
    gauss4N N (-d) = gauss4N N (-a) := by
  have hu : (a : ZMod (2 * N)) * d = 1 := by
    obtain ⟨l, hl⟩ := had
    have e : a * d = 1 + 2 * N * (2 * l) := by linarith
    rw [← Int.cast_mul, e]
    push_cast
    rw [show (2 * (N : ZMod (2 * N))) = 0 by exact_mod_cast ZMod.natCast_self (2 * N)]
    ring
  let w : (ZMod (2 * N))ˣ := ⟨a, d, hu, (mul_comm _ _).trans hu⟩
  unfold gauss4N
  rw [← Equiv.sum_comp w.mulRight (fun μ ↦ phase4N N (-d * (μ.val : ℤ) ^ 2))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hc : (((μ.val : ℤ) * a : ℤ) : ZMod (2 * N)) = μ * (w : ZMod (2 * N)) := by
    push_cast; simp [w]
  rw [show w.mulRight μ = μ * (w : ZMod (2 * N)) from rfl, phase4N_sq_congr N (-d) hc]
  apply phase4N_congr
  obtain ⟨l, hl⟩ := had
  exact ⟨-(l * (μ.val : ℤ) ^ 2 * a), by linear_combination (-((μ.val : ℤ) ^ 2 * a)) * hl⟩

/-! ## Orthogonality mod `N` -/

/-- `Σ_{t < N} e(tx/N) = N` if `N ∣ x`, else `0`. -/
theorem sum_range_exp_mul [NeZero N] (x : ℤ) :
    ∑ t ∈ Finset.range N, cexp (2 * π * I * t * x / N) = if (N : ℤ) ∣ x then (N : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set ζ : ℂ := cexp (2 * π * I * x / N) with hζ
  have hpow : ∀ t : ℕ, cexp (2 * π * I * t * x / N) = ζ ^ t := by
    intro t
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hζN : ζ ^ N = 1 := by
    rw [hζ, ← Complex.exp_natCast_mul, show (N : ℂ) * (2 * π * I * x / N) = (x : ℂ) * (2 * π * I) by
      field_simp, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hx
  · obtain ⟨l, hl⟩ := hx
    have hζ1 : ζ = 1 := by
      rw [hζ, hl, show 2 * π * I * (((N : ℤ) * l : ℤ) : ℂ) / N = (l : ℂ) * (2 * π * I) by
        push_cast; field_simp, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hx
      refine ⟨n, ?_⟩
      have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have : (x : ℂ) = N * n := by
        field_simp at hn
        linear_combination hn
      exact_mod_cast this
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

/-! ## The rank lemma -/

theorem isCoprime_four_mul_of_odd (hN : N.Prime) {a : ℤ} (ha : Odd a) (haN : ¬ (N : ℤ) ∣ a) :
    IsCoprime a (4 * N) := by
  apply IsCoprime.mul_right
  · obtain ⟨t, rfl⟩ := ha
    exact ⟨2 * t + 1, -(t ^ 2 + t), by ring⟩
  · exact ((Nat.prime_iff_prime_int.mp hN).irreducible.coprime_iff_not_dvd.mpr haN).symm

theorem four_ne_zero_zmod (hN : N.Prime) (hN2 : N ≠ 2) : (4 : ZMod N) ≠ 0 := by
  intro h4
  have h : ((4 : ℕ) : ZMod N) = 0 := by exact_mod_cast h4
  rw [ZMod.natCast_eq_zero_iff] at h
  have h2 : N ∣ 2 := hN.dvd_of_dvd_pow (show N ∣ 2 ^ 2 by simpa using h)
  exact hN2 ((Nat.prime_dvd_prime_iff_eq hN Nat.prime_two).mp h2)

/-- **Step 1 of the rank lemma**: if the relations hold at `a = 4t + 1` for every `t` with
`N ∤ 4t + 1`, then `Σ_{μ² ≡ s (N)} e(−μ²/4N) X(μ) = 0` for every `s`. The relations, summed against
`e(ts/N)` over `t < N`, give `N·Σ_{μ² ≡ s} e(−μ²/4N) X(μ) = e(t₀s/N)·K`, with `K` the relation at the
one missing `t₀`; a non-square `s` gives `K = 0`. -/
theorem sum_sqClass_eq_zero [NeZero N] (hN : N.Prime) (hN2 : N ≠ 2) {X : ZMod (2 * N) → ℂ}
    (h : ∀ t : ℕ, ¬ (N : ℤ) ∣ 4 * t + 1 →
      ∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * X μ = 0) (s : ℤ) :
    ∑ μ : ZMod (2 * N), (if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
      phase4N N (-(μ.val : ℤ) ^ 2) * X μ else 0) = 0 := by
  have : Fact N.Prime := ⟨hN⟩
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h4 := four_ne_zero_zmod N hN hN2
  set t₀ : ℕ := (-(4 : ZMod N)⁻¹).val with ht₀def
  have ht₀N : t₀ < N := ZMod.val_lt _
  have huniq : ∀ t : ℕ, t < N → ((N : ℤ) ∣ 4 * t + 1 ↔ t = t₀) := by
    intro t ht
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h0
      have : (t : ZMod N) = -(4 : ZMod N)⁻¹ := by
        field_simp
        linear_combination h0
      rw [ht₀def, ← this, ZMod.val_natCast_of_lt ht]
    · rintro rfl
      rw [ht₀def, ZMod.natCast_zmod_val]
      field_simp
      ring
  let R : ℕ → ℂ := fun t ↦ ∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * X μ
  let Y : ℤ → ℂ := fun s ↦ ∑ μ : ZMod (2 * N), (if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
      phase4N N (-(μ.val : ℤ) ^ 2) * X μ else 0)
  have key : ∀ s : ℤ, (N : ℂ) * Y s = cexp (2 * π * I * t₀ * s / N) * R t₀ := by
    intro s
    have hS1 : ∑ t ∈ Finset.range N, cexp (2 * π * I * t * s / N) * R t =
        cexp (2 * π * I * t₀ * s / N) * R t₀ := by
      refine Finset.sum_eq_single t₀ (fun t ht hne ↦ ?_) (fun h ↦ absurd (Finset.mem_range.mpr ht₀N) h)
      have hR : R t = 0 := h t fun hd ↦ hne ((huniq t (Finset.mem_range.mp ht)).mp hd)
      rw [hR, mul_zero]
    have hS2 : ∑ t ∈ Finset.range N, cexp (2 * π * I * t * s / N) * R t = (N : ℂ) * Y s := by
      simp only [R, Y, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hfac : ∀ t : ℕ, cexp (2 * π * I * t * s / N) *
          (phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * X μ) =
          phase4N N (-(μ.val : ℤ) ^ 2) * X μ *
            cexp (2 * π * I * t * ((s - (μ.val : ℤ) ^ 2 : ℤ) : ℂ) / N) := by
        intro t
        have e : cexp (2 * π * I * t * s / N) * phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) =
            phase4N N (-(μ.val : ℤ) ^ 2) *
              cexp (2 * π * I * t * ((s - (μ.val : ℤ) ^ 2 : ℤ) : ℂ) / N) := by
          unfold phase4N
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          field_simp
          ring
        linear_combination X μ * e
      simp_rw [hfac]
      rw [← Finset.mul_sum, sum_range_exp_mul]
      have hiff : (N : ℤ) ∣ s - (μ.val : ℤ) ^ 2 ↔ (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - s := by
        rw [← dvd_neg, neg_sub]
      split_ifs with h1 h2 h2
      · ring
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · ring
    rw [← hS2, hS1]
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod N) (by rw [ZMod.ringChar_zmod_n]; exact hN2)
  have hY1 : Y (b.val : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hd
    exfalso
    revert hd
    intro hd
    apply hb
    refine ⟨(μ.val : ZMod N), ?_⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hd
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    linear_combination -this
  have hK : R t₀ = 0 := by
    have := key (b.val : ℤ)
    rw [hY1, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)
  have := key s
  rw [hK, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hN0

/-- `e(−2Nx²/4N) = (−1)^x`. -/
theorem phase4N_neg_two_mul_sq [NeZero N] (x : ℕ) :
    phase4N N (-(2 * N * (x : ℤ) ^ 2)) = (-1) ^ x := by
  rw [phase4N_neg_two_mul]
  rw [show ((x : ℤ) ^ 2) = ((x * x : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
  rcases Nat.even_or_odd x with hx | hx <;> simp [hx.neg_one_pow]

theorem eq_of_two_mul_dvd_sub [NeZero N] {μ ν : ZMod (2 * N)} (h : (2 * N : ℤ) ∣ (μ.val : ℤ) - ν.val) :
    μ = ν := by
  have h' : ((μ.val : ℤ) : ZMod (2 * N)) = ((ν.val : ℤ) : ZMod (2 * N)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨l, hl⟩ := h
    exact ⟨-l, by push_cast; linarith⟩
  simpa using h'

theorem eq_neg_of_two_mul_dvd_add [NeZero N] {μ ν : ZMod (2 * N)}
    (h : (2 * N : ℤ) ∣ (μ.val : ℤ) + ν.val) : μ = -ν := by
  have h' : ((μ.val : ℤ) : ZMod (2 * N)) = ((-(ν.val : ℤ) : ℤ) : ZMod (2 * N)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨l, hl⟩ := h
    exact ⟨-l, by push_cast; linarith⟩
  rw [neg_val_cast] at h'
  simpa using h'

theorem neg_val_mod_two [NeZero N] (μ : ZMod (2 * N)) : (-μ).val % 2 = μ.val % 2 := by
  rw [ZMod.neg_val]
  split_ifs with h0
  · subst h0; simp
  · have := ZMod.val_lt μ
    omega

/-- **The rank lemma**: for `N` an odd prime and `X` even on `ℤ/2N`, if
`Σ_{μ mod 2N} e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N`, then `X = 0`. -/
theorem eq_zero_of_sum_phase4N [NeZero N] (hN : N.Prime) (hN2 : N ≠ 2) {X : ZMod (2 * N) → ℂ}
    (heven : ∀ μ, X (-μ) = X μ)
    (h : ∀ a : ℤ, IsCoprime a (4 * N) →
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ = 0)
    (β : ZMod (2 * N)) : X β = 0 := by
  obtain ⟨m, hm⟩ := hN.odd_of_ne_two hN2
  have hcop : IsCoprime (4 : ℤ) N := ⟨-(m ^ 2 + m), N, by rw [hm]; push_cast; ring⟩
  let Xp : ZMod (2 * N) → ℂ := fun μ ↦ if μ.val % 2 = β.val % 2 then X μ else 0
  have hsign : ∀ μ : ZMod (2 * N), Xp μ = X μ * (1 + (-1) ^ β.val * (-1) ^ μ.val) / 2 := by
    intro μ
    simp only [Xp]
    rcases Nat.even_or_odd β.val with hb | hb <;> rcases Nat.even_or_odd μ.val with hμ | hμ
    · rw [hb.neg_one_pow, hμ.neg_one_pow, ite_eq_left (by rw [Nat.even_iff.mp hb, Nat.even_iff.mp hμ])]
      ring
    · rw [hb.neg_one_pow, hμ.neg_one_pow,
        ite_eq_right (by rw [Nat.even_iff.mp hb, Nat.odd_iff.mp hμ]; omega)]
      ring
    · rw [hb.neg_one_pow, hμ.neg_one_pow,
        ite_eq_right (by rw [Nat.odd_iff.mp hb, Nat.even_iff.mp hμ]; omega)]
      ring
    · rw [hb.neg_one_pow, hμ.neg_one_pow, ite_eq_left (by rw [Nat.odd_iff.mp hb, Nat.odd_iff.mp hμ])]
      ring
  have hrel : ∀ t : ℕ, ¬ (N : ℤ) ∣ 4 * t + 1 →
      ∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * Xp μ = 0 := by
    intro t ht
    have ha : IsCoprime (4 * (t : ℤ) + 1) (4 * N) :=
      isCoprime_four_mul_of_odd N hN ⟨2 * t, by ring⟩ ht
    have ha' : IsCoprime (4 * (t : ℤ) + 1 + 2 * N) (4 * N) := by
      refine isCoprime_four_mul_of_odd N hN ⟨2 * t + N, by ring⟩ fun hd ↦ ht ?_
      have := dvd_sub hd (⟨2, by ring⟩ : (N : ℤ) ∣ 2 * N)
      simpa using this
    have h1 := h _ ha
    have h2 := h _ ha'
    have hsplit : ∀ μ : ZMod (2 * N), phase4N N (-(4 * t + 1 + 2 * N) * (μ.val : ℤ) ^ 2) =
        phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * (-1) ^ μ.val := by
      intro μ
      rw [← phase4N_neg_two_mul_sq N, ← phase4N_add]
      congr 1
      ring
    have e : ∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * Xp μ =
        (1 / 2) * (∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1) * (μ.val : ℤ) ^ 2) * X μ) +
          ((-1) ^ β.val / 2) *
            ∑ μ : ZMod (2 * N), phase4N N (-(4 * t + 1 + 2 * N) * (μ.val : ℤ) ^ 2) * X μ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hsign, hsplit]
      ring
    rw [e, h1, h2]
    ring
  have hY := sum_sqClass_eq_zero N hN hN2 hrel ((β.val : ℤ) ^ 2)
  by_contra hXβ
  have hXpβ : Xp β = X β := ite_eq_left rfl
  have hterm : ∀ μ : ZMod (2 * N), (if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 then
      phase4N N (-(μ.val : ℤ) ^ 2) * Xp μ else 0) =
      if μ = β ∨ μ = -β then phase4N N (-(β.val : ℤ) ^ 2) * X β else 0 := by
    intro μ
    by_cases hμ : μ = β ∨ μ = -β
    · rw [ite_eq_left hμ]
      rcases hμ with rfl | rfl
      · rw [ite_eq_left (by simp), hXpβ]
      · have h4 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (neg_val_cast N β))
        rw [neg_sq] at h4
        rw [ite_eq_left (dvd_trans ⟨4, by ring⟩ h4)]
        have hXn : Xp (-β) = X β := by
          simp only [Xp, neg_val_mod_two, ite_eq_left, heven]
        rw [hXn]
        congr 1
        apply phase4N_congr
        rw [show -((-β).val : ℤ) ^ 2 - -(β.val : ℤ) ^ 2 = -(((-β).val : ℤ) ^ 2 - (β.val : ℤ) ^ 2) by
          ring]
        exact dvd_neg.mpr h4
    · rw [ite_eq_right hμ]
      split_ifs with hd
      · by_cases hXμ : Xp μ = 0
        · rw [hXμ, mul_zero]
        · exfalso
          have hpar : μ.val % 2 = β.val % 2 := by
            by_contra hne
            exact hXμ (ite_eq_right hne)
          have h2 : (2 : ℤ) ∣ (μ.val : ℤ) - β.val := by omega
          obtain ⟨c, hc⟩ := h2
          have h4 : (4 : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 :=
            ⟨c * (c + β.val), by
              rw [show (μ.val : ℤ) = 2 * c + β.val by linarith]
              ring⟩
          have h4N := hcop.mul_dvd h4 hd
          rcases dvd_sub_or_dvd_add_of_sq (Or.inr hN) h4N with h' | h'
          · exact hμ (Or.inl (eq_of_two_mul_dvd_sub N h'))
          · exact hμ (Or.inr (eq_neg_of_two_mul_dvd_add N h'))
      · rfl
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ] at hY
  set c := phase4N N (-(β.val : ℤ) ^ 2) * X β with hc
  have hc0 : c ≠ 0 := mul_ne_zero (phase4N_ne_zero N _) hXβ
  by_cases hb : β = -β
  · rw [← hb] at hY
    simp only [or_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hY
    exact hc0 hY
  · have hsplit : ∀ μ : ZMod (2 * N), (if μ = β ∨ μ = -β then c else 0) =
        (if μ = β then c else 0) + (if μ = -β then c else 0) := by
      intro μ
      by_cases h1 : μ = β
      · subst h1
        simp only [hb, or_false, ↓reduceIte, add_zero]
      · by_cases h2 : μ = -β
        · subst h2
          simp only [h1, or_true, ↓reduceIte, zero_add]
        · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun μ _ ↦ hsplit μ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at hY
    simp only [Finset.mem_univ, ↓reduceIte] at hY
    exact hc0 (by linear_combination hY / 2)

end TauTrack.Siegel.PlusSpace
