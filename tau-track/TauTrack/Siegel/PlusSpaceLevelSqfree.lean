module

public import TauTrack.Siegel.PlusSpaceLevelRank

/-!
# The rank lemma at squarefree index

Algebra for the image of `J_{k,N} → M_{k−½}(Γ₀(4N))` at squarefree `N`
(`PlusSpaceLevelImage.lean`).

* **Unit frequencies see squares** (`eq_zero_of_sum_exp_coprime`): for `N` odd and squarefree, an
  `N`-periodic `F` supported on the squares mod `N` with `Σ_{s mod N} F(s) e(vs/N) = 0` for every `v`
  prime to `N` is zero. Induction on the primes of `N = pM`: the frequencies `v = xM + yp` with
  `p ∤ x` and `y` prime to `M` are prime to `N`; summing over `x` against `e(−xa/p)` isolates the
  residue class `s ≡ a (p)` up to the missing term `x = 0`, and a non-square `b` mod `p` shows the
  missing term vanishes. The slice `s ≡ a (p)`, read mod `M`, satisfies the hypothesis at `M`.
* **Square roots mod `4N` differ by a unit** (`exists_sq_one_of_sq_eq`): for `N` odd and squarefree,
  `4N ∣ μ'² − μ²` gives `ε` with `ε² ≡ 1 (4N)` and `μ' ≡ εμ (2N)`; take `ε ≡ 1 (2a)` and
  `ε ≡ −1 (b)` with `a = gcd(μ' − μ, N)`, `b = N/a`. These are the Atkin–Lehner involutions `W_a`
  on `ℤ/2N`.
* **The rank lemma** (`eq_zero_of_sum_phase4N_sqfree`): for `N` odd and squarefree, an `X` on `ℤ/2N`
  that depends only on `μ² mod 4N`, with `Σ_μ e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N`, is
  zero. The relations at `a = N + 4w` and `a = 3N + 4w` split off one parity class and become the
  hypothesis of the first item, for the class sums `F(s) = Σ_{μ² ≡ s (N)} e(−μ²/4)X(μ)`.
* **Even squarefree `N = 2M`**: square roots mod `8M` still differ by a unit
  (`exists_sq_one_of_sq_eq_two_mul`, `ε ≡ ±1 (4)` glued to the odd case), so every squarefree `N`
  has the unit lemma (`exists_sq_one_of_sq_eq_sqfree`). The rank lemma becomes
  `rank_two_mul`: the relations at `a = Mb − 8v` give the class sums
  `Σ_{μ² ≡ s (M)} e(−bμ²/8) X(μ) = 0` (`b` odd, `classSum_eq_zero_two_mul`); `b = 1, 5` split the
  parities, so `X` vanishes on odd `μ`, and on even `μ` the shift `μ ↦ μ + N` pairs `μ ≡ 0` with
  `μ ≡ 2 (4)` and gives `X(μ + N) = X(μ)`. That is all: such `X` satisfy every relation, the gap
  already seen at `N = 2`.

At `N` prime this is `eq_zero_of_sum_phase4N` (`PlusSpaceLevelRank.lean`), which needs only `X` even.
For composite `N` evenness is not enough: the relations see only the sums of `X` over the classes
`μ² mod 4N`, which hold up to `2^ω(N)` residues.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel.PlusSpace

/-! ## Unit frequencies see squares -/

/-- `Σ_{s < Mp} f(s) = Σ_{j < p} Σ_{t < M} f(jM + t)`. -/
theorem sum_range_mul_split (f : ℕ → ℂ) (M p : ℕ) :
    ∑ s ∈ Finset.range (M * p), f s = ∑ j ∈ Finset.range p, ∑ t ∈ Finset.range M, f (j * M + t) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ← ih, show M * (p + 1) = M * p + M by ring, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    ring

/-- **Unit frequencies see squares.** For `N` odd and squarefree, an `N`-periodic `F` supported on
the squares mod `N`, with `Σ_{s mod N} F(s) e(vs/N) = 0` for every `v` prime to `N`, is zero. -/
theorem eq_zero_of_sum_exp_coprime : ∀ (N : ℕ), Squarefree N → Odd N → ∀ F : ℤ → ℂ,
    (∀ s, F (s + N) = F s) → (∀ s, F s ≠ 0 → ∃ x : ℤ, (N : ℤ) ∣ x ^ 2 - s) →
    (∀ v : ℤ, IsCoprime v N →
      ∑ s ∈ Finset.range N, F s * cexp (2 * π * I * v * s / N) = 0) →
    ∀ s, F s = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hsq hodd F hper hsupp hrel
  have hperZ : ∀ (s k : ℤ), F (s + k * N) = F s := fun s k ↦
    ((show Function.Periodic F (N : ℤ) from hper).int_mul k) s
  by_cases hN1 : N = 1
  · subst hN1
    have h0 := hrel 1 isCoprime_one_left
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one] at h0
    intro s
    have := hperZ 0 s
    simp only [Nat.cast_one, mul_one, zero_add] at this
    rw [this]
    exact_mod_cast h0
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hodd
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hN1
  obtain ⟨M, hNM⟩ : p ∣ N := Nat.minFac_dvd N
  have hM0 : M ≠ 0 := by rintro rfl; simp at hNM; exact hN0 hNM
  have hMlt : M < N := by
    have := hp.two_le
    have : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    rw [hNM]; nlinarith
  have hsqM : Squarefree M := Squarefree.squarefree_of_dvd ⟨p, by rw [hNM]; ring⟩ hsq
  have hoddpM := Nat.odd_mul.mp (hNM ▸ hodd)
  have hcop : Nat.Coprime p M := Nat.coprime_of_squarefree_mul (hNM ▸ hsq)
  have hp2 : p ≠ 2 := by intro h; have := hoddpM.1; rw [h] at this; norm_num at this
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero M := ⟨hM0⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpM : ¬ (p : ℤ) ∣ M := by
    intro h
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop (Int.natCast_dvd_natCast.mp h))
  have hNZ : (N : ℤ) = p * M := by rw [hNM]; push_cast; ring
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  -- the slices `s ≡ a (p)`, read mod `M`
  let Fa : ℤ → ℤ → ℂ := fun a t ↦
    ∑ j ∈ Finset.range p, if (p : ℤ) ∣ t + j * M - a then F (t + j * M) else 0
  have hFa : ∀ a t, Fa a t = 0 := by
    intro a
    refine ih M hMlt hsqM hoddpM.2 (Fa a) ?_ ?_ ?_
    · intro t
      set g : ℕ → ℂ := fun j ↦ if (p : ℤ) ∣ t + j * M - a then F (t + j * M) else 0 with hg
      have hshift : ∀ j : ℕ, (if (p : ℤ) ∣ t + M + j * M - a then F (t + M + j * M) else 0) =
          g (j + 1) := by
        intro j
        simp only [hg]
        push_cast
        rw [show t + M + j * M = t + (j + 1) * M by ring]
      have hgp : g p = g 0 := by
        simp only [hg, Nat.cast_zero, zero_mul, add_zero]
        have h1 : t + (p : ℤ) * M = t + 1 * N := by rw [hNZ]; ring
        rw [h1, hperZ]
        simp only [show t + 1 * (N : ℤ) - a = t - a + p * M by rw [hNZ]; ring,
          dvd_add_left (dvd_mul_right (p : ℤ) (M : ℤ))]
      show ∑ j ∈ Finset.range p, (if (p : ℤ) ∣ t + M + j * M - a then F (t + M + j * M) else 0) =
        ∑ j ∈ Finset.range p, g j
      simp_rw [hshift]
      have h1 := Finset.sum_range_succ' g p
      have h2 := Finset.sum_range_succ g p
      rw [hgp] at h2
      linear_combination h2 - h1
    · intro t ht
      by_contra hne
      push Not at hne
      apply ht
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine ite_eq_right_iff.mpr fun _ ↦ ?_
      by_contra hF
      obtain ⟨x, hx⟩ := hsupp _ hF
      apply hne x
      have hMN : (M : ℤ) ∣ N := ⟨p, by rw [hNZ]; ring⟩
      have := dvd_add (hMN.trans hx) (⟨j, by ring⟩ : (M : ℤ) ∣ j * M)
      convert this using 1
      ring
    · intro y hy
      have hcopZ : IsCoprime (M : ℤ) p := Nat.isCoprime_iff_coprime.mpr hcop.symm
      have hR : ∀ x : ℕ, x ∈ Finset.range p → x ≠ 0 →
          ∑ s ∈ Finset.range N, F s * (cexp (2 * π * I * x * s / p) *
            cexp (2 * π * I * y * s / M)) = 0 := by
        intro x hx hx0
        have hxp : IsCoprime (x : ℤ) p := by
          refine ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr fun hd ↦ ?_).symm
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Int.natCast_dvd_natCast.mp hd)
          exact absurd (Finset.mem_range.mp hx) (by omega)
        have hv : IsCoprime ((x : ℤ) * M + y * p) N := by
          rw [hNZ]
          refine IsCoprime.mul_right ((hxp.mul_left hcopZ).add_mul_right_left y) ?_
          rw [add_comm]
          exact ((hy.mul_left hcopZ.symm).add_mul_right_left x)
        rw [← hrel _ hv]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        rw [← Complex.exp_add]
        congr 1
        rw [hNM]
        push_cast
        field_simp
      set K := ∑ s ∈ Finset.range N, F s * cexp (2 * π * I * y * s / M) with hK
      have hA : ∀ b : ℤ, (p : ℂ) * ∑ s ∈ Finset.range N,
          (if (p : ℤ) ∣ s - b then F s else 0) * cexp (2 * π * I * y * s / M) = K := by
        intro b
        have e1 : ∑ x ∈ Finset.range p, cexp (2 * π * I * x * (-b) / p) *
            ∑ s ∈ Finset.range N, F s * (cexp (2 * π * I * x * s / p) *
              cexp (2 * π * I * y * s / M)) = K := by
          rw [Finset.sum_eq_single 0]
          · simp [hK]
          · intro x hx hx0
            rw [hR x hx hx0, mul_zero]
          · intro h
            exact absurd (Finset.mem_range.mpr hp.pos) h
        rw [← e1]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsum := sum_range_exp_mul p ((s : ℤ) - b)
        have hterm : ∀ x : ℕ, cexp (2 * π * I * x * (-b) / p) *
            (F s * (cexp (2 * π * I * x * s / p) * cexp (2 * π * I * y * s / M))) =
            F s * cexp (2 * π * I * y * s / M) *
              cexp (2 * π * I * x * (((s : ℤ) - b : ℤ) : ℂ) / p) := by
          intro x
          have : cexp (2 * π * I * x * (-b) / p) * cexp (2 * π * I * x * s / p) =
              cexp (2 * π * I * x * (((s : ℤ) - b : ℤ) : ℂ) / p) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          linear_combination (F s * cexp (2 * π * I * y * s / M)) * this
        simp_rw [hterm]
        rw [← Finset.mul_sum, hsum]
        split_ifs <;> ring
      obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      have hAb : ∑ s ∈ Finset.range N, (if (p : ℤ) ∣ s - (b.val : ℤ) then F s else 0) *
          cexp (2 * π * I * y * s / M) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [ite_eq_right_iff.mpr, zero_mul]
        intro hd
        by_contra hF
        obtain ⟨x, hx⟩ := hsupp _ hF
        apply hb
        refine ⟨(x : ZMod p), ?_⟩
        have h1 : (p : ℤ) ∣ x ^ 2 - b.val := by
          have hpN : (p : ℤ) ∣ N := ⟨M, hNZ⟩
          have := dvd_add (hpN.trans hx) hd
          convert this using 1
          ring
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
        push_cast at this
        rw [ZMod.natCast_zmod_val] at this
        linear_combination -this
      have hK0 : K = 0 := by rw [← hA b.val, hAb, mul_zero]
      have hAa : ∑ s ∈ Finset.range N, (if (p : ℤ) ∣ s - a then F s else 0) *
          cexp (2 * π * I * y * s / M) = 0 := by
        have := hA a
        rw [hK0] at this
        exact (mul_eq_zero.mp this).resolve_left hpC
      rw [← hAa, hNM, mul_comm p M, sum_range_mul_split]
      simp only [Fa, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have he : cexp (2 * π * I * y * ((j * M + t : ℕ) : ℂ) / M) =
          cexp (2 * π * I * y * (t : ℂ) / M) := by
        rw [show 2 * π * I * y * ((j * M + t : ℕ) : ℂ) / M =
            2 * π * I * y * (t : ℂ) / M + ((y * j : ℤ) : ℂ) * (2 * π * I) by
          push_cast; field_simp; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [he]
      push_cast
      rw [show (j : ℤ) * M + t = t + j * M by ring]
  intro s
  have h := hFa s s
  simp only [Fa] at h
  rw [Finset.sum_eq_single 0 ?_ (fun h0 ↦ absurd (Finset.mem_range.mpr hp.pos) h0)] at h
  · simpa using h
  · intro j hj hj0
    refine ite_eq_right_iff.mpr fun hd ↦ absurd hd ?_
    intro hd
    rw [show s + (j : ℤ) * M - s = j * M by ring] at hd
    rcases hpZ.dvd_or_dvd hd with h1 | h1
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (Int.natCast_dvd_natCast.mp h1)
      exact absurd (Finset.mem_range.mp hj) (by omega)
    · exact hpM h1

/-! ## Square roots mod `4N` differ by a unit -/

/-- **Square roots mod `4N` differ by a unit** (`N` odd and squarefree): if `4N ∣ μ'² − μ²` there is
`ε` with `ε² ≡ 1 (4N)` and `μ' ≡ εμ (2N)`. With `a = gcd(μ' − μ, N)` and `N = ab`, `b ∣ μ' + μ`, and
`ε ≡ 1 (2a)`, `ε ≡ −1 (b)`. -/
theorem exists_sq_one_of_sq_eq {N : ℕ} (hsq : Squarefree N) (hodd : Odd N) {μ μ' : ℤ}
    (h : (4 * N : ℤ) ∣ μ' ^ 2 - μ ^ 2) :
    ∃ ε : ℤ, (4 * N : ℤ) ∣ ε ^ 2 - 1 ∧ (2 * N : ℤ) ∣ μ' - ε * μ := by
  have h2 : (2 : ℤ) ∣ μ' - μ := by
    have h4 : (2 : ℤ) ∣ μ' ^ 2 - μ ^ 2 := dvd_trans ⟨2 * N, by ring⟩ h
    rw [← even_iff_two_dvd, Int.even_sub] at h4 ⊢
    simpa [Int.even_pow] using h4
  set a : ℕ := Int.gcd (μ' - μ) N with ha
  have haμ : (a : ℤ) ∣ μ' - μ := Int.gcd_dvd_left ..
  obtain ⟨b, hb⟩ : a ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ..)
  have hab : Nat.Coprime a b := Nat.coprime_of_squarefree_mul (hb ▸ hsq)
  have hoddab := Nat.odd_mul.mp (hb ▸ hodd)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hoddab
    exact (Nat.not_odd_zero) hoddab.1
  have hNab : (N : ℤ) = a * b := by rw [hb]; push_cast; ring
  obtain ⟨m, hm⟩ := haμ
  have hbm : IsCoprime (b : ℤ) m := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg1 : ((a * Int.gcd b m : ℕ) : ℤ) ∣ μ' - μ := by
      rw [hm]; push_cast; exact mul_dvd_mul_left _ (Int.gcd_dvd_right ..)
    have hg2 : ((a * Int.gcd b m : ℕ) : ℤ) ∣ N := by
      rw [hNab]; push_cast; exact mul_dvd_mul_left _ (Int.gcd_dvd_left ..)
    have hg3 : a * Int.gcd b m ∣ a * 1 := by
      have h3 := Int.dvd_gcd hg1 hg2
      rw [← ha] at h3
      rw [mul_one]
      exact_mod_cast h3
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha0) hg3)
  have hbsum : (b : ℤ) ∣ μ' + μ := by
    have hN' : (N : ℤ) ∣ (μ' - μ) * (μ' + μ) :=
      (dvd_mul_left (N : ℤ) 4).trans (by convert h using 1; ring)
    rw [hNab, hm, mul_assoc] at hN'
    exact hbm.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast ha0) hN')
  have h2a : IsCoprime (2 : ℤ) a := by
    obtain ⟨t, ht⟩ := hoddab.1
    exact ⟨-t, 1, by rw [ht]; push_cast; ring⟩
  have h2b : IsCoprime (2 : ℤ) b := by
    obtain ⟨t, ht⟩ := hoddab.2
    exact ⟨-t, 1, by rw [ht]; push_cast; ring⟩
  have hcab : IsCoprime (2 * a : ℤ) b := (h2b.mul_left (Nat.isCoprime_iff_coprime.mpr hab))
  obtain ⟨u, w, huw⟩ := hcab
  have hm2 : (2 : ℤ) ∣ m := by
    rw [hm] at h2
    exact h2a.dvd_of_dvd_mul_left h2
  obtain ⟨m', hm'⟩ := hm2
  obtain ⟨k, hk⟩ := hbsum
  refine ⟨w * b - u * (2 * a), ⟨-2 * u * w, ?_⟩, ?_⟩
  · rw [hNab]
    linear_combination (w * b + 2 * a * u + 1) * huw
  · have hd : (2 * a * b : ℤ) ∣ μ' - (w * b - u * (2 * a)) * μ := by
      refine IsCoprime.mul_dvd (show IsCoprime (2 * a : ℤ) b from ⟨u, w, huw⟩)
        ⟨m' + 2 * u * μ, ?_⟩ ⟨k - 2 * w * μ, ?_⟩
      · rw [hm'] at hm
        linear_combination hm - μ * huw
      · linear_combination hk + μ * huw
    rw [hNab]
    convert hd using 1
    ring

/-! ## The rank lemma at odd squarefree `N` -/

/-- `e(v x/N) = e(v y/N)` when `N ∣ x − y`. -/
theorem cexp_div_congr {N : ℕ} [NeZero N] (v : ℤ) {x y : ℤ} (h : (N : ℤ) ∣ x - y) :
    cexp (2 * π * I * v * x / N) = cexp (2 * π * I * v * y / N) := by
  obtain ⟨l, hl⟩ := h
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show (x : ℂ) = y + N * l by exact_mod_cast (by linarith : x = y + N * l),
    show 2 * π * I * v * (y + N * l) / N = 2 * π * I * v * y / N + ((v * l : ℤ) : ℂ) * (2 * π * I) by
      push_cast; field_simp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The rank lemma at odd squarefree `N`**: if `X` on `ℤ/2N` depends only on `μ² mod 4N` and
`Σ_μ e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N`, then `X = 0`. -/
theorem eq_zero_of_sum_phase4N_sqfree {N : ℕ} [NeZero N] (hsq : Squarefree N) (hodd : Odd N)
    {X : ZMod (2 * N) → ℂ}
    (hX : ∀ μ ν : ZMod (2 * N), (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2 → X μ = X ν)
    (h : ∀ a : ℤ, IsCoprime a (4 * N) →
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ = 0)
    (β : ZMod (2 * N)) : X β = 0 := by
  classical
  obtain ⟨m, hm⟩ := hodd
  have hcop4 : IsCoprime (4 : ℤ) N := ⟨-(m ^ 2 + m), N, by rw [hm]; push_cast; ring⟩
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
  -- the relations at `a = N + 4w` and `a + 2N`, for `w` prime to `N`
  have hrelp : ∀ w : ℤ, IsCoprime w N →
      ∑ μ : ZMod (2 * N), phase4N N (-(N + 4 * w) * (μ.val : ℤ) ^ 2) * Xp μ = 0 := by
    intro w hw
    have h34 : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
    have ha : IsCoprime ((N : ℤ) + 4 * w) (4 * N) := by
      refine IsCoprime.mul_right (hcop4.symm.add_mul_left_left w) ?_
      have := (hcop4.mul_left hw).add_mul_left_left 1
      convert this using 1
      ring
    have ha' : IsCoprime ((N : ℤ) + 4 * w + 2 * N) (4 * N) := by
      refine IsCoprime.mul_right ?_ ?_
      · have := (h34.mul_left hcop4.symm).add_mul_left_left w
        convert this using 1
        ring
      · have := (hcop4.mul_left hw).add_mul_left_left 3
        convert this using 1
        ring
    have h1 := h _ ha
    have h2 := h _ ha'
    have hsplit : ∀ μ : ZMod (2 * N), phase4N N (-((N : ℤ) + 4 * w + 2 * N) * (μ.val : ℤ) ^ 2) =
        phase4N N (-((N : ℤ) + 4 * w) * (μ.val : ℤ) ^ 2) * (-1) ^ μ.val := by
      intro μ
      rw [← phase4N_neg_two_mul_sq N, ← phase4N_add]
      congr 1
      ring
    have e : ∑ μ : ZMod (2 * N), phase4N N (-((N : ℤ) + 4 * w) * (μ.val : ℤ) ^ 2) * Xp μ =
        (1 / 2) * (∑ μ : ZMod (2 * N), phase4N N (-((N : ℤ) + 4 * w) * (μ.val : ℤ) ^ 2) * X μ) +
          ((-1) ^ β.val / 2) * ∑ μ : ZMod (2 * N),
            phase4N N (-((N : ℤ) + 4 * w + 2 * N) * (μ.val : ℤ) ^ 2) * X μ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hsign, hsplit]
      ring
    rw [e, h1, h2]
    ring
  -- the class sums `F(s) = Σ_{μ² ≡ s (N)} e(−μ²/4) Xp(μ)`
  let Z : ZMod (2 * N) → ℂ := fun μ ↦ phase4N N (-(N * (μ.val : ℤ) ^ 2)) * Xp μ
  let F : ℤ → ℂ := fun s ↦ ∑ μ : ZMod (2 * N), if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then Z μ else 0
  have hF := eq_zero_of_sum_exp_coprime N hsq ⟨m, hm⟩ F ?_ ?_ ?_ ((β.val : ℤ) ^ 2)
  · set c := phase4N N (-(N * (β.val : ℤ) ^ 2)) * X β with hc
    have hterm : ∀ μ : ZMod (2 * N),
        (if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 then Z μ else 0) =
          (if (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ μ.val % 2 = β.val % 2 then 1 else 0) *
            c := by
      intro μ
      by_cases hd : (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2
      · by_cases hpar : μ.val % 2 = β.val % 2
        · simp only [hd, hpar, and_self, ↓reduceIte, one_mul, Z, Xp]
          have h2 : (2 : ℤ) ∣ (μ.val : ℤ) - β.val := by omega
          obtain ⟨c', hc'⟩ := h2
          have h4 : (4 : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 :=
            ⟨c' * (c' + β.val), by rw [show (μ.val : ℤ) = 2 * c' + β.val by linarith]; ring⟩
          have h4N := hcop4.mul_dvd h4 hd
          rw [hX μ β h4N, phase4N_congr N (x := -(N * (μ.val : ℤ) ^ 2))
            (y := -(N * (β.val : ℤ) ^ 2)) (by
            have := h4N.mul_left (-(N : ℤ))
            convert this using 1
            ring), hc]
        · simp only [hd, hpar, and_false, ↓reduceIte, Z, Xp, mul_zero, zero_mul]
      · simp only [hd, false_and, ↓reduceIte, zero_mul]
    have hsum : F ((β.val : ℤ) ^ 2) = ((Finset.univ.filter fun μ : ZMod (2 * N) ↦
        (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ μ.val % 2 = β.val % 2).card : ℂ) * c := by
      simp only [F]
      rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.sum_mul, Finset.sum_boole]
    rw [hsum] at hF
    have hcard : ((Finset.univ.filter fun μ : ZMod (2 * N) ↦
        (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ μ.val % 2 = β.val % 2).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ β, by simp⟩))
    have hc0 := (mul_eq_zero.mp hF).resolve_left hcard
    exact (mul_eq_zero.mp hc0).resolve_left (phase4N_ne_zero N _)
  · intro s
    simp only [F]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [show (μ.val : ℤ) ^ 2 - (s + N) = (μ.val : ℤ) ^ 2 - s - N by ring,
      dvd_sub_self_right]
  · intro s hs
    by_contra hne
    push Not at hne
    apply hs
    simp only [F]
    exact Finset.sum_eq_zero fun μ _ ↦ ite_eq_right_iff.mpr fun hd ↦ absurd hd (hne μ.val)
  · intro v hv
    rw [← hrelp (-v) hv.neg_left]
    simp only [F, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hd0 : (N : ℤ) ∣ (μ.val : ℤ) ^ 2 - ((μ.val ^ 2 % N : ℕ) : ℤ) := by
      push_cast
      exact ⟨(μ.val : ℤ) ^ 2 / N, by rw [Int.emod_def]; ring⟩
    rw [Finset.sum_eq_single (μ.val ^ 2 % N)]
    · simp only [hd0, ↓reduceIte, Z]
      have he : cexp (2 * π * I * v * ((μ.val ^ 2 % N : ℕ) : ℂ) / N) =
          cexp (2 * π * I * v * (((μ.val : ℤ) ^ 2 : ℤ) : ℂ) / N) := by
        have := cexp_div_congr (N := N) v (x := ((μ.val ^ 2 % N : ℕ) : ℤ)) (y := (μ.val : ℤ) ^ 2)
          (by rw [← dvd_neg, neg_sub]; exact hd0)
        rw [Int.cast_natCast] at this
        exact this
      rw [he]
      unfold phase4N
      have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      rw [mul_comm, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp
      ring
    · intro s hs hne
      rw [ite_eq_right_iff.mpr, zero_mul]
      intro hd
      exfalso
      apply hne
      obtain ⟨q, hq⟩ := dvd_sub hd0 hd
      have hs' : (s : ℤ) < N := by exact_mod_cast Finset.mem_range.mp hs
      have hs0 : ((μ.val ^ 2 % N : ℕ) : ℤ) < N := by exact_mod_cast Nat.mod_lt _ hN0
      have hq0 : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with h | h
        · have : (N : ℤ) * q ≤ -N := by nlinarith
          linarith
        · have : (N : ℤ) * q ≥ N := by nlinarith
          linarith
      rw [hq0, mul_zero] at hq
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hN0)) h

/-! ## Even squarefree `N = 2M` -/

/-- An even squarefree `N` is `2M` with `M` odd and squarefree. -/
theorem exists_odd_sqfree_of_even {N : ℕ} (hsq : Squarefree N) (he : Even N) :
    ∃ M : ℕ, N = 2 * M ∧ Odd M ∧ Squarefree M := by
  obtain ⟨M, hM⟩ := he
  refine ⟨M, by omega, ?_, hsq.squarefree_of_dvd ⟨2, by omega⟩⟩
  rcases Nat.even_or_odd M with ⟨t, ht⟩ | h
  · exfalso
    have := hsq 2 ⟨t, by omega⟩
    exact absurd this (by decide)
  · exact h

theorem isCoprime_two_pow_of_odd {M : ℕ} (hodd : Odd M) (n : ℕ) : IsCoprime ((2 : ℤ) ^ n) M := by
  obtain ⟨t, ht⟩ := hodd
  exact IsCoprime.pow_left ⟨-t, 1, by rw [ht]; push_cast; ring⟩

/-- **Square roots mod `8M` differ by a unit** (`M` odd and squarefree): if `8M ∣ μ'² − μ²` there is
`ε` with `ε² ≡ 1 (8M)` and `μ' ≡ εμ (4M)`. Glue `ε ≡ ±1 (4)` to the odd case by CRT. -/
theorem exists_sq_one_of_sq_eq_two_mul {M : ℕ} (hsq : Squarefree M) (hodd : Odd M) {μ μ' : ℤ}
    (h : (4 * (2 * M : ℕ) : ℤ) ∣ μ' ^ 2 - μ ^ 2) :
    ∃ ε : ℤ, (4 * (2 * M : ℕ) : ℤ) ∣ ε ^ 2 - 1 ∧ (2 * (2 * M : ℕ) : ℤ) ∣ μ' - ε * μ := by
  have h4M : (4 * M : ℤ) ∣ μ' ^ 2 - μ ^ 2 := dvd_trans ⟨2, by push_cast; ring⟩ h
  obtain ⟨ε₁, ⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_sq_one_of_sq_eq hsq hodd h4M
  have h8 : (8 : ℤ) ∣ μ' ^ 2 - μ ^ 2 := dvd_trans ⟨M, by push_cast; ring⟩ h
  obtain ⟨s, hs, C, hC⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ (4 : ℤ) ∣ μ' - s * μ := by
    have key : ∀ a b : ZMod 8, a ^ 2 = b ^ 2 → 2 * (a - b) = 0 ∨ 2 * (a + b) = 0 := by decide
    have hc : ((μ' : ℤ) : ZMod 8) ^ 2 = ((μ : ℤ) : ZMod 8) ^ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (μ' ^ 2 - μ ^ 2) 8).mpr (by exact_mod_cast h8)
      push_cast at this
      linear_combination this
    rcases key _ _ hc with h1 | h1
    · refine ⟨1, by norm_num, ?_⟩
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (μ' - μ)) 8).mp
        (by push_cast; exact h1)
      exact ⟨c, by push_cast at hc; linarith⟩
    · refine ⟨-1, by norm_num, ?_⟩
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (μ' + μ)) 8).mp
        (by push_cast; exact h1)
      exact ⟨c, by push_cast at hc; linarith⟩
  obtain ⟨u, v, huv⟩ := isCoprime_two_pow_of_odd hodd 2
  norm_num at huv
  set ε := ε₁ * 4 * u + s * M * v with hε
  have hεM : ε = ε₁ + M * v * (s - ε₁) := by rw [hε]; linear_combination ε₁ * huv
  have hε4 : ε = s + 4 * u * (ε₁ - s) := by rw [hε]; linear_combination s * huv
  have h8M : IsCoprime (8 : ℤ) M := by
    have := isCoprime_two_pow_of_odd hodd 3
    norm_num at this
    exact this
  have h4M' : IsCoprime (4 : ℤ) M := by
    have := isCoprime_two_pow_of_odd hodd 2
    norm_num at this
    exact this
  refine ⟨ε, ?_, ?_⟩
  · have e1 : (8 : ℤ) ∣ ε ^ 2 - 1 :=
      ⟨u * s * (ε₁ - s) + 2 * u ^ 2 * (ε₁ - s) ^ 2, by rw [hε4]; linear_combination hs⟩
    have e2 : (M : ℤ) ∣ ε ^ 2 - 1 :=
      ⟨4 * A + 2 * ε₁ * v * (s - ε₁) + M * v ^ 2 * (s - ε₁) ^ 2, by rw [hεM]; linear_combination hA⟩
    have := h8M.mul_dvd e1 e2
    convert this using 1
    push_cast; ring
  · have e1 : (4 : ℤ) ∣ μ' - ε * μ := ⟨C - u * (ε₁ - s) * μ, by rw [hε4]; linear_combination hC⟩
    have e2 : (M : ℤ) ∣ μ' - ε * μ :=
      ⟨2 * B - v * (s - ε₁) * μ, by rw [hεM]; linear_combination hB⟩
    have := h4M'.mul_dvd e1 e2
    convert this using 1
    push_cast; ring

/-- **Square roots mod `4N` differ by a unit**, `N` squarefree. -/
theorem exists_sq_one_of_sq_eq_sqfree {N : ℕ} (hsq : Squarefree N) {μ μ' : ℤ}
    (h : (4 * N : ℤ) ∣ μ' ^ 2 - μ ^ 2) :
    ∃ ε : ℤ, (4 * N : ℤ) ∣ ε ^ 2 - 1 ∧ (2 * N : ℤ) ∣ μ' - ε * μ := by
  rcases Nat.even_or_odd N with he | hodd
  · obtain ⟨M, rfl, hoddM, hsqM⟩ := exists_odd_sqfree_of_even hsq he
    exact exists_sq_one_of_sq_eq_two_mul hsqM hoddM h
  · exact exists_sq_one_of_sq_eq hsq hodd h


/-! ## The rank lemma at `N = 2M` -/

theorem odd_isCoprime_two_pow {x : ℤ} (hx : Odd x) (n : ℕ) : IsCoprime x (2 ^ n) := by
  obtain ⟨t, rfl⟩ := hx
  exact IsCoprime.pow_right ⟨1, -t, by ring⟩

theorem eight_dvd_sq_sub_sq_of_odd {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    (8 : ℤ) ∣ x ^ 2 - y ^ 2 := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self p
  obtain ⟨r', hr'⟩ := Int.even_mul_succ_self q
  exact ⟨r - r', by linear_combination 4 * hr - 4 * hr'⟩

theorem eight_dvd_sq_sub_sq_of_four_dvd {x y : ℤ} (hx : Even x) (h4 : (4 : ℤ) ∣ x - y) :
    (8 : ℤ) ∣ x ^ 2 - y ^ 2 := by
  obtain ⟨c, hc⟩ := h4
  obtain ⟨p, hp⟩ := hx
  exact ⟨2 * c * (p - c), by rw [show y = x - 4 * c by linarith, hp]; ring⟩

theorem four_mul_dvd_of_eight_dvd {N M : ℕ} (hNM : N = 2 * M) (hodd : Odd M) {x : ℤ}
    (h8 : (8 : ℤ) ∣ x) (hM : (M : ℤ) ∣ x) : (4 * N : ℤ) ∣ x := by
  have h := (isCoprime_two_pow_of_odd hodd 3).mul_dvd (by norm_num; exact h8) hM
  have e : (4 * N : ℤ) = 2 ^ 3 * M := by rw [hNM]; push_cast; ring
  rw [e]; exact h

theorem exists_val_add_natCast {N : ℕ} [NeZero N] (μ : ZMod (2 * N)) :
    ∃ t : ℤ, ((μ + (N : ZMod (2 * N))).val : ℤ) = μ.val + N + 2 * N * t := by
  obtain ⟨t, ht⟩ := two_mul_dvd_val_sub N (μ := μ + (N : ZMod (2 * N))) (x := μ.val + N)
    (by push_cast; simp)
  exact ⟨t, by linarith⟩

theorem add_natCast_add_natCast {N : ℕ} (μ : ZMod (2 * N)) :
    μ + (N : ZMod (2 * N)) + N = μ := by
  rw [add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]

theorem val_add_natCast_mod_two {N : ℕ} [NeZero N] (hN : Even N) (μ : ZMod (2 * N)) :
    (μ + (N : ZMod (2 * N))).val % 2 = μ.val % 2 := by
  obtain ⟨t, ht⟩ := exists_val_add_natCast μ
  obtain ⟨n, hn⟩ := hN
  have hNz : (N : ℤ) = n + n := by exact_mod_cast hn
  have e : ((μ + (N : ZMod (2 * N))).val : ℤ) = μ.val + 2 * (n + 2 * n * t) := by
    rw [ht, hNz]; ring
  generalize (n : ℤ) + 2 * n * t = w at e
  omega

theorem neg_one_pow_val_add_natCast {N : ℕ} [NeZero N] (hN : Even N) (μ : ZMod (2 * N)) :
    (-1 : ℂ) ^ (μ + (N : ZMod (2 * N))).val = (-1) ^ μ.val := by
  rw [neg_one_pow_eq_pow_mod_two, val_add_natCast_mod_two hN, ← neg_one_pow_eq_pow_mod_two]

/-- `e(−c(μ + N)²/4N) = −(−1)^μ e(−cμ²/4N)` for `N = 2M`, `M` and `c` odd. -/
theorem phase4N_val_add_natCast {N M : ℕ} [NeZero N] (hNM : N = 2 * M) (hodd : Odd M) {c : ℤ}
    (hc : Odd c) (μ : ZMod (2 * N)) :
    phase4N N (-c * ((μ + (N : ZMod (2 * N))).val : ℤ) ^ 2) =
      -(-1) ^ μ.val * phase4N N (-c * (μ.val : ℤ) ^ 2) := by
  rw [phase4N_sq_congr N (-c) (x := μ.val + N) (by push_cast; simp)]
  have hNz : (N : ℤ) = 2 * M := by rw [hNM]; push_cast; ring
  have e : -c * ((μ.val : ℤ) + N) ^ 2 =
      -c * (μ.val : ℤ) ^ 2 + -(2 * N * (c * μ.val)) + -(2 * N * (c * M)) := by
    rw [hNz]; ring
  rw [e, phase4N_add, phase4N_add, phase4N_neg_two_mul, phase4N_neg_two_mul, zpow_mul, zpow_mul,
    hc.neg_one_zpow, zpow_natCast, zpow_natCast, hodd.neg_one_pow]
  ring

/-- **Class sums at `N = 2M`**: the relations at `a = Mb − 8v` (`b` odd, `v` prime to `M`) and
unit frequencies at `M` give `Σ_{μ² ≡ s (M)} e(−bMμ²/8M) X(μ) = 0` for every `s`. -/
theorem classSum_eq_zero_two_mul {N M : ℕ} [NeZero N] (hNM : N = 2 * M) (hsq : Squarefree M)
    (hodd : Odd M) {X : ZMod (2 * N) → ℂ}
    (h : ∀ a : ℤ, IsCoprime a (4 * N) →
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ = 0)
    {b : ℤ} (hb : Odd b) (s : ℤ) :
    ∑ μ : ZMod (2 * N), (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
      phase4N N (-(M * b) * (μ.val : ℤ) ^ 2) * X μ else 0) = 0 := by
  classical
  have hM0 : M ≠ 0 := by rintro rfl; obtain ⟨t, ht⟩ := hodd; omega
  have : NeZero M := ⟨hM0⟩
  let F : ℤ → ℂ := fun s ↦ ∑ μ : ZMod (2 * N), (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
      phase4N N (-(M * b) * (μ.val : ℤ) ^ 2) * X μ else 0)
  show F s = 0
  refine eq_zero_of_sum_exp_coprime M hsq hodd F ?_ ?_ ?_ s
  · intro s
    simp only [F]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [show (μ.val : ℤ) ^ 2 - (s + M) = (μ.val : ℤ) ^ 2 - s - M by ring,
      dvd_sub_self_right]
  · intro s hs
    by_contra hne
    push Not at hne
    apply hs
    simp only [F]
    exact Finset.sum_eq_zero fun μ _ ↦ ite_eq_right_iff.mpr fun hd ↦ absurd hd (hne μ.val)
  · intro v hv
    have h8M : IsCoprime (8 : ℤ) M := by
      have := isCoprime_two_pow_of_odd hodd 3
      norm_num at this
      exact this
    have hMb : Odd ((M : ℤ) * b) := Int.odd_mul.mpr ⟨(Int.odd_natCast M).mpr hodd, hb⟩
    have ha : IsCoprime ((M : ℤ) * b - 8 * v) (4 * N) := by
      have e1 : IsCoprime ((M : ℤ) * b - 8 * v) 8 := by
        have := (odd_isCoprime_two_pow hMb 3).add_mul_left_left (-v)
        norm_num at this
        convert this using 1
        ring
      have e2 : IsCoprime ((M : ℤ) * b - 8 * v) M := by
        have := ((h8M.mul_left hv).neg_left).add_mul_left_left b
        convert this using 1
        ring
      have := e1.mul_right e2
      have e : (4 * N : ℤ) = 8 * M := by rw [hNM]; push_cast; ring
      rw [e]
      exact this
    rw [← h _ ha]
    simp only [F, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hM0' : 0 < M := Nat.pos_of_ne_zero hM0
    have hd0 : (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - ((μ.val ^ 2 % M : ℕ) : ℤ) := by
      push_cast
      exact ⟨(μ.val : ℤ) ^ 2 / M, by rw [Int.emod_def]; ring⟩
    rw [Finset.sum_eq_single (μ.val ^ 2 % M)]
    · simp only [hd0, ↓reduceIte]
      have he : cexp (2 * π * I * v * ((μ.val ^ 2 % M : ℕ) : ℂ) / M) =
          cexp (2 * π * I * v * (((μ.val : ℤ) ^ 2 : ℤ) : ℂ) / M) := by
        have := cexp_div_congr (N := M) v (x := ((μ.val ^ 2 % M : ℕ) : ℤ)) (y := (μ.val : ℤ) ^ 2)
          (by rw [← dvd_neg, neg_sub]; exact hd0)
        rw [Int.cast_natCast] at this
        exact this
      rw [he]
      unfold phase4N
      have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      have hNc : (N : ℂ) = 2 * M := by rw [hNM]; push_cast; ring
      rw [mul_comm, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [hNc]
      push_cast
      field_simp
      ring
    · intro s hs hne
      rw [ite_eq_right_iff.mpr, zero_mul]
      intro hd
      exfalso
      apply hne
      obtain ⟨q, hq⟩ := dvd_sub hd0 hd
      have hs' : (s : ℤ) < M := by exact_mod_cast Finset.mem_range.mp hs
      have hs0 : ((μ.val ^ 2 % M : ℕ) : ℤ) < M := by exact_mod_cast Nat.mod_lt _ hM0'
      have hq0 : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with h | h
        · have : (M : ℤ) * q ≤ -M := by nlinarith
          linarith
        · have : (M : ℤ) * q ≥ M := by nlinarith
          linarith
      rw [hq0, mul_zero] at hq
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hM0')) h

/-- **The rank lemma at `N = 2M`** (`M` odd and squarefree): if `X` on `ℤ/2N` depends only on
`μ² mod 4N` and `Σ_μ e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N`, then `X` vanishes on odd `μ`
and `X(μ + N) = X(μ)`. The relations at `a` and `a + 4M` (`b = 1, 5`) split off the parities; on the
even classes the shift `μ ↦ μ + N` pairs `μ ≡ 0` with `μ ≡ 2 (4)`. This is all the relations give:
such `X` satisfy them. -/
theorem rank_two_mul {N M : ℕ} [NeZero N] (hNM : N = 2 * M) (hsq : Squarefree M) (hodd : Odd M)
    {X : ZMod (2 * N) → ℂ}
    (hX : ∀ μ ν : ZMod (2 * N), (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2 → X μ = X ν)
    (h : ∀ a : ℤ, IsCoprime a (4 * N) →
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ = 0) :
    (∀ β : ZMod (2 * N), Odd β.val → X β = 0) ∧ (∀ β : ZMod (2 * N), X (β + N) = X β) := by
  classical
  have hNe : Even N := ⟨M, by omega⟩
  have hMo : Odd (M : ℤ) := (Int.odd_natCast M).mpr hodd
  have hNz : (N : ℤ) = 2 * M := by rw [hNM]; push_cast; ring
  -- the class sums at `b = 1` plus or minus those at `b = 5`
  have hpm : ∀ σ : ℂ, ∀ s : ℤ, ∑ μ : ZMod (2 * N),
      (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
        phase4N N (-(M : ℤ) * (μ.val : ℤ) ^ 2) * (1 + σ * (-1) ^ μ.val) * X μ else 0) = 0 := by
    intro σ s
    have e1 := classSum_eq_zero_two_mul hNM hsq hodd h (b := 1) odd_one s
    have e5 := classSum_eq_zero_two_mul hNM hsq hodd h (b := 5) ⟨2, by norm_num⟩ s
    have h5 : ∀ x : ℕ, phase4N N (-((M : ℤ) * 5) * (x : ℤ) ^ 2) =
        phase4N N (-(M : ℤ) * (x : ℤ) ^ 2) * (-1) ^ x := by
      intro x
      rw [← phase4N_neg_two_mul_sq N x, ← phase4N_add]
      congr 1
      rw [hNz]
      ring
    calc _ = ∑ μ : ZMod (2 * N), (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
          phase4N N (-((M : ℤ) * 1) * (μ.val : ℤ) ^ 2) * X μ else 0) +
        σ * ∑ μ : ZMod (2 * N), (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - s then
          phase4N N (-((M : ℤ) * 5) * (μ.val : ℤ) ^ 2) * X μ else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          split_ifs
          · rw [h5, mul_one]
            ring
          · ring
      _ = 0 := by rw [e1, e5]; ring
  -- odd `β`
  have hodd_part : ∀ β : ZMod (2 * N), Odd β.val → X β = 0 := by
    intro β hβ
    have hβz : Odd (β.val : ℤ) := (Int.odd_natCast _).mpr hβ
    set c := phase4N N (-(M : ℤ) * (β.val : ℤ) ^ 2) * X β with hc
    have key := hpm (-1) ((β.val : ℤ) ^ 2)
    have hterm : ∀ μ : ZMod (2 * N), (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 then
        phase4N N (-(M : ℤ) * (μ.val : ℤ) ^ 2) * (1 + -1 * (-1) ^ μ.val) * X μ else 0) =
        (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ Odd μ.val then 1 else 0) * (2 * c) := by
      intro μ
      by_cases hd : (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2
      · rcases Nat.even_or_odd μ.val with hμ | hμ
        · have hn : ¬ Odd μ.val := Nat.not_odd_iff_even.mpr hμ
          simp only [hd, hn, and_false, ↓reduceIte, hμ.neg_one_pow, zero_mul]
          ring
        · obtain ⟨t, ht⟩ := eight_dvd_sq_sub_sq_of_odd ((Int.odd_natCast _).mpr hμ) hβz
          simp only [hd, hμ, and_self, ↓reduceIte, hμ.neg_one_pow, one_mul, hc]
          rw [hX μ β (four_mul_dvd_of_eight_dvd hNM hodd ⟨t, ht⟩ hd),
            phase4N_congr N (x := -(M : ℤ) * (μ.val : ℤ) ^ 2) (y := -(M : ℤ) * (β.val : ℤ) ^ 2)
              ⟨-t, by rw [hNz]; linear_combination (-(M : ℤ)) * ht⟩]
          ring
      · simp only [hd, false_and, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.sum_mul, Finset.sum_boole] at key
    have hcard : ((Finset.univ.filter fun μ : ZMod (2 * N) ↦
        (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ Odd μ.val).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ β, by simp [hβ]⟩))
    have h2c := (mul_eq_zero.mp key).resolve_left hcard
    have hc0 : c = 0 := (mul_eq_zero.mp h2c).resolve_left two_ne_zero
    exact (mul_eq_zero.mp hc0).resolve_left (phase4N_ne_zero N _)
  refine ⟨hodd_part, fun β ↦ ?_⟩
  rcases Nat.even_or_odd β.val with hβ | hβ
  swap
  · have hβN : Odd (β + (N : ZMod (2 * N))).val := by
      rw [Nat.odd_iff, val_add_natCast_mod_two hNe β, ← Nat.odd_iff]
      exact hβ
    rw [hodd_part β hβ, hodd_part _ hβN]
  -- even `β`: the pairing `μ ↦ μ + N`
  let Qf : ZMod (2 * N) → ℂ := fun μ ↦
    phase4N N (-(M : ℤ) * (μ.val : ℤ) ^ 2) * (X μ - X (μ + N))
  have hB : ∀ μ : ZMod (2 * N), Even μ.val → Qf (μ + N) = Qf μ := by
    intro μ hμ
    simp only [Qf]
    rw [phase4N_val_add_natCast hNM hodd hMo μ, add_natCast_add_natCast, hμ.neg_one_pow]
    ring
  have hC : ∀ μ ν : ZMod (2 * N), Even μ.val → (4 : ℤ) ∣ (μ.val : ℤ) - ν.val →
      (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2 → Qf μ = Qf ν := by
    intro μ ν hμ h4 hM
    obtain ⟨t, ht⟩ := eight_dvd_sq_sub_sq_of_four_dvd ((Int.even_natCast _).mpr hμ) h4
    have h4N := four_mul_dvd_of_eight_dvd hNM hodd ⟨t, ht⟩ hM
    have hXN : X (μ + N) = X (ν + N) := by
      apply hX
      have a1 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (μ := μ + (N : ZMod (2 * N)))
        (x := μ.val + N) (by push_cast; simp))
      have a2 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (μ := ν + (N : ZMod (2 * N)))
        (x := ν.val + N) (by push_cast; simp))
      obtain ⟨c, hc⟩ := h4
      have a3 : (4 * N : ℤ) ∣ ((μ.val : ℤ) + N) ^ 2 - ((ν.val : ℤ) + N) ^ 2 := by
        have e : ((μ.val : ℤ) + N) ^ 2 - ((ν.val : ℤ) + N) ^ 2 =
            ((μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2) + 4 * N * (2 * c) := by
          linear_combination (2 * (N : ℤ)) * hc
        rw [e]
        exact dvd_add h4N (dvd_mul_right _ _)
      have := dvd_add (dvd_sub a1 a2) a3
      convert this using 1
      ring
    simp only [Qf]
    rw [hX μ ν h4N, hXN, phase4N_congr N (x := -(M : ℤ) * (μ.val : ℤ) ^ 2)
      (y := -(M : ℤ) * (ν.val : ℤ) ^ 2) ⟨-t, by rw [hNz]; linear_combination (-(M : ℤ)) * ht⟩]
  have hdiv : ∀ μ : ZMod (2 * N), ((M : ℤ) ∣ ((μ + (N : ZMod (2 * N))).val : ℤ) ^ 2 -
      (β.val : ℤ) ^ 2 ↔ (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2) := by
    intro μ
    obtain ⟨t, ht⟩ := exists_val_add_natCast μ
    have hd : (M : ℤ) ∣ ((μ + (N : ZMod (2 * N))).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2 :=
      ⟨2 * (1 + 2 * t) * (2 * μ.val + N + 2 * N * t), by rw [ht, hNz]; ring⟩
    constructor
    · intro h'
      have := dvd_sub h' hd
      convert this using 1
      ring
    · intro h'
      have := dvd_add h' hd
      convert this using 1
      ring
  have hD : ∀ μ : ZMod (2 * N), Even μ.val → (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 →
      Qf μ = Qf β := by
    intro μ hμ hd
    by_cases h4 : (4 : ℤ) ∣ (μ.val : ℤ) - β.val
    · exact hC μ β hμ h4 hd
    · rw [← hB μ hμ]
      have hμN : Even (μ + (N : ZMod (2 * N))).val := by
        rw [Nat.even_iff, val_add_natCast_mod_two hNe μ, ← Nat.even_iff]
        exact hμ
      refine hC _ β hμN ?_ ((hdiv μ).mpr hd)
      obtain ⟨t, ht⟩ := exists_val_add_natCast μ
      obtain ⟨m, hm⟩ := hodd
      have hMz : (M : ℤ) = 2 * m + 1 := by exact_mod_cast hm
      have e : ((μ + (N : ZMod (2 * N))).val : ℤ) = μ.val + 2 + 4 * (m + M * t) := by
        rw [ht, hNz, hMz]
        ring
      generalize (m : ℤ) + M * t = w at e
      have hμ2 := Nat.even_iff.mp hμ
      have hβ2 := Nat.even_iff.mp hβ
      omega
  let g : ZMod (2 * N) → ℂ := fun μ ↦ if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 then
      phase4N N (-(M : ℤ) * (μ.val : ℤ) ^ 2) * (1 + 1 * (-1) ^ μ.val) * X μ else 0
  have hkey : ∑ μ : ZMod (2 * N), g μ = 0 := hpm 1 ((β.val : ℤ) ^ 2)
  have hkey' : ∑ μ : ZMod (2 * N), g (μ + N) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (N : ZMod (2 * N))) g).trans hkey
  have hterm : ∀ μ : ZMod (2 * N), g μ + g (μ + N) =
      (if (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ Even μ.val then 1 else 0) * (2 * Qf β) := by
    intro μ
    simp only [g]
    simp only [hdiv μ, neg_one_pow_val_add_natCast hNe μ, phase4N_val_add_natCast hNM hodd hMo μ]
    by_cases hd : (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2
    · rcases Nat.even_or_odd μ.val with hμ | hμ
      · rw [← hD μ hμ hd]
        simp only [hd, hμ, and_self, ↓reduceIte, hμ.neg_one_pow, Qf]
        ring
      · have hn : ¬ Even μ.val := Nat.not_even_iff_odd.mpr hμ
        simp only [hd, hn, and_false, ↓reduceIte, hμ.neg_one_pow]
        ring
    · simp only [hd, false_and, ↓reduceIte]
      ring
  have hsum2 : ∑ μ : ZMod (2 * N), (g μ + g (μ + N)) = 0 := by
    rw [Finset.sum_add_distrib, hkey, hkey', add_zero]
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.sum_mul, Finset.sum_boole] at hsum2
  have hcard : ((Finset.univ.filter fun μ : ZMod (2 * N) ↦
      (M : ℤ) ∣ (μ.val : ℤ) ^ 2 - (β.val : ℤ) ^ 2 ∧ Even μ.val).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ β, by simp [hβ]⟩))
  have hQ : Qf β = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hsum2).resolve_left hcard)).resolve_left two_ne_zero
  have := (mul_eq_zero.mp hQ).resolve_left (phase4N_ne_zero N _)
  exact (sub_eq_zero.mp this).symm

end TauTrack.Siegel.PlusSpace
