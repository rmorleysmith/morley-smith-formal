module

public import TauTrack.SiegelEisenstein.LagrangianUnfold

/-!
# S3b: the seed's Fourier expansion (Lipschitz)

The unfolded kernel of `SiegelEisenstein/LagrangianUnfold.lean` is a Poincaré-type sum of the seed
`H(z, w) = Σ_{M ∈ seedSet n} (M₀₀ z + M₁₁ w + M₁₀)^{−κ}`. Here `H` is expanded in `z`.

* `isPrimMat_shift`, `seedIndex`, `mem_seedIndex`, `seed_eq`, `seedEquiv`: **a seed is
  `[[a, 0], [b₀ + a t, n/a]]`** with `a ∣ n`, `0 ≤ b₀ < a`, `gcd(a, b₀, n/a) = 1` and `t ∈ ℤ`, and
  primitivity depends only on `b mod a`; `seedSet n ≃ seedIndex n × ℤ` for `n > 0`.
* `tsum_seedLine`: **Lipschitz along one line**, `Σ_t (az + dw + b + at)^{−κ} =
  a^{−κ}(−2πi)^κ/(κ − 1)! Σ_m m^{κ−1} e(m(z + (dw + b)/a))`, from Mathlib's
  `EisensteinSeries.qExpansion_identity`.
* `seedKernel_expansion`: **`H(z, w) = (−2πi)^κ/(κ − 1)! Σ_{(a, b₀)} a^{−κ} Σ_m m^{κ−1}
  e(m(z + (dw + b₀)/a))`**, `d = n/a`, at `n = x²`, `κ > 6` (where the corpus has absolute
  convergence of the whole kernel).

The `m`-th Fourier coefficient in `z` of `H` is therefore
`(−2πi)^κ/(κ − 1)! m^{κ−1} Σ_{(a, b₀)} a^{−κ} e(m(dw + b₀)/a)`, and the `b₀`-sum is a Ramanujan-type
sum which, paired with a cusp form `f(w)`, gives the Hecke operator `T_n` on `f` (Zagier 1977, §5).

## Status (29 Nov 2026)

Done: the residue reindexing and the expansion. Used by `SiegelEisenstein/LagrangianStrip.lean` (S4: periodicity and
holomorphy of the seed) and `SiegelEisenstein/LagrangianPetersson.lean` (S5: the seed as one `q`-series).
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups Nat

namespace TauTrack.Siegel

theorem isPrimMat_shift {a b d : ℤ} (t : ℤ) :
    IsPrimMat !![a, 0; b + a * t, d] ↔ IsPrimMat !![a, 0; b, d] := by
  unfold IsPrimMat
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ not_congr ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (dvd_add_left (h1.mul_right t)).1 h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (dvd_add_left (h1.mul_right t)).2 h3, h4⟩

open Classical in
/-- The seed index: `(a, b₀)` with `a ∣ n`, `0 ≤ b₀ < a` and `gcd(a, b₀, n/a) = 1`. -/
noncomputable def seedIndex (n : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Ico 0 n)).filter
    (fun p ↦ p.1 ∣ n ∧ p.2 < p.1 ∧ IsPrimMat !![p.1, 0; p.2, n / p.1])

theorem mem_seedIndex {n : ℤ} (hn : 0 < n) {p : ℤ × ℤ} :
    p ∈ seedIndex n ↔ 0 < p.1 ∧ p.1 ∣ n ∧ 0 ≤ p.2 ∧ p.2 < p.1 ∧
      IsPrimMat !![p.1, 0; p.2, n / p.1] := by
  unfold seedIndex
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3, h4, h5⟩; exact ⟨h1, h3, h2, h4, h5⟩
  · rintro ⟨h1, h3, h2, h4, h5⟩
    have := Int.le_of_dvd hn h3
    exact ⟨⟨⟨h1, this⟩, h2, by omega⟩, h3, h4, h5⟩

theorem seed_eq {n : ℤ} (M : seedSet n) :
    M.1.1 = !![M.1.1 0 0, 0; M.1.1 1 0, n / M.1.1 0 0] := by
  have hdet := M.1.2.1
  have h01 := M.2.1
  have ha := M.2.2
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  have : n / M.1.1 0 0 = M.1.1 1 1 := by
    exact (Int.eq_ediv_of_mul_eq_right ha.ne' hdet).symm
  rw [this]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01]

/-- **Seeds by residue**: `M = [[a, 0], [b₀ + a t, n/a]]`. -/
noncomputable def seedEquiv {n : ℤ} (hn : 0 < n) : seedSet n ≃ {p // p ∈ seedIndex n} × ℤ where
  toFun M := (⟨(M.1.1 0 0, M.1.1 1 0 % M.1.1 0 0), by
      have ha := M.2.2
      have hdet := M.1.2.1
      rw [Matrix.det_fin_two, M.2.1, zero_mul, sub_zero] at hdet
      have hp := M.1.2.2
      rw [seed_eq M] at hp
      refine (mem_seedIndex hn).2 ⟨ha, ⟨_, hdet.symm⟩, Int.emod_nonneg _ ha.ne',
        Int.emod_lt_of_pos _ ha, ?_⟩
      show IsPrimMat !![M.1.1 0 0, 0; M.1.1 1 0 % M.1.1 0 0, n / M.1.1 0 0]
      rw [← isPrimMat_shift (M.1.1 1 0 / M.1.1 0 0), Int.emod_add_mul_ediv]
      exact hp⟩, M.1.1 1 0 / M.1.1 0 0)
  invFun q := ⟨⟨!![q.1.1.1, 0; q.1.1.2 + q.1.1.1 * q.2, n / q.1.1.1], by
      obtain ⟨h1, h2, -, -, h5⟩ := (mem_seedIndex hn).1 q.1.2
      refine ⟨?_, (isPrimMat_shift q.2).2 h5⟩
      rw [Matrix.det_fin_two_of, zero_mul, sub_zero, Int.mul_ediv_cancel' h2]⟩,
    rfl, ((mem_seedIndex hn).1 q.1.2).1⟩
  left_inv M := by
    apply Subtype.ext; apply Subtype.ext
    conv_rhs => rw [seed_eq M]
    simp only
    rw [Int.emod_add_mul_ediv]
  right_inv q := by
    obtain ⟨⟨⟨a, b⟩, hp⟩, t⟩ := q
    obtain ⟨h1, -, h3, h4, -⟩ := (mem_seedIndex hn).1 hp
    simp only at h1 h3 h4
    have e1 : (b + a * t) % a = b := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
    have e2 : (b + a * t) / a = t := by
      rw [Int.add_mul_ediv_left _ _ h1.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, e1, e2]

/-- **Lipschitz along one seed line**: for `a > 0` and `τ = z + (dw + b)/a ∈ ℍ`,
`Σ_t (az + dw + b + at)^{−κ} = a^{−κ} (−2πi)^κ/(κ − 1)! Σ_m m^{κ−1} e(τ)^m` (Mathlib's
`EisensteinSeries.qExpansion_identity`). -/
theorem tsum_seedLine {κ : ℕ} (hκ : 2 ≤ κ) {a : ℤ} (ha : 0 < a) (d b : ℤ) (z w : ℂ)
    (hτ : 0 < (z + (d * w + b) / a).im) :
    ∑' t : ℤ, ((a : ℂ) * z + d * w + (b + a * t)) ^ (-(κ : ℤ)) =
      (a : ℂ) ^ (-(κ : ℤ)) * (((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        ∑' m : ℕ, (m : ℂ) ^ (κ - 1) *
          Complex.exp (2 * Real.pi * Complex.I * (z + (d * w + b) / a)) ^ m) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have h := EisensteinSeries.qExpansion_identity hk ⟨z + (d * w + b) / a, hτ⟩
  have e : ∀ t : ℤ, ((a : ℂ) * z + d * w + (b + a * t)) ^ (-((k + 1 : ℕ) : ℤ)) =
      (a : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (1 / ((z + (d * w + b) / a) + t) ^ (k + 1)) := by
    intro t
    have : (a : ℂ) * z + d * w + (b + a * t) = a * ((z + (d * w + b) / a) + t) := by
      field_simp; ring
    rw [this, mul_zpow, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, one_div]
  rw [tsum_congr e, tsum_mul_left, h, Nat.add_sub_cancel]


theorem im_seedPoint {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) (z w : ℍ) :
    0 < ((z : ℂ) + (d * (w : ℂ) + b) / a).im := by
  have : ((z : ℂ) + (d * (w : ℂ) + b) / a).im = z.im + d / a * w.im := by
    rw [Complex.add_im, show (d * (w : ℂ) + b) / a = ((d / a : ℝ) : ℂ) * w + ((b / a : ℝ) : ℂ) by
      push_cast; field_simp, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    rfl
  rw [this]
  have : (0 : ℝ) < d / a := div_pos (by exact_mod_cast hd) (by exact_mod_cast ha)
  have := z.im_pos; have := w.im_pos
  positivity

/-- **The seed's Fourier expansion in `z`** (S3b): with `d = n/a`,
`H(z, w) = (−2πi)^κ/(κ − 1)! Σ_{(a, b₀)} a^{−κ} Σ_m m^{κ−1} e(m(z + (dw + b₀)/a))`,
the sum over `a ∣ n`, `0 ≤ b₀ < a`, `gcd(a, b₀, n/a) = 1`. -/
theorem seedKernel_expansion {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    seedKernel κ (x ^ 2) z w = ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
      ∑ p ∈ seedIndex (x ^ 2), (p.1 : ℂ) ^ (-(κ : ℤ)) *
        ∑' m : ℕ, (m : ℂ) ^ (κ - 1) * Complex.exp (2 * Real.pi * Complex.I *
          ((z : ℂ) + (((x ^ 2 / p.1 : ℤ) : ℂ) * w + p.2) / p.1)) ^ m := by
  have hn : 0 < x ^ 2 := by positivity
  set f : seedSet (x ^ 2) → ℂ := fun M ↦ pairM M.1.1 z w ^ (-(κ : ℤ)) with hf
  have hs : Summable f :=
    Summable.of_norm ((summable_heckeKernel hκ hx z w).subtype fun M ↦ M.1 0 1 = 0 ∧ 0 < M.1 0 0)
  have hs' : Summable fun c ↦ f ((seedEquiv hn).symm c) := (Equiv.summable_iff _).2 hs
  unfold seedKernel
  change ∑' M, f M = _
  rw [← Equiv.tsum_eq (seedEquiv hn).symm, Summable.tsum_prod' hs' (fun p ↦ hs'.prod_factor p),
    tsum_fintype, ← Finset.sum_coe_sort (seedIndex (x ^ 2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨p, hp⟩ := q
  obtain ⟨h1, h2, -, -, -⟩ := (mem_seedIndex hn).1 hp
  have hd : 0 < x ^ 2 / p.1 := Int.ediv_pos_of_pos_of_dvd hn h1.le h2
  have e : ∀ t : ℤ, f ((seedEquiv hn).symm (⟨p, hp⟩, t)) =
      ((p.1 : ℂ) * z + ((x ^ 2 / p.1 : ℤ) : ℂ) * w + (p.2 + p.1 * t)) ^ (-(κ : ℤ)) := by
    intro t
    have : f ((seedEquiv hn).symm (⟨p, hp⟩, t)) =
        pairM !![p.1, 0; p.2 + p.1 * t, x ^ 2 / p.1] z w ^ (-(κ : ℤ)) := rfl
    rw [this]
    simp only [pairM, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; ring_nf
  rw [tsum_congr e, tsum_seedLine (by omega) h1 _ _ _ _ (im_seedPoint h1 hd _ z w)]
  ring

end TauTrack.Siegel
