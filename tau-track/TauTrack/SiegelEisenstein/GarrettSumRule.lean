module

public import TauTrack.SiegelEisenstein.SiegelEisenstein
public import TauTrack.Siegel.FourierDegreeTwo

/-!
# Garrett's pullback on Fourier coefficients (S65, stage F4)

Restricting a Siegel modular form of degree two to the diagonal `ℍ × ℍ` sets `τ = 0` in
`F(Z) = Σ A(n, r, m) e(nz + rτ + mw)`, so the coefficient of `e(nz)e(mw)` in the restriction is the
finite sum `Σ_r A(n, r, m)`. When the restriction is a finite sum of products `Σᵢ fᵢ(z)gᵢ(w)` of
`q`-series, this sum is `Σᵢ aᵢ(n)bᵢ(m)`.

* `eq_of_hasSum_qseries`: **uniqueness of `q`-series** on `ℍ`: if `Σ cₙ e(nz)` and `Σ dₙ e(nz)` have
  the same sum at every `z ∈ ℍ`, then `c = d`. From the corpus's uniqueness for Fourier series on a
  horizontal line (`eq_of_hasSum_cexp_int`), with absolute convergence from convergence at half the
  height.
* `SiegelModularForm.sum_coeff₂_eq_of_restrict`: **if `F(diag(z, w)) = Σᵢ fᵢ(z)gᵢ(w)` with
  `fᵢ = Σ aᵢ(n)e(nz)`, `gᵢ = Σ bᵢ(m)e(mw)`, then `Σ_r A(n, r, m) = Σᵢ aᵢ(n)bᵢ(m)`** for all
  `n, m ≥ 0`.

## Status

Done (30 Nov 2026): both results, for every Siegel modular form of degree two. Applied to
`E⁽²⁾_k` in `SiegelEisenstein/SiegelEisensteinCoeff.lean`.
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

variable {k : ℤ}

/-- `‖e(n · it)‖ = e^{−2πnt}`. -/
theorem norm_cexp_nat_mul_I (n : ℕ) (x t : ℝ) :
    ‖cexp (2 * π * I * (n * (x + t * I)))‖ = Real.exp (-(2 * π * n * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A `q`-series converging at height `s` converges absolutely at height `2s`. -/
theorem summable_norm_qseries {c : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (h : Summable fun n : ℕ ↦ c n * cexp (2 * π * I * (n * (((0 : ℝ) : ℂ) + (s : ℂ) * I)))) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖c n * cexp (2 * π * I * (n * ((x : ℂ) + ((2 * s : ℝ) : ℂ) * I)))‖ := by
  have h0 := h.tendsto_atTop_zero.norm
  rw [norm_zero] at h0
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖c n * cexp (2 * π * I * (n * (((0 : ℝ) : ℂ) + (s : ℂ) * I)))‖ ≤ 1 :=
    (h0.eventually (ge_mem_nhds one_pos))
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ Real.exp (-(2 * π * s)) ^ n) ?_ ?_
  · exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith))
  · filter_upwards [hev] with n hn
    rw [norm_norm, norm_mul, norm_cexp_nat_mul_I]
    rw [norm_mul, norm_cexp_nat_mul_I] at hn
    have he : Real.exp (-(2 * π * n * (2 * s))) = Real.exp (-(2 * π * n * s)) *
        Real.exp (-(2 * π * s)) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [he, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hn

/-- **Uniqueness of `q`-series on the upper half-plane.** -/
theorem eq_of_hasSum_qseries {c d : ℕ → ℂ} {f : ℂ → ℂ}
    (hc : ∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * (n * z))) (f z))
    (hd : ∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ ↦ d n * cexp (2 * π * I * (n * z))) (f z)) :
    c = d := by
  classical
  have him : ∀ x s : ℝ, 0 < s → 0 < ((x : ℂ) + s * I).im := fun x s hs ↦ by simpa using hs
  -- reindex `n ↦ 2n` to the half-period exponentials of `eq_of_hasSum_cexp_int`
  let ι : ℕ → ℤ := fun n ↦ 2 * n
  have hι : Function.Injective ι := fun a b h ↦ by simpa [ι] using h
  let α : ℤ → ℂ := Function.extend ι c 0
  let β : ℤ → ℂ := Function.extend ι d 0
  have hα : ∀ n, α (ι n) = c n := fun n ↦ hι.extend_apply c 0 n
  have hβ : ∀ n, β (ι n) = d n := fun n ↦ hι.extend_apply d 0 n
  have hα0 : ∀ m ∉ Set.range ι, α m = 0 := fun m hm ↦ by
    change Function.extend ι c 0 m = 0; rw [Function.extend_apply' _ _ _ (by simpa using hm)]; rfl
  have hβ0 : ∀ m ∉ Set.range ι, β m = 0 := fun m hm ↦ by
    change Function.extend ι d 0 m = 0; rw [Function.extend_apply' _ _ _ (by simpa using hm)]; rfl
  have hexp : ∀ (n : ℕ) (z : ℂ), cexp (π * I * ((ι n : ℤ) * z)) = cexp (2 * π * I * (n * z)) := by
    intro n z; congr 1; simp [ι]; ring
  have key : ∀ (e : ℕ → ℂ) (ε : ℤ → ℂ), (∀ n, ε (ι n) = e n) → (∀ m ∉ Set.range ι, ε m = 0) →
      ∀ z : ℂ, ∀ s, HasSum (fun n : ℕ ↦ e n * cexp (2 * π * I * (n * z))) s →
        HasSum (fun m : ℤ ↦ ε m * cexp (π * I * (m * z))) s := by
    intro e ε he he0 z s hs
    refine (hι.hasSum_iff (fun m hm ↦ by rw [he0 m hm, zero_mul])).mp ?_
    convert hs using 1; funext n; simp only [Function.comp_apply, he, hexp]
  have keyN : ∀ (e : ℕ → ℂ) (ε : ℤ → ℂ), (∀ n, ε (ι n) = e n) → (∀ m ∉ Set.range ι, ε m = 0) →
      ∀ z : ℂ, Summable (fun n : ℕ ↦ ‖e n * cexp (2 * π * I * (n * z))‖) →
        Summable (fun m : ℤ ↦ ‖ε m * cexp (π * I * (m * z))‖) := by
    intro e ε he he0 z hs
    refine (hι.summable_iff (f := fun m : ℤ ↦ ‖ε m * cexp (π * I * (m * z))‖)
      (fun m hm ↦ by simp [he0 m hm])).mp ?_
    convert hs using 1; funext n; simp only [Function.comp_apply, he, hexp]
  have hcs := summable_norm_qseries (c := c) (s := 1 / 2) (by norm_num)
    (hc _ (him 0 (1 / 2) (by norm_num))).summable 0
  have hds := summable_norm_qseries (c := d) (s := 1 / 2) (by norm_num)
    (hd _ (him 0 (1 / 2) (by norm_num))).summable 0
  have h1 : ((0 : ℝ) : ℂ) + ((2 * (1 / 2) : ℝ) : ℂ) * I = ((1 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1] at hcs hds
  funext n
  have := eq_of_hasSum_cexp_int (α := α) (β := β) (g := fun x : ℝ ↦ f (x + ((1 : ℝ) : ℂ) * I)) 1
    (keyN c α hα hα0 _ hcs) (keyN d β hβ hβ0 _ hds)
    (fun x ↦ key c α hα hα0 _ _ (hc _ (him x 1 one_pos)))
    (fun x ↦ key d β hβ hβ0 _ _ (hd _ (him x 1 one_pos))) (ι n)
  rwa [hα, hβ] at this

/-- Uniqueness of `q`-series, for functions on `ℍ`. -/
theorem eq_of_hasSum_qseries' {c d : ℕ → ℂ} {f : UpperHalfPlane → ℂ}
    (hc : ∀ z : UpperHalfPlane, HasSum (fun n : ℕ ↦ c n * cexp (2 * π * I * (n * (z : ℂ)))) (f z))
    (hd : ∀ z : UpperHalfPlane, HasSum (fun n : ℕ ↦ d n * cexp (2 * π * I * (n * (z : ℂ)))) (f z)) :
    c = d := by
  classical
  let f' : ℂ → ℂ := fun z ↦ if h : 0 < z.im then f ⟨z, h⟩ else 0
  refine eq_of_hasSum_qseries (f := f') (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · simpa [f', hz] using hc ⟨z, hz⟩
  · simpa [f', hz] using hd ⟨z, hz⟩

theorem qexp_diagZ (t : ℤ × ℤ × ℤ) (z w : UpperHalfPlane) :
    qexp t (diagZ z w).1 =
      cexp (2 * π * I * (t.1 * (z : ℂ))) * cexp (2 * π * I * (t.2.2 * (w : ℂ))) := by
  rw [qexp, diagZ_val, ← Complex.exp_add]; congr 1; simp; ring

private theorem SiegelModularForm.summable_norm_coeff₂ (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) : Summable fun t ↦ ‖F.coeff₂ t * qexp t Z.1‖ := by
  have h := (F.summable_norm_fourier Z.2).comp_injective triMatrix_injective
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply, SiegelModularForm.coeff₂, cexp_fpair_triMatrix t Z.2.1]

theorem SiegelModularForm.coeff₂_eq_zero_of_fst_neg (F : SiegelModularForm (Fin 2) k)
    {t : ℤ × ℤ × ℤ} (ht : t.1 < 0) : F.coeff₂ t = 0 := by
  by_contra h
  have := (F.posSemidef_of_coeff_ne_zero h).diag_nonneg (i := 0)
  simp only [triMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one] at this
  have : ((2 * t.1 : ℤ) : ℝ) < 0 := by exact_mod_cast (by linarith : 2 * t.1 < 0)
  linarith

theorem SiegelModularForm.coeff₂_eq_zero_of_snd_neg (F : SiegelModularForm (Fin 2) k)
    {t : ℤ × ℤ × ℤ} (ht : t.2.2 < 0) : F.coeff₂ t = 0 := by
  by_contra h
  have := (F.posSemidef_of_coeff_ne_zero h).diag_nonneg (i := 1)
  simp only [triMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one] at this
  have : ((2 * t.2.2 : ℤ) : ℝ) < 0 := by exact_mod_cast (by linarith : 2 * t.2.2 < 0)
  linarith

/-- Restrict a `HasSum` over `ℤ` to `ℕ` when the negative terms vanish. -/
theorem hasSum_nat_of_int {e : ℤ → ℂ} {s : ℂ} (h : HasSum e s) (h0 : ∀ n : ℤ, n < 0 → e n = 0) :
    HasSum (fun n : ℕ ↦ e n) s := by
  refine (Nat.cast_injective.hasSum_iff (fun n hn ↦ h0 n ?_)).mpr h
  by_contra hn'
  exact hn ⟨n.toNat, Int.toNat_of_nonneg (not_lt.mp hn')⟩

/-- **Garrett's pullback on Fourier coefficients.** If the restriction of `F` to the diagonal is
`Σᵢ fᵢ(z)gᵢ(w)` with `fᵢ = Σ aᵢ(n)e(nz)` and `gᵢ = Σ bᵢ(m)e(mw)`, then
`Σ_r A(n, r, m) = Σᵢ aᵢ(n)bᵢ(m)`. -/
theorem SiegelModularForm.sum_coeff₂_eq_of_restrict (G : SiegelModularForm (Fin 2) k) {ι : Type*}
    (s : Finset ι) (a b : ι → ℕ → ℂ) (f g : ι → UpperHalfPlane → ℂ)
    (ha : ∀ i (z : UpperHalfPlane), HasSum (fun n : ℕ ↦ a i n * cexp (2 * π * I * (n * (z : ℂ)))) (f i z))
    (hb : ∀ i (w : UpperHalfPlane), HasSum (fun m : ℕ ↦ b i m * cexp (2 * π * I * (m * (w : ℂ)))) (g i w))
    (h : ∀ z w : UpperHalfPlane, G (diagZ z w) = ∑ i ∈ s, f i z * g i w) (n m : ℕ) :
    ∑' r : ℤ, G.coeff₂ (n, r, m) = ∑ i ∈ s, a i n * b i m := by
  set A := G.coeff₂
  let E : ℤ → UpperHalfPlane → ℂ := fun n z ↦ cexp (2 * π * I * (n * (z : ℂ)))
  have hsum : ∀ z w : UpperHalfPlane, Summable fun t : ℤ × ℤ × ℤ ↦ A t * (E t.1 z * E t.2.2 w) := fun z w ↦ by
    refine (G.summable_norm_coeff₂ (diagZ z w)).of_norm.congr fun t ↦ ?_
    rw [qexp_diagZ]
  have hfull : ∀ z w : UpperHalfPlane, HasSum (fun t : ℤ × ℤ × ℤ ↦ A t * (E t.1 z * E t.2.2 w)) (G (diagZ z w)) :=
    fun z w ↦ by
      have := G.hasSum_coeff₂ (diagZ z w)
      convert this using 1; funext t; rw [qexp_diagZ]
  -- first variable
  let Φ : UpperHalfPlane → ℕ → ℂ := fun w n ↦ ∑' rm : ℤ × ℤ, A (n, rm) * E rm.2 w
  have hΦ : ∀ w z : UpperHalfPlane, HasSum (fun n : ℕ ↦ Φ w n * cexp (2 * π * I * (n * (z : ℂ)))) (G (diagZ z w)) := by
    intro w z
    have hf := (hfull z w).prod_fiberwise fun n ↦ ((hsum z w).prod_factor n).hasSum
    refine hasSum_nat_of_int (e := fun n : ℤ ↦ ∑' rm : ℤ × ℤ, A (n, rm) * (E n z * E rm.2 w))
      hf (fun n hn ↦ ?_) |>.congr_fun ?_
    · simp [A, G.coeff₂_eq_zero_of_fst_neg (t := (n, _)) hn]
    · intro n
      simp only [Φ, E]
      rw [← tsum_mul_right]
      exact tsum_congr fun rm ↦ by push_cast; ring
  have hR : ∀ w z : UpperHalfPlane, HasSum (fun n : ℕ ↦ (∑ i ∈ s, a i n * g i w) * cexp (2 * π * I * (n * (z : ℂ))))
      (G (diagZ z w)) := by
    intro w z
    rw [h z w]
    refine (hasSum_sum fun i _ ↦ (ha i z).mul_right (g i w)).congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∀ w : UpperHalfPlane, Φ w = fun n ↦ ∑ i ∈ s, a i n * g i w := fun w ↦
    eq_of_hasSum_qseries' (f := fun z ↦ G (diagZ z w)) (hΦ w) (hR w)
  -- second variable
  have hI : (0 : ℝ) < 1 := one_pos
  let z₀ : UpperHalfPlane := UpperHalfPlane.I
  have hE0 : E n z₀ ≠ 0 := Complex.exp_ne_zero _
  have hsum2 : ∀ w : UpperHalfPlane, Summable fun rm : ℤ × ℤ ↦ A (n, rm) * E rm.2 w := fun w ↦ by
    have := ((hsum z₀ w).prod_factor (n : ℤ)).mul_left (E n z₀)⁻¹
    refine this.congr fun rm ↦ ?_
    simp only
    field_simp
  have hΨ : ∀ w : UpperHalfPlane, HasSum (fun m : ℕ ↦ (∑' r : ℤ, A (n, r, m)) * cexp (2 * π * I * (m * (w : ℂ))))
      (Φ w n) := by
    intro w
    have hs' := (Equiv.prodComm ℤ ℤ).summable_iff.mpr (hsum2 w)
    have hf := hs'.hasSum.prod_fiberwise fun m ↦ (hs'.prod_factor m).hasSum
    have hΦe : Φ w n = ∑' mr : ℤ × ℤ, A (n, mr.2, mr.1) * E mr.1 w := by
      simp only [Φ]
      exact ((Equiv.prodComm ℤ ℤ).tsum_eq (fun rm : ℤ × ℤ ↦ A (n, rm) * E rm.2 w)).symm
    rw [hΦe]
    refine hasSum_nat_of_int (e := fun m : ℤ ↦ ∑' r : ℤ, A (n, r, m) * E m w) hf
      (fun m hm ↦ ?_) |>.congr_fun ?_
    · simp [A, G.coeff₂_eq_zero_of_snd_neg (t := (_, _, m)) hm]
    · intro m
      simp only [E]
      rw [← tsum_mul_right]
      exact tsum_congr fun r ↦ by push_cast; ring
  have hR2 : ∀ w : UpperHalfPlane, HasSum (fun m : ℕ ↦ (∑ i ∈ s, a i n * b i m) * cexp (2 * π * I * (m * (w : ℂ))))
      (Φ w n) := by
    intro w
    rw [h1 w]
    refine (hasSum_sum fun i _ ↦ (hb i w).mul_left (a i n)).congr_fun fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have := eq_of_hasSum_qseries' (f := fun w ↦ Φ w n) hΨ hR2
  exact congrFun this m

end TauTrack.Siegel
