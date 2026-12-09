module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The distribution relation of Siegel functions

TauCeti's `siegelFunction r τ` is the Siegel function
`g_r(τ) = −e^{πiB₂(r₁)τ}·e^{πi r₂(r₁ − 1)}·(1 − w)·∏_{n ≥ 1}(1 − qⁿw)(1 − qⁿw⁻¹)`,
`q = e^{2πiτ}`, `w = e^{2πi(r₁τ + r₂)}`. The Siegel functions `g_s` with `N·s ≡ r` are the modular
analogue of the numbers `1 − ζ` with `ζ^N = η`, and their product is again a Siegel function
(Kubert–Lang, *Modular Units*, ch. 2). This file proves that relation, in two halves.

Vertical (the second coordinate is divided; `τ` becomes `Nτ`):

* `prod_one_sub_pow_mul`: `∏_{b<N}(1 − ζᵇy) = 1 − y^N` for a primitive `N`-th root of unity `ζ`.
* `prod_tprod_one_sub_pow_mul`: `∏_{b<N} ∏_{n≥1}(1 − qⁿζᵇv) = ∏_{n≥1}(1 − q^{Nn}v^N)`.
* `siegelFunction_prod_vertical`: `∏_{b<N} g_{(r₁, (r₂+b)/N)}(τ) = c·g_{(r₁, r₂)}(Nτ)`, with
  `c = (−1)^{N+1}·e^{πi(r₁ − 1)(N − 1)/2}`.

Horizontal (the first coordinate is divided; `Nτ` comes back to `τ`):

* `tprod_one_sub_regroup`: an absolutely convergent product over `ℕ` regrouped by residue modulo
  `N`.
* `prod_mul_tprod_one_sub_pow_mul`, `prod_tprod_one_sub_pow_mul_of_pow_mul`: the two sides of the
  theta product regrouped.
* `sum_bernoulliFun_two`: `Σ_{a<N} N·B₂((x + a)/N) = B₂(x)`.
* `siegelFunction_prod_horizontal`: `∏_{a<N} g_{((r₁+a)/N, r₂)}(Nτ) = c′·g_{(r₁, r₂)}(τ)`, with
  `c′ = (−1)^{N+1}·e^{−πi r₂(N − 1)/2}`.

Together:

* `siegelFunction_prod_grid`: **the distribution relation**: the product of `g_s(τ)` over the
  `N²` points `s = ((r₁ + a)/N, (r₂ + b)/N)` is a constant times `g_{(r₁, r₂)}(τ)`.

S52 step 7(c) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex Polynomial
open scoped Real

namespace TauTrack.EtaQuotients

open TauCeti.ModularForm

/-- `∏_{b<N}(1 − ζᵇy) = 1 − y^N` for a primitive `N`-th root of unity `ζ`. -/
theorem prod_one_sub_pow_mul {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (y : R) :
    ∏ b ∈ Finset.range N, (1 - ζ ^ b * y) = 1 - y ^ N := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hN (rfl : y ^ N = y ^ N))
  simpa [Polynomial.eval_prod] using h.symm

/-- `∏_{b<N} ∏_{n≥1}(1 − qⁿζᵇv) = ∏_{n≥1}(1 − q^{Nn}v^N)`. -/
theorem prod_tprod_one_sub_pow_mul {q : ℂ} (hq : ‖q‖ < 1) {ζ : ℂ} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (v : ℂ) :
    ∏ b ∈ Finset.range N, ∏' n : ℕ, (1 - q ^ (n + 1) * (ζ ^ b * v)) =
      ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * v ^ N) := by
  rw [← Multipliable.tprod_finsetProd fun b _ ↦ TauCeti.multipliable_one_sub_pow_mul hq _]
  refine tprod_congr fun n ↦ ?_
  have h := prod_one_sub_pow_mul hζ hN (q ^ (n + 1) * v)
  have e : (q ^ (n + 1) * v) ^ N = (q ^ N) ^ (n + 1) * v ^ N := by ring
  rw [e] at h
  rw [← h]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  ring

theorem sum_range_natCast (N : ℕ) : ∑ b ∈ Finset.range N, (b : ℂ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The distribution relation in the vertical direction**:
`∏_{b<N} g_{(r₁, (r₂+b)/N)}(τ) = (−1)^{N+1}·e^{πi(r₁ − 1)(N − 1)/2}·g_{(r₁, r₂)}(Nτ)`. -/
theorem siegelFunction_prod_vertical (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ b ∈ Finset.range N, siegelFunction ![r₀, (r₁ + b) / N] τ =
      (-1) ^ (N + 1) * cexp (π * I * (r₀ - 1) * ((N - 1) / 2)) *
        siegelFunction ![r₀, r₁] (N * τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNτ : 0 < ((N : ℂ) * τ).im := by
    rw [Complex.mul_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hN) hτ
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hζ : IsPrimitiveRoot (cexp (2 * π * I / N)) N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hζ' : IsPrimitiveRoot (cexp (2 * π * I / N))⁻¹ N := hζ.inv
  -- the three exponentials of the member `b`, in terms of `ζᵇ`
  have hw : ∀ b : ℕ, cexp (2 * π * I * (r₀ * τ + (((r₁ + b) / N : ℝ) : ℂ))) =
      cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N)) := by
    intro b
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hv : ∀ b : ℕ, cexp (-(2 * π * I * (r₀ * τ + (((r₁ + b) / N : ℝ) : ℂ)))) =
      (cexp (2 * π * I / N))⁻¹ ^ b * cexp (-(2 * π * I * (r₀ * τ + r₁ / N))) := by
    intro b
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hterm : ∀ b ∈ Finset.range N, siegelFunction ![r₀, (r₁ + b) / N] τ =
      -cexp (π * I * bernoulliFun 2 r₀ * τ) * cexp (π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1)) *
        (1 - cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
            (cexp (2 * π * I / N) ^ b * cexp (2 * π * I * (r₀ * τ + r₁ / N))))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
            ((cexp (2 * π * I / N))⁻¹ ^ b * cexp (-(2 * π * I * (r₀ * τ + r₁ / N)))))) := by
    intro b _
    rw [siegelFunction_eq_mul_tprod_mul_tprod _ hτ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hw b, hv b]
  -- the pieces at `Nτ`
  have hQ : cexp (2 * π * I * (N * τ)) = cexp (2 * π * I * τ) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hW : cexp (2 * π * I * (r₀ * (N * τ) + r₁)) = cexp (2 * π * I * (r₀ * τ + r₁ / N)) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    field_simp
  have hV : cexp (-(2 * π * I * (r₀ * (N * τ) + r₁))) =
      cexp (-(2 * π * I * (r₀ * τ + r₁ / N))) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    field_simp
  have hE : ∏ _ ∈ Finset.range N, -cexp (π * I * bernoulliFun 2 r₀ * τ) =
      (-1) ^ N * cexp (π * I * bernoulliFun 2 r₀ * (N * τ)) := by
    rw [Finset.prod_const, Finset.card_range, neg_pow, ← Complex.exp_natCast_mul]
    congr 2
    ring
  have hP : ∏ b ∈ Finset.range N, cexp (π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1)) =
      cexp (π * I * (r₀ - 1) * ((N - 1) / 2)) * cexp (π * I * r₁ * (r₀ - 1)) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hs : ∑ b ∈ Finset.range N, π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1) =
        π * I * (r₀ - 1) / N * (N * r₁ + ∑ b ∈ Finset.range N, (b : ℂ)) := by
      have hb : ∀ b ∈ Finset.range N, π * I * (((r₁ + b) / N : ℝ) : ℂ) * (r₀ - 1) =
          π * I * (r₀ - 1) / N * r₁ + π * I * (r₀ - 1) / N * (b : ℂ) := by
        intro b _
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        ← Finset.mul_sum, nsmul_eq_mul]
      ring
    rw [hs, sum_range_natCast]
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hE, hP, prod_one_sub_pow_mul hζ hN,
    prod_tprod_one_sub_pow_mul hq hζ hN, prod_tprod_one_sub_pow_mul hq hζ' hN,
    siegelFunction_eq_mul_tprod_mul_tprod _ hNτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hQ, hW, hV, pow_succ]
  ring

/-! ## The horizontal direction -/

/-- **Regrouping by residue.** An absolutely convergent product `∏_m (1 − g m)` is the product,
over the residues `a` modulo `N`, of the products along `m = nN + a`. -/
theorem tprod_one_sub_regroup {N : ℕ} [NeZero N] (g : ℕ → ℂ) (hg : Summable fun m ↦ ‖g m‖) :
    ∏' m, (1 - g m) = ∏ a ∈ Finset.range N, ∏' n : ℕ, (1 - g (n * N + a)) := by
  let e : Fin N × ℕ ≃ ℕ := (Equiv.prodComm (Fin N) ℕ).trans (Nat.divModEquiv N).symm
  have he : ∀ (a : Fin N) (n : ℕ), e (a, n) = n * N + a := fun a n ↦ rfl
  have hsum : Summable fun p : Fin N × ℕ ↦ ‖g (e p)‖ := (e.summable_iff (f := fun m ↦ ‖g m‖)).mpr hg
  have hm : Multipliable fun p : Fin N × ℕ ↦ 1 - g (e p) := multipliable_one_sub_of_summable hsum
  have hfib : ∀ a : Fin N, Multipliable fun n : ℕ ↦ 1 - g (e (a, n)) := fun a ↦
    multipliable_one_sub_of_summable (hsum.comp_injective (Prod.mk_right_injective a))
  calc ∏' m, (1 - g m) = ∏' p : Fin N × ℕ, (1 - g (e p)) := (e.tprod_eq fun m ↦ 1 - g m).symm
    _ = ∏' a : Fin N, ∏' n : ℕ, (1 - g (e (a, n))) := hm.tprod_prod' hfib
    _ = ∏ a : Fin N, ∏' n : ℕ, (1 - g (n * N + a)) := by
      rw [tprod_fintype]
      rfl
    _ = ∏ a ∈ Finset.range N, ∏' n : ℕ, (1 - g (n * N + a)) :=
      Fin.prod_univ_eq_prod_range (fun a ↦ ∏' n : ℕ, (1 - g (n * N + a))) N

/-- The `w`-side: `∏_{a<N} (1 − qᵃx)·∏_{n≥1}(1 − q^{Nn}·qᵃx) = (1 − x)·∏_{m≥1}(1 − q^m x)`. -/
theorem prod_mul_tprod_one_sub_pow_mul {q : ℂ} (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) (x : ℂ) :
    ∏ a ∈ Finset.range N, ((1 - q ^ a * x) * ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ a * x))) =
      (1 - x) * ∏' m : ℕ, (1 - q ^ (m + 1) * x) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hN.ne'
  have hg : Summable fun m : ℕ ↦ ‖q ^ m * x‖ := by
    simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖x‖
  have h0 : ∏' m : ℕ, (1 - q ^ m * x) = (1 - x) * ∏' m : ℕ, (1 - q ^ (m + 1) * x) := by
    rw [tprod_eq_zero_mul' (f := fun m ↦ 1 - q ^ m * x) (TauCeti.multipliable_one_sub_pow_mul hq x)]
    simp
  rw [← h0, tprod_one_sub_regroup (N := N) (fun m ↦ q ^ m * x) hg]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hshift : (fun n : ℕ ↦ 1 - q ^ ((n + 1) * N + a) * x) =
      fun n : ℕ ↦ 1 - (q ^ N) ^ (n + 1) * (q ^ a * x) := by
    funext n
    ring
  rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - q ^ (n * N + a) * x)
    (by rw [hshift]; exact TauCeti.multipliable_one_sub_pow_mul hqN _), hshift]
  simp

/-- The `w⁻¹`-side: if `qᵃ·y_a = y` for `a < N`, then
`∏_{a<N} ∏_{n≥1}(1 − q^{Nn}·y_a) = ∏_{m≥1}(1 − q^m y)`. -/
theorem prod_tprod_one_sub_pow_mul_of_pow_mul {q : ℂ} (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N)
    (y : ℂ) (ya : ℕ → ℂ) (hy : ∀ a < N, q ^ a * ya a = y) :
    ∏ a ∈ Finset.range N, ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * ya a) =
      ∏' m : ℕ, (1 - q ^ (m + 1) * y) := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [tprod_one_sub_regroup (N := N) (fun m ↦ q ^ (m + 1) * y)
    (TauCeti.summable_norm_pow_succ_mul hq y),
    ← Finset.prod_range_reflect (fun a ↦ ∏' n : ℕ, (1 - q ^ (n * N + a + 1) * y)) N]
  refine Finset.prod_congr rfl fun a ha ↦ tprod_congr fun n ↦ ?_
  have haN : a < N := Finset.mem_range.mp ha
  have hexp : (n + 1) * N = n * N + (N - 1 - a) + 1 + a := by
    have : N - 1 - a + 1 + a = N := by omega
    rw [add_mul, one_mul]
    omega
  rw [← hy a haN, ← pow_mul, mul_comm N (n + 1), hexp, pow_add]
  ring

theorem sum_range_natCast_real (N : ℕ) : ∑ a ∈ Finset.range N, (a : ℝ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_natCast_sq_real (N : ℕ) :
    ∑ a ∈ Finset.range N, (a : ℝ) ^ 2 = (N - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The distribution relation of `B₂`**: `Σ_{a<N} N·B₂((x + a)/N) = B₂(x)`. -/
theorem sum_bernoulliFun_two (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ a ∈ Finset.range N, bernoulliFun 2 ((x + a) / N) * N = bernoulliFun 2 x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ a ∈ Finset.range N, bernoulliFun 2 ((x + a) / N) * N =
      (x ^ 2 / N - x + N / 6) + (2 * x / N - 1) * (a : ℝ) + 1 / N * (a : ℝ) ^ 2 := by
    intro a _
    rw [bernoulliFun_two]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_natCast_real,
    sum_range_natCast_sq_real, bernoulliFun_two, nsmul_eq_mul]
  field_simp
  ring

/-- **The distribution relation in the horizontal direction**:
`∏_{a<N} g_{((r₁+a)/N, r₂)}(Nτ) = (−1)^{N+1}·e^{−πi r₂(N − 1)/2}·g_{(r₁, r₂)}(τ)`. -/
theorem siegelFunction_prod_horizontal (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ a ∈ Finset.range N, siegelFunction ![(r₀ + a) / N, r₁] (N * τ) =
      (-1) ^ (N + 1) * cexp (-(π * I * r₁ * ((N - 1) / 2))) * siegelFunction ![r₀, r₁] τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNτ : 0 < ((N : ℂ) * τ).im := by
    rw [Complex.mul_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hN) hτ
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hQ : cexp (2 * π * I * (N * τ)) = cexp (2 * π * I * τ) ^ N := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hwa : ∀ a : ℕ, cexp (2 * π * I * ((((r₀ + a) / N : ℝ) : ℂ) * (N * τ) + r₁)) =
      cexp (2 * π * I * τ) ^ a * cexp (2 * π * I * (r₀ * τ + r₁)) := by
    intro a
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hya : ∀ a < N, cexp (2 * π * I * τ) ^ a *
      cexp (-(2 * π * I * ((((r₀ + a) / N : ℝ) : ℂ) * (N * τ) + r₁))) =
      cexp (-(2 * π * I * (r₀ * τ + r₁))) := by
    intro a _
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hterm : ∀ a ∈ Finset.range N, siegelFunction ![(r₀ + a) / N, r₁] (N * τ) =
      -cexp (π * I * (bernoulliFun 2 ((r₀ + a) / N) : ℝ) * (N * τ)) *
        cexp (π * I * r₁ * ((((r₀ + a) / N : ℝ) : ℂ) - 1)) *
        ((1 - cexp (2 * π * I * τ) ^ a * cexp (2 * π * I * (r₀ * τ + r₁))) *
          ∏' n : ℕ, (1 - (cexp (2 * π * I * τ) ^ N) ^ (n + 1) *
            (cexp (2 * π * I * τ) ^ a * cexp (2 * π * I * (r₀ * τ + r₁))))) *
        ∏' n : ℕ, (1 - (cexp (2 * π * I * τ) ^ N) ^ (n + 1) *
          cexp (-(2 * π * I * ((((r₀ + a) / N : ℝ) : ℂ) * (N * τ) + r₁)))) := by
    intro a _
    rw [siegelFunction_eq_mul_tprod_mul_tprod _ hNτ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hQ, hwa a]
    ring
  have hE : ∏ a ∈ Finset.range N, -cexp (π * I * (bernoulliFun 2 ((r₀ + a) / N) : ℝ) * (N * τ)) =
      (-1) ^ N * cexp (π * I * (bernoulliFun 2 r₀ : ℝ) * τ) := by
    rw [Finset.prod_neg, Finset.card_range, ← Complex.exp_sum]
    congr 2
    have h := congrArg (fun t : ℝ ↦ (t : ℂ)) (sum_bernoulliFun_two r₀ hN)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at h
    rw [← h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hF : ∏ a ∈ Finset.range N, cexp (π * I * r₁ * ((((r₀ + a) / N : ℝ) : ℂ) - 1)) =
      cexp (-(π * I * r₁ * ((N - 1) / 2))) * cexp (π * I * r₁ * (r₀ - 1)) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hb : ∀ a ∈ Finset.range N, π * I * r₁ * ((((r₀ + a) / N : ℝ) : ℂ) - 1) =
        π * I * r₁ * (r₀ / N - 1) + π * I * r₁ / N * (a : ℂ) := by
      intro a _
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Finset.mul_sum, sum_range_natCast, nsmul_eq_mul]
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, hE, hF, prod_mul_tprod_one_sub_pow_mul hq hN,
    prod_tprod_one_sub_pow_mul_of_pow_mul hq hN _ _ hya,
    siegelFunction_eq_mul_tprod_mul_tprod _ hτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_succ]
  ring

/-- **The distribution relation of Siegel functions** (Kubert–Lang): the product of `g_s` over
the `N²` points `s = ((r₁ + a)/N, (r₂ + b)/N)` is a constant times `g_r`. The constant is
`(−1)^{N+1}·e^{−πi r₂(N−1)/2}·∏_{a<N} (−1)^{N+1} e^{πi((r₁+a)/N − 1)(N−1)/2}`. -/
theorem siegelFunction_prod_grid (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N, siegelFunction ![(r₀ + a) / N, (r₁ + b) / N] τ =
      (∏ a ∈ Finset.range N, ((-1) ^ (N + 1) *
        cexp (π * I * ((((r₀ + a) / N : ℝ) : ℂ) - 1) * ((N - 1) / 2)))) *
        ((-1) ^ (N + 1) * cexp (-(π * I * r₁ * ((N - 1) / 2)))) * siegelFunction ![r₀, r₁] τ := by
  have h : ∀ a ∈ Finset.range N,
      ∏ b ∈ Finset.range N, siegelFunction ![(r₀ + a) / N, (r₁ + b) / N] τ =
        ((-1) ^ (N + 1) * cexp (π * I * ((((r₀ + a) / N : ℝ) : ℂ) - 1) * ((N - 1) / 2))) *
          siegelFunction ![(r₀ + a) / N, r₁] (N * τ) :=
    fun a _ ↦ siegelFunction_prod_vertical ((r₀ + a) / N) r₁ hN hτ
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, siegelFunction_prod_horizontal r₀ r₁ hN hτ]
  ring

/-- **The constant of the distribution relation, in closed form**:
`(−1)^{N+1}·e^{πi(N−1)(r₀ − r₁ − (N+1)/2)/2}`. -/
theorem siegelFunction_prod_grid_const (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) :
    (∏ a ∈ Finset.range N, ((-1 : ℂ) ^ (N + 1) *
        cexp (π * I * ((((r₀ + a) / N : ℝ) : ℂ) - 1) * ((N - 1) / 2)))) *
        ((-1) ^ (N + 1) * cexp (-(π * I * r₁ * ((N - 1) / 2)))) =
      (-1) ^ (N + 1) * cexp (π * I * ((N - 1) / 2) * (r₀ - r₁ - (N + 1) / 2)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : ((-1 : ℂ) ^ (N + 1)) ^ N = 1 := by
    rw [← pow_mul, mul_comm]
    exact (Nat.even_mul_succ_self N).neg_one_pow
  have hs : ∑ a ∈ Finset.range N, ((((r₀ + a) / N : ℝ) : ℂ) - 1) = r₀ - (N + 1) / 2 := by
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_range, sum_range_natCast, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  have h2 : ∑ a ∈ Finset.range N, π * I * ((((r₀ + a) / N : ℝ) : ℂ) - 1) * ((N - 1) / 2) =
      π * I * ((N - 1) / 2) * (r₀ - (N + 1) / 2) := by
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, h1, one_mul,
    ← Complex.exp_sum, h2, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- **The distribution relation of Siegel functions, with its constant.** -/
theorem siegelFunction_prod_grid' (r₀ r₁ : ℝ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N, siegelFunction ![(r₀ + a) / N, (r₁ + b) / N] τ =
      (-1) ^ (N + 1) * cexp (π * I * ((N - 1) / 2) * (r₀ - r₁ - (N + 1) / 2)) *
        siegelFunction ![r₀, r₁] τ := by
  rw [siegelFunction_prod_grid r₀ r₁ hN hτ, siegelFunction_prod_grid_const r₀ r₁ hN]

end TauTrack.EtaQuotients
