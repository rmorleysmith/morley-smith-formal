module

public import TauTrack.Hub.RHPencil
public import TauTrack.SingularSeries.KaufholdCohen

/-!
# Hub: every genus is genus one over `K⁺`

A Weil polynomial of genus `g` over `𝔽_q` is `P(X) = X^g · P⁺(X + q/X)`, where `P⁺` is the real
polynomial of degree `g` whose roots are `β = π + q/π`, the Frobenius of the real multiplication field
`K⁺`. So `π` is a root of `X² − βX + q` over `K⁺`. **The Frobenius pencil in genus `g` is the
genus-one index `(1, β, q)` over `K⁺`.**

* `weilOf g q P⁺` is `Σ_i c_i (X² + q)^i X^{g−i}`, and `weilOf_eval` says it equals `X^g·P⁺(X + q/X)`
  away from `0`.
* `rh_relative_iff`, for any function `f`, and `rh_weilOf_iff`, for polynomials: every root of
  `weilOf g q P⁺` lies on `|α|² = q` **if and only if** every root of `P⁺` is real with `β² ≤ 4q`.
  That is Hasse's bound at every real place of `K⁺`. Genus two is `rh_genus_two_iff` in
  `Hub/RHPencil.lean`, and genus one is `rh_genus_one_iff`.
* **The count over `K⁺` is Cohen's** (`cohen_local_orders`, `cohen_kplus_local`). The number of
  genus-two curves over `𝔽_p` with a given ordinary `P` is computed in
  `scripts/numerics/genus_two_cohen.py`. When `ℤ[β] = O_{K⁺}` and `w_K = 2`, the count is
  `(e/4)·H_{K⁺}(β² − 4p)`, with
  `H_{K⁺}(Δ) = L_{K⁺}(0, χ)·Σ_{𝔡 ∣ 𝔣} μ(𝔡)χ(𝔡)σ₁(𝔣/𝔡)`, Cohen's function over `K⁺`
  (141 polynomials, `p ≤ 7`). The local factor at `𝔩^a ∥ 𝔣` is `σ₁(𝔩^a) − χ(𝔩)σ₁(𝔩^{a−1})`. It is the
  sum over the orders `O_{K⁺} + 𝔩^j O_K`, `j ≤ a`, of `N𝔩^j(1 − χ/N𝔩)`, and it is the genus-one Cohen
  factor `cohen_G` (S65) at `k = 2` with `p` replaced by `N𝔩`.

Credits: Weil (1948) for the theorem; the substitution `X + q/X` is the classical passage to real
Weil polynomials (Honda–Tate, and Howe for its use in counting). Cohen (1975) defined `H` over totally
real fields. Deuring (1941), Shimura–Taniyama (1961), Deligne (1969), Howe (1995), Gekeler (2003) and
Achter–Williams (2015) did the counting.
-/

@[expose] public section

open Polynomial Complex

namespace TauTrack.Hub

/-- **Every genus is genus one over `K⁺`.** For any `f : ℂ → ℂ` (the real Weil polynomial `P⁺`),
the non-zero `α` with `f(α + q/α) = 0` all lie on `|α|² = q` if and only if every zero `β` of `f` is
real with `β² ≤ 4q`. -/
theorem rh_relative_iff {q : ℝ} (hq : 0 < q) (f : ℂ → ℂ) :
    (∀ α : ℂ, α ≠ 0 → f (α + q / α) = 0 → normSq α = q) ↔
      ∀ β : ℂ, f β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * q := by
  constructor
  · intro h β hβ
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * q) two_pos
    set α := (β + δ) / 2 with hαdef
    have hquad : α ^ 2 - β * α + q = 0 := by
      rw [hαdef]; linear_combination (1 / 4 : ℂ) * hδ
    have hα0 : α ≠ 0 := by
      rintro h0; rw [h0] at hquad; simp at hquad; exact hq.ne' hquad
    have hsum : α + q / α = β := by
      field_simp; linear_combination hquad
    have hn := h α hα0 (by rw [hsum]; exact hβ)
    have hconj : (q : ℂ) / α = starRingEnd ℂ α := by
      rw [div_eq_iff hα0, mul_comm, mul_conj, hn]
    rw [hconj] at hsum
    rw [← hsum, add_conj]
    refine ⟨by simp, ?_⟩
    simp only [ofReal_re]
    have : α.re ^ 2 ≤ normSq α := by rw [normSq_apply]; nlinarith [sq_nonneg α.im]
    nlinarith
  · intro h α hα0 hα
    set β := α + q / α
    obtain ⟨him, hle⟩ := h β hα
    have hβr : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hquad : α ^ 2 - (β.re : ℂ) * α + q = 0 := by
      rw [← hβr]; simp only [β]; field_simp; ring
    exact (rh_genus_one_iff (a := β.re) (q := q)).mp hle α hquad

/-- The Weil polynomial of genus `g` with real Weil polynomial `P⁺`:
`Σ_{i ≤ g} c_i (X² + q)^i X^{g − i} = X^g P⁺(X + q/X)`. -/
noncomputable def weilOf (g : ℕ) (q : ℝ) (Pp : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (g + 1), C (Pp.coeff i) * (X ^ 2 + C (q : ℂ)) ^ i * X ^ (g - i)

theorem weilOf_eval {g : ℕ} {q : ℝ} {Pp : ℂ[X]} (hdeg : Pp.natDegree ≤ g) {α : ℂ} (hα : α ≠ 0) :
    (weilOf g q Pp).eval α = α ^ g * Pp.eval (α + q / α) := by
  rw [weilOf, eval_finsetSum, eval_eq_sum_range' (n := g + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  have hg : α ^ g = α ^ i * α ^ (g - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have hx : α ^ i * (α + q / α) ^ i = (α ^ 2 + q) ^ i := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hg]
  linear_combination (Pp.coeff i * α ^ (g - i)) * hx.symm

theorem weilOf_eval_zero {g : ℕ} {q : ℝ} {Pp : ℂ[X]} :
    (weilOf g q Pp).eval 0 = Pp.coeff g * (q : ℂ) ^ g := by
  rw [weilOf, eval_finsetSum, Finset.sum_eq_single g]
  · simp
  · intro i hi hig
    have : 0 < g - i := by
      have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h

/-- **The Riemann hypothesis in every genus, read over `K⁺`.** If `P⁺` has degree `g` (non-zero
coefficient at `g`), then every root of the Weil polynomial `X^g P⁺(X + q/X)` lies on `|α|² = q` if
and only if every root of `P⁺` is real with `β² ≤ 4q`. -/
theorem rh_weilOf_iff {g : ℕ} {q : ℝ} (hq : 0 < q) {Pp : ℂ[X]} (hdeg : Pp.natDegree ≤ g)
    (hlead : Pp.coeff g ≠ 0) :
    (∀ α : ℂ, (weilOf g q Pp).eval α = 0 → normSq α = q) ↔
      ∀ β : ℂ, Pp.eval β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * q := by
  rw [← rh_relative_iff hq (fun β ↦ Pp.eval β)]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro h α hα0 hα
    exact h α (by rw [weilOf_eval hdeg hα0, hα, mul_zero])
  · intro h α hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [weilOf_eval_zero] at hα
      exact mul_ne_zero hlead (pow_ne_zero _ hq') hα
    rw [weilOf_eval hdeg hα0] at hα
    exact h α hα0 ((mul_eq_zero.mp hα).resolve_left (pow_ne_zero _ hα0))

/-- Genus two: `weilOf 2 p (Y² − s₁Y + (s₂ − 2p))` is `X⁴ − s₁X³ + s₂X² − p s₁X + p²`. -/
theorem weilOf_two (p s₁ s₂ : ℝ) (α : ℂ) :
    (weilOf 2 p (X ^ 2 - C (s₁ : ℂ) * X + C ((s₂ : ℂ) - 2 * p))).eval α = weil2 p s₁ s₂ α := by
  simp [weilOf, Finset.sum_range_succ, weil2, coeff_X, coeff_C]
  ring

/-! ### Cohen's local factor over `K⁺` -/

/-- **The local factor of Cohen's function at `𝔩^a ∥ 𝔣` is a sum over orders.**
`σ₁(𝔩^a) − χσ₁(𝔩^{a−1}) = 1 + Σ_{j=1}^{a} N^j(1 − χ/N)`, where the `j`-th term is the weight
`[Ô_K^× : Ô^×]` of the order `O_{K⁺} + 𝔩^j O_K` and `N = N𝔩`. -/
theorem cohen_local_orders (N χ : ℂ) (a : ℕ) :
    Siegel.sigP N (a + 1) - χ * Siegel.sigP N a =
      1 + ∑ j ∈ Finset.range a, (N ^ (j + 1) - χ * N ^ j) := by
  induction a with
  | zero => simp [Siegel.sigP]
  | succ a ih =>
    simp only [Siegel.sigP] at ih ⊢
    rw [Finset.sum_range_succ (fun i ↦ N ^ i) (a + 1), Finset.sum_range_succ (fun i ↦ N ^ i) a,
      Finset.sum_range_succ (fun j ↦ N ^ (j + 1) - χ * N ^ j) a]
    rw [Finset.sum_range_succ (fun i ↦ N ^ i) a] at ih
    linear_combination ih

/-- **Cohen over `K⁺` is Cohen over `ℚ` at the norm.** The genus-one Cohen factor of S65 at
`k = 2`, evaluated with `p` replaced by `N = N𝔩` (any natural number), is the order sum
`1 + Σ_{j=1}^{a} N^j(1 − χ/N)`. -/
theorem cohen_kplus_local (N : ℕ) (χ : ℂ) (x : ℂ) (hx : (N : ℂ) ^ 2 * x = 1) (a : ℕ) :
    (N : ℂ) ^ a * (Siegel.kaufG N χ a).eval x =
      1 + ∑ j ∈ Finset.range a, ((N : ℂ) ^ (j + 1) - χ * (N : ℂ) ^ j) := by
  have := Siegel.cohen_G (p := N) χ 0 x (by simpa using hx) a
  simp only [mul_zero, zero_add, pow_one, pow_zero, mul_one] at this
  rw [this, cohen_local_orders]

end TauTrack.Hub
