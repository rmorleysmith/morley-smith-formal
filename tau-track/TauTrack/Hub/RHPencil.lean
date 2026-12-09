module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import TauTrack.Hub.FrobeniusPencil

/-!
# Hub: the Riemann hypothesis for a Weil polynomial is the positivity of its Frobenius pencil

Let `q > 0` and let `R` be a finite multiset of non-zero complex numbers, the roots of a characteristic
polynomial of Frobenius. Write `σ(z) = q / z̄` for the **inversion in the circle `|z| = √q`**. The
functional equation and the reality of the coefficients make `R` stable under `z ↦ q/z` and under
`z ↦ z̄`, so `R` is stable under `σ` (`hR`).

The **Frobenius pencil** of `R` is the Hermitian form on polynomials (`pencilForm`)

  `H(f) = Σ_{α ∈ R} f(α) · conj f(σα)`.

In the basis `1, X, X², …` its matrix is `M_ij = Σ_α α^i (q/α)^j = Tr(π^i (q/π)^j)`
(`pencilForm_eq_sum`, `pencilMat`). For a genus-`g` curve, `½M` on `i, j < 2g` is the Siegel index `T_C`
of `docs/CENTRAL-OBJECT.md` G5. For `g = 1` it is `(1, a, q)`.

**Theorem** (`rh_iff_pencil_nonneg`). `H(f)` has non-negative real part for every `f` of degree below
`#R` **if and only if** every root lies on the circle: `|α|² = q` for all `α ∈ R`.

* `⇐`: on the circle `σα = α`, so `H(f) = Σ |f(α)|²`.
* `⇒`: if `α` is off the circle, then `σα ≠ α` is another root. Interpolate `f = 1` at `α`, `f = −1` at
  `σα` and `f = 0` at the other roots (Lagrange, degree below the number of distinct roots). Then
  `H(f) = −(mult α + mult σα) < 0`.

So the Riemann hypothesis for a curve over `𝔽_q` is exactly **"the higher Frobenius pencil is a Siegel
index"**, meaning a positive semi-definite form, which is the condition for it to index a Fourier
coefficient. In genus one (`rh_genus_one_iff`, `frobenius_rh`) the pencil is `T_E = (1, a, q)`, and
TauCeti's Hasse bound gives `|α|² = q` for both Frobenius eigenvalues. In genus two
(`rh_genus_two_iff`) the pencil over `K⁺ = ℚ(π + p/π)` is a genus-one index `(1, β, p)`, and RH is
Hasse's bound for it at both real places of `K⁺`.

Credits: the theorem for curves is Weil's (1948), and the positivity of the Rosati form is his route. The
equivalence "RH ⇔ positivity of a quadratic form" is the shape of Weil's explicit-formula criterion for
`ζ` (1952). What is ours: the form written as a Siegel index (a Gram matrix of powers of Frobenius), the
circle inversion `σ` as the symmetry, and the elementary proof of the converse by one interpolating
polynomial.
-/

@[expose] public section

open Polynomial Complex

namespace TauTrack.Hub

/-- Inversion in the circle `|z| = √q`: `σ(z) = q / z̄`. -/
noncomputable def circInv (q : ℝ) (z : ℂ) : ℂ := (q : ℂ) / (starRingEnd ℂ z)

theorem circInv_circInv {q : ℝ} (hq : q ≠ 0) {z : ℂ} (hz : z ≠ 0) : circInv q (circInv q z) = z := by
  have hz' : starRingEnd ℂ z ≠ 0 := by simpa using hz
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simp only [circInv, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
  field_simp

/-- `σ` fixes exactly the circle `|z|² = q`. -/
theorem circInv_eq_self_iff {q : ℝ} {z : ℂ} (hz : z ≠ 0) : circInv q z = z ↔ normSq z = q := by
  have hz' : starRingEnd ℂ z ≠ 0 := by simpa using hz
  rw [circInv, div_eq_iff hz', mul_conj]
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; rw [h]

/-- The Frobenius pencil: `H(f) = Σ_{α ∈ R} f(α) conj f(σα)`. -/
noncomputable def pencilForm (q : ℝ) (R : Multiset ℂ) (f : ℂ[X]) : ℂ :=
  (R.map fun α ↦ f.eval α * starRingEnd ℂ (f.eval (circInv q α))).sum

/-- Its matrix in the monomial basis: `M_ij = Σ_α α^i conj(σα)^j = Σ_α α^i (q/α)^j`. -/
noncomputable def pencilMat (q : ℝ) (R : Multiset ℂ) (i j : ℕ) : ℂ :=
  (R.map fun α ↦ α ^ i * starRingEnd ℂ (circInv q α) ^ j).sum

theorem conj_circInv (q : ℝ) (z : ℂ) : starRingEnd ℂ (circInv q z) = (q : ℂ) / z := by
  simp [circInv]

/-- **The pencil in coordinates**: `H(Σ cᵢXⁱ) = Σ_{i,j} cᵢ c̄ⱼ M_ij`. -/
theorem pencilForm_eq_sum (q : ℝ) (R : Multiset ℂ) (n : ℕ) (c : ℕ → ℂ) :
    pencilForm q R (∑ i ∈ Finset.range n, C (c i) * X ^ i) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        c i * starRingEnd ℂ (c j) * pencilMat q R i j := by
  induction R using Multiset.induction_on with
  | empty => simp [pencilForm, pencilMat]
  | cons a R ih =>
    have e1 : pencilForm q (a ::ₘ R) (∑ i ∈ Finset.range n, C (c i) * X ^ i) =
        pencilForm q {a} (∑ i ∈ Finset.range n, C (c i) * X ^ i) +
          pencilForm q R (∑ i ∈ Finset.range n, C (c i) * X ^ i) := by
      simp [pencilForm]
    have e2 : ∀ i j, pencilMat q (a ::ₘ R) i j = pencilMat q {a} i j + pencilMat q R i j := by
      intro i j; simp [pencilMat]
    rw [e1, ih]
    simp only [e2, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [pencilForm, pencilMat, Multiset.map_singleton, Multiset.sum_singleton, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **The Riemann hypothesis for `R` is the positivity of its Frobenius pencil.** -/
theorem rh_iff_pencil_nonneg {q : ℝ} (hq : 0 < q) (R : Multiset ℂ) (h0 : (0 : ℂ) ∉ R)
    (hR : ∀ α ∈ R, circInv q α ∈ R) :
    (∀ f : ℂ[X], f.degree < R.card → 0 ≤ (pencilForm q R f).re) ↔ ∀ α ∈ R, normSq α = q := by
  classical
  constructor
  · intro hpos α hα
    by_contra hne
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
    set β := circInv q α with hβ
    have hβR : β ∈ R := hR α hα
    have hβα : β ≠ α := fun h ↦ hne ((circInv_eq_self_iff hα0).mp h)
    have hββ : circInv q β = α := circInv_circInv hq.ne' hα0
    set s := R.toFinset
    let r : ℂ → ℂ := fun z ↦ if z = α then 1 else if z = β then -1 else 0
    set f := Lagrange.interpolate s id r
    have hinj : Set.InjOn (id : ℂ → ℂ) s := Set.injOn_id _
    have hf : ∀ z ∈ R, f.eval z = r z := fun z hz ↦
      Lagrange.eval_interpolate_at_node (v := id) r hinj (Multiset.mem_toFinset.mpr hz)
    have hdeg : f.degree < R.card := by
      calc f.degree < s.card := Lagrange.degree_interpolate_lt r hinj
        _ ≤ R.card := by exact_mod_cast Multiset.toFinset_card_le R
    have hneg : (pencilForm q R f).re < 0 := by
      have e : pencilForm q R f = ∑ z ∈ s, R.count z • (f.eval z * starRingEnd ℂ (f.eval (circInv q z))) := by
        rw [pencilForm, Finset.sum_multiset_map_count]
      have term : ∀ z ∈ s, (f.eval z * starRingEnd ℂ (f.eval (circInv q z))) =
          if z = α ∨ z = β then -1 else 0 := by
        intro z hz
        have hzR : z ∈ R := Multiset.mem_toFinset.mp hz
        have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hzR)
        rw [hf z hzR, hf _ (hR z hzR)]
        by_cases hza : z = α
        · subst hza; simp [r, hβα, ← hβ]
        · by_cases hzb : z = β
          · subst hzb; simp [r, hββ, hβα]
          · simp [r, hza, hzb]
      rw [e, Finset.sum_congr rfl fun z hz ↦ by rw [term z hz], Complex.re_sum]
      have hαs : α ∈ s := Multiset.mem_toFinset.mpr hα
      have hlt : ∑ z ∈ s, (R.count z • (if z = α ∨ z = β then (-1 : ℂ) else 0)).re ≤
          (R.count α • (-1 : ℂ)).re := by
        rw [← Finset.add_sum_erase s _ hαs]
        simp only [true_or, ↓reduceIte]
        have : ∀ z ∈ s.erase α, (R.count z • (if z = α ∨ z = β then (-1 : ℂ) else 0)).re ≤ 0 := by
          intro z _
          split_ifs <;> simp
        linarith [Finset.sum_nonpos this]
      have hc : 0 < R.count α := Multiset.count_pos.mpr hα
      have : (R.count α • (-1 : ℂ)).re < 0 := by
        simp only [nsmul_eq_mul, mul_neg, mul_one, neg_re, natCast_re, Left.neg_neg_iff]
        exact_mod_cast hc
      linarith
    exact absurd (hpos f hdeg) (not_le.mpr hneg)
  · intro hrh f _
    have : pencilForm q R f = ((R.map fun α ↦ (normSq (f.eval α) : ℂ)).sum) := by
      rw [pencilForm]
      congr 1
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
      rw [(circInv_eq_self_iff hα0).mpr (hrh α hα), mul_conj]
    have e : (R.map fun α ↦ (normSq (f.eval α) : ℂ)).sum =
        (((R.map fun α ↦ normSq (f.eval α)).sum : ℝ) : ℂ) := by
      have := map_multiset_sum Complex.ofRealHom (R.map fun α ↦ normSq (f.eval α))
      rw [Multiset.map_map] at this
      exact this.symm
    rw [this, e, Complex.ofReal_re]
    exact Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
      exact normSq_nonneg _

/-! ### Genus one: Hasse's bound is the Riemann hypothesis for `E` -/

/-- **Genus one.** For real `a` and `q`, `a² ≤ 4q` (the index `(1, a, q)` is positive) if and only
if every complex root of `X² − aX + q` has `|α|² = q`. -/
theorem rh_genus_one_iff {a q : ℝ} :
    a ^ 2 ≤ 4 * q ↔ ∀ α : ℂ, α ^ 2 - a * α + q = 0 → normSq α = q := by
  constructor
  · intro h α hα
    have hc : (starRingEnd ℂ α) ^ 2 - a * starRingEnd ℂ α + q = 0 := by
      have := congrArg (starRingEnd ℂ) hα
      simpa using this
    by_cases hr : α = starRingEnd ℂ α
    · -- a real root: then the discriminant vanishes and `α = a/2`
      have him : α.im = 0 := by
        have := congrArg Complex.im hr; simp at this; linarith
      have hre := congrArg Complex.re hα
      simp [pow_two, him] at hre
      have hsq : (α.re - a / 2) ^ 2 = (a ^ 2 - 4 * q) / 4 := by nlinarith
      have h0 : α.re = a / 2 := by nlinarith [sq_nonneg (α.re - a / 2)]
      rw [normSq_apply, him, h0]
      nlinarith [hsq, h0]
    · -- conjugate roots: `α + ᾱ = a`, so `αᾱ = q`
      have hsum : α + starRingEnd ℂ α = a := by
        have : (α - starRingEnd ℂ α) * (α + starRingEnd ℂ α - a) = 0 := by
          linear_combination hα - hc
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (sub_eq_zero.mp h1) hr
        · linear_combination h1
      have : α * starRingEnd ℂ α = q := by linear_combination -hα + α * hsum
      rw [mul_conj] at this
      exact_mod_cast this
  · intro h
    by_contra hlt'
    have hlt := not_le.mp hlt'
    -- two real roots `(a ± √(a² − 4q))/2` with product `q`
    set d := Real.sqrt (a ^ 2 - 4 * q)
    have hd : d ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    have hd0 : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have h1 := h (((a + d) / 2 : ℝ) : ℂ) (by push_cast; linear_combination (1 / 4 : ℂ) * (by exact_mod_cast hd : ((d : ℂ)) ^ 2 = a ^ 2 - 4 * q))
    have h2 := h (((a - d) / 2 : ℝ) : ℂ) (by push_cast; linear_combination (1 / 4 : ℂ) * (by exact_mod_cast hd : ((d : ℂ)) ^ 2 = a ^ 2 - 4 * q))
    rw [normSq_ofReal] at h1 h2
    nlinarith [h1, h2, hd, hd0]

/-- **TauCeti's Hasse bound is the Riemann hypothesis for `E`**: both Frobenius eigenvalues of an
elliptic curve over `𝔽_q` lie on `|α|² = q`. -/
theorem frobenius_rh {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) (α : ℂ)
    (hα : α ^ 2 - (W.frobeniusTrace : ℂ) * α + (Nat.card F : ℂ) = 0) :
    normSq α = (Nat.card F : ℝ) := by
  refine (rh_genus_one_iff (a := (W.frobeniusTrace : ℝ))).mp ?_ α (by exact_mod_cast hα)
  exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card

/-! ### Genus two: the pencil over `K⁺` is a genus-one pencil

For `P(X) = X⁴ − s₁X³ + s₂X² − p s₁X + p²`, put `β = π + p/π`. Then `P(α) = α²·P⁺(α + p/α)` with
`P⁺(Y) = Y² − s₁Y + (s₂ − 2p)` (`weil2_eq`), and `π` is a root of `X² − βX + p` over `K⁺ = ℚ(β)`. So
the genus-two Frobenius pencil is the genus-one index `(1, β, p)` over the real quadratic field `K⁺`,
and RH for the curve is Hasse's bound at both real places of `K⁺` (`rh_genus_two_iff`). The count of
curves with a given `P` follows the same reading: it is a genus-one class number over `K⁺`
(`scripts/numerics/genus_two_count.py`, C3; `docs/CENTRAL-OBJECT.md` G7). -/

/-- The genus-two Weil polynomial `X⁴ − s₁X³ + s₂X² − p s₁X + p²` at `α`. -/
def weil2 (p s₁ s₂ : ℝ) (α : ℂ) : ℂ :=
  α ^ 4 - s₁ * α ^ 3 + s₂ * α ^ 2 - p * s₁ * α + p ^ 2

/-- The real Weil polynomial `Y² − s₁Y + (s₂ − 2p)` of `β = π + p/π`. -/
def weil2Plus (p s₁ s₂ : ℝ) (β : ℂ) : ℂ := β ^ 2 - s₁ * β + (s₂ - 2 * p)

theorem weil2_eq (p s₁ s₂ : ℝ) {α : ℂ} (hα : α ≠ 0) :
    weil2 p s₁ s₂ α = α ^ 2 * weil2Plus p s₁ s₂ (α + p / α) := by
  unfold weil2 weil2Plus
  field_simp
  ring

/-- **Genus two is genus one over `K⁺`.** All roots of the Weil polynomial lie on `|α|² = p` if and
only if every root `β` of `Y² − s₁Y + (s₂ − 2p)` is real with `β² ≤ 4p`: the relative index
`(1, β, p)` over `K⁺ = ℚ(β)` is positive at both real places. -/
theorem rh_genus_two_iff {p : ℝ} (hp : 0 < p) (s₁ s₂ : ℝ) :
    (∀ α : ℂ, weil2 p s₁ s₂ α = 0 → normSq α = p) ↔
      ∀ β : ℂ, weil2Plus p s₁ s₂ β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * p := by
  constructor
  · intro h β hβ
    -- a root `α` of `X² − βX + p`
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * p) two_pos
    set α := (β + δ) / 2 with hαdef
    have hquad : α ^ 2 - β * α + p = 0 := by
      rw [hαdef]; linear_combination (1 / 4 : ℂ) * hδ
    have hα0 : α ≠ 0 := by
      rintro h0; rw [h0] at hquad; simp at hquad; exact hp.ne' hquad
    have hsum : α + p / α = β := by
      field_simp; linear_combination hquad
    have hroot : weil2 p s₁ s₂ α = 0 := by
      rw [weil2_eq p s₁ s₂ hα0, hsum, hβ, mul_zero]
    have hn := h α hroot
    have hconj : (p : ℂ) / α = starRingEnd ℂ α := by
      rw [div_eq_iff hα0, mul_comm, mul_conj, hn]
    rw [hconj] at hsum
    rw [← hsum, add_conj]
    refine ⟨by simp, ?_⟩
    simp only [ofReal_re]
    have : α.re ^ 2 ≤ normSq α := by rw [normSq_apply]; nlinarith [sq_nonneg α.im]
    nlinarith
  · intro h α hα
    have hα0 : α ≠ 0 := by
      rintro rfl; simp [weil2] at hα; exact hp.ne' hα
    set β := α + p / α
    have hβ : weil2Plus p s₁ s₂ β = 0 := by
      rw [weil2_eq p s₁ s₂ hα0] at hα
      exact (mul_eq_zero.mp hα).resolve_left (pow_ne_zero _ hα0)
    obtain ⟨him, hle⟩ := h β hβ
    have hβr : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hquad : α ^ 2 - (β.re : ℂ) * α + p = 0 := by
      rw [← hβr]; simp only [β]; field_simp; ring
    exact (rh_genus_one_iff (a := β.re) (q := p)).mp hle α hquad

end TauTrack.Hub
