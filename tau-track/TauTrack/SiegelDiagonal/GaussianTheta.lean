module

public import TauTrack.HeckeCharacters.GaussPsiSquared
public import TauTrack.Siegel.ThetaFourier
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The degree-two theta series of the Gaussian integers counts divisors

For integers `a, b, c` let

`pairSet a b c = {(α, β) ∈ ℤ[i]² : Nα = a, Re(αβ̄) = b, Nβ = c}`.

Its size is the coefficient at `T = (a b; b c)` of the degree-two Siegel theta series of `ℤ[i]`
(`repNumber_gaussLat`: our `Siegel.repNumber` of the lattice `gaussLat ⊂ ℂ`). Put `γ = αβ̄`. Then
`Nγ = ac`, `Re γ = b` and `β = conj(γ/α)`:

* `bijOn_pairDiv`: for `a > 0`, `(α, β) ↦ (α, αβ̄)` is a bijection from `pairSet a b c` onto
  `divSet a b c = {(α, γ) : Nα = a, Re γ = b, Nγ = ac, α ∣ γ}`.
* `divSet_eq_empty`: if `ac − b²` is not a square, there are none.
* `ncard_pairSet`: **if `ac − b² = d²` with `d > 0` then
  `r(T) = #{α : Nα = a, α ∣ b + di} + #{α : Nα = a, α ∣ b − di}`**;
  `ncard_pairSet_of_eq`: if `ac = b²`, `r(T) = #{α : Nα = a, α ∣ b}`.
* `ncard_pairSet_zero`: Siegel's `Φ`: `r(0 0; 0 c) = #{β : Nβ = c}`, the degree-one coefficient.

This is the identity asserted numerically in `scripts/numerics/s42_evidence.py` (part A) and
`scripts/numerics/siegel_tower_gauss.py` (part A).

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex GaussianInt
open scoped RealInnerProductSpace

local notation "ℤ[i]" => GaussianInt

namespace TauTrack.SiegelDiagonal

open TauTrack.HeckeCharacters

/-! ## Norm and real part -/

theorem gaussInt_norm_eq (α : ℤ[i]) : α.norm = α.re ^ 2 + α.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

theorem re_mul_star (α β : ℤ[i]) : (α * star β).re = α.re * β.re + α.im * β.im := by
  rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  ring

/-- The set of Gaussian integers of norm `a` is finite. -/
theorem finite_norm_eq (a : ℤ) : {α : ℤ[i] | α.norm = a}.Finite := by
  refine (((Set.finite_Icc (-a) a).prod (Set.finite_Icc (-a) a)).image
    fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : ℤ[i])).subset fun α hα ↦ ?_
  have h : α.re ^ 2 + α.im ^ 2 = a := by
    rw [← gaussInt_norm_eq]
    exact hα
  have h1 := Int.le_self_sq α.re
  have h2 := Int.le_self_sq (-α.re)
  have h3 := Int.le_self_sq α.im
  have h4 := Int.le_self_sq (-α.im)
  have hre2 : 0 ≤ α.im ^ 2 := sq_nonneg _
  have him2 : 0 ≤ α.re ^ 2 := sq_nonneg _
  refine ⟨(α.re, α.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> nlinarith

/-! ## The bijection `(α, β) ↦ (α, αβ̄)` -/

/-- Pairs with Gram matrix `(a b; b c)`. -/
def pairSet (a b c : ℤ) : Set (ℤ[i] × ℤ[i]) :=
  {p | p.1.norm = a ∧ (p.1 * star p.2).re = b ∧ p.2.norm = c}

/-- Pairs `(α, γ)` with `Nα = a`, `Re γ = b`, `Nγ = ac` and `α ∣ γ`. -/
def divSet (a b c : ℤ) : Set (ℤ[i] × ℤ[i]) :=
  {q | q.1.norm = a ∧ q.2.re = b ∧ q.2.norm = a * c ∧ q.1 ∣ q.2}

/-- `(α, β) ↦ (α, αβ̄)`. -/
def pairDiv (p : ℤ[i] × ℤ[i]) : ℤ[i] × ℤ[i] := (p.1, p.1 * star p.2)

theorem ne_zero_of_norm_pos {α : ℤ[i]} {a : ℤ} (ha : 0 < a) (h : α.norm = a) : α ≠ 0 := by
  intro h0
  rw [h0, Zsqrtd.norm_zero] at h
  omega

/-- **The bijection** behind the degree-two identity. -/
theorem bijOn_pairDiv {a b c : ℤ} (ha : 0 < a) :
    Set.BijOn pairDiv (pairSet a b c) (divSet a b c) := by
  refine ⟨fun p ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_, dvd_mul_right _ _⟩, ?_, ?_⟩
  · change (p.1 * star p.2).norm = a * c
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, h1, h3]
  · intro p hp q hq hpq
    have h1 : (pairDiv p).1 = (pairDiv q).1 := congrArg Prod.fst hpq
    have h2 : (pairDiv p).2 = (pairDiv q).2 := congrArg Prod.snd hpq
    change p.1 = q.1 at h1
    change p.1 * star p.2 = q.1 * star q.2 at h2
    rw [h1] at h2
    have hq0 := ne_zero_of_norm_pos ha hq.1
    have h3 : star p.2 = star q.2 := mul_left_cancel₀ hq0 h2
    exact Prod.ext h1 (star_injective h3)
  · rintro ⟨α, γ⟩ ⟨h1, h2, h3, ⟨κ, hκγ⟩⟩
    obtain rfl : γ = α * κ := hκγ
    change α.norm = a at h1
    change (α * κ).re = b at h2
    change (α * κ).norm = a * c at h3
    have hα := ne_zero_of_norm_pos ha h1
    have hκ : κ.norm = c := by
      rw [Zsqrtd.norm_mul, h1] at h3
      exact mul_left_cancel₀ ha.ne' h3
    refine ⟨(α, star κ), ⟨h1, ?_, ?_⟩, ?_⟩
    · change (α * star (star κ)).re = b
      rw [star_star]
      exact h2
    · change (star κ).norm = c
      rw [Zsqrtd.norm_conj, hκ]
    · change (α, α * star (star κ)) = (α, α * κ)
      rw [star_star]

/-! ## The two candidates for `γ` -/

theorem mem_gamma_iff {b d : ℤ} (γ : ℤ[i]) (ac : ℤ) (hd : ac - b ^ 2 = d ^ 2) :
    (γ.re = b ∧ γ.norm = ac) ↔ (γ = ⟨b, d⟩ ∨ γ = ⟨b, -d⟩) := by
  constructor
  · rintro ⟨hre, hn⟩
    rw [gaussInt_norm_eq, hre] at hn
    have him : γ.im ^ 2 = d ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
    · exact Or.inl (Zsqrtd.ext hre h)
    · exact Or.inr (Zsqrtd.ext hre h)
  · rintro (rfl | rfl)
    · refine ⟨rfl, ?_⟩
      rw [gaussInt_norm_eq]
      change b ^ 2 + d ^ 2 = ac
      linarith
    · refine ⟨rfl, ?_⟩
      rw [gaussInt_norm_eq]
      change b ^ 2 + (-d) ^ 2 = ac
      linarith

/-- **No pairs unless `ac − b²` is a square.** -/
theorem divSet_eq_empty {a b c : ℤ} (hns : ∀ d : ℤ, a * c - b ^ 2 ≠ d ^ 2) :
    divSet a b c = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q ⟨_, h2, h3, _⟩ ↦ hns q.2.im ?_
  rw [gaussInt_norm_eq, h2] at h3
  linarith

theorem pairSet_eq_empty {a b c : ℤ} (ha : 0 < a) (hns : ∀ d : ℤ, a * c - b ^ 2 ≠ d ^ 2) :
    pairSet a b c = ∅ := by
  have h := (bijOn_pairDiv (b := b) (c := c) ha).image_eq
  rw [divSet_eq_empty hns, Set.image_eq_empty] at h
  exact h

/-- Divisors of norm `a` of a fixed `γ`. -/
def divisorsOfNorm (a : ℤ) (γ : ℤ[i]) : Set ℤ[i] := {α | α.norm = a ∧ α ∣ γ}

theorem finite_divisorsOfNorm (a : ℤ) (γ : ℤ[i]) : (divisorsOfNorm a γ).Finite :=
  (finite_norm_eq a).subset fun _ h ↦ h.1

theorem divSet_eq_union {a b c d : ℤ} (hd : a * c - b ^ 2 = d ^ 2) :
    divSet a b c = (fun α ↦ (α, (⟨b, d⟩ : ℤ[i]))) '' divisorsOfNorm a ⟨b, d⟩ ∪
      (fun α ↦ (α, (⟨b, -d⟩ : ℤ[i]))) '' divisorsOfNorm a ⟨b, -d⟩ := by
  ext ⟨α, γ⟩
  simp only [divSet, divisorsOfNorm, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases (mem_gamma_iff γ (a * c) hd).mp ⟨h2, h3⟩ with rfl | rfl
    · exact Or.inl ⟨α, ⟨h1, h4⟩, rfl, rfl⟩
    · exact Or.inr ⟨α, ⟨h1, h4⟩, rfl, rfl⟩
  · rintro (⟨α', ⟨h1, h4⟩, rfl, rfl⟩ | ⟨α', ⟨h1, h4⟩, rfl, rfl⟩)
    · have h := (mem_gamma_iff (⟨b, d⟩ : ℤ[i]) (a * c) hd).mpr (Or.inl rfl)
      exact ⟨h1, h.1, h.2, h4⟩
    · have h := (mem_gamma_iff (⟨b, -d⟩ : ℤ[i]) (a * c) hd).mpr (Or.inr rfl)
      exact ⟨h1, h.1, h.2, h4⟩

theorem ncard_pairSet_eq_divSet {a b c : ℤ} (ha : 0 < a) :
    (pairSet a b c).ncard = (divSet a b c).ncard := by
  have h := bijOn_pairDiv (b := b) (c := c) ha
  rw [← h.image_eq, h.injOn.ncard_image]

/-- **The degree-two identity for `ℤ[i]`**: if `ac − b² = d²` with `d > 0`, the number of pairs
with Gram matrix `(a b; b c)` is `#{α : Nα = a, α ∣ b + di} + #{α : Nα = a, α ∣ b − di}`. -/
theorem ncard_pairSet {a b c d : ℤ} (ha : 0 < a) (hd0 : 0 < d) (hd : a * c - b ^ 2 = d ^ 2) :
    (pairSet a b c).ncard =
      (divisorsOfNorm a ⟨b, d⟩).ncard + (divisorsOfNorm a ⟨b, -d⟩).ncard := by
  have hinj (γ : ℤ[i]) : Function.Injective fun α : ℤ[i] ↦ (α, γ) :=
    fun _ _ h ↦ congrArg Prod.fst h
  have hdisj : Disjoint ((fun α ↦ (α, (⟨b, d⟩ : ℤ[i]))) '' divisorsOfNorm a ⟨b, d⟩)
      ((fun α ↦ (α, (⟨b, -d⟩ : ℤ[i]))) '' divisorsOfNorm a ⟨b, -d⟩) := by
    rw [Set.disjoint_left]
    rintro _ ⟨α, _, rfl⟩ ⟨α', _, h⟩
    have h2 : (⟨b, -d⟩ : ℤ[i]) = ⟨b, d⟩ := congrArg Prod.snd h
    have h3 : -d = d := congrArg Zsqrtd.im h2
    omega
  rw [ncard_pairSet_eq_divSet ha, divSet_eq_union hd,
    Set.ncard_union_eq hdisj ((finite_divisorsOfNorm a _).image _)
      ((finite_divisorsOfNorm a _).image _),
    Set.ncard_image_of_injective _ (hinj _), Set.ncard_image_of_injective _ (hinj _)]

/-- The degenerate case `ac = b²`: one candidate `γ = b`. -/
theorem ncard_pairSet_of_eq {a b c : ℤ} (ha : 0 < a) (hd : a * c - b ^ 2 = 0 ^ 2) :
    (pairSet a b c).ncard = (divisorsOfNorm a ⟨b, 0⟩).ncard := by
  rw [ncard_pairSet_eq_divSet ha, divSet_eq_union hd, neg_zero, Set.union_self,
    Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h]

/-! ## Siegel's `Φ`: the case `a = 0` -/

/-- With `a = b = 0` the pairs are `(0, β)`, `Nβ = c`. -/
theorem pairSet_zero (c : ℤ) : pairSet 0 0 c = (fun β ↦ ((0 : ℤ[i]), β)) '' {β | β.norm = c} := by
  ext ⟨α, β⟩
  simp only [pairSet, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, GaussianInt.norm_eq_zero]
  constructor
  · rintro ⟨rfl, _, h⟩
    exact ⟨β, h, rfl, rfl⟩
  · rintro ⟨β', h, rfl, rfl⟩
    refine ⟨rfl, ?_, h⟩
    rw [zero_mul]
    rfl

/-- **`Φ` returns degree one**: `r_2(0 0; 0 c) = r_1(c) = #{β : Nβ = c}`. -/
theorem ncard_pairSet_zero (c : ℤ) : (pairSet 0 0 c).ncard = {β : ℤ[i] | β.norm = c}.ncard := by
  rw [pairSet_zero, Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h]

/-! ## The coefficient of the Siegel theta series -/

theorem coe_gaussIntEquiv (g : ℤ[i]) : ((gaussIntEquiv g : gaussLat) : ℂ) = (g : ℂ) := rfl

theorem inner_gaussInt (g h : ℤ[i]) :
    ⟪(g : ℂ), (h : ℂ)⟫ = (((g * star h).re : ℤ) : ℝ) := by
  have hs : (h * star g).re = (g * star h).re := by
    rw [re_mul_star, re_mul_star]
    ring
  rw [Complex.inner, ← toComplex_star, ← toComplex_mul, ← GaussianInt.intCast_re, hs]

/-- **`r_2(a b; b c)` of the lattice `ℤ[i] ⊂ ℂ` is the size of `pairSet a b c`**: the Fourier
coefficient of the degree-two Siegel theta series (`Siegel.repNumber`). -/
theorem repNumber_gaussLat (a b c : ℤ) :
    Siegel.repNumber gaussLat !![(a : ℝ), b; b, c] = (pairSet a b c).ncard := by
  let e : (Fin 2 → gaussLat) ≃ ℤ[i] × ℤ[i] :=
    (finTwoArrowEquiv gaussLat).trans (Equiv.prodCongr gaussIntEquiv.symm gaussIntEquiv.symm)
  have key : ∀ x : Fin 2 → gaussLat,
      Siegel.gramL x = !![(a : ℝ), b; b, c] ↔ e x ∈ pairSet a b c := by
    intro x
    obtain ⟨g, hg⟩ : ∃ g, gaussIntEquiv g = x 0 := gaussIntEquiv.surjective _
    obtain ⟨h, hh⟩ : ∃ h, gaussIntEquiv h = x 1 := gaussIntEquiv.surjective _
    have hex : e x = (g, h) := by
      change (gaussIntEquiv.symm (x 0), gaussIntEquiv.symm (x 1)) = (g, h)
      rw [← hg, ← hh, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hnorm (k : ℤ[i]) : (k * star k).re = k.norm := by
      rw [re_mul_star, gaussInt_norm_eq]
      ring
    have hsymm : (h * star g).re = (g * star h).re := by
      rw [re_mul_star, re_mul_star]
      ring
    rw [hex, ← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Siegel.gramL_apply, ← hg, ← hh, coe_gaussIntEquiv, inner_gaussInt, hnorm, hsymm,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_inj, pairSet,
      Set.mem_ofPred_eq]
    tauto
  rw [Siegel.repNumber, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.subtypeEquiv key)

end TauTrack.SiegelDiagonal
