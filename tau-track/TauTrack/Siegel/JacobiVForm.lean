module

public import TauTrack.Siegel.JacobiV
import Mathlib.Tactic

/-!
# `V_l` maps Jacobi forms of index `m` to Jacobi forms of index `m l`

* `hnf_exists`, `hnf_unique`: **Hermite normal form.** Every integral `2 × 2` matrix of
  determinant `l > 0` is `γ · (a b; 0 d)` with `γ ∈ SL(2, ℤ)`, `a > 0`, `ad = l`, `0 ≤ b < d`, and
  the triangular factor is unique.
* `exists_rep`, `repPerm`: so right multiplication by `γ ∈ SL(2, ℤ)` permutes the triangular
  representatives: `A γ = γ_A · σ(A)` with `σ` a bijection.
* `vTerm_modular`: the term of `V_l φ` at `A`, moved by `γ`, is the automorphy factor of weight `k`
  and index `m l` times the term at `σ(A)`.
* `jacobiV_modular`, `jacobiV_elliptic`, `differentiableAt_jacobiV`, `coefV_support`: the four
  conditions, and `JacobiForm.V φ l : JacobiForm k (m * l)`.

Sources for `V_l`: see `JacobiV.lean`.

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k m : ℤ}

/-! ## Hermite normal form -/

/-- **Existence of the Hermite normal form** of an integral matrix `(α β; γ δ)` of determinant
`l > 0`: it is `(p q; r s)(a b; 0 d)` with `ps − qr = 1`, `a > 0`, `ad = l`, `0 ≤ b < d`. -/
theorem hnf_exists {α β γ δ l : ℤ} (hl : 0 < l) (hdet : α * δ - β * γ = l) :
    ∃ p q r s a b d : ℤ, p * s - q * r = 1 ∧ 0 < a ∧ a * d = l ∧ 0 ≤ b ∧ b < d ∧
      α = p * a ∧ β = p * b + q * d ∧ γ = r * a ∧ δ = r * b + s * d := by
  have hg0 : Int.gcd α γ ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    rw [h.1, h.2] at hdet
    simp at hdet
    omega
  have hgpos : (0 : ℤ) < (Int.gcd α γ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
  obtain ⟨p, hp⟩ : (Int.gcd α γ : ℤ) ∣ α := Int.gcd_dvd_left α γ
  obtain ⟨r, hr⟩ : (Int.gcd α γ : ℤ) ∣ γ := Int.gcd_dvd_right α γ
  have hbez := Int.gcd_eq_gcd_ab α γ
  generalize Int.gcdA α γ = x at hbez
  generalize Int.gcdB α γ = y at hbez
  generalize (Int.gcd α γ : ℤ) = g at hgpos hp hr hbez
  have hpr : p * x + r * y = 1 := by
    have h1 : g * (p * x + r * y) = g * 1 := by
      rw [mul_one]
      linear_combination -hbez - x * hp - y * hr
    exact mul_left_cancel₀ hgpos.ne' h1
  have hgd : g * (p * δ - r * β) = l := by
    linear_combination hdet - δ * hp + β * hr
  have hdpos : 0 < p * δ - r * β := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg hgpos.le (neg_nonneg.mpr hneg)]
  refine ⟨p, -y + (x * β + y * δ) / (p * δ - r * β) * p, r,
    x + (x * β + y * δ) / (p * δ - r * β) * r, g,
    (x * β + y * δ) % (p * δ - r * β), p * δ - r * β, ?_, hgpos, hgd,
    Int.emod_nonneg _ hdpos.ne', Int.emod_lt_of_pos _ hdpos, ?_, ?_, ?_, ?_⟩
  · linear_combination hpr
  · rw [hp]; ring
  · rw [Int.emod_def]
    linear_combination (-β) * hpr
  · rw [hr]; ring
  · rw [Int.emod_def]
    linear_combination (-δ) * hpr

/-- **Uniqueness of the Hermite normal form**: if `(p q; r s)(a b; 0 d) = (a' b'; 0 d')` with
`ps − qr = 1` and both triangular matrices reduced, they are equal. -/
theorem hnf_unique {p q r s a b d a' b' d' : ℤ} (hγ : p * s - q * r = 1) (ha : 0 < a)
    (ha' : 0 < a') (hb : 0 ≤ b) (hbd : b < d) (hb' : 0 ≤ b') (hbd' : b' < d')
    (h00 : p * a = a') (h01 : p * b + q * d = b') (h10 : r * a = 0) (h11 : r * b + s * d = d') :
    a = a' ∧ b = b' ∧ d = d' := by
  have hr : r = 0 := by
    rcases mul_eq_zero.mp h10 with h | h
    · exact h
    · omega
  subst hr
  have hps : p * s = 1 := by linarith
  have hp : 0 < p := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hneg)]
  have hp1 : p = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with h | h <;> omega
  subst hp1
  have hs : s = 1 := by linarith
  subst hs
  have hd : d = d' := by linarith
  have hq : q = 0 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with h | h
    · nlinarith
    · nlinarith
  subst hq
  exact ⟨by linarith, by linarith, hd⟩

/-! ## The triangular representatives and their permutation -/

/-- The representatives `(a b; 0 d)`, `ad = l`, `0 ≤ b < d`, indexed by the pair `(d, b)`. -/
def repSet (l : ℕ) : Finset (Σ _ : ℕ, ℕ) := l.divisors.sigma fun d => Finset.range d

/-- The matrix `(l/d b; 0 d)`. -/
def repOf (l : ℕ) (x : Σ _ : ℕ, ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![((l / x.1 : ℕ) : ℤ), (x.2 : ℤ); 0, (x.1 : ℤ)]

theorem mem_repSet {l : ℕ} {x : Σ _ : ℕ, ℕ} : x ∈ repSet l ↔ (x.1 ∣ l ∧ l ≠ 0) ∧ x.2 < x.1 := by
  obtain ⟨d, b⟩ := x
  simp [repSet]

theorem jacobiV_eq_sum (k : ℤ) (l : ℕ) (φ : ℂ → ℂ → ℂ) (τ z : ℂ) :
    jacobiV k l φ τ z =
      ∑ x ∈ repSet l, vTerm k φ ((l / x.1 : ℕ) : ℤ) (x.2 : ℤ) (x.1 : ℤ) τ z := by
  rw [jacobiV, repSet, Finset.sum_sigma]

theorem repOf_cast_mul {l : ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ repSet l) :
    ((l / x.1 : ℕ) : ℤ) * (x.1 : ℤ) = l := by
  have h := (mem_repSet.mp hx).1.1
  exact_mod_cast Nat.div_mul_cancel h

theorem repOf_pos {l : ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ repSet l) :
    (0 : ℤ) < ((l / x.1 : ℕ) : ℤ) ∧ (0 : ℤ) < (x.1 : ℤ) := by
  obtain ⟨⟨hd, hl⟩, hb⟩ := mem_repSet.mp hx
  have hd0 : 0 < x.1 := by omega
  have hl0 : 0 < l := Nat.pos_of_ne_zero hl
  exact ⟨by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hl0 hd) hd0, by exact_mod_cast hd0⟩

/-- Right multiplication by a matrix of determinant one sends a representative to
`SL(2, ℤ)` times a representative. -/
theorem exists_rep {l : ℕ} (G : Matrix (Fin 2) (Fin 2) ℤ) (hG : G.det = 1)
    (x : Σ _ : ℕ, ℕ) (hx : x ∈ repSet l) :
    ∃ y : Σ _ : ℕ, ℕ, ∃ G' : Matrix (Fin 2) (Fin 2) ℤ,
      y ∈ repSet l ∧ G'.det = 1 ∧ repOf l x * G = G' * repOf l y := by
  have hl0 : 0 < l := Nat.pos_of_ne_zero (mem_repSet.mp hx).1.2
  have hdetM : (repOf l x * G).det = l := by
    rw [det_mul, hG, mul_one, repOf, det_fin_two_of, mul_zero, sub_zero, repOf_cast_mul hx]
  rw [det_fin_two] at hdetM
  obtain ⟨p, q, r, s, a, b, d, hγ, ha, had, hb, hbd, h00, h01, h10, h11⟩ :=
    hnf_exists (by exact_mod_cast hl0 : (0 : ℤ) < l) hdetM
  have hd : 0 < d := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hneg)]
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
  have han : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hprod : a.toNat * d.toNat = l := by
    have : ((a.toNat * d.toNat : ℕ) : ℤ) = (l : ℤ) := by
      push_cast
      rw [han, hdn, had]
    exact_mod_cast this
  have hdiv : l / d.toNat = a.toNat := by
    rw [← hprod, Nat.mul_div_cancel _ (by omega)]
  refine ⟨⟨d.toNat, b.toNat⟩, !![p, q; r, s], ?_, ?_, ?_⟩
  · rw [mem_repSet]
    exact ⟨⟨⟨a.toNat, by rw [← hprod, mul_comm]⟩, hl0.ne'⟩, by change b.toNat < d.toNat; omega⟩
  · rw [det_fin_two_of, hγ]
  · rw [eta_fin_two (repOf l x * G), h00, h01, h10, h11, repOf]
    simp only [hdiv, han, hbn, hdn]
    rw [mul_fin_two]
    simp

/-- A map of a finite set into itself that is injective on it leaves sums over it unchanged. -/
theorem sum_comp_of_injOn {ι M : Type*} [AddCommMonoid M] [DecidableEq ι] (s : Finset ι)
    (σ : ι → ι) (hmap : ∀ x ∈ s, σ x ∈ s) (hinj : ∀ x ∈ s, ∀ y ∈ s, σ x = σ y → x = y)
    (f : ι → M) : ∑ x ∈ s, f (σ x) = ∑ x ∈ s, f x := by
  have himg : s.image σ = s := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmap) ?_
    rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

/-- Two representatives in the same left coset of `SL(2, ℤ)` are equal. -/
theorem rep_eq_of_mul {l : ℕ} {x y : Σ _ : ℕ, ℕ} (hx : x ∈ repSet l) (hy : y ∈ repSet l)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = 1) (h : N * repOf l x = repOf l y) : x = y := by
  rw [det_fin_two] at hN
  have e00 : N 0 0 * ((l / x.1 : ℕ) : ℤ) = ((l / y.1 : ℕ) : ℤ) := by
    have := congrFun (congrFun h 0) 0
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e01 : N 0 0 * (x.2 : ℤ) + N 0 1 * (x.1 : ℤ) = (y.2 : ℤ) := by
    have := congrFun (congrFun h 0) 1
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e10 : N 1 0 * ((l / x.1 : ℕ) : ℤ) = 0 := by
    have := congrFun (congrFun h 1) 0
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e11 : N 1 0 * (x.2 : ℤ) + N 1 1 * (x.1 : ℤ) = (y.1 : ℤ) := by
    have := congrFun (congrFun h 1) 1
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  obtain ⟨hax, hdx⟩ := repOf_pos hx
  obtain ⟨hay, hdy⟩ := repOf_pos hy
  have hbx := (mem_repSet.mp hx).2
  have hby := (mem_repSet.mp hy).2
  obtain ⟨-, hb, hd⟩ := hnf_unique hN hax hay (Int.natCast_nonneg x.2)
    (by exact_mod_cast hbx : (x.2 : ℤ) < (x.1 : ℤ)) (Int.natCast_nonneg y.2)
    (by exact_mod_cast hby : (y.2 : ℤ) < (y.1 : ℤ)) e00 e01 e10 e11
  obtain ⟨d, b⟩ := x
  obtain ⟨d', b'⟩ := y
  simp only at hb hd
  have hb' : b = b' := by exact_mod_cast hb
  have hd' : d = d' := by exact_mod_cast hd
  subst hb' hd'
  rfl

/-! ## The modular law -/

theorem aux_point {a b d d' N D : ℂ} (hd : d ≠ 0) (hd' : d' ≠ 0) (hD : D ≠ 0) :
    (a * (N / D) + b) / d = ((a * N + b * D) / d') / (d * D / d') := by
  field_simp

theorem aux_exponent {a d a' d' r r' z D : ℂ} (hd : d ≠ 0) (hD : D ≠ 0)
    (el : a * d = a' * d') (e10 : d * r = r' * a') :
    r' * (a' * z) ^ 2 / (d * D / d') = a * d * (r * z ^ 2 / D) := by
  rw [div_div_eq_mul_div, div_eq_iff (mul_ne_zero hd hD)]
  have h1 : r * z ^ 2 / D * D = r * z ^ 2 := div_mul_cancel₀ _ hD
  linear_combination (-(a * d ^ 2)) * h1 - (z ^ 2 * a' * d') * e10 - (z ^ 2 * d * r) * el

theorem den_ne_zero_of_det {p q r s : ℤ} (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    (r : ℂ) * τ + s ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hr : r = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  subst hr
  simp only [Int.cast_zero, zero_mul, zero_add] at h0
  have hs : s = 0 := by exact_mod_cast h0
  subst hs
  simp at h

/-- **The modular law, term by term.** If `(a b; 0 d)(p q; r s) = (p' q'; r' s')(a' b'; 0 d')`,
the term at `(a b; 0 d)` evaluated at the moved point is the automorphy factor of weight `k` and
index `m · ad` times the term at `(a' b'; 0 d')`. -/
theorem vTerm_modular (φ : JacobiForm k m) {a b d a' b' d' p q r s p' q' r' s' : ℤ}
    (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d') (hl : a * d = a' * d')
    (hγ : p * s - q * r = 1) (hγ' : p' * s' - q' * r' = 1)
    (h00 : a * p + b * r = p' * a') (h01 : a * q + b * s = p' * b' + q' * d')
    (h10 : d * r = r' * a') (h11 : d * s = r' * b' + s' * d')
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    vTerm k φ.toFun a b d ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ k *
        cexp (2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) *
        vTerm k φ.toFun a' b' d' τ z := by
  have hD : (r : ℂ) * τ + s ≠ 0 := den_ne_zero_of_det hγ hτ
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha'0 : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
  have hd'0 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  have el : (a : ℂ) * d = a' * d' := by exact_mod_cast hl
  have e00 : (a : ℂ) * p + b * r = p' * a' := by exact_mod_cast h00
  have e01 : (a : ℂ) * q + b * s = p' * b' + q' * d' := by exact_mod_cast h01
  have e10 : (d : ℂ) * r = r' * a' := by exact_mod_cast h10
  have e11 : (d : ℂ) * s = r' * b' + s' * d' := by exact_mod_cast h11
  have hτ₁ : 0 < (((a' : ℂ) * τ + b') / d').im := im_affine_pos ha' hd' b' hτ
  -- the new denominator
  have hD' : (r' : ℂ) * (((a' : ℂ) * τ + b') / d') + s' = d * (r * τ + s) / d' := by
    field_simp
    linear_combination (-τ) * e10 - e11
  have hnum : (p' : ℂ) * (((a' : ℂ) * τ + b') / d') + q' =
      (a * (p * τ + q) + b * (r * τ + s)) / d' := by
    field_simp
    linear_combination (-τ) * e00 - e01
  have e1 : ((a : ℂ) * ((p * τ + q) / (r * τ + s)) + b) / d =
      (p' * (((a' : ℂ) * τ + b') / d') + q') / (r' * (((a' : ℂ) * τ + b') / d') + s') := by
    rw [hnum, hD']
    exact aux_point hd0 hd'0 hD
  have e2 : (a : ℂ) * (z / (r * τ + s)) =
      a' * z / (r' * (((a' : ℂ) * τ + b') / d') + s') := by
    rw [hD', div_div_eq_mul_div, eq_div_iff (mul_ne_zero hd0 hD)]
    have h1 : z / ((r : ℂ) * τ + s) * (r * τ + s) = z := div_mul_cancel₀ z hD
    linear_combination (a * d : ℂ) * h1 + z * el
  have hmod := φ.modular p' q' r' s' hγ' _ hτ₁ (a' * z)
  have hexp : cexp (2 * π * I * m *
      (r' * ((a' : ℂ) * z) ^ 2 / (r' * (((a' : ℂ) * τ + b') / d') + s'))) =
      cexp (2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) := by
    congr 1
    rw [hD', aux_exponent hd0 hD el e10]
    push_cast
    ring
  have hcoef : (a : ℂ) ^ (k - 1) * (d : ℂ)⁻¹ *
      (r' * (((a' : ℂ) * τ + b') / d') + s') ^ k =
      ((r : ℂ) * τ + s) ^ k * ((a' : ℂ) ^ (k - 1) * (d' : ℂ)⁻¹) := by
    rw [hD', zpow_sub_one₀ ha0, zpow_sub_one₀ ha'0, div_zpow, mul_zpow]
    have hk : (a : ℂ) ^ k * (d : ℂ) ^ k = (a' : ℂ) ^ k * (d' : ℂ) ^ k := by
      rw [← mul_zpow, ← mul_zpow, el]
    have hinv : (a : ℂ)⁻¹ * (d : ℂ)⁻¹ = (a' : ℂ)⁻¹ * (d' : ℂ)⁻¹ := by
      rw [← mul_inv, ← mul_inv, el]
    have h3 : (d' : ℂ) ^ k / (d' : ℂ) ^ k = 1 := div_self (zpow_ne_zero k hd'0)
    have h4 : (a : ℂ) ^ k * (a : ℂ)⁻¹ * (d : ℂ)⁻¹ * ((d : ℂ) ^ k * ((r : ℂ) * τ + s) ^ k /
        (d' : ℂ) ^ k) = ((r : ℂ) * τ + s) ^ k * ((a : ℂ)⁻¹ * (d : ℂ)⁻¹) *
          ((a : ℂ) ^ k * (d : ℂ) ^ k / (d' : ℂ) ^ k) := by ring
    rw [h4, hk, hinv, mul_div_assoc, h3]
    ring
  unfold vTerm
  rw [e1, e2, hmod, hexp]
  linear_combination (cexp (2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) *
    φ.toFun (((a' : ℂ) * τ + b') / d') (a' * z)) * hcoef

/-- **The modular law for `V_l φ`**, of weight `k` and index `m l`. -/
theorem jacobiV_modular (φ : JacobiForm k m) {l : ℕ} (p q r s : ℤ)
    (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiV k l φ.toFun ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ k *
        cexp (2 * π * I * ((m * l : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) *
        jacobiV k l φ.toFun τ z := by
  have hG : (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [det_fin_two_of, h]
  choose! σ G' hσ hG' hmat using exists_rep (l := l) !![p, q; r, s] hG
  -- `σ` is injective on the representatives
  have hinj : ∀ x ∈ repSet l, ∀ y ∈ repSet l, σ x = σ y → x = y := by
    intro x hx y hy hxy
    have hx' := hmat x hx
    have hy' := hmat y hy
    rw [← hxy] at hy'
    have hGadj : (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ) * adjugate !![p, q; r, s] = 1 := by
      rw [mul_adjugate, hG, one_smul]
    have hG'adj : adjugate (G' x) * G' x = 1 := by
      rw [adjugate_mul, hG' x hx, one_smul]
    refine rep_eq_of_mul hx hy (G' y * adjugate (G' x)) ?_ ?_
    · rw [det_mul, det_adjugate, hG' y hy, hG' x hx]
      simp
    · calc G' y * adjugate (G' x) * repOf l x
          = G' y * adjugate (G' x) * (repOf l x * !![p, q; r, s] * adjugate !![p, q; r, s]) := by
            rw [Matrix.mul_assoc (repOf l x), hGadj, Matrix.mul_one]
        _ = G' y * (adjugate (G' x) * G' x) * repOf l (σ x) * adjugate !![p, q; r, s] := by
            rw [hx']
            simp only [Matrix.mul_assoc]
        _ = repOf l y * !![p, q; r, s] * adjugate !![p, q; r, s] := by
            rw [hG'adj, Matrix.mul_one, ← hy']
        _ = repOf l y := by rw [Matrix.mul_assoc, hGadj, Matrix.mul_one]
  have hsum : ∑ x ∈ repSet l, vTerm k φ.toFun ((l / (σ x).1 : ℕ) : ℤ) ((σ x).2 : ℤ)
      ((σ x).1 : ℤ) τ z =
      ∑ x ∈ repSet l, vTerm k φ.toFun ((l / x.1 : ℕ) : ℤ) (x.2 : ℤ) (x.1 : ℤ) τ z :=
    sum_comp_of_injOn (repSet l) σ hσ hinj
      (fun y => vTerm k φ.toFun ((l / y.1 : ℕ) : ℤ) (y.2 : ℤ) (y.1 : ℤ) τ z)
  rw [jacobiV_eq_sum, jacobiV_eq_sum, ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hax, hdx⟩ := repOf_pos hx
  obtain ⟨hay, hdy⟩ := repOf_pos (hσ x hx)
  have hdet' := hG' x hx
  rw [det_fin_two] at hdet'
  have hm := hmat x hx
  have e00 : ((l / x.1 : ℕ) : ℤ) * p + (x.2 : ℤ) * r = G' x 0 0 * ((l / (σ x).1 : ℕ) : ℤ) := by
    have := congrFun (congrFun hm 0) 0
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e01 : ((l / x.1 : ℕ) : ℤ) * q + (x.2 : ℤ) * s =
      G' x 0 0 * ((σ x).2 : ℤ) + G' x 0 1 * ((σ x).1 : ℤ) := by
    have := congrFun (congrFun hm 0) 1
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e10 : (x.1 : ℤ) * r = G' x 1 0 * ((l / (σ x).1 : ℕ) : ℤ) := by
    have := congrFun (congrFun hm 1) 0
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e11 : (x.1 : ℤ) * s = G' x 1 0 * ((σ x).2 : ℤ) + G' x 1 1 * ((σ x).1 : ℤ) := by
    have := congrFun (congrFun hm 1) 1
    simpa [repOf, Matrix.mul_apply, Fin.sum_univ_two] using this
  have key := vTerm_modular φ hax hdx hay hdy
    ((repOf_cast_mul hx).trans (repOf_cast_mul (hσ x hx)).symm) h hdet' e00 e01 e10 e11 hτ z
  rw [key, repOf_cast_mul hx]

/-! ## The elliptic law -/

theorem vTerm_elliptic (φ : JacobiForm k m) (a b : ℤ) {d : ℤ} (hd : d ≠ 0) (lam mu : ℤ)
    (τ z : ℂ) :
    vTerm k φ.toFun a b d τ (z + lam * τ + mu) =
      cexp (-(2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (lam ^ 2 * τ + 2 * lam * z))) *
        vTerm k φ.toFun a b d τ z := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have e : (a : ℂ) * (z + lam * τ + mu) =
      a * z + ((lam * d : ℤ) : ℂ) * (((a : ℂ) * τ + b) / d) + ((a * mu - lam * b : ℤ) : ℂ) := by
    push_cast
    field_simp
    ring
  have hexp : cexp (-(2 * π * I * m * (((lam * d : ℤ) : ℂ) ^ 2 * (((a : ℂ) * τ + b) / d) +
      2 * ((lam * d : ℤ) : ℂ) * ((a : ℂ) * z)))) =
      cexp (-(2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (lam ^ 2 * τ + 2 * lam * z))) := by
    have e2 : -(2 * π * I * m * (((lam * d : ℤ) : ℂ) ^ 2 * (((a : ℂ) * τ + b) / d) +
        2 * ((lam * d : ℤ) : ℂ) * ((a : ℂ) * z))) =
        -(2 * π * I * ((m * (a * d) : ℤ) : ℂ) * (lam ^ 2 * τ + 2 * lam * z)) +
          ((-(m * lam ^ 2 * d * b) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      field_simp
      ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold vTerm
  rw [e, φ.elliptic, hexp]
  ring

/-- **The elliptic law for `V_l φ`**, of index `m l`. -/
theorem jacobiV_elliptic (φ : JacobiForm k m) (l : ℕ) (lam mu : ℤ) (τ z : ℂ) :
    jacobiV k l φ.toFun τ (z + lam * τ + mu) =
      cexp (-(2 * π * I * ((m * l : ℤ) : ℂ) * (lam ^ 2 * τ + 2 * lam * z))) *
        jacobiV k l φ.toFun τ z := by
  rw [jacobiV_eq_sum, jacobiV_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [vTerm_elliptic φ _ _ (repOf_pos hx).2.ne', repOf_cast_mul hx]

/-! ## Holomorphy and the support of the coefficients -/

theorem differentiableAt_jacobiV (φ : JacobiForm k m) (l : ℕ) (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiV k l φ.toFun p.1 p.2) p := by
  simp only [jacobiV_eq_sum]
  refine DifferentiableAt.fun_sum fun x hx => ?_
  obtain ⟨hax, hdx⟩ := repOf_pos hx
  have h1 := φ.holo ((((l / x.1 : ℕ) : ℤ) * p.1 + (x.2 : ℤ)) / (x.1 : ℤ),
    ((l / x.1 : ℕ) : ℤ) * p.2) (im_affine_pos hax hdx _ hp)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ =>
      (((((l / x.1 : ℕ) : ℤ) : ℂ) * p.1 + ((x.2 : ℤ) : ℂ)) / ((x.1 : ℤ) : ℂ),
        (((l / x.1 : ℕ) : ℤ) : ℂ) * p.2)) p := by fun_prop
  have h3 : DifferentiableAt ℂ ((fun p : ℂ × ℂ => φ.toFun p.1 p.2) ∘ fun p : ℂ × ℂ =>
      (((((l / x.1 : ℕ) : ℤ) : ℂ) * p.1 + ((x.2 : ℤ) : ℂ)) / ((x.1 : ℤ) : ℂ),
        (((l / x.1 : ℕ) : ℤ) : ℂ) * p.2)) p := h1.comp p h2
  exact h3.const_mul _

/-- The coefficients of `V_l φ` vanish unless `r² ≤ 4 n (m l)`. -/
theorem coefV_support {c : ℤ → ℤ → ℂ} (hc : ∀ n r, c n r ≠ 0 → r ^ 2 ≤ 4 * n * m) (l : ℕ)
    {n r : ℤ} (h : coefV k l c n r ≠ 0) : r ^ 2 ≤ 4 * n * (m * l) := by
  by_contra hcon
  apply h
  unfold coefV
  refine Finset.sum_eq_zero fun a ha => ?_
  split_ifs with hcond
  · have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors ha
    obtain ⟨n', hn'⟩ := hcond.1
    obtain ⟨r', hr'⟩ := hcond.2
    have h1 : ((l : ℕ) : ℤ) * n = (a : ℤ) ^ 2 * (e * n') := by
      rw [hn', he]
      push_cast
      ring
    rw [h1, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 ha0), hr',
      Int.mul_ediv_cancel_left _ ha0]
    by_contra hne
    have hne' : c (e * n') r' ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have h2 := hc _ _ hne'
    apply hcon
    have hl : ((l : ℕ) : ℤ) = a * e := by exact_mod_cast he
    rw [hn', hr', hl]
    nlinarith [sq_nonneg (a : ℤ)]
  · rfl

/-! ## The bundled operator -/

/-- **`V_l` maps Jacobi forms of weight `k` and index `m` to Jacobi forms of weight `k` and index
`m l`.** -/
noncomputable def JacobiForm.V (φ : JacobiForm k m) (l : ℕ) (hl : 0 < l) :
    JacobiForm k (m * l) where
  toFun := jacobiV k l φ.toFun
  holo p hp := differentiableAt_jacobiV φ l p hp
  modular p q r s h τ hτ z := jacobiV_modular φ p q r s h hτ z
  elliptic lam mu τ z := jacobiV_elliptic φ l lam mu τ z
  expansion := by
    obtain ⟨c, hc, hs⟩ := φ.expansion
    exact ⟨coefV k l c, fun n r h => coefV_support hc l h,
      fun τ hτ z => hasSum_jacobiV hs hl hτ z⟩

theorem JacobiForm.V_apply (φ : JacobiForm k m) (l : ℕ) (hl : 0 < l) (τ z : ℂ) :
    (φ.V l hl).toFun τ z = jacobiV k l φ.toFun τ z := rfl

end TauTrack.Siegel
