module

public import TauTrack.Siegel.HeckeFourier
public import TauTrack.SingularSeries.PluckerRootCount
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The Hecke eigenvalue of a Maass form, from its coefficients (S66, stage D′)

Let `c : ℤ → ℂ` and `A(n, r, m) = Σ_{d ∣ (n, r, m)} d^{k−1} c((4nm − r²)/d²)`, the coefficients of a
Siegel form in Maass's Spezialschar. If `c` is an eigenvector of Kohnen's `T(p²)`,

  `c(p²N) + (−N/p) p^{k−2} c(N) + p^{2k−3} c(N/p²) = a·c(N)`   (`N ≡ 0, 3 mod 4`),

then the right side of `coeff₂_hecke` sends `A` to `(a + p^{k−1} + p^{k−2})·A`
(`heckeRHS_maassA`), so a Siegel form with these coefficients is a `T(p)`-eigenform with eigenvalue
`a + p^{k−1} + p^{k−2}` (`hecke_eq_smul_of_maass`). This is Maass's theorem (1979) on the
Spezialschar (Eichler–Zagier, Theorem 6.3; Andrianov), proved here on coefficients, at every prime `p`,
`p = 2` included.

## The proof

* `T(p)` moves a form `Q = (n, r, m)` of discriminant `D = 4nm − r²` to `pQ`, `Q/p` and the
  `p + 1` neighbours `Q∘γ/p` (`γ` of determinant `p`); all neighbours have discriminant `D`.
* **Away from `p`** (`maassA_split`): `A(X) = Σ_{e ∣ g'} Σ_i [p^i ∣ X] e^{k−1} p^{i(k−1)} c(D/(ep^i)²)`
  where `g'` is the prime-to-`p` part of the content, which is the same for `Q` and all its moves.
* **The local count** (`cntN_eq`): write `Q = p^a Q₀` with `Q₀` primitive at `p`. The number of
  neighbours divisible by `p^i` is `p + 1` for `i < a`, `ν = 1 + (Δ₀/p)` for `i = a` (the roots of
  `Q₀` on `P¹(𝔽_p)`, `rootNum_eq`), and `ε` for `i = a + 1`, where `ε = 1` when `D₀/p²` is a
  discriminant (`epsNum_eq_one`).
* **The recursion** (`seq_identity`): with `x_j = c(p^{2j}N₀)`, `P_a = Σ_{i ≤ a} p^{i(k−1)} x_{a−i}`,
  the defect `E_a = P_{a+1} + p^{2k−3}P_{a−1} − aP_a` satisfies `E_{a+1} = p^{k−1}E_a` (Kohnen's
  relation at `p ∣ N`), and `E_0` is Kohnen's relation at `N₀` with `ν − 1 = (−N₀/p)`.

Script check: `scripts/numerics/siegel_spinor_pencil.py` and the D′ test in
`docs/SIEGEL-EIGEN-ROUTE.md` (random `c` satisfying the relation at `p`, `p = 2, 3, 5`).
-/

@[expose] public section

open Complex

namespace TauTrack.Siegel

/-! ### The Kronecker symbol of a discriminant -/

/-- `(Δ/p)` for a discriminant `Δ ≡ 0, 1 mod 4`: the Jacobi symbol for odd `p`; at `p = 2`,
`1` for `Δ ≡ 1 mod 8`, `−1` for `Δ ≡ 5 mod 8`, `0` for even `Δ`. -/
def kronDisc (Δ : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then (if Δ % 8 = 1 then 1 else if Δ % 8 = 5 then -1 else 0) else jacobiSym Δ p

theorem kronDisc_of_dvd {p : ℕ} (hp : p.Prime) {Δ : ℤ} (h : (p : ℤ) ∣ Δ) : kronDisc Δ p = 0 := by
  by_cases h2 : p = 2
  · subst h2
    simp only [kronDisc, if_true]
    have : Δ % 8 ≠ 1 ∧ Δ % 8 ≠ 5 := by omega
    rw [if_neg this.1, if_neg this.2]
  · simp only [kronDisc, if_neg h2]
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro h1
    have : (p : ℤ) ∣ (Δ.gcd p : ℤ) := Int.dvd_coe_gcd h dvd_rfl
    rw [h1] at this
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.one_lt
    omega

theorem kronDisc_mul_sq {p : ℕ} (hp : p.Prime) (Δ : ℤ) {e : ℕ} (he : Nat.Coprime p e) :
    kronDisc (Δ * (e : ℤ) ^ 2) p = kronDisc Δ p := by
  by_cases h2 : p = 2
  · subst h2
    have hodd : (e : ℤ) % 2 = 1 := by
      have : ¬ 2 ∣ e := fun h ↦ by simpa using Nat.Coprime.coprime_dvd_right h he
      omega
    have he2 : ((e : ℤ) ^ 2) % 8 = 1 := by
      have h8 : (e : ℤ) % 8 = 1 ∨ (e : ℤ) % 8 = 3 ∨ (e : ℤ) % 8 = 5 ∨ (e : ℤ) % 8 = 7 := by omega
      rcases h8 with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
    have hm : Δ * (e : ℤ) ^ 2 % 8 = Δ % 8 := by rw [Int.mul_emod, he2]; simp
    simp only [kronDisc, if_true, hm]
  · simp only [kronDisc, if_neg h2]
    rw [jacobiSym.mul_left, jacobiSym.sq_one', mul_one]
    rw [Int.gcd_natCast_natCast]
    exact he.symm

/-! ### The recursion -/

/-- **Kohnen's recursion gives the eigenvalue.** `q = p s`, `p^{2k−3} = p s²`. -/
theorem seq_identity (x : ℕ → ℂ) (p s l0 nu eps z y : ℂ) (a : ℕ)
    (hrec : ∀ j, x (j + 2) = l0 * x (j + 1) - p * s ^ 2 * x j)
    (h1 : x 1 = l0 * x 0 - (nu - 1) * s * x 0 - p * s ^ 2 * y) (hez : eps * z = y) :
    ∑ i ∈ Finset.range (a + 2), (p * s) ^ i * (x (a + 1 - i) +
        (if i + 1 ≤ a then p * s ^ 2 * x (a - 1 - i) else 0) +
        s * (if i + 1 ≤ a then p + 1 else if i = a then nu else eps) *
          (if i ≤ a then x (a - i) else z)) =
      (l0 + p * s + s) * ∑ i ∈ Finset.range (a + 2), (p * s) ^ i * (if i ≤ a then x (a - i) else 0) := by
  set q := p * s with hq
  let P : ℕ → ℂ := fun a ↦ ∑ i ∈ Finset.range (a + 1), q ^ i * x (a - i)
  let Pm : ℕ → ℂ := fun a ↦ ∑ i ∈ Finset.range a, q ^ i * x (a - 1 - i)
  have hP : ∀ a, P (a + 1) = x (a + 1) + q * P a := by
    intro a
    simp only [P]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show a + 1 - (i + 1) = a - i by omega]
    ring
  have hPm : ∀ a, P a = x a + q * Pm a := by
    intro a
    cases a with
    | zero => simp [P, Pm]
    | succ b =>
      rw [hP b]
      congr 2
  have hE : ∀ a, P (a + 1) + p * s ^ 2 * Pm a - l0 * P a =
      s * q ^ a * ((p + 1 - nu) * x 0 - q * y) := by
    intro a
    induction a with
    | zero =>
      have h00 : P 0 = x 0 := by simp [P]
      have hPm0 : Pm 0 = 0 := by simp [Pm]
      rw [hP 0, h00, hPm0, h1, hq]; ring
    | succ b ih =>
      have e1 := hP (b + 1)
      have e2 := hPm (b + 1)
      have e3 : Pm (b + 1) = P b := by
        simp only [P, Pm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [show b + 1 - 1 - i = b - i by omega]
      rw [e3] at e2
      have e4 := hP b
      rw [e1, e3, e4, hrec b, pow_succ]
      have e5 := hPm b
      linear_combination q * ih + p * s ^ 2 * e5 - q * e4
  -- the sums
  have L1 : ∑ i ∈ Finset.range (a + 2), q ^ i * x (a + 1 - i) = P (a + 1) := rfl
  have L2 : ∑ i ∈ Finset.range (a + 2), q ^ i * (if i + 1 ≤ a then p * s ^ 2 * x (a - 1 - i) else 0) =
      p * s ^ 2 * Pm a := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show ¬ (a + 1 ≤ a) from by omega, show ¬ (a + 1 + 1 ≤ a) from by omega, ite_false,
      mul_zero, add_zero]
    simp only [Pm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega)]; ring
  have L3 : ∑ i ∈ Finset.range (a + 2), q ^ i *
      (s * (if i + 1 ≤ a then p + 1 else if i = a then nu else eps) *
        (if i ≤ a then x (a - i) else z)) =
      s * ((p + 1) * (P a - q ^ a * x 0) + nu * q ^ a * x 0 + q ^ (a + 1) * y) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show ¬ (a + 1 ≤ a) from by omega, show ¬ (a + 1 + 1 ≤ a) from by omega, ite_false,
      ite_true, le_refl, show a + 1 ≠ a from by omega, Nat.sub_self]
    have hPa : P a = ∑ i ∈ Finset.range a, q ^ i * x (a - i) + q ^ a * x 0 := by
      simp only [P]; rw [Finset.sum_range_succ, Nat.sub_self]
    rw [hPa, ← hez]
    have : ∑ i ∈ Finset.range a, q ^ i * (s * (if i + 1 ≤ a then p + 1 else if i = a then nu else eps) *
        (if i ≤ a then x (a - i) else z)) = s * (p + 1) * ∑ i ∈ Finset.range a, q ^ i * x (a - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [if_pos (by omega), if_pos (by omega)]; ring
    rw [this]; ring
  have R : ∑ i ∈ Finset.range (a + 2), q ^ i * (if i ≤ a then x (a - i) else 0) = P a := by
    rw [Finset.sum_range_succ]
    simp only [show ¬ (a + 1 ≤ a) from by omega, ite_false, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (by omega)]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [L1, L2, L3, R]
  have := hE a
  have hs : s * (p + 1) = q + s := by rw [hq]; ring
  linear_combination this + (P a) * hs

/-! ### Roots of a binary form on `P¹(𝔽_p)` -/

/-- The number of roots of `Q₀ = (n, r, m)` on `P¹(𝔽_p)`: the point `∞` when `p ∣ m`, and the
`v < p` with `p ∣ n + rv + mv²`. These are the neighbours `Q₀∘γ/p` that are integral. -/
noncomputable def rootNum (p : ℕ) (n r m : ℤ) : ℕ :=
  (if (p : ℤ) ∣ m then 1 else 0) +
    ((Finset.range p).filter fun v : ℕ ↦ (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2).card

/-- The number of neighbours `Q₀∘γ` divisible by `p²`. -/
noncomputable def epsNum (p : ℕ) (n r m : ℤ) : ℕ :=
  (if (p : ℤ) ∣ r ∧ (p : ℤ) ^ 2 ∣ m then 1 else 0) +
    ((Finset.range p).filter fun v : ℕ ↦
      (p : ℤ) ^ 2 ∣ n + r * v + m * (v : ℤ) ^ 2 ∧ (p : ℤ) ∣ r + 2 * m * v).card

theorem card_filter_range_eq_zmod (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P]
    (Q : ℕ → Prop) [DecidablePred Q] (h : ∀ v : ℕ, Q v ↔ P (v : ZMod p)) :
    ((Finset.range p).filter Q).card = (Finset.univ.filter P).card := by
  refine Finset.card_nbij' (fun v ↦ (v : ZMod p)) (fun t ↦ t.val) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact (h v).mp hv.2
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨ZMod.val_lt t, (h t.val).mpr (by rwa [ZMod.natCast_zmod_val])⟩
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
    exact ZMod.val_cast_of_lt hv.1
  · intro t _
    exact ZMod.natCast_zmod_val t

theorem intCast_zmod_eq_zero_iff {p : ℕ} (x : ℤ) : ((x : ZMod p) = 0) ↔ (p : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x p

theorem not_dvd_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp (by exact_mod_cast h))
  have := hp.two_le
  have : p = 2 := by omega
  exact hp2 this

theorem gcd_eq_one_of_not_dvd {p : ℕ} (hp : p.Prime) {x : ℤ} (h : ¬ (p : ℤ) ∣ x) :
    x.gcd p = 1 := by
  have : IsCoprime (p : ℤ) x :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr h
  rw [Int.gcd_comm]; exact Int.isCoprime_iff_gcd_eq_one.mp this

/-- **Roots of `Q₀` on `P¹(𝔽_p)`, odd `p`**: `1 + (Δ/p)`. -/
theorem rootNum_eq_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n r m : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m)) :
    (rootNum p n r m : ℤ) = 1 + kronDisc (r ^ 2 - 4 * n * m) p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hc := card_filter_range_eq_zmod p (fun t : ZMod p ↦ (n : ZMod p) + r * t + m * t ^ 2 = 0)
    (fun v : ℕ ↦ (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2)
    (fun v ↦ by rw [← intCast_zmod_eq_zero_iff]; push_cast; rfl)
  unfold rootNum
  rw [hc]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h; apply not_dvd_two_of_ne_two hp hp2
    rw [← intCast_zmod_eq_zero_iff]; exact_mod_cast h
  by_cases hm : (p : ℤ) ∣ m
  · -- `p ∣ m`: one root at `∞`, one finite root iff `p ∤ r`
    rw [if_pos hm]
    have hm0 : (m : ZMod p) = 0 := (intCast_zmod_eq_zero_iff m).mpr hm
    have hK : kronDisc (r ^ 2 - 4 * n * m) p = kronDisc (r ^ 2) p := by
      simp only [kronDisc, if_neg hp2]
      exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by
        have : (p : ℤ) ∣ 4 * n * m := dvd_mul_of_dvd_right hm _
        simpa using this))
    rw [hK]
    by_cases hr : (p : ℤ) ∣ r
    · have hn : ¬ (p : ℤ) ∣ n := fun hn ↦ hprim ⟨hn, hr, hm⟩
      rw [kronDisc_of_dvd hp (dvd_pow hr two_ne_zero)]
      have hr0 : (r : ZMod p) = 0 := (intCast_zmod_eq_zero_iff r).mpr hr
      have hn0 : (n : ZMod p) ≠ 0 := fun h ↦ hn ((intCast_zmod_eq_zero_iff n).mp h)
      have : (Finset.univ.filter fun t : ZMod p ↦ (n : ZMod p) + r * t + m * t ^ 2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ ht
        rw [hr0, hm0] at ht
        exact hn0 (by simpa using ht)
      rw [this]; simp
    · simp only [kronDisc, if_neg hp2]
      rw [jacobiSym.sq_one' (gcd_eq_one_of_not_dvd hp hr)]
      have hr0 : (r : ZMod p) ≠ 0 := fun h ↦ hr ((intCast_zmod_eq_zero_iff r).mp h)
      have : (Finset.univ.filter fun t : ZMod p ↦ (n : ZMod p) + r * t + m * t ^ 2 = 0) =
          {-(n : ZMod p) * (r : ZMod p)⁻¹} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hm0,
          zero_mul, add_zero]
        constructor
        · intro h
          field_simp
          linear_combination h
        · intro h
          rw [h]
          field_simp
          ring
      rw [this]; simp
  · -- `p ∤ m`: `t ↦ 2mt + r` matches roots with square roots of `Δ`
    rw [if_neg hm, zero_add]
    have hm0 : (m : ZMod p) ≠ 0 := fun h ↦ hm ((intCast_zmod_eq_zero_iff m).mp h)
    have hu : (2 * (m : ZMod p)) ≠ 0 := mul_ne_zero h2 hm0
    have hsq : (Finset.univ.filter fun t : ZMod p ↦ (n : ZMod p) + r * t + m * t ^ 2 = 0).card =
        (Finset.univ.filter fun z : ZMod p ↦ z ^ 2 = ((r ^ 2 - 4 * n * m : ℤ) : ZMod p)).card := by
      refine Finset.card_nbij' (fun t ↦ 2 * m * t + r) (fun z ↦ (z - r) / (2 * m)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
        push_cast
        linear_combination (4 * (m : ZMod p)) * ht
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
        push_cast at hz
        have h4 : (4 * (m : ZMod p)) ≠ 0 := by
          have : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) hm0
        have hz' : z = 2 * m * ((z - r) / (2 * m)) + r := by field_simp; ring
        generalize (z - r) / (2 * (m : ZMod p)) = t at hz' ⊢
        subst hz'
        have : (4 * (m : ZMod p)) * (n + r * t + m * t ^ 2) = 0 := by linear_combination hz
        exact (mul_eq_zero.mp this).resolve_left h4
      · intro t _
        simp only
        field_simp
        ring
      · intro z _
        simp only
        field_simp
        ring
    rw [hsq]
    have hq := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      ((r ^ 2 - 4 * n * m : ℤ) : ZMod p)
    rw [Set.toFinset_setOf] at hq
    rw [hq]
    simp only [kronDisc, if_neg hp2, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    ring

/-- **Roots of `Q₀` on `P¹(𝔽₂)`**: `1 + (Δ/2)`, by residues mod `8`. -/
theorem rootNum_two {n r m : ℤ} (hprim : ¬ ((2 : ℤ) ∣ n ∧ (2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ m)) :
    (rootNum 2 n r m : ℤ) = 1 + kronDisc (r ^ 2 - 4 * n * m) 2 := by
  have hc : ((Finset.range 2).filter fun v : ℕ ↦ ((2 : ℕ) : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2).card =
      (if (2 : ℤ) ∣ n then 1 else 0) + (if (2 : ℤ) ∣ n + r + m then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one]; simp
  unfold rootNum
  rw [hc]
  have key : r ^ 2 - 4 * n * m = 8 * (2 * (r / 4) ^ 2 + (r / 4) * (r % 4) - 2 * (n / 2) * (m / 2) -
      (n / 2) * (m % 2) - (n % 2) * (m / 2)) + ((r % 4) * (r % 4) - 4 * (n % 2) * (m % 2)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod r 4, ← Int.mul_ediv_add_emod n 2, ← Int.mul_ediv_add_emod m 2]
    ring
  generalize 2 * (r / 4) ^ 2 + (r / 4) * (r % 4) - 2 * (n / 2) * (m / 2) -
      (n / 2) * (m % 2) - (n % 2) * (m / 2) = w at key
  rw [key]
  have h1 := Int.emod_nonneg r (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2)
  have h5 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
  have h6 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
  generalize hR : r % 4 = R at h1 h2
  generalize hN : n % 2 = N at h3 h4
  generalize hM : m % 2 = M at h5 h6
  simp only [kronDisc, ite_true, Nat.cast_ofNat]
  interval_cases R <;> interval_cases N <;> interval_cases M <;> norm_num <;> split_ifs <;> omega

/-- The number of roots on `P¹(𝔽_p)` is `1 + (Δ/p)` at every prime. -/
theorem rootNum_eq {p : ℕ} (hp : p.Prime) {n r m : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m)) :
    (rootNum p n r m : ℤ) = 1 + kronDisc (r ^ 2 - 4 * n * m) p := by
  by_cases hp2 : p = 2
  · subst hp2; exact rootNum_two (by exact_mod_cast hprim)
  · exact rootNum_eq_odd hp hp2 hprim

/-- A neighbour divisible by `p²` forces `p² ∣ D`. -/
theorem sq_dvd_disc_of_epsNum {p : ℕ} {n r m : ℤ} (h : epsNum p n r m ≠ 0) :
    (p : ℤ) ^ 2 ∣ 4 * n * m - r ^ 2 := by
  unfold epsNum at h
  by_cases hI : (p : ℤ) ∣ r ∧ (p : ℤ) ^ 2 ∣ m
  · exact dvd_sub (dvd_mul_of_dvd_right hI.2 _) (pow_dvd_pow_of_dvd hI.1 2)
  · rw [if_neg hI, zero_add, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
    obtain ⟨v, hv⟩ := h
    rw [Finset.mem_filter] at hv
    obtain ⟨-, h1, h2⟩ := hv
    have e : 4 * n * m - r ^ 2 = 4 * m * (n + r * v + m * (v : ℤ) ^ 2) - (r + 2 * m * v) ^ 2 := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (pow_dvd_pow_of_dvd h2 2)

theorem isCoprime_sq_of_not_dvd {p : ℕ} (hp : p.Prime) {x : ℤ} (h : ¬ (p : ℤ) ∣ x) :
    IsCoprime ((p : ℤ) ^ 2) x :=
  ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr h).pow_left

/-- **One neighbour divisible by `p²`, odd `p`**, when `p² ∣ D`. -/
theorem epsNum_eq_one_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n r m : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m))
    (hD : (p : ℤ) ^ 2 ∣ 4 * n * m - r ^ 2) : epsNum p n r m = 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2p : ¬ (p : ℤ) ∣ 2 := not_dvd_two_of_ne_two hp hp2
  have h4p : ¬ (p : ℤ) ∣ 4 := by
    intro h; exact h2p (hpZ.dvd_of_dvd_pow (show (p : ℤ) ∣ 2 ^ 2 by norm_num; exact h))
  unfold epsNum
  by_cases hm : (p : ℤ) ∣ m
  · have hr : (p : ℤ) ∣ r := by
      have : (p : ℤ) ∣ r ^ 2 := by
        have h1 : (p : ℤ) ∣ 4 * n * m := dvd_mul_of_dvd_right hm _
        have h2 : (p : ℤ) ∣ 4 * n * m - r ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hD
        have := dvd_sub h1 h2
        simpa using this
      exact hpZ.dvd_of_dvd_pow this
    have hn : ¬ (p : ℤ) ∣ n := fun hn ↦ hprim ⟨hn, hr, hm⟩
    have hm2 : (p : ℤ) ^ 2 ∣ m := by
      have h1 : (p : ℤ) ^ 2 ∣ (4 * n) * m := by
        have := dvd_add hD (pow_dvd_pow_of_dvd hr 2)
        simpa using this
      exact (isCoprime_sq_of_not_dvd hp (fun h ↦ (hpZ.dvd_or_dvd h).elim h4p hn)).dvd_of_dvd_mul_left h1
    rw [if_pos ⟨hr, hm2⟩]
    have : ((Finset.range p).filter fun v : ℕ ↦
        (p : ℤ) ^ 2 ∣ n + r * v + m * (v : ℤ) ^ 2 ∧ (p : ℤ) ∣ r + 2 * m * v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hv
      apply hn
      have h1 : (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hv.1
      have h2 : (p : ℤ) ∣ r * v + m * (v : ℤ) ^ 2 :=
        dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hm _)
      have := dvd_sub h1 h2
      simpa using this
    rw [this]; simp
  · rw [if_neg (fun h ↦ hm (dvd_trans (dvd_pow_self _ two_ne_zero) h.2)), zero_add]
    have hcop : IsCoprime ((p : ℤ) ^ 2) (4 * m) :=
      isCoprime_sq_of_not_dvd hp (fun h ↦ (hpZ.dvd_or_dvd h).elim h4p hm)
    have hfil : ((Finset.range p).filter fun v : ℕ ↦
        (p : ℤ) ^ 2 ∣ n + r * v + m * (v : ℤ) ^ 2 ∧ (p : ℤ) ∣ r + 2 * m * v) =
        ((Finset.range p).filter fun v : ℕ ↦ (p : ℤ) ∣ r + 2 * m * v) := by
      refine Finset.filter_congr fun v _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      have e : 4 * m * (n + r * v + m * (v : ℤ) ^ 2) = (r + 2 * m * v) ^ 2 + (4 * n * m - r ^ 2) := by
        ring
      have : (p : ℤ) ^ 2 ∣ 4 * m * (n + r * v + m * (v : ℤ) ^ 2) := by
        rw [e]; exact dvd_add (pow_dvd_pow_of_dvd h 2) hD
      exact hcop.dvd_of_dvd_mul_left this
    rw [hfil]
    rw [card_filter_range_eq_zmod p (fun t : ZMod p ↦ (r : ZMod p) + 2 * m * t = 0) _
      (fun v ↦ by rw [← intCast_zmod_eq_zero_iff]; push_cast; rfl)]
    have hm0 : (m : ZMod p) ≠ 0 := fun h ↦ hm ((intCast_zmod_eq_zero_iff m).mp h)
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h; apply h2p
      rw [← intCast_zmod_eq_zero_iff]; exact_mod_cast h
    rw [Finset.card_eq_one]
    refine ⟨-(r : ZMod p) / (2 * m), ?_⟩
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; rw [h]; field_simp; ring

/-- **One neighbour divisible by `4`, `p = 2`**, when `D/4` is a discriminant. -/
theorem epsNum_two_eq_one {n r m : ℤ} (hprim : ¬ ((2 : ℤ) ∣ n ∧ (2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ m))
    (hD : ((2 : ℕ) : ℤ) ^ 2 ∣ 4 * n * m - r ^ 2)
    (h4 : (4 * n * m - r ^ 2) / ((2 : ℕ) : ℤ) ^ 2 % 4 = 0 ∨
      (4 * n * m - r ^ 2) / ((2 : ℕ) : ℤ) ^ 2 % 4 = 3) : epsNum 2 n r m = 1 := by
  norm_num at hD h4
  have hr : r % 2 = 0 := by
    by_contra h
    have h1 : r % 2 = 1 := by omega
    have e : 4 * n * m - r ^ 2 = 4 * (n * m - (r / 2) ^ 2 - (r / 2) * (r % 2)) - (r % 2) * (r % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod r 2]
      ring
    rw [e, h1] at hD
    omega
  have e : 4 * n * m - r ^ 2 = 4 * (n * m - (r / 2) ^ 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod r 2, hr]
    ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)] at h4
  have key : n * m - (r / 2) ^ 2 = 4 * (4 * (n / 4) * (m / 4) + (n / 4) * (m % 4) + (n % 4) * (m / 4) -
      (r / 2 / 2) ^ 2 - (r / 2 / 2) * (r / 2 % 2)) + ((n % 4) * (m % 4) - (r / 2 % 2) * (r / 2 % 2)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod n 4, ← Int.mul_ediv_add_emod m 4, ← Int.mul_ediv_add_emod (r / 2) 2]
    ring
  generalize 4 * (n / 4) * (m / 4) + (n / 4) * (m % 4) + (n % 4) * (m / 4) -
      (r / 2 / 2) ^ 2 - (r / 2 / 2) * (r / 2 % 2) = w at key
  rw [key] at h4
  have hc : ((Finset.range 2).filter fun v : ℕ ↦ ((2 : ℕ) : ℤ) ^ 2 ∣ n + r * v + m * (v : ℤ) ^ 2 ∧
      ((2 : ℕ) : ℤ) ∣ r + 2 * m * v).card =
      (if (4 : ℤ) ∣ n ∧ (2 : ℤ) ∣ r then 1 else 0) +
        (if (4 : ℤ) ∣ n + r + m ∧ (2 : ℤ) ∣ r + 2 * m then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  unfold epsNum
  rw [hc]
  have h1 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg m (by norm_num : (4 : ℤ) ≠ 0)
  have h5 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 4)
  have h6 := Int.emod_nonneg (r / 2) (by norm_num : (2 : ℤ) ≠ 0)
  have h7 := Int.emod_lt_of_pos (r / 2) (by norm_num : (0 : ℤ) < 2)
  generalize hN : n % 4 = N at h1 h2 h4
  generalize hM : m % 4 = M at h3 h5 h4
  generalize hS : r / 2 % 2 = S at h6 h7 h4
  push_cast
  interval_cases N <;> interval_cases M <;> interval_cases S <;> norm_num at h4 <;> split_ifs <;> omega

/-- **Exactly one neighbour is divisible by `p²`** when `D/p²` is a discriminant. -/
theorem epsNum_eq_one {p : ℕ} (hp : p.Prime) {n r m : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m))
    (hD : (p : ℤ) ^ 2 ∣ 4 * n * m - r ^ 2)
    (h4 : (4 * n * m - r ^ 2) / (p : ℤ) ^ 2 % 4 = 0 ∨ (4 * n * m - r ^ 2) / (p : ℤ) ^ 2 % 4 = 3) :
    epsNum p n r m = 1 := by
  by_cases hp2 : p = 2
  · subst hp2; exact epsNum_two_eq_one (by exact_mod_cast hprim) hD h4
  · exact epsNum_eq_one_odd hp hp2 hprim hD

/-! ### The Maass coefficients and their `p`-part -/

/-- `d` divides all three entries of `t`. -/
def Dvd3 (d : ℤ) (t : ℤ × ℤ × ℤ) : Prop := d ∣ t.1 ∧ d ∣ t.2.1 ∧ d ∣ t.2.2

instance (d : ℤ) (t : ℤ × ℤ × ℤ) : Decidable (Dvd3 d t) := by unfold Dvd3; infer_instance

/-- The content `gcd(n, r, m)`. -/
def cont3 (t : ℤ × ℤ × ℤ) : ℕ := Int.gcd t.1 (Int.gcd t.2.1 t.2.2)

/-- The discriminant `D = 4nm − r²`. -/
def disc3 (t : ℤ × ℤ × ℤ) : ℤ := 4 * t.1 * t.2.2 - t.2.1 ^ 2

theorem dvd_cont3_iff {d : ℕ} {t : ℤ × ℤ × ℤ} : d ∣ cont3 t ↔ Dvd3 d t := by
  unfold cont3 Dvd3
  simp [Int.gcd, Nat.dvd_gcd_iff, Int.natCast_dvd]

/-- **The Maass coefficients** `A(n, r, m) = Σ_{d ∣ (n, r, m)} d^{k−1} c((4nm − r²)/d²)`. -/
noncomputable def maassA (k : ℤ) (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ℂ :=
  ∑ d ∈ (cont3 t).divisors, (d : ℂ) ^ (k - 1) * c (disc3 t / (d : ℤ) ^ 2)

/-- **Away from `p`.** If the prime-to-`p` part of the content of `t` is `g'` and `p^{B+1} ∤ t`,
`A(t) = Σ_{e ∣ g'} Σ_{i ≤ B} [p^i ∣ t] e^{k−1} p^{i(k−1)} c(D/(ep^i)²)`. -/
theorem maassA_split {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {g' B : ℕ}
    (hg' : Nat.Coprime p g') {t : ℤ × ℤ × ℤ} (ht : cont3 t ≠ 0)
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 e t ↔ e ∣ g'))
    (hB : ¬ Dvd3 ((p : ℤ) ^ (B + 1)) t) :
    maassA k c t = ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (B + 1),
      if Dvd3 ((p : ℤ) ^ i) t then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i * c (disc3 t / ((e : ℤ) * (p : ℤ) ^ i) ^ 2)
      else 0 := by
  set G := cont3 t with hGdef
  set b := G.factorization p with hb
  have hG : p ^ b * ordCompl[p] G = G := Nat.ordProj_mul_ordCompl_eq_self G p
  have hcop : Nat.Coprime p (ordCompl[p] G) := Nat.coprime_ordCompl hp ht
  have hG' : ordCompl[p] G = g' := by
    apply Nat.dvd_antisymm
    · exact (hH _ hcop).mp (dvd_cont3_iff.mp (Nat.ordCompl_dvd G p))
    · have h1 : g' ∣ G := dvd_cont3_iff.mpr ((hH g' hg').mpr dvd_rfl)
      rw [← hG] at h1
      exact (Nat.Coprime.pow_left b hg').symm.dvd_of_dvd_mul_left h1
  have hpi : ∀ i, Dvd3 ((p : ℤ) ^ i) t ↔ i ≤ b := by
    intro i
    rw [show ((p : ℤ) ^ i) = ((p ^ i : ℕ) : ℤ) by push_cast; rfl, ← dvd_cont3_iff, ← hGdef, ← hG, hG']
    constructor
    · intro h
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        ((Nat.Coprime.pow_left i hg').dvd_of_dvd_mul_right h)
    · intro h; exact dvd_mul_of_dvd_left (pow_dvd_pow p h) _
  have hbB : b ≤ B := by
    by_contra h; exact hB ((hpi (B + 1)).mpr (by omega))
  unfold maassA
  rw [← hGdef, ← hG, hG', Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image ((Nat.Coprime.pow_left b hg').mul_injOn_divisors), Finset.sum_product,
    Nat.sum_divisors_prime_pow hp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [hpi]
  rw [← Finset.sum_filter]
  have hfil : (Finset.range (B + 1)).filter (fun i ↦ i ≤ b) = Finset.range (b + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  congr 1
  · push_cast
    rw [mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (i : ℤ)]
    ring
  · congr 2
    push_cast
    ring

/-! ### The moves of `T(p)` and their contents -/

theorem pow_succ_dvd_mul_iff {p : ℤ} (hp : p ≠ 0) {i : ℕ} {x : ℤ} :
    p ^ (i + 1) ∣ p * x ↔ p ^ i ∣ x := by
  rw [pow_succ', mul_dvd_mul_iff_left hp]

theorem pow_dvd_ediv_iff {p : ℤ} (hp : p ≠ 0) {i : ℕ} {x : ℤ} (h : p ∣ x) :
    p ^ i ∣ x / p ↔ p ^ (i + 1) ∣ x := by
  obtain ⟨y, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left _ hp, pow_succ_dvd_mul_iff hp]

theorem dvd3_pow_mul {p : ℤ} (hp : p ≠ 0) (a j : ℕ) (x y z : ℤ) :
    Dvd3 (p ^ j) (p ^ a * x, p ^ a * y, p ^ a * z) ↔ j ≤ a ∨ Dvd3 (p ^ (j - a)) (x, y, z) := by
  unfold Dvd3
  by_cases h : j ≤ a
  · simp only [h, true_or, iff_true]
    have := pow_dvd_pow p h
    exact ⟨dvd_mul_of_dvd_left this _, dvd_mul_of_dvd_left this _, dvd_mul_of_dvd_left this _⟩
  · have e : p ^ j = p ^ a * p ^ (j - a) := by rw [← pow_add]; congr 1; omega
    simp only [h, false_or, e, mul_dvd_mul_iff_left (pow_ne_zero a hp)]

/-- A finite neighbour `Q_v = (Q(1, v)/p, r + 2mv, pm)` is integral and divisible by `p^i` iff
`Q∘γ_v = (Q(1, v), p(r + 2mv), p²m)` is divisible by `p^{i+1}`. -/
theorem nbV_iff {p : ℤ} (hp : p ≠ 0) (i : ℕ) (n r m v : ℤ) :
    (p ∣ n + r * v + m * v ^ 2 ∧ Dvd3 (p ^ i) ((n + r * v + m * v ^ 2) / p, r + 2 * m * v, p * m)) ↔
      Dvd3 (p ^ (i + 1)) (n + r * v + m * v ^ 2, p * (r + 2 * m * v), p * (p * m)) := by
  unfold Dvd3
  simp only [pow_succ_dvd_mul_iff hp]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨(pow_dvd_ediv_iff hp h0).mp h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h0 : p ∣ n + r * v + m * v ^ 2 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) h1
    exact ⟨h0, (pow_dvd_ediv_iff hp h0).mpr h1, h2, h3⟩

/-- The neighbour at `∞`, `Q_∞ = (pn, r, m/p)`. -/
theorem nbI_iff {p : ℤ} (hp : p ≠ 0) (i : ℕ) (n r m : ℤ) :
    (p ∣ m ∧ Dvd3 (p ^ i) (p * n, r, m / p)) ↔ Dvd3 (p ^ (i + 1)) (p * (p * n), p * r, m) := by
  unfold Dvd3
  simp only [pow_succ_dvd_mul_iff hp]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h1, h2, (pow_dvd_ediv_iff hp h0).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h0 : p ∣ m := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) h3
    exact ⟨h0, h1, h2, (pow_dvd_ediv_iff hp h0).mpr h3⟩

theorem scaledV (p : ℤ) (a : ℕ) (n r m v : ℤ) :
    (p ^ a * n + p ^ a * r * v + p ^ a * m * v ^ 2, p * (p ^ a * r + 2 * (p ^ a * m) * v),
      p * (p * (p ^ a * m))) =
    (p ^ a * (n + r * v + m * v ^ 2), p ^ a * (p * (r + 2 * m * v)), p ^ a * (p * (p * m))) := by
  ext <;> simp only <;> ring

theorem scaledI (p : ℤ) (a : ℕ) (n r m : ℤ) :
    (p * (p * (p ^ a * n)), p * (p ^ a * r), p ^ a * m) =
    (p ^ a * (p * (p * n)), p ^ a * (p * r), p ^ a * m) := by
  ext <;> simp only <;> ring

/-- The number of neighbours of `Q` (integral, and divisible by `p^i`). -/
noncomputable def cntN (p : ℕ) (n r m : ℤ) (i : ℕ) : ℕ :=
  (if (p : ℤ) ∣ m ∧ Dvd3 ((p : ℤ) ^ i) (p * n, r, m / p) then 1 else 0) +
    ((Finset.range p).filter fun v : ℕ ↦ (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 ∧
      Dvd3 ((p : ℤ) ^ i) ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m)).card

theorem dvd3_one (x : ℤ × ℤ × ℤ) : Dvd3 1 x := ⟨one_dvd _, one_dvd _, one_dvd _⟩

/-- **The local count.** For `Q = p^a Q₀` with `Q₀` primitive at `p`, the number of neighbours
divisible by `p^i` is `p + 1` (`i < a`), the root count `ν` (`i = a`), `ε` (`i = a + 1`). -/
theorem cntN_eq {p : ℕ} (hp : p.Prime) {n r m : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m)) (a i : ℕ) (hi : i ≤ a + 1) :
    cntN p ((p : ℤ) ^ a * n) ((p : ℤ) ^ a * r) ((p : ℤ) ^ a * m) i =
      if i + 1 ≤ a then p + 1 else if i = a then rootNum p n r m else epsNum p n r m := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold cntN
  simp_rw [nbI_iff hp0, nbV_iff hp0,
    scaledV, scaledI, dvd3_pow_mul hp0]
  by_cases h1 : i + 1 ≤ a
  · rw [if_pos h1]
    simp only [h1, true_or, ite_true]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_range]
    ring
  rw [if_neg h1]
  simp only [h1, false_or]
  by_cases h2 : i = a
  · subst h2
    rw [if_pos rfl, show i + 1 - i = 1 by omega, pow_one]
    unfold rootNum Dvd3
    simp only [dvd_mul_right, and_true, true_and]
  · rw [if_neg h2, show i + 1 - a = 2 by omega]
    unfold epsNum Dvd3
    have e2 : ∀ x : ℤ, (p : ℤ) ^ 2 ∣ (p : ℤ) * x ↔ (p : ℤ) ∣ x := fun x ↦ by
      simpa using pow_succ_dvd_mul_iff hp0 (i := 1) (x := x)
    simp only [e2, ← mul_assoc, ← pow_two, dvd_mul_right, and_true, true_and]
    done

/-! ### Contents away from `p`, discriminants, and the top divisibility -/

theorem dvd_pow_mul_iff_of_isCoprime {e P : ℤ} (h : IsCoprime e P) (j : ℕ) (x : ℤ) :
    e ∣ P ^ j * x ↔ e ∣ x :=
  ⟨fun hd ↦ (h.pow_right (n := j)).dvd_of_dvd_mul_left hd, fun hd ↦ dvd_mul_of_dvd_right hd _⟩

theorem dvd_ediv_iff_of_isCoprime {e P : ℤ} (h : IsCoprime e P) (hP : P ≠ 0) {x : ℤ} (hx : P ∣ x) :
    e ∣ x / P ↔ e ∣ x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Int.mul_ediv_cancel_left _ hP]
  simpa using (dvd_pow_mul_iff_of_isCoprime h 1 y).symm

theorem dvd3_scaled_iff {e P : ℤ} (h : IsCoprime e P) (j : ℕ) (x y z : ℤ) :
    Dvd3 e (P ^ j * x, P ^ j * y, P ^ j * z) ↔ Dvd3 e (x, y, z) := by
  unfold Dvd3; simp only [dvd_pow_mul_iff_of_isCoprime h]

theorem dvd3_nbV_iff {e P : ℤ} (h : IsCoprime e P) (hP : P ≠ 0) {n r m v : ℤ}
    (hc : P ∣ n + r * v + m * v ^ 2) :
    Dvd3 e ((n + r * v + m * v ^ 2) / P, r + 2 * m * v, P * m) ↔ Dvd3 e (n, r, m) := by
  unfold Dvd3
  simp only
  rw [dvd_ediv_iff_of_isCoprime h hP hc, show P * m = P ^ 1 * m by ring,
    dvd_pow_mul_iff_of_isCoprime h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : e ∣ r := by
      have := dvd_sub h2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 2) v)
      simpa using this
    refine ⟨?_, hr, h3⟩
    have := dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_left hr v)) (dvd_mul_of_dvd_left h3 (v ^ 2))
    rwa [show n + r * v + m * v ^ 2 - r * v - m * v ^ 2 = n by ring] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨dvd_add (dvd_add h1 (dvd_mul_of_dvd_left h2 v)) (dvd_mul_of_dvd_left h3 _),
      dvd_add h2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 2) v), h3⟩

theorem dvd3_nbI_iff {e P : ℤ} (h : IsCoprime e P) (hP : P ≠ 0) {n r m : ℤ} (hc : P ∣ m) :
    Dvd3 e (P * n, r, m / P) ↔ Dvd3 e (n, r, m) := by
  unfold Dvd3
  simp only
  rw [dvd_ediv_iff_of_isCoprime h hP hc, show P * n = P ^ 1 * n by ring,
    dvd_pow_mul_iff_of_isCoprime h]

theorem disc3_scaled (P : ℤ) (j : ℕ) (x y z : ℤ) :
    disc3 (P ^ j * x, P ^ j * y, P ^ j * z) = P ^ (2 * j) * disc3 (x, y, z) := by
  unfold disc3; simp only; ring

theorem disc3_nbV {P : ℤ} (hP : P ≠ 0) {n r m v : ℤ} (hc : P ∣ n + r * v + m * v ^ 2) :
    disc3 ((n + r * v + m * v ^ 2) / P, r + 2 * m * v, P * m) = disc3 (n, r, m) := by
  obtain ⟨y, hy⟩ := hc
  rw [hy, Int.mul_ediv_cancel_left _ hP]
  unfold disc3; simp only
  linear_combination (-4 * m) * hy

theorem disc3_nbI {P : ℤ} (hP : P ≠ 0) {n r m : ℤ} (hc : P ∣ m) :
    disc3 (P * n, r, m / P) = disc3 (n, r, m) := by
  obtain ⟨y, rfl⟩ := hc
  rw [Int.mul_ediv_cancel_left _ hP]
  unfold disc3; simp only; ring

theorem ediv_sq_pow {P e : ℤ} (hP : P ≠ 0) (he : e ≠ 0) (N : ℤ) {i j : ℕ} (h : i ≤ j) :
    P ^ (2 * j) * (e ^ 2 * N) / (e * P ^ i) ^ 2 = P ^ (2 * (j - i)) * N := by
  have : P ^ (2 * j) * (e ^ 2 * N) = (e * P ^ i) ^ 2 * (P ^ (2 * (j - i)) * N) := by
    rw [show 2 * j = 2 * i + 2 * (j - i) by omega, pow_add]; ring
  rw [this, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero he (pow_ne_zero _ hP)))]

theorem ediv_sq_pow_top {P e : ℤ} (hP : P ≠ 0) (he : e ≠ 0) (N : ℤ) (j : ℕ) :
    P ^ (2 * j) * (e ^ 2 * N) / (e * P ^ (j + 1)) ^ 2 = N / P ^ 2 := by
  have h1 : P ^ (2 * j) * (e ^ 2 * N) = (e * P ^ j) ^ 2 * N := by ring
  have h2 : (e * P ^ (j + 1)) ^ 2 = (e * P ^ j) ^ 2 * P ^ 2 := by ring
  rw [h1, h2, Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem cont3_ne_zero_of {P : ℕ} {j : ℕ} {t : ℤ × ℤ × ℤ} (h : ¬ Dvd3 ((P : ℤ) ^ j) t) :
    cont3 t ≠ 0 := by
  intro h0
  apply h
  have : (P ^ j : ℕ) ∣ cont3 t := by rw [h0]; exact dvd_zero _
  have := dvd_cont3_iff.mp this
  push_cast at this
  exact this

theorem no_cube_V {P : ℤ} (hPp : Prime P) {n r m : ℤ} (hprim : ¬ (P ∣ n ∧ P ∣ r ∧ P ∣ m)) (v : ℤ) :
    ¬ Dvd3 (P ^ 3) (n + r * v + m * v ^ 2, P * (r + 2 * m * v), P * (P * m)) := by
  rintro ⟨h1, h2, h3⟩
  have hP : P ≠ 0 := hPp.ne_zero
  have hm : P ∣ m := by
    have : P ^ 3 = P * (P * P) := by ring
    rw [this, mul_dvd_mul_iff_left hP, mul_dvd_mul_iff_left hP] at h3; exact h3
  have hr : P ∣ r := by
    have : P ∣ r + 2 * m * v := by
      have : P ^ 3 = P * (P * P) := by ring
      rw [this, mul_dvd_mul_iff_left hP] at h2
      exact dvd_trans (dvd_mul_right P P) h2
    have := dvd_sub this (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm 2) v)
    simpa using this
  have hn : P ∣ n := by
    have h0 : P ∣ n + r * v + m * v ^ 2 := dvd_trans (dvd_pow_self P (by norm_num)) h1
    have := dvd_sub (dvd_sub h0 (dvd_mul_of_dvd_left hr v)) (dvd_mul_of_dvd_left hm (v ^ 2))
    rwa [show n + r * v + m * v ^ 2 - r * v - m * v ^ 2 = n by ring] at this
  exact hprim ⟨hn, hr, hm⟩

theorem no_cube_I {P : ℤ} (hPp : Prime P) {n r m : ℤ} (hprim : ¬ (P ∣ n ∧ P ∣ r ∧ P ∣ m)) :
    ¬ Dvd3 (P ^ 3) (P * (P * n), P * r, m) := by
  rintro ⟨h1, h2, h3⟩
  have hP : P ≠ 0 := hPp.ne_zero
  have e3 : P ^ 3 = P * (P * P) := by ring
  rw [e3, mul_dvd_mul_iff_left hP, mul_dvd_mul_iff_left hP] at h1
  rw [e3, mul_dvd_mul_iff_left hP] at h2
  exact hprim ⟨h1, dvd_trans (dvd_mul_right P P) h2,
    dvd_trans (dvd_pow_self P (by norm_num)) h3⟩

theorem mod4_sq_mul {N : ℤ} (hN : N % 4 = 0 ∨ N % 4 = 3) (t : ℤ) :
    (t ^ 2 * N) % 4 = 0 ∨ (t ^ 2 * N) % 4 = 3 := by
  obtain ⟨u, rfl | rfl⟩ := Int.even_or_odd' t
  · have : (2 * u) ^ 2 * N = 4 * (u ^ 2 * N) := by ring
    rw [this]; omega
  · have : (2 * u + 1) ^ 2 * N = 4 * ((u ^ 2 + u) * N) + N := by ring
    rw [this]; omega

theorem disc3_mod4 (x y z : ℤ) : disc3 (x, y, z) % 4 = 0 ∨ disc3 (x, y, z) % 4 = 3 := by
  unfold disc3; simp only
  obtain ⟨u, rfl | rfl⟩ := Int.even_or_odd' y
  · have : 4 * x * z - (2 * u) ^ 2 = 4 * (x * z - u ^ 2) := by ring
    rw [this]; omega
  · have : 4 * x * z - (2 * u + 1) ^ 2 = 4 * (x * z - u ^ 2 - u - 1) + 3 := by ring
    rw [this]; omega

/-! ### Expanding the four terms of `T(p)` -/

theorem isCoprime_of_coprime {p e : ℕ} (he : Nat.Coprime p e) : IsCoprime (e : ℤ) (p : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr he.symm

theorem dvd3_of_pow {P : ℤ} {t : ℕ} (ht : 1 ≤ t) {x : ℤ × ℤ × ℤ} (h : Dvd3 (P ^ t) x) : Dvd3 P x :=
  have hd : P ∣ P ^ t := dvd_pow_self P (by omega)
  ⟨dvd_trans hd h.1, dvd_trans hd h.2.1, dvd_trans hd h.2.2⟩

/-- The divisors `e` of `g'` divide `Q₀`, and `disc Q₀ = e² · disc(Q₀/e)`. -/
theorem disc3_div {p : ℕ} {n₀ r₀ m₀ : ℤ} {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) {e : ℕ}
    (he : e ∈ g'.divisors) :
    disc3 (n₀, r₀, m₀) = (e : ℤ) ^ 2 * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2) ∧
      (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2 % 4 = 0 ∨ disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2 % 4 = 3) := by
  have he' := Nat.dvd_of_mem_divisors he
  have hd : Dvd3 (e : ℤ) (n₀, r₀, m₀) := (hH e (Nat.Coprime.coprime_dvd_right he' hg')).mpr he'
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hd
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  have h1 : disc3 (n₀, r₀, m₀) = (e : ℤ) ^ 2 * disc3 (x, y, z) := by
    unfold disc3; simp only at hx hy hz ⊢; rw [hx, hy, hz]; ring
  rw [h1, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 he0)]
  exact ⟨rfl, disc3_mod4 x y z⟩

/-- `A(p^j Q₀)` for `j ≤ a + 1`. -/
theorem maassA_scaled {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a j : ℕ)
    (hj : j ≤ a + 1) :
    maassA k c ((p : ℤ) ^ j * n₀, (p : ℤ) ^ j * r₀, (p : ℤ) ^ j * m₀) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), if i ≤ j then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (j - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2)) else 0 := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hB : ¬ Dvd3 ((p : ℤ) ^ (a + 1 + 1)) ((p : ℤ) ^ j * n₀, (p : ℤ) ^ j * r₀, (p : ℤ) ^ j * m₀) := by
    rw [dvd3_pow_mul hP0]
    rintro (h | h)
    · omega
    · exact hprim (dvd3_of_pow (by omega) h)
  have hHX : ∀ e : ℕ, Nat.Coprime p e →
      (Dvd3 (e : ℤ) ((p : ℤ) ^ j * n₀, (p : ℤ) ^ j * r₀, (p : ℤ) ^ j * m₀) ↔ e ∣ g') := by
    intro e he
    rw [dvd3_scaled_iff (isCoprime_of_coprime he)]
    exact hH e he
  rw [maassA_split hp k c hg' (cont3_ne_zero_of hB) hHX hB]
  refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : Dvd3 ((p : ℤ) ^ i) ((p : ℤ) ^ j * n₀, (p : ℤ) ^ j * r₀, (p : ℤ) ^ j * m₀) ↔ i ≤ j := by
    rw [dvd3_pow_mul hP0]
    constructor
    · rintro (h | h)
      · exact h
      · by_contra hij
        exact hprim (dvd3_of_pow (by omega) h)
    · exact Or.inl
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  simp only [hiff]
  split_ifs with h
  · congr 2
    rw [disc3_scaled, (disc3_div hg' hH he).1, ediv_sq_pow hP0 he0 _ h,
      ← (disc3_div hg' hH he).1]
  · rfl

/-- `A(Q_v)` for an integral finite neighbour of `Q = p^a Q₀`. -/
theorem maassA_nbV {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ) (v : ℤ)
    (hc : (p : ℤ) ∣ (p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * v ^ 2) :
    maassA k c (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * v ^ 2) / p,
        (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2),
        if Dvd3 ((p : ℤ) ^ i) (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * v ^ 2) / p,
          (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2) else 0 := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hB : ¬ Dvd3 ((p : ℤ) ^ (a + 1 + 1))
      (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * v ^ 2) / p,
        (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) := by
    intro h
    have := (nbV_iff hP0 (a + 1 + 1) _ _ _ v).mp ⟨hc, h⟩
    rw [scaledV, dvd3_pow_mul hP0] at this
    rcases this with h | h
    · omega
    · rw [show a + 1 + 1 + 1 - a = 3 by omega] at h
      exact no_cube_V hPp hprim v h
  have hHX : ∀ e : ℕ, Nat.Coprime p e →
      (Dvd3 (e : ℤ) (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * v ^ 2) / p,
        (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) ↔ e ∣ g') := by
    intro e he
    rw [dvd3_nbV_iff (isCoprime_of_coprime he) hP0 hc, dvd3_scaled_iff (isCoprime_of_coprime he)]
    exact hH e he
  rw [maassA_split hp k c hg' (cont3_ne_zero_of hB) hHX hB]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [disc3_nbV hP0 hc, disc3_scaled]

/-- `A(Q_∞)` for the neighbour at `∞` of `Q = p^a Q₀`, when integral. -/
theorem maassA_nbI {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ)
    (hc : (p : ℤ) ∣ (p : ℤ) ^ a * m₀) :
    maassA k c (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2),
        if Dvd3 ((p : ℤ) ^ i) (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2) else 0 := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hB : ¬ Dvd3 ((p : ℤ) ^ (a + 1 + 1))
      (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) := by
    intro h
    have := (nbI_iff hP0 (a + 1 + 1) _ _ _).mp ⟨hc, h⟩
    rw [scaledI, dvd3_pow_mul hP0] at this
    rcases this with h | h
    · omega
    · rw [show a + 1 + 1 + 1 - a = 3 by omega] at h
      exact no_cube_I hPp hprim h
  have hHX : ∀ e : ℕ, Nat.Coprime p e →
      (Dvd3 (e : ℤ) (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) ↔ e ∣ g') := by
    intro e he
    rw [dvd3_nbI_iff (isCoprime_of_coprime he) hP0 hc, dvd3_scaled_iff (isCoprime_of_coprime he)]
    exact hH e he
  rw [maassA_split hp k c hg' (cont3_ne_zero_of hB) hHX hB]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [disc3_nbI hP0 hc, disc3_scaled]

/-- **The neighbour terms** of `T(p)` at `Q = p^a Q₀`, grouped by the content counts. -/
theorem nb_sum {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ) (s : ℂ) :
    ((if (p : ℤ) ∣ (p : ℤ) ^ a * m₀ then
        s * maassA k c (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) else 0) +
      ∑ v ∈ Finset.range p,
        if (p : ℤ) ∣ (p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2 then
          s * maassA k c (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2) / p,
            (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) else 0) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2),
        s * (cntN p ((p : ℤ) ^ a * n₀) ((p : ℤ) ^ a * r₀) ((p : ℤ) ^ a * m₀) i : ℂ) *
          ((e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
            c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2)) := by
  classical
  set F : ℕ → ℕ → ℂ := fun e i ↦ (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
    c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2) with hF
  have hI : (if (p : ℤ) ∣ (p : ℤ) ^ a * m₀ then
      s * maassA k c (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p) else 0) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), s * (if (p : ℤ) ∣ (p : ℤ) ^ a * m₀ ∧
        Dvd3 ((p : ℤ) ^ i) (p * ((p : ℤ) ^ a * n₀), (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀ / p)
          then (1 : ℂ) else 0) * F e i := by
    by_cases hc : (p : ℤ) ∣ (p : ℤ) ^ a * m₀
    · rw [if_pos hc, maassA_nbI hp k c hprim hg' hH a hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hc, true_and, hF]
      split_ifs <;> ring
    · rw [if_neg hc]; simp [hc]
  have hV : ∀ v ∈ Finset.range p,
      (if (p : ℤ) ∣ (p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2 then
          s * maassA k c (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2) / p,
            (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀)) else 0) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), s * (if (p : ℤ) ∣ (p : ℤ) ^ a * n₀ +
          (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2 ∧
        Dvd3 ((p : ℤ) ^ i) (((p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2) / p,
            (p : ℤ) ^ a * r₀ + 2 * ((p : ℤ) ^ a * m₀) * v, p * ((p : ℤ) ^ a * m₀))
          then (1 : ℂ) else 0) * F e i := by
    intro v _
    by_cases hc : (p : ℤ) ∣ (p : ℤ) ^ a * n₀ + (p : ℤ) ^ a * r₀ * v + (p : ℤ) ^ a * m₀ * (v : ℤ) ^ 2
    · rw [if_pos hc, maassA_nbV hp k c hprim hg' hH a v hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hc, true_and, hF]
      split_ifs <;> ring
    · rw [if_neg hc]; simp [hc]
  rw [hI, Finset.sum_congr rfl hV]
  have hVV : ∀ (G : ℕ → ℕ → ℕ → ℂ), ∑ v ∈ Finset.range p, ∑ e ∈ g'.divisors,
      ∑ i ∈ Finset.range (a + 2), G v e i =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), ∑ v ∈ Finset.range p, G v e i := by
    intro G
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
  rw [hVV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole]
  simp only [cntN, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- The term `p^{2k−3} A(Q/p)` of `T(p)` at `Q = p^a Q₀`. -/
theorem T2_eq {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ) (t : ℂ) :
    (if (p : ℤ) ∣ (p : ℤ) ^ a * n₀ ∧ (p : ℤ) ∣ (p : ℤ) ^ a * r₀ ∧ (p : ℤ) ∣ (p : ℤ) ^ a * m₀ then
        t * maassA k c ((p : ℤ) ^ a * n₀ / p, (p : ℤ) ^ a * r₀ / p, (p : ℤ) ^ a * m₀ / p) else 0) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), if i + 1 ≤ a then
        t * ((e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (a - 1 - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2))) else 0 := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases a with
  | zero =>
    rw [if_neg (by simpa using hprim)]
    simp
  | succ b =>
    have hpd : ∀ x : ℤ, (p : ℤ) ∣ (p : ℤ) ^ (b + 1) * x :=
      fun x ↦ dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero b)) x
    rw [if_pos ⟨hpd _, hpd _, hpd _⟩]
    have hd : ∀ x : ℤ, (p : ℤ) ^ (b + 1) * x / p = (p : ℤ) ^ b * x := fun x ↦ by
      rw [pow_succ, mul_comm ((p : ℤ) ^ b), mul_assoc, Int.mul_ediv_cancel_left _ hP0]
    rw [hd, hd, hd, maassA_scaled hp k c hprim hg' hH (b + 1) b (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ≤ b
    · rw [if_pos h, if_pos (by omega), show b + 1 - 1 - i = b - i by omega]
    · rw [if_neg h, if_neg (by omega), mul_zero]

/-! ### Kohnen's relation, one divisor at a time -/

/-- `c` is an eigenvector of Kohnen's `T(p²)` with eigenvalue `l0`. -/
def KohnenEigen (p : ℕ) (k : ℤ) (c : ℤ → ℂ) (l0 : ℂ) : Prop :=
  ∀ N : ℤ, N % 4 = 0 ∨ N % 4 = 3 →
    c ((p : ℤ) ^ 2 * N) + (kronDisc (-N) p : ℂ) * (p : ℂ) ^ (k - 2) * c N +
      (p : ℂ) ^ (2 * k - 3) * (if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0) = l0 * c N

/-- `c` vanishes off the discriminants `N ≡ 0, 3 mod 4`. -/
def DiscSupported (c : ℤ → ℂ) : Prop := ∀ N : ℤ, N % 4 = 1 ∨ N % 4 = 2 → c N = 0

theorem per_e {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (l0 : ℂ) (hK : KohnenEigen p k c l0)
    (hc4 : DiscSupported c) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ) {e : ℕ}
    (he : e ∈ g'.divisors) :
    ∑ i ∈ Finset.range (a + 2), (if i ≤ a + 1 then (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
        c ((p : ℤ) ^ (2 * (a + 1 - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2)) else 0) +
      ∑ i ∈ Finset.range (a + 2), (if i + 1 ≤ a then
        (p : ℂ) ^ (2 * k - 3) * ((e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (a - 1 - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2))) else 0) +
      ∑ i ∈ Finset.range (a + 2),
        (p : ℂ) ^ (k - 2) * (cntN p ((p : ℤ) ^ a * n₀) ((p : ℤ) ^ a * r₀) ((p : ℤ) ^ a * m₀) i : ℂ) *
          ((e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
            c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2)) =
      (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) *
        ∑ i ∈ Finset.range (a + 2), (if i ≤ a then (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (a - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2)) else 0) := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  have hcop : Nat.Coprime p e := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hg'
  set s : ℂ := (p : ℂ) ^ (k - 2) with hs
  have hq : (p : ℂ) ^ (k - 1) = p * s := by
    rw [hs, ← zpow_one_add₀ hp0]; congr 1; ring
  have h23 : (p : ℂ) ^ (2 * k - 3) = p * s ^ 2 := by
    rw [hs, ← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ hp0]; congr 1; push_cast; ring
  obtain ⟨hD, hmod⟩ := disc3_div hg' hH he
  set N : ℤ := disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2 with hN
  set x : ℕ → ℂ := fun j ↦ c ((p : ℤ) ^ (2 * j) * N) with hx
  set E : ℂ := (e : ℂ) ^ (k - 1) with hE
  set nu : ℂ := (rootNum p n₀ r₀ m₀ : ℂ) with hnu
  set eps : ℂ := (epsNum p n₀ r₀ m₀ : ℂ) with heps
  set y : ℂ := if (p : ℤ) ^ 2 ∣ N then c (N / (p : ℤ) ^ 2) else 0 with hy
  -- Kohnen's relation at `p ∣ N`
  have hrec : ∀ j, x (j + 2) = l0 * x (j + 1) - p * s ^ 2 * x j := by
    intro j
    have hN4 : ((p : ℤ) ^ (2 * (j + 1)) * N) % 4 = 0 ∨ ((p : ℤ) ^ (2 * (j + 1)) * N) % 4 = 3 := by
      rw [show (p : ℤ) ^ (2 * (j + 1)) = ((p : ℤ) ^ (j + 1)) ^ 2 by ring]
      exact mod4_sq_mul hmod _
    have h := hK _ hN4
    have hdvd : (p : ℤ) ∣ -((p : ℤ) ^ (2 * (j + 1)) * N) :=
      (dvd_neg).mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have hsq : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (2 * (j + 1)) * N :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [kronDisc_of_dvd hp hdvd, if_pos hsq] at h
    have e1 : (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * (j + 1)) * N) = (p : ℤ) ^ (2 * (j + 2)) * N := by ring
    have e2 : (p : ℤ) ^ (2 * (j + 1)) * N / (p : ℤ) ^ 2 = (p : ℤ) ^ (2 * j) * N := by
      rw [show (p : ℤ) ^ (2 * (j + 1)) * N = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j) * N) by ring,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hP0)]
    rw [e1, e2, h23] at h
    simp only [hx]
    push_cast at h
    linear_combination h
  -- Kohnen's relation at `N`
  have hkron : (kronDisc (-N) p : ℂ) = nu - 1 := by
    have h1 := rootNum_eq hp hprim
    have h2 : r₀ ^ 2 - 4 * n₀ * m₀ = (-N) * (e : ℤ) ^ 2 := by
      have : disc3 (n₀, r₀, m₀) = 4 * n₀ * m₀ - r₀ ^ 2 := rfl
      linear_combination this - hD
    rw [h2, kronDisc_mul_sq hp _ hcop] at h1
    rw [hnu]
    have : (kronDisc (-N) p : ℤ) = (rootNum p n₀ r₀ m₀ : ℤ) - 1 := by linarith
    exact_mod_cast this
  have h1 : x 1 = l0 * x 0 - (nu - 1) * s * x 0 - p * s ^ 2 * y := by
    have h := hK N hmod
    rw [hkron, h23] at h
    show c ((p : ℤ) ^ (2 * 1) * N) = l0 * c ((p : ℤ) ^ (2 * 0) * N) -
      (nu - 1) * s * c ((p : ℤ) ^ (2 * 0) * N) - p * s ^ 2 * y
    rw [show (p : ℤ) ^ (2 * 1) * N = (p : ℤ) ^ 2 * N by ring, show (p : ℤ) ^ (2 * 0) * N = N by ring]
    linear_combination h
  -- the neighbour divisible by `p²`
  have hez : eps * c (N / (p : ℤ) ^ 2) = y := by
    have hDN : 4 * n₀ * m₀ - r₀ ^ 2 = (e : ℤ) ^ 2 * N := hD
    by_cases hdiv : (p : ℤ) ^ 2 ∣ N
    · rw [hy, if_pos hdiv]
      by_cases hz : c (N / (p : ℤ) ^ 2) = 0
      · rw [hz, mul_zero]
      · have hm4 : N / (p : ℤ) ^ 2 % 4 = 0 ∨ N / (p : ℤ) ^ 2 % 4 = 3 := by
          by_contra hcon
          apply hz; apply hc4; omega
        have hε : epsNum p n₀ r₀ m₀ = 1 := by
          apply epsNum_eq_one hp hprim
          · rw [hDN]; exact dvd_mul_of_dvd_right hdiv _
          · obtain ⟨w, hw⟩ := hdiv
            rw [hDN, hw, show (e : ℤ) ^ 2 * ((p : ℤ) ^ 2 * w) = (p : ℤ) ^ 2 * ((e : ℤ) ^ 2 * w) by ring,
              Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hP0)]
            rw [hw, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hP0)] at hm4
            exact mod4_sq_mul hm4 _
        rw [heps, hε]; simp
    · rw [hy, if_neg hdiv]
      have hε : epsNum p n₀ r₀ m₀ = 0 := by
        by_contra hne
        apply hdiv
        have h1 := sq_dvd_disc_of_epsNum hne
        rw [hDN] at h1
        have hc2 : IsCoprime ((p : ℤ) ^ 2) ((e : ℤ) ^ 2) :=
          ((Nat.isCoprime_iff_coprime.mpr hcop).pow_left).pow_right
        exact hc2.dvd_of_dvd_mul_left h1
      rw [heps, hε]; simp
  have key := seq_identity x p s l0 nu eps (c (N / (p : ℤ) ^ 2)) y a hrec h1 hez
  -- the counts and the values
  have hcnt : ∀ i ∈ Finset.range (a + 2),
      (cntN p ((p : ℤ) ^ a * n₀) ((p : ℤ) ^ a * r₀) ((p : ℤ) ^ a * m₀) i : ℂ) =
        if i + 1 ≤ a then (p : ℂ) + 1 else if i = a then nu else eps := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [cntN_eq hp hprim a i (by omega)]
    split_ifs <;> push_cast <;> rfl
  have hval : ∀ i ∈ Finset.range (a + 2),
      c ((p : ℤ) ^ (2 * a) * disc3 (n₀, r₀, m₀) / ((e : ℤ) * (p : ℤ) ^ i) ^ 2) =
        if i ≤ a then x (a - i) else c (N / (p : ℤ) ^ 2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hD]
    split_ifs with h
    · simp only [hx]; rw [ediv_sq_pow hP0 he0 N h]
    · rw [show i = a + 1 by omega, ediv_sq_pow_top hP0 he0 N a]
  calc _ = E * ∑ i ∈ Finset.range (a + 2), (p * s) ^ i * (x (a + 1 - i) +
        (if i + 1 ≤ a then p * s ^ 2 * x (a - 1 - i) else 0) +
        s * (if i + 1 ≤ a then (p : ℂ) + 1 else if i = a then nu else eps) *
          (if i ≤ a then x (a - i) else c (N / (p : ℤ) ^ 2))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hcnt i hi, hval i hi, hq, h23]
        have hi' := Finset.mem_range.mp hi
        simp only [hx, hE]
        rw [if_pos (show i ≤ a + 1 by omega)]
        split_ifs <;> ring
    _ = E * ((l0 + p * s + s) * ∑ i ∈ Finset.range (a + 2), (p * s) ^ i *
        (if i ≤ a then x (a - i) else 0)) := by rw [key]
    _ = _ := by
        rw [hq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hx, hE]
        split_ifs <;> ring

/-! ### The theorem -/

/-- The right side of `coeff₂_hecke`, for any function `A` of `(n, r, m)`. -/
noncomputable def heckeRHS (k : ℤ) (p : ℕ) (A : ℤ × ℤ × ℤ → ℂ) (n r m : ℤ) : ℂ :=
  A (p * n, p * r, p * m) +
    (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
      (p : ℂ) ^ (2 * k - 3) * A (n / p, r / p, m / p) else 0) +
    (if (p : ℤ) ∣ m then (p : ℂ) ^ (k - 2) * A (p * n, r, m / p) else 0) +
    ∑ v ∈ Finset.range p, if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
      (p : ℂ) ^ (k - 2) * A ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m) else 0

theorem coeff₂_hecke_eq_heckeRHS {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ}
    (F : SiegelModularForm (Fin 2) k) (n r m : ℤ) :
    (hecke k p F).coeff₂ (n, r, m) = heckeRHS k p F.coeff₂ n r m :=
  coeff₂_hecke hp F n r m

theorem heckeRHS_maassA_local {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (l0 : ℂ)
    (hK : KohnenEigen p k c l0) (hc4 : DiscSupported c) {n₀ r₀ m₀ : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀)) {g' : ℕ} (hg' : Nat.Coprime p g')
    (hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ g')) (a : ℕ) :
    heckeRHS k p (maassA k c) ((p : ℤ) ^ a * n₀) ((p : ℤ) ^ a * r₀) ((p : ℤ) ^ a * m₀) =
      (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) *
        maassA k c ((p : ℤ) ^ a * n₀, (p : ℤ) ^ a * r₀, (p : ℤ) ^ a * m₀) := by
  have hT1 : maassA k c ((p : ℤ) * ((p : ℤ) ^ a * n₀), (p : ℤ) * ((p : ℤ) ^ a * r₀),
      (p : ℤ) * ((p : ℤ) ^ a * m₀)) =
      ∑ e ∈ g'.divisors, ∑ i ∈ Finset.range (a + 2), if i ≤ a + 1 then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (a + 1 - i)) * (disc3 (n₀, r₀, m₀) / (e : ℤ) ^ 2)) else 0 := by
    have h : ∀ x : ℤ, (p : ℤ) * ((p : ℤ) ^ a * x) = (p : ℤ) ^ (a + 1) * x := fun x ↦ by ring
    rw [h, h, h]
    exact maassA_scaled hp k c hprim hg' hH a (a + 1) le_rfl
  unfold heckeRHS
  rw [hT1, T2_eq hp k c hprim hg' hH a, add_assoc, nb_sum hp k c hprim hg' hH a,
    maassA_scaled hp k c hprim hg' hH a a (by omega), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  exact per_e hp k c l0 hK hc4 hprim hg' hH a he

/-- **The Hecke eigenvalue of a Maass form, from its coefficients.** If `c` vanishes off the
discriminants and satisfies Kohnen's `T(p²)` relation with eigenvalue `l0`, then `T(p)` multiplies
`A(n, r, m) = Σ_{d ∣ (n, r, m)} d^{k−1} c((4nm − r²)/d²)` by `l0 + p^{k−1} + p^{k−2}`, at every
`(n, r, m)` and every prime `p`. -/
theorem heckeRHS_maassA {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (l0 : ℂ)
    (hK : KohnenEigen p k c l0) (hc4 : DiscSupported c) (n r m : ℤ) :
    heckeRHS k p (maassA k c) n r m =
      (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * maassA k c (n, r, m) := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h0 : cont3 (n, r, m) = 0
  · have hz : n = 0 ∧ r = 0 ∧ m = 0 := by
      unfold cont3 at h0
      simp only [Int.gcd_eq_zero_iff, Int.natCast_eq_zero] at h0
      exact ⟨h0.1, h0.2⟩
    obtain ⟨rfl, rfl, rfl⟩ := hz
    simp [heckeRHS, maassA, cont3]
  obtain ⟨G, hG⟩ : ∃ G, G = cont3 (n, r, m) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = G.factorization p := ⟨_, rfl⟩
  have hG0 : G ≠ 0 := hG ▸ h0
  have hpa : Dvd3 ((p : ℤ) ^ a) (n, r, m) := by
    have := Nat.ordProj_dvd G p
    rw [← ha, hG, dvd_cont3_iff] at this
    push_cast at this; exact this
  obtain ⟨⟨n₀, hn⟩, ⟨r₀, hr⟩, ⟨m₀, hm⟩⟩ := hpa
  simp only at hn hr hm
  have hprim : ¬ ((p : ℤ) ∣ n₀ ∧ (p : ℤ) ∣ r₀ ∧ (p : ℤ) ∣ m₀) := by
    intro h
    apply Nat.pow_succ_factorization_not_dvd hG0 hp
    rw [← ha, hG, dvd_cont3_iff]
    push_cast
    rw [hn, hr, hm, pow_succ]
    exact ⟨mul_dvd_mul_left _ h.1, mul_dvd_mul_left _ h.2.1, mul_dvd_mul_left _ h.2.2⟩
  have hg' : Nat.Coprime p (ordCompl[p] G) := Nat.coprime_ordCompl hp hG0
  have hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n₀, r₀, m₀) ↔ e ∣ ordCompl[p] G) := by
    intro e he
    rw [← dvd3_scaled_iff (isCoprime_of_coprime he) a, ← hn, ← hr, ← hm, ← dvd_cont3_iff, ← hG]
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self G p]
    exact (Nat.Coprime.pow_right _ he.symm).dvd_mul_left
  rw [hn, hr, hm]
  exact heckeRHS_maassA_local hp k c l0 hK hc4 hprim hg' hH a

/-! ### Siegel modular forms with Maass coefficients -/

/-- The coefficients of the lift: `A(n, r, m)` for `n > 0`, and `0` otherwise. -/
noncomputable def maassG (k : ℤ) (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) : ℂ :=
  if 0 < t.1 then maassA k c t else 0

theorem maassA_eq_zero_of_disc_nonpos (k : ℤ) {c : ℤ → ℂ} (hneg : ∀ N ≤ 0, c N = 0)
    {t : ℤ × ℤ × ℤ} (h : disc3 t ≤ 0) : maassA k c t = 0 := by
  unfold maassA
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : (0 : ℤ) < (d : ℤ) ^ 2 := by
    have := Nat.pos_of_mem_divisors hd; positivity
  rw [hneg _ (Int.ediv_nonpos_of_nonpos_of_neg h hd0), mul_zero]

/-- When `D ≤ 0`, every term of `T(p)` sees only `D ≤ 0`. -/
theorem heckeRHS_eq_zero {p : ℕ} (hp : p.Prime) (k : ℤ) (A : ℤ × ℤ × ℤ → ℂ)
    (hA : ∀ t, disc3 t ≤ 0 → A t = 0) {n r m : ℤ} (hD : disc3 (n, r, m) ≤ 0) :
    heckeRHS k p A n r m = 0 := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPpos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  unfold disc3 at hD; simp only at hD
  unfold heckeRHS
  have h1 : A (p * n, p * r, p * m) = 0 := hA _ (by
    unfold disc3; simp only
    have : 4 * (↑p * n) * (↑p * m) - (↑p * r) ^ 2 = (p : ℤ) ^ 2 * (4 * n * m - r ^ 2) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hPpos.le hD)
  have h2 : (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
      (p : ℂ) ^ (2 * k - 3) * A (n / p, r / p, m / p) else 0) = 0 := by
    split_ifs with h
    · obtain ⟨⟨n', rfl⟩, ⟨r', rfl⟩, ⟨m', rfl⟩⟩ := h
      rw [Int.mul_ediv_cancel_left _ hP0, Int.mul_ediv_cancel_left _ hP0,
        Int.mul_ediv_cancel_left _ hP0, hA, mul_zero]
      unfold disc3; simp only
      by_contra hc
      have : 4 * (↑p * n') * (↑p * m') - (↑p * r') ^ 2 = (p : ℤ) ^ 2 * (4 * n' * m' - r' ^ 2) := by ring
      rw [this] at hD
      nlinarith
    · rfl
  have h3 : (if (p : ℤ) ∣ m then (p : ℂ) ^ (k - 2) * A (p * n, r, m / p) else 0) = 0 := by
    split_ifs with h
    · rw [hA, mul_zero]; rw [disc3_nbI hP0 h]; exact hD
    · rfl
  have h4 : (∑ v ∈ Finset.range p, if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
      (p : ℂ) ^ (k - 2) * A ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h
    · rw [hA, mul_zero]; rw [disc3_nbV hP0 h]; exact hD
    · rfl
  rw [h1, h2, h3, h4]; simp

theorem pos_ediv_iff {P x : ℤ} (hP : 0 < P) (h : P ∣ x) : 0 < x / P ↔ 0 < x := by
  obtain ⟨w, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left _ hP.ne']
  constructor
  · intro hw; exact mul_pos hP hw
  · intro hw; exact pos_of_mul_pos_right hw hP.le

theorem pos_iff_of_disc_pos {n r m : ℤ} (hD : 0 < 4 * n * m - r ^ 2) (v : ℤ) :
    0 < n + r * v + m * v ^ 2 ↔ 0 < n := by
  have hn : n ≠ 0 := by rintro rfl; nlinarith [sq_nonneg r]
  have key : 4 * n * (n + r * v + m * v ^ 2) = (2 * n + r * v) ^ 2 + (4 * n * m - r ^ 2) * v ^ 2 := by
    ring
  have hpos : 0 < n * (n + r * v + m * v ^ 2) := by
    by_cases hv : v = 0
    · subst hv
      rw [show n + r * 0 + m * 0 ^ 2 = n by ring]
      exact mul_self_pos.mpr hn
    · have : 0 < (4 * n * m - r ^ 2) * v ^ 2 := mul_pos hD (by positivity)
      nlinarith [sq_nonneg (2 * n + r * v)]
  constructor
  · intro h; exact pos_of_mul_pos_left hpos h.le |> fun h' ↦ by
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · nlinarith
      · exact hn'
  · intro h; exact pos_of_mul_pos_right hpos h.le

theorem maassG_eq_of_iff (k : ℤ) (c : ℤ → ℂ) {t : ℤ × ℤ × ℤ} {n : ℤ} (h : 0 < t.1 ↔ 0 < n) :
    maassG k c t = if 0 < n then maassA k c t else 0 := by
  unfold maassG
  by_cases hn : 0 < n <;> simp [hn, h]

/-- **The lift is an eigenform on coefficients**: the coefficients `A(n, r, m)` for `n > 0` (and
`0` otherwise) are multiplied by `l0 + p^{k−1} + p^{k−2}`. -/
theorem heckeRHS_maassG {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (l0 : ℂ)
    (hK : KohnenEigen p k c l0) (hc4 : DiscSupported c) (hneg : ∀ N ≤ 0, c N = 0) (n r m : ℤ) :
    heckeRHS k p (maassG k c) n r m =
      (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * maassG k c (n, r, m) := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hGz : ∀ t, disc3 t ≤ 0 → maassG k c t = 0 := fun t ht ↦ by
    unfold maassG; split_ifs
    · exact maassA_eq_zero_of_disc_nonpos k hneg ht
    · rfl
  by_cases hD : disc3 (n, r, m) ≤ 0
  · rw [heckeRHS_eq_zero hp k _ hGz hD, hGz _ hD, mul_zero]
  push Not at hD
  have hD' : 0 < 4 * n * m - r ^ 2 := hD
  have s1 : 0 < (p * n, p * r, p * m).1 ↔ 0 < n := by
    simp only; exact ⟨fun h ↦ pos_of_mul_pos_right h hPpos.le, fun h ↦ mul_pos hPpos h⟩
  have s3 : 0 < (p * n, r, m / p).1 ↔ 0 < n := s1
  unfold heckeRHS
  rw [maassG_eq_of_iff k c s1, maassG_eq_of_iff k c s3]
  have e2 : (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
      (p : ℂ) ^ (2 * k - 3) * maassG k c (n / p, r / p, m / p) else 0) =
      (if (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m then
      (p : ℂ) ^ (2 * k - 3) * (if 0 < n then maassA k c (n / p, r / p, m / p) else 0) else 0) := by
    by_cases h : (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ m
    · rw [if_pos h, if_pos h]
      simp only [maassG, pos_ediv_iff hPpos h.1]
    · rw [if_neg h, if_neg h]
  have e4 : ∀ v ∈ Finset.range p, (if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
      (p : ℂ) ^ (k - 2) * maassG k c ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m) else 0) =
      (if (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2 then
      (p : ℂ) ^ (k - 2) * (if 0 < n then
        maassA k c ((n + r * v + m * (v : ℤ) ^ 2) / p, r + 2 * m * v, p * m) else 0) else 0) := by
    intro v _
    by_cases h : (p : ℤ) ∣ n + r * v + m * (v : ℤ) ^ 2
    · rw [if_pos h, if_pos h]
      simp only [maassG, pos_ediv_iff hPpos h, pos_iff_of_disc_pos hD' v]
    · rw [if_neg h, if_neg h]
  rw [e2, Finset.sum_congr rfl e4, maassG_eq_of_iff k c (n := n) (by simp only)]
  by_cases hn : 0 < n
  · simp only [hn, ite_true]
    have := heckeRHS_maassA hp k c l0 hK hc4 n r m
    unfold heckeRHS at this
    exact this
  · simp [hn]

/-- **Maass's theorem, on coefficients.** A Siegel modular form of degree two whose coefficients
are `A(n, r, m) = Σ_{d ∣ (n, r, m)} d^{k−1} c((4nm − r²)/d²)` (for `n > 0`, and `0` otherwise),
with `c` supported on the discriminants `N > 0` and an eigenvector of Kohnen's `T(p²)` with
eigenvalue `l0`, satisfies `T(p) F = (l0 + p^{k−1} + p^{k−2}) F`. -/
theorem hecke_eq_smul_of_maass {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (c : ℤ → ℂ) (l0 : ℂ)
    (hK : KohnenEigen p k c l0) (hc4 : DiscSupported c) (hneg : ∀ N ≤ 0, c N = 0)
    (F : SiegelModularForm (Fin 2) k) (hF : ∀ t, F.coeff₂ t = maassG k c t) :
    hecke k p F = (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) • F := by
  have hcoef : ∀ t, (hecke k p F).coeff₂ t =
      (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * F.coeff₂ t := by
    rintro ⟨n, r, m⟩
    rw [coeff₂_hecke_eq_heckeRHS hp, show F.coeff₂ = maassG k c from funext hF,
      heckeRHS_maassG hp k c l0 hK hc4 hneg]
  apply DFunLike.ext
  intro Z
  have h1 := (hecke k p F).hasSum_coeff₂ Z
  have h2 := (F.hasSum_coeff₂ Z).mul_left (l0 + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2))
  simp_rw [hcoef, mul_assoc] at h1
  rw [SiegelModularForm.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact h1.unique h2

end TauTrack.Siegel
