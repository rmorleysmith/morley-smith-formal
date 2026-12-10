module

public import TauTrack.SingularSeries.PluckerPrimePowers

/-!
# S65 F7: the sublattice move at bad primes

For `T = (n, r, m)` and `g = diag(1, p)` put `T[g] = (n, pr, p²m)`, the form on the index-`p`
sublattice `{y ≡ 0 mod p}`. The local Siegel series `L_p(T, X) = Σ_j S_T(p^j) X^j` obeys

  `L_p(T[g], X) = p³X² L_p(T, X) + (1 − X)(1 − p²X²)`   (`p ∤ n`),

at every prime `p`, `p = 2` included, good or bad for `T` (script `siegel_bad_prime_moves.py`, K1). With the content move
(`L_p(pT) = p²X L_p(T) + L_p(T[g])`, K2) it generates Kaufhold's polynomial from the good factor
`(1 − X)(1 + χpX)` and the ramified factor `(1 − X)(1 − p²X²)` (K3), and at `X = p^{−k}` it is the
conductor recursion in Cohen's `H(k − 1, N)` (K4).

## The proof

* `uSum T p q`: the cone sum over residues with `b` a unit,
  `U_T(q) = Σ_{b, c, x mod q, p ∤ b, q ∣ bc − x²} e(ℓ_T(b, c, x)/q)`.
* `zSum_top_eq_uSum`: **a free digit in `c`** kills the part `p ∣ b` of the cone mod `p^{k+1}`
  (`c ↦ c + p^k` keeps `bc − x²` mod `p^{k+1}` and turns the character by `e(n/p)`), so
  `Z(p^{k+1}, p^{k+1}) = U_T(p^{k+1})`; likewise `Hens_{k+2}(T) = U_T(p^{k+2})`.
* `plSum_eq_uSum`: hence, from the climbing identity, `S_T(p^{j+2}) = U_T(p^{j+2}) − U_T(p^{j+1})`
  and `S_T(p) = U_T(p) − 1`, for every `T` with `p ∤ n` and every prime `p`.
* `uSum_eq_uPar`: on the cone a unit `b` fixes `c = x²/b`, so
  `U_T(N) = Σ_{b unit, x} e((mb + nx²/b + rx)/N)`.
* `sum_xunit_eq_zero`: for `T[g]` the part with `x` a unit vanishes: with `c = x²/b` the sum is
  `Σ_{c unit} e((p²mx²/c + nc + prx)/p^K)`, and `c ↦ c + p^{K−1}` fixes `p²/c` and turns the
  character by `e(n/p)`.
* `uPar_sublattice`: the part `x = py` is `e((mb + ny²/b + ry)/p^k)` after dividing by `p²`; it
  depends only on `b` and `y` mod `p^k`, and the reductions `ℤ/p^{k+2} → ℤ/p^k` (for `b`) and
  `ℤ/p^{k+1} → ℤ/p^k` (for `y`) are `p²`- and `p`-to-one (`sum_castHom`), so
  `U_{T[g]}(p^{k+2}) = p³ U_T(p^k)` for `k ≥ 1`.
* `plSum_sublattice`: with `U_{T[g]}(p) = 0` and `U_{T[g]}(p²) = p²(p − 1)` this is the move.

## Status

Done (30 Nov 2026): the sublattice move at every prime. The content move is in
`SingularSeries/PluckerContent.lean`, the ramified base in `SingularSeries/PluckerRootCount.lean`. With these,
`SingularSeries/KaufholdCohen.lean` gives Kaufhold's polynomial for every `T` at odd `p` and the local factor of
Cohen's `H(k − 1, N)`.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

section Units

variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- `U_T(q) = Σ_{b, c, x mod q, p ∤ b, q ∣ bc − x²} e(ℓ_T(b, c, x)/q)`. -/
noncomputable def uSum (T : ℤ × ℤ × ℤ) (p q : ℕ) [NeZero q] : ℂ :=
  ∑ v : ZMod q × ZMod q × ZMod q,
    if ¬ (p : ℤ) ∣ v.1.val ∧ (q : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
      ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0

open Classical in
/-- **A free digit in `c`**: if the condition does not see the shift `c ↦ c + q'`, `q = pq'`, and
`p ∤ n`, the sum vanishes (the character turns by `e(n/p)`). -/
theorem sum_cshift_eq_zero (T : ℤ × ℤ × ℤ) {q q' : ℕ} [NeZero q] (hq : q = p * q')
    (hn : ¬ (p : ℤ) ∣ T.1) (C : ℤ → ℤ → ℤ → Prop) [∀ b c x, Decidable (C b c x)]
    (hC : ∀ v : ZMod q × ZMod q × ZMod q,
      C v.1.val (v.2.1 + ((q' : ℤ) : ZMod q)).val v.2.2.val ↔ C v.1.val v.2.1.val v.2.2.val) :
    ∑ v : ZMod q × ZMod q × ZMod q,
      (if C v.1.val v.2.1.val v.2.2.val then ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0) =
      0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq; exact hq0 hq
  have hn' : ¬ (p : ℤ) ∣ linT T 0 1 0 := by simpa [linT] using hn
  let w : ZMod q × ZMod q × ZMod q := (0, ((q' : ℤ) : ZMod q), 0)
  refine sum_eq_zero_of_shift _ w (ePh_ne_one hp.out.ne_zero hn') fun v ↦ ?_
  simp only [w, Prod.fst_add, Prod.snd_add, add_zero]
  have h2 := val_add_intCast_modEq v.2.1 (q' : ℤ)
  have hL : ePh q (linT T v.1.val (v.2.1 + ((q' : ℤ) : ZMod q)).val v.2.2.val) =
      ePh p (linT T 0 1 0) * ePh q (linT T v.1.val v.2.1.val v.2.2.val) := by
    rw [ePh_congr hq0 (linT_modEq T (Int.ModEq.refl _) h2 (Int.ModEq.refl _))]
    have : linT T v.1.val (v.2.1.val + q') v.2.2.val =
        linT T v.1.val v.2.1.val v.2.2.val + q' * linT T 0 1 0 := by unfold linT; ring
    rw [this, ePh_add, mul_comm]
    congr 1
    rw [hq, mul_comm p q']
    exact_mod_cast ePh_mul_cancel hq'0 _
  rw [hL]
  by_cases hc : C v.1.val v.2.1.val v.2.2.val
  · simp only [(hC v).mpr hc, hc, ↓reduceIte]
  · have : ¬ C v.1.val (v.2.1 + ((q' : ℤ) : ZMod q)).val v.2.2.val := fun h ↦ hc ((hC v).mp h)
    simp only [this, hc, ↓reduceIte, mul_zero]

omit hp in
/-- Shifting `c` by `q'` moves `bc − x²` by a multiple of `q = pq'` when `p ∣ b`. -/
theorem coneF_cshift {q q' : ℕ} [NeZero q] (hq : q = p * q') (v : ZMod q × ZMod q × ZMod q)
    (hb : (p : ℤ) ∣ v.1.val) :
    coneF v.1.val (v.2.1 + ((q' : ℤ) : ZMod q)).val v.2.2.val ≡
      coneF v.1.val v.2.1.val v.2.2.val [ZMOD q] := by
  have h2 := val_add_intCast_modEq v.2.1 (q' : ℤ)
  refine (coneF_modEq (Int.ModEq.refl _) h2 (Int.ModEq.refl _)).trans ?_
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  obtain ⟨t, ht⟩ := hb
  have : coneF v.1.val (v.2.1.val + q') v.2.2.val - coneF v.1.val v.2.1.val v.2.2.val =
      (q : ℤ) * t := by
    have hq' : (q : ℤ) = p * q' := by exact_mod_cast hq
    unfold coneF; rw [hq', ht]; ring
  rw [this]; exact dvd_mul_right _ _

omit hp in
theorem pDvd_cshift {q q' : ℕ} [NeZero q] (hq : q = p * q') (hq' : p ∣ q') (y : ZMod q) :
    (p : ℤ) ∣ (y + ((q' : ℤ) : ZMod q)).val ↔ (p : ℤ) ∣ y.val := by
  have h := val_add_intCast_modEq y (q' : ℤ)
  have hpq : (p : ℤ) ∣ q := by rw [hq]; exact_mod_cast dvd_mul_right p q'
  have h' := h.of_dvd hpq
  have hq'' : (p : ℤ) ∣ q' := by exact_mod_cast hq'
  constructor
  · intro hy
    exact (Int.dvd_add_left hq'').mp ((Int.ModEq.dvd_iff h').mp hy)
  · intro hy
    exact (Int.ModEq.dvd_iff h').mpr (dvd_add hy hq'')

set_option linter.unusedSimpArgs false in
open Classical in
/-- **The top cone sum is the unit part**: `Z(q, q) = U_T(q)` for `q = pq'`, `p ∤ n`. -/
theorem zSum_top_eq_uSum (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) {q q' : ℕ} [NeZero q]
    (hq : q = p * q') : zSum T q q = uSum T p q := by
  have h0 := sum_cshift_eq_zero (p := p) T hq hn
    (fun b c x ↦ (p : ℤ) ∣ b ∧ (q : ℤ) ∣ coneF b c x) (fun v ↦ by
      by_cases hb : (p : ℤ) ∣ v.1.val
      · simp only [hb, true_and]
        exact dvd_iff_of_modEq (coneF_cshift hq v hb)
      · simp only [hb, false_and])
  have hsplit : ∀ v : ZMod q × ZMod q × ZMod q,
      (if (q : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0) =
      (if ¬ (p : ℤ) ∣ v.1.val ∧ (q : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0) +
      (if (p : ℤ) ∣ v.1.val ∧ (q : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0) := by
    intro v
    by_cases hb : (p : ℤ) ∣ v.1.val <;>
      by_cases hF : (q : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val <;>
      simp only [hb, hF, not_true_eq_false, not_false_eq_true, and_self, and_true, true_and,
        false_and, and_false, ↓reduceIte, add_zero, zero_add]
  unfold zSum uSum
  rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib, h0, add_zero]

set_option linter.unusedSimpArgs false in
open Classical in
/-- **The Hensel part is the unit part**: `Hens_{k+2}(T) = U_T(p^{k+2})` for `p ∤ n`. -/
theorem hensSum_eq_uSum (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) (k : ℕ) :
    hensSum T p (k + 2) = uSum T p (p ^ (k + 2)) := by
  have hq : p ^ (k + 2) = p * p ^ (k + 1) := pow_succ' p (k + 1)
  have hpq' : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
  have h0 := sum_cshift_eq_zero (p := p) T hq hn
    (fun b c x ↦ (p : ℤ) ∣ b ∧ ¬ AllDvd p b c x ∧ ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF b c x)
    (fun v ↦ by
      by_cases hb : (p : ℤ) ∣ v.1.val
      · simp only [hb, true_and, AllDvd, pDvd_cshift hq hpq']
        rw [dvd_iff_of_modEq (coneF_cshift hq v hb)]
      · simp only [hb, false_and])
  have hsplit : ∀ v : ZMod (p ^ (k + 2)) × ZMod (p ^ (k + 2)) × ZMod (p ^ (k + 2)),
      (if ¬ AllDvd p v.1.val v.2.1.val v.2.2.val ∧
          ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh (p ^ (k + 2)) (linT T v.1.val v.2.1.val v.2.2.val) else 0) =
      (if ¬ (p : ℤ) ∣ v.1.val ∧ ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh (p ^ (k + 2)) (linT T v.1.val v.2.1.val v.2.2.val) else 0) +
      (if (p : ℤ) ∣ v.1.val ∧ ¬ AllDvd p v.1.val v.2.1.val v.2.2.val ∧
          ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh (p ^ (k + 2)) (linT T v.1.val v.2.1.val v.2.2.val) else 0) := by
    intro v
    by_cases hb : (p : ℤ) ∣ v.1.val
    · by_cases ha : AllDvd p v.1.val v.2.1.val v.2.2.val <;>
        by_cases hF : ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val <;>
        simp only [hb, hF, ha, not_true_eq_false, not_false_eq_true, and_self, and_true, true_and, false_and, and_false, ↓reduceIte, add_zero, zero_add]
    · have ha : ¬ AllDvd p v.1.val v.2.1.val v.2.2.val := fun h ↦ hb h.1
      by_cases hF : ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val <;>
        simp only [hb, hF, ha, not_true_eq_false, not_false_eq_true, and_self, and_true, true_and, false_and, and_false, ↓reduceIte, add_zero, zero_add]
  unfold hensSum uSum
  rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib, h0, add_zero]

/-- **`S_T(p^{j+2}) = U_T(p^{j+2}) − U_T(p^{j+1})`** for `p ∤ n`, every prime `p`. -/
theorem plSum_eq_uSum (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) (j : ℕ) :
    plSum T (p ^ (j + 2)) = uSum T p (p ^ (j + 2)) - uSum T p (p ^ (j + 1)) := by
  have hT : ¬ AllDvd p T.2.2 T.1 T.2.1 := fun h ↦ hn h.2.1
  rw [plSum_climb T j, hensSum_eq_uSum T hn j,
    zSum_eq_zero_of_free_digit T (q' := p ^ j) (pow_succ' p j) dvd_rfl hT,
    zSum_top_eq_uSum T hn (pow_succ' p j)]
  ring

/-- **`S_T(p) = U_T(p) − 1`** for `p ∤ n`. -/
theorem plSum_prime_eq_uSum (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    plSum T p = uSum T p p - 1 := by
  have h := zSum_prime (p := p) T
  rw [zSum_top_eq_uSum T hn (q' := 1) (mul_one p).symm] at h
  linear_combination -h

end Units

/-! ## The unit part in coordinates `(b, x)`, and the sublattice -/

section Param

variable {p : ℕ} [hp : Fact p.Prime]

/-- `e(t/N)` is the standard additive character of `ZMod N`. -/
theorem ePh_eq_stdAddChar' {N : ℕ} [NeZero N] (t : ℤ) : ePh N t = ZMod.stdAddChar (t : ZMod N) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ePh]

theorem isUnit_iff_not_dvd {K : ℕ} (hK : 1 ≤ K) (b : ZMod (p ^ K)) : IsUnit b ↔ ¬ p ∣ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    hp.out.coprime_iff_not_dvd]

theorem dvd_coneF_iff {N : ℕ} [NeZero N] (b c x : ZMod N) :
    (N : ℤ) ∣ coneF b.val c.val x.val ↔ b * c = x ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero.symm.trans (Iff.rfl)]
  simp [coneF, sub_eq_zero]

theorem ePh_linT {N : ℕ} [NeZero N] (T : ℤ × ℤ × ℤ) (b c x : ZMod N) :
    ePh N (linT T b.val c.val x.val) =
      ZMod.stdAddChar ((T.2.2 : ZMod N) * b + (T.1 : ZMod N) * c + (T.2.1 : ZMod N) * x) := by
  rw [ePh_eq_stdAddChar']
  simp [linT]

open Classical in
/-- `U_T(N)` in coordinates: `Σ_{b unit, x} e((mb + nx²b⁻¹ + rx)/N)`. -/
noncomputable def uPar (T : ℤ × ℤ × ℤ) (N : ℕ) [NeZero N] : ℂ :=
  ∑ b : ZMod N, ∑ x : ZMod N, if IsUnit b then
    ZMod.stdAddChar ((T.2.2 : ZMod N) * b + (T.1 : ZMod N) * x ^ 2 * b⁻¹ + (T.2.1 : ZMod N) * x)
  else 0

open Classical in
/-- **On the cone a unit `b` fixes `c = x²/b`.** -/
theorem uSum_eq_uPar (T : ℤ × ℤ × ℤ) {K : ℕ} (hK : 1 ≤ K) : uSum T p (p ^ K) = uPar T (p ^ K) := by
  unfold uSum uPar
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hb : IsUnit b
  · have hb' : ¬ (p : ℤ) ∣ (b.val : ℤ) := by exact_mod_cast (isUnit_iff_not_dvd hK b).mp hb
    simp only [hb', not_false_eq_true, true_and, hb, ↓reduceIte]
    have h1 := ZMod.mul_inv_of_unit b hb
    rw [Finset.sum_eq_single (x ^ 2 * b⁻¹)]
    · have hc : b * (x ^ 2 * b⁻¹) = x ^ 2 := by linear_combination x ^ 2 * h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((dvd_coneF_iff b _ x).mpr hc)), ePh_linT]
      congr 1; ring
    · intro c _ hc
      refine ite_eq_right_of_eq_false _ _ (eq_false fun hF ↦ ?_)
      apply hc
      have h2 := (dvd_coneF_iff b c x).mp hF
      have h3 := ZMod.inv_mul_of_unit b hb
      linear_combination b⁻¹ * h2 - c * h3
    · simp
  · have hb' : (p : ℤ) ∣ (b.val : ℤ) := by
      have := (isUnit_iff_not_dvd hK b).not.mp hb
      push Not at this
      exact_mod_cast this
    simp only [hb', not_true_eq_false, false_and, ↓reduceIte, hb, Finset.sum_const_zero]

omit hp in
/-- `p²/(c + q') = p²/c` modulo `p^K` when `q' = p^{K−1}`. -/
theorem sq_mul_inv_shift {K : ℕ} (hK : 1 ≤ K) (c : ZMod (p ^ K)) (hc : IsUnit c)
    (hc' : IsUnit (c + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)))) :
    (p : ZMod (p ^ K)) ^ 2 * (c + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)))⁻¹ =
      (p : ZMod (p ^ K)) ^ 2 * c⁻¹ := by
  have h1 := ZMod.mul_inv_of_unit c hc
  have h2 := ZMod.mul_inv_of_unit _ hc'
  have h3 : (p : ZMod (p ^ K)) ^ 2 * ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)) = 0 := by
    rw [show (p : ZMod (p ^ K)) ^ 2 * ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)) =
      ((p * p ^ K : ℕ) : ZMod (p ^ K)) by
        push_cast; rw [show K = K - 1 + 1 by omega]; simp only [Nat.add_sub_cancel]; ring]
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  set w := ((p ^ (K - 1) : ℕ) : ZMod (p ^ K))
  linear_combination (p : ZMod (p ^ K)) ^ 2 * c⁻¹ * h2 - (p : ZMod (p ^ K)) ^ 2 *
    (c + w)⁻¹ * h1 - c⁻¹ * (c + w)⁻¹ * h3

theorem isUnit_shift {K : ℕ} (hK : 2 ≤ K) (c : ZMod (p ^ K)) :
    IsUnit (c + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K))) ↔ IsUnit c := by
  rw [isUnit_iff_not_dvd (by omega), isUnit_iff_not_dvd (by omega)]
  have h := pDvd_cshift (p := p) (q := p ^ K) (q' := p ^ (K - 1))
    (by rw [← pow_succ']; congr 1; omega) (dvd_pow_self p (by omega)) c
  push_cast at h
  rw [not_iff_not]
  exact_mod_cast h

/-- **The `x`-unit part of the sublattice form vanishes**: for a unit `x` mod `p^K`, `K ≥ 2`,
`Σ_{b unit} e((p²mb + nx²/b + prx)/p^K) = 0`. Put `c = x²/b`: the sum becomes
`Σ_{c unit} e((p²mx²/c + nc + prx)/p^K)`, and `c ↦ c + p^{K−1}` leaves `p²/c` alone and turns the
character by `e(n/p) ≠ 1`. -/
theorem sum_xunit_eq_zero (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) {K : ℕ} (hK : 2 ≤ K)
    (x : ZMod (p ^ K)) (hx : IsUnit x) :
    ∑ b : ZMod (p ^ K), (if IsUnit b then
      ZMod.stdAddChar ((p : ZMod (p ^ K)) ^ 2 * (T.2.2 : ZMod (p ^ K)) * b +
        (T.1 : ZMod (p ^ K)) * x ^ 2 * b⁻¹ + (p : ZMod (p ^ K)) * (T.2.1 : ZMod (p ^ K)) * x)
      else 0) = 0 := by
  classical
  have hxx := ZMod.mul_inv_of_unit x hx
  -- `c = x²/b`
  have hinv : ∀ b : ZMod (p ^ K), IsUnit b → (x ^ 2 * b⁻¹)⁻¹ = b * x⁻¹ ^ 2 := fun b hb ↦
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by
      have := ZMod.inv_mul_of_unit b hb
      linear_combination (x * x⁻¹ + 1) * b⁻¹ * b * hxx + this)
  have hunit : ∀ b : ZMod (p ^ K), IsUnit b → IsUnit (x ^ 2 * b⁻¹) := fun b hb ↦
    (hx.pow 2).mul (isUnit_iff_exists_inv.mpr ⟨b, ZMod.inv_mul_of_unit b hb⟩)
  rw [← Finset.sum_filter]
  rw [show (∑ b ∈ Finset.univ.filter IsUnit, ZMod.stdAddChar ((p : ZMod (p ^ K)) ^ 2 * (T.2.2 : ZMod (p ^ K)) * b +
      (T.1 : ZMod (p ^ K)) * x ^ 2 * b⁻¹ + (p : ZMod (p ^ K)) * (T.2.1 : ZMod (p ^ K)) * x)) =
      ∑ c ∈ Finset.univ.filter IsUnit, ZMod.stdAddChar ((p : ZMod (p ^ K)) ^ 2 * (T.2.2 : ZMod (p ^ K)) * (x ^ 2 * c⁻¹) +
      (T.1 : ZMod (p ^ K)) * c + (p : ZMod (p ^ K)) * (T.2.1 : ZMod (p ^ K)) * x) from by
    refine Finset.sum_nbij' (fun b ↦ x ^ 2 * b⁻¹) (fun c ↦ x ^ 2 * c⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hunit b hb
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hunit b hb
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hinv b hb]; linear_combination b * (x * x⁻¹ + 1) * hxx
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [hinv b hb]; linear_combination b * (x * x⁻¹ + 1) * hxx
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      congr 1
      rw [hinv b hb]
      linear_combination (-(p : ZMod (p ^ K)) ^ 2 * (T.2.2 : ZMod (p ^ K)) * b * (x * x⁻¹ + 1)) * hxx]
  rw [Finset.sum_filter]
  -- the shift `c ↦ c + p^{K−1}`
  set w : ZMod (p ^ K) := ((p ^ (K - 1) : ℕ) : ZMod (p ^ K))
  have hζ : ZMod.stdAddChar ((T.1 : ZMod (p ^ K)) * w) ≠ 1 := by
    have : (T.1 : ZMod (p ^ K)) * w = (((p ^ (K - 1) : ℕ) * T.1 : ℤ) : ZMod (p ^ K)) := by
      simp only [w]; push_cast; ring
    rw [this, ← ePh_eq_stdAddChar', show p ^ K = p ^ (K - 1) * p by
      rw [← pow_succ]; congr 1; omega]
    rw [ePh_mul_cancel (pow_ne_zero _ hp.out.ne_zero)]
    exact ePh_ne_one hp.out.ne_zero hn
  refine sum_eq_zero_of_shift _ w hζ fun c ↦ ?_
  by_cases hc : IsUnit c
  · have hc' : IsUnit (c + w) := (isUnit_shift hK c).mpr hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true hc),
      ← AddChar.map_add_eq_mul]
    congr 1
    have := sq_mul_inv_shift (p := p) (by omega) c hc hc'
    linear_combination (T.2.2 : ZMod (p ^ K)) * x ^ 2 * this
  · have hc' : ¬ IsUnit (c + w) := fun h ↦ hc ((isUnit_shift hK c).mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc),
      mul_zero]

/-- **The nonunits mod `p^{j+1}` are `p` times the residues mod `p^j`.** -/
theorem sum_nonunit (j : ℕ) (h : ZMod (p ^ (j + 1)) → ℂ) :
    ∑ x : ZMod (p ^ (j + 1)), (if IsUnit x then 0 else h x) = ∑ z : ZMod (p ^ j), h (upP p j z) := by
  classical
  rw [Finset.sum_congr rfl fun x _ ↦ (ite_not (IsUnit x) (h x) 0).symm, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun z ↦ upP p j z) (fun x ↦ downP p j x) ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_iff_not_dvd (K := j + 1) (by omega),
      not_not, upP_val]
    exact dvd_mul_right _ _
  · intro x _; simp
  · intro z _; simp only [downP_upP]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isUnit_iff_not_dvd (K := j + 1) (by omega), not_not] at hx
    exact upP_downP j hx
  · intro z _; rfl

/-- **A surjective homomorphism of finite groups pulls sums back `|ker|`-to-one.** -/
theorem sum_comp_of_surjective {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (F : H → ℂ) :
    ∑ g, F (f g) = (Nat.card f.ker : ℂ) * ∑ h, F h := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  rw [← Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf h), Nat.card_eq_card_toFinset]
  congr 2
  ext g
  simp

/-- Reduction `ZMod M → ZMod N` pulls sums back `M/N`-to-one. -/
theorem sum_castHom {M N : ℕ} [NeZero M] [NeZero N] (hNM : N ∣ M) (F : ZMod N → ℂ) :
    ∑ y : ZMod M, F (ZMod.castHom hNM (ZMod N) y) = ((M / N : ℕ) : ℂ) * ∑ y : ZMod N, F y := by
  have hs := ZMod.castHom_surjective (n := M) hNM
  have h := sum_comp_of_surjective (ZMod.castHom hNM (ZMod N)).toAddMonoidHom hs F
  rw [show ∑ y, F (ZMod.castHom hNM (ZMod N) y) =
    ∑ g, F ((ZMod.castHom hNM (ZMod N)).toAddMonoidHom g) from rfl, h]
  congr 2
  have hk := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (ZMod.castHom hNM (ZMod N)).toAddMonoidHom) hs
  rw [Nat.card_zmod, Nat.card_zmod] at hk
  exact Nat.eq_div_of_mul_eq_left (NeZero.ne N) hk

theorem stdAddChar_sq_mul (k : ℕ) (w : ZMod (p ^ (k + 2))) :
    ZMod.stdAddChar ((p : ZMod (p ^ (k + 2))) ^ 2 * w) =
      ZMod.stdAddChar (ZMod.castHom (pow_dvd_pow p (by omega : k ≤ k + 2)) (ZMod (p ^ k)) w) := by
  have e1 : (p : ZMod (p ^ (k + 2))) ^ 2 * w = (((p : ℤ) ^ 2 * (w.val : ℤ) : ℤ) : ZMod (p ^ (k + 2))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have e2 : ZMod.castHom (pow_dvd_pow p (by omega : k ≤ k + 2)) (ZMod (p ^ k)) w =
      (((w.val : ℤ)) : ZMod (p ^ k)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  rw [e1, e2, ← ePh_eq_stdAddChar', ← ePh_eq_stdAddChar']
  have h := ePh_mul_cancel (a := p ^ k) (pow_ne_zero 2 hp.out.ne_zero) (w.val : ℤ)
  rw [show p ^ 2 * p ^ k = p ^ (k + 2) by ring] at h
  exact_mod_cast h

theorem castHom_inv_of_unit {M N : ℕ} (h : N ∣ M) (b : ZMod M) (hb : IsUnit b) :
    ZMod.castHom h (ZMod N) b⁻¹ = (ZMod.castHom h (ZMod N) b)⁻¹ := by
  symm
  refine ZMod.inv_eq_of_mul_eq_one _ _ _ ?_
  rw [← map_mul, ZMod.mul_inv_of_unit b hb, map_one]

theorem isUnit_castHom_iff {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) (b : ZMod (p ^ K)) :
    IsUnit (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k)) b) ↔ IsUnit b := by
  rw [isUnit_iff_not_dvd hk, isUnit_iff_not_dvd (by omega), ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.val_natCast, Nat.dvd_mod_iff (dvd_pow_self p (by omega))]

theorem castHom_natCast_val {k K L : ℕ} (hkK : k ≤ K) (hkL : k ≤ L) (z : ZMod (p ^ L)) :
    ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k)) ((z.val : ℕ) : ZMod (p ^ K)) =
      ZMod.castHom (pow_dvd_pow p hkL) (ZMod (p ^ k)) z := by
  rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

open Classical in
/-- **The sublattice step on the unit sums**: `U_{T[g]}(p^{k+2}) = p³ U_T(p^k)` for `k ≥ 1`,
`T[g] = (n, pr, p²m)`, `p ∤ n`, every prime `p`. -/
theorem uPar_sublattice (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) {k : ℕ} (hk : 1 ≤ k) :
    uPar (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (k + 2)) = (p : ℂ) ^ 3 * uPar T (p ^ k) := by
  set red2 := ZMod.castHom (pow_dvd_pow p (by omega : k ≤ k + 2)) (ZMod (p ^ k))
  set red1 := ZMod.castHom (pow_dvd_pow p (by omega : k ≤ k + 1)) (ZMod (p ^ k))
  set Φ : ZMod (p ^ k) → ZMod (p ^ k) → ℂ := fun b x ↦ if IsUnit b then
    ZMod.stdAddChar ((T.2.2 : ZMod (p ^ k)) * b + (T.1 : ZMod (p ^ k)) * x ^ 2 * b⁻¹ +
      (T.2.1 : ZMod (p ^ k)) * x) else 0 with hΦ
  set G : ZMod (p ^ (k + 2)) → ZMod (p ^ (k + 2)) → ℂ := fun b x ↦ if IsUnit b then
    ZMod.stdAddChar ((p : ZMod (p ^ (k + 2))) ^ 2 * (T.2.2 : ZMod (p ^ (k + 2))) * b +
      (T.1 : ZMod (p ^ (k + 2))) * x ^ 2 * b⁻¹ +
      (p : ZMod (p ^ (k + 2))) * (T.2.1 : ZMod (p ^ (k + 2))) * x) else 0 with hG
  have hL : uPar (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (k + 2)) = ∑ b, ∑ x, G b x := by
    unfold uPar
    simp only [hG, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  -- units and nonunits in `x`
  have hsplit : ∀ b x, G b x = (if IsUnit x then G b x else 0) + (if IsUnit x then 0 else G b x) :=
    fun b x ↦ by by_cases hx : IsUnit x <;> simp [hx]
  have hunits : ∑ b, ∑ x, (if IsUnit x then G b x else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : IsUnit x
    · simp only [hx, ↓reduceIte]
      exact sum_xunit_eq_zero T hn (by omega) x hx
    · simp [hx]
  have hnon : ∀ b, ∑ x, (if IsUnit x then 0 else G b x) = ∑ z, Φ (red2 b) (red1 z) := by
    intro b
    rw [sum_nonunit (k + 1) (G b)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hup : upP p (k + 1) z = (p : ZMod (p ^ (k + 2))) * ((z.val : ℕ) : ZMod (p ^ (k + 2))) := by
      unfold upP; push_cast; ring
    simp only [hG, hΦ, hup]
    by_cases hb : IsUnit b
    · have hb2 : IsUnit (red2 b) := (isUnit_castHom_iff hk (by omega) b).mpr hb
      simp only [hb, hb2, ↓reduceIte]
      rw [show (p : ZMod (p ^ (k + 2))) ^ 2 * (T.2.2 : ZMod (p ^ (k + 2))) * b +
          (T.1 : ZMod (p ^ (k + 2))) * ((p : ZMod (p ^ (k + 2))) * ((z.val : ℕ) : ZMod (p ^ (k + 2)))) ^ 2 * b⁻¹ +
          (p : ZMod (p ^ (k + 2))) * (T.2.1 : ZMod (p ^ (k + 2))) *
            ((p : ZMod (p ^ (k + 2))) * ((z.val : ℕ) : ZMod (p ^ (k + 2)))) =
          (p : ZMod (p ^ (k + 2))) ^ 2 * ((T.2.2 : ZMod (p ^ (k + 2))) * b +
            (T.1 : ZMod (p ^ (k + 2))) * ((z.val : ℕ) : ZMod (p ^ (k + 2))) ^ 2 * b⁻¹ +
            (T.2.1 : ZMod (p ^ (k + 2))) * ((z.val : ℕ) : ZMod (p ^ (k + 2)))) by ring,
        stdAddChar_sq_mul]
      congr 1
      simp only [red2, map_add, map_mul, map_pow, map_intCast, castHom_inv_of_unit _ b hb]
      rw [castHom_natCast_val (by omega) (by omega : k ≤ k + 1) z]
    · have hb2 : ¬ IsUnit (red2 b) := fun h ↦ hb ((isUnit_castHom_iff hk (by omega) b).mp h)
      simp only [hb, hb2, ↓reduceIte]
  rw [hL, Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ hsplit b x]
  simp only [Finset.sum_add_distrib]
  rw [hunits, zero_add, Finset.sum_congr rfl fun b _ ↦ hnon b]
  -- pull back along the two reductions
  rw [Finset.sum_congr rfl fun b _ ↦ sum_castHom (pow_dvd_pow p (by omega : k ≤ k + 1))
    (fun z ↦ Φ (red2 b) z)]
  rw [← Finset.mul_sum, sum_castHom (pow_dvd_pow p (by omega : k ≤ k + 2))
    (fun b ↦ ∑ z, Φ b z)]
  rw [Nat.pow_div (by omega) hp.out.pos, Nat.pow_div (by omega) hp.out.pos,
    show k + 1 - k = 1 by omega, show k + 2 - k = 2 by omega]
  unfold uPar
  simp only [hΦ]
  push_cast
  ring

/-- `S_{T[g]}(p) = −1`: modulo `p` the sublattice form is `nt²`, with one zero on `ℙ¹(𝔽_p)`. -/
theorem plSum_sublattice_prime (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) p = -1 := by
  classical
  rw [plSum_prime_veronese]
  have hn0 : (T.1 : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hfil : (Finset.univ.filter fun t : ZMod p ↦
      (((p ^ 2 * T.2.2 : ℤ)) : ZMod p) + (((p * T.2.1 : ℤ)) : ZMod p) * t + (T.1 : ZMod p) * t ^ 2 = 0) =
      {0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_eq_zero, hn0, false_or, pow_eq_zero_iff]
  simp only [hn0, ↓reduceIte, hfil, Finset.card_singleton]
  push_cast
  ring

theorem card_units_zmod_sq :
    ((Finset.univ.filter fun b : ZMod (p ^ 2) ↦ IsUnit b).card : ℂ) = (p : ℂ) * (p - 1) := by
  classical
  have e : (Finset.univ.filter fun b : ZMod (p ^ 2) ↦ IsUnit b) =
      Finset.univ.map ⟨((↑) : (ZMod (p ^ 2))ˣ → ZMod (p ^ 2)), Units.val_injective⟩ := by
    ext b
    simp [IsUnit, eq_comm]
  rw [e, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient,
    show p ^ 2 = p ^ (1 + 1) by ring, Nat.totient_prime_pow_succ hp.out]
  push_cast [Nat.cast_sub hp.out.one_le]
  ring

open Classical in
/-- `U_{T[g]}(p²) = p²(p − 1)`. -/
theorem uPar_sublattice_sq (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    uPar (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (0 + 2)) = (p : ℂ) ^ 2 * (p - 1) := by
  set G : ZMod (p ^ (0 + 2)) → ZMod (p ^ (0 + 2)) → ℂ := fun b x ↦ if IsUnit b then
    ZMod.stdAddChar ((p : ZMod (p ^ (0 + 2))) ^ 2 * (T.2.2 : ZMod (p ^ (0 + 2))) * b +
      (T.1 : ZMod (p ^ (0 + 2))) * x ^ 2 * b⁻¹ +
      (p : ZMod (p ^ (0 + 2))) * (T.2.1 : ZMod (p ^ (0 + 2))) * x) else 0 with hG
  have hL : uPar (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (0 + 2)) = ∑ b, ∑ x, G b x := by
    unfold uPar
    simp only [hG, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hsplit : ∀ b x, G b x = (if IsUnit x then G b x else 0) + (if IsUnit x then 0 else G b x) :=
    fun b x ↦ by by_cases hx : IsUnit x <;> simp [hx]
  have hunits : ∑ b, ∑ x, (if IsUnit x then G b x else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : IsUnit x
    · simp only [hx, ↓reduceIte]
      exact sum_xunit_eq_zero T hn (by omega) x hx
    · simp [hx]
  have hp2 : (p : ZMod (p ^ (0 + 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, show p ^ 2 = p ^ (0 + 2) by ring, ZMod.natCast_self]
  have hnon : ∀ b, ∑ x, (if IsUnit x then 0 else G b x) = (p : ℂ) * (if IsUnit b then 1 else 0) := by
    intro b
    rw [sum_nonunit (0 + 1) (G b)]
    have hup : ∀ z : ZMod (p ^ (0 + 1)), upP p (0 + 1) z =
        (p : ZMod (p ^ (0 + 2))) * ((z.val : ℕ) : ZMod (p ^ (0 + 2))) := by
      intro z; unfold upP; push_cast; ring
    have hz : ∀ z : ZMod (p ^ (0 + 1)), G b (upP p (0 + 1) z) = if IsUnit b then 1 else 0 := by
      intro z
      simp only [hG, hup]
      by_cases hb : IsUnit b
      · simp only [hb, ↓reduceIte]
        rw [show (p : ZMod (p ^ (0 + 2))) ^ 2 * (T.2.2 : ZMod (p ^ (0 + 2))) * b +
            (T.1 : ZMod (p ^ (0 + 2))) * ((p : ZMod (p ^ (0 + 2))) *
              ((z.val : ℕ) : ZMod (p ^ (0 + 2)))) ^ 2 * b⁻¹ +
            (p : ZMod (p ^ (0 + 2))) * (T.2.1 : ZMod (p ^ (0 + 2))) *
              ((p : ZMod (p ^ (0 + 2))) * ((z.val : ℕ) : ZMod (p ^ (0 + 2)))) =
            (p : ZMod (p ^ (0 + 2))) ^ 2 * ((T.2.2 : ZMod (p ^ (0 + 2))) * b +
              (T.1 : ZMod (p ^ (0 + 2))) * ((z.val : ℕ) : ZMod (p ^ (0 + 2))) ^ 2 * b⁻¹ +
              (T.2.1 : ZMod (p ^ (0 + 2))) * ((z.val : ℕ) : ZMod (p ^ (0 + 2)))) by ring,
          hp2, zero_mul, AddChar.map_zero_eq_one]
      · simp only [hb, ↓reduceIte]
    rw [Finset.sum_congr rfl fun z _ ↦ hz z, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast; ring
  rw [hL, Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ hsplit b x]
  simp only [Finset.sum_add_distrib]
  rw [hunits, zero_add, Finset.sum_congr rfl fun b _ ↦ hnon b, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have := card_units_zmod_sq (p := p)
  simp only [show (0 + 2 : ℕ) = 2 from rfl] at *
  rw [this]
  ring

/-- **The sublattice move at a prime power**, `T[g] = (n, pr, p²m)`, `p ∤ n`, every prime `p`:
`S_{T[g]}(1) = 1`, `S_{T[g]}(p) = −1`, `S_{T[g]}(p²) = p³ − p²`, `S_{T[g]}(p³) = p³ S_T(p) + p²`, and
`S_{T[g]}(p^{j+4}) = p³ S_T(p^{j+2})`; that is,
`L_p(T[g], X) = p³X² L_p(T, X) + (1 − X)(1 − p²X²)`. -/
theorem plSum_sublattice (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) 1 = 1 ∧
    plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) p = -1 ∧
    plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ 2) = (p : ℂ) ^ 3 - p ^ 2 ∧
    plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ 3) = (p : ℂ) ^ 3 * plSum T p + p ^ 2 ∧
    ∀ j, plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (j + 4)) =
      (p : ℂ) ^ 3 * plSum T (p ^ (j + 2)) := by
  set T' : ℤ × ℤ × ℤ := (T.1, p * T.2.1, p ^ 2 * T.2.2) with hT'
  have hn' : ¬ (p : ℤ) ∣ T'.1 := hn
  have h1 := plSum_sublattice_prime T hn
  have hU1 : uSum T' p p = 0 := by
    have := plSum_prime_eq_uSum T' hn'
    rw [h1] at this
    linear_combination -this
  have hU2 : uSum T' p (p ^ 2) = (p : ℂ) ^ 2 * (p - 1) := by
    rw [uSum_eq_uPar T' (K := 2) (by omega)]
    exact uPar_sublattice_sq T hn
  refine ⟨plSum_one _, h1, ?_, ?_, fun j ↦ ?_⟩
  · have := plSum_eq_uSum T' hn' 0
    simp only [zero_add, pow_one] at this
    rw [this, hU2, hU1]
    ring
  · have h := plSum_eq_uSum T' hn' 1
    have hk1 := uPar_sublattice T hn (k := 1) le_rfl
    have hu1 := uSum_eq_uPar (p := p) T (K := 1) le_rfl
    have hu3 := uSum_eq_uPar (p := p) T' (K := 1 + 2) (by omega)
    have hS := plSum_prime_eq_uSum T hn
    simp only [pow_one] at hu1 hk1
    have e2 : uSum T' p (p ^ (1 + 1)) = uSum T' p (p ^ 2) := rfl
    show plSum T' (p ^ (1 + 2)) = (p : ℂ) ^ 3 * plSum T p + p ^ 2
    rw [h, hu3, hk1, ← hu1, hS, e2, hU2]
    ring
  · have h := plSum_eq_uSum T' hn' (j + 2)
    rw [show j + 2 + 2 = j + 4 from rfl, show j + 2 + 1 = j + 1 + 2 from rfl] at h
    rw [h, uSum_eq_uPar T' (K := j + 4) (by omega), uSum_eq_uPar T' (K := j + 1 + 2) (by omega),
      show j + 4 = (j + 2) + 2 from rfl, uPar_sublattice T hn (by omega : 1 ≤ j + 2),
      uPar_sublattice T hn (by omega : 1 ≤ j + 1), ← uSum_eq_uPar T (by omega),
      ← uSum_eq_uPar T (by omega), plSum_eq_uSum T hn j]
    ring

end Param

end TauTrack.Siegel
