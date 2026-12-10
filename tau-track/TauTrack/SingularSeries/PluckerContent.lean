module

public import TauTrack.SingularSeries.PluckerSublattice

/-!
# S65 F7: the content move at bad primes

For `T = (n, r, m)` and a prime `p`, the local Siegel series of the form `pT` obeys

  `L_p(pT, X) = p²X L_p(T, X) + L_p(T[g], X)`   (`p ∤ n`, `T[g] = (n, pr, p²m)`),

at every prime `p`, `p = 2` included (script `siegel_bad_prime_moves.py`, K2). With the sublattice
move (`SingularSeries/PluckerSublattice.lean`) this is the pair of moves that builds Kaufhold's polynomial.

## The proof

Write `C_T(K) = Z(p^K, p^K)` for the whole cone sum mod `p^K` and `Hens_K(T)` for its part off the
vertex mod `p`.

* `hensSum_eq_gPar`: off the vertex either `b` or `c` is a unit, and a unit fixes the other one, so
  `Hens_K(T) = Σ_{b unit, x} e((mb + nx²/b + rx)/p^K) + Σ_{c unit, x nonunit} e((nc + mx²/c + rx)/p^K)`.
* `gPar_content`: for `pT` both sums are `e(p·f/p^{K+1}) = e(f/p^K)` with `f` and the unit
  conditions read mod `p^K`; the reduction `ℤ/p^{K+1} → ℤ/p^K` is `p`-to-one in `b` and in `x`, so
  `Hens_{K+1}(pT) = p² Hens_K(T)` (`hensSum_content`). This is Hensel's lemma in counting form:
  a smooth point of the cone mod `p^K` has `p²` lifts mod `p^{K+1}`, and `pT` does not see the
  lift.
* `zSum_content_low`: the multiples of `p`, one level down, are `p³ C_T(j)`: the character of `pT`
  and the condition `p^j ∣ F` are both read mod `p^j`.
* `zSum_content`: hence **`C_{pT}(j + 2) = p² Hens_{j+1}(T) + p³ C_T(j)`** for every `T` and `p`.
* `plSum_content`: with the free digit (`p ∤ n`) and the sublattice move, the content move.

## Status

Done (30 Nov 2026): the content move at every prime. Open: the ramified base
`(1 − X)(1 − p²X²)` at `p ∥ Δ` and the reduction of every `T` to `p^a(n, 0, p^{2b+d}m₀)`.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

section Content

variable {p : ℕ} [hp : Fact p.Prime]

theorem stdAddChar_p_mul (K : ℕ) (w : ZMod (p ^ (K + 1))) :
    ZMod.stdAddChar ((p : ZMod (p ^ (K + 1))) * w) =
      ZMod.stdAddChar (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) w) := by
  have e1 : (p : ZMod (p ^ (K + 1))) * w = (((p : ℤ) * (w.val : ℤ) : ℤ) : ZMod (p ^ (K + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have e2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) w =
      (((w.val : ℤ)) : ZMod (p ^ K)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  rw [e1, e2, ← ePh_eq_stdAddChar', ← ePh_eq_stdAddChar']
  have h := ePh_mul_cancel (a := p ^ K) hp.out.ne_zero (w.val : ℤ)
  rw [show p * p ^ K = p ^ (K + 1) by ring] at h
  exact_mod_cast h

open Classical in
/-- `G(A, B, R; P)(N) = Σ_{b unit, P x} e((Ab + Bx²b⁻¹ + Rx)/N)`. -/
noncomputable def gPar (A B R : ℤ) (N : ℕ) [NeZero N] (P : ZMod N → Prop) : ℂ :=
  ∑ b : ZMod N, ∑ x : ZMod N, if IsUnit b ∧ P x then
    ZMod.stdAddChar ((A : ZMod N) * b + (B : ZMod N) * x ^ 2 * b⁻¹ + (R : ZMod N) * x) else 0

theorem card_div_succ (K : ℕ) : ((p ^ (K + 1) / p ^ K : ℕ) : ℂ) = p := by
  rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos K)]

open Classical in
/-- **The content step on the parametrised sums**: `G(pA, pB, pR)(p^{K+1}) = p² G(A, B, R)(p^K)`
when the condition on `x` is read mod `p^K`. -/
theorem gPar_content (A B R : ℤ) {K : ℕ} (hK : 1 ≤ K) (P : ZMod (p ^ K) → Prop)
    (P' : ZMod (p ^ (K + 1)) → Prop)
    (hP : ∀ x, P' x ↔ P (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) x)) :
    gPar (p * A) (p * B) (p * R) (p ^ (K + 1)) P' = (p : ℂ) ^ 2 * gPar A B R (p ^ K) P := by
  let Φ : ZMod (p ^ K) → ZMod (p ^ K) → ℂ := fun b x ↦ if IsUnit b ∧ P x then
    ZMod.stdAddChar ((A : ZMod (p ^ K)) * b + (B : ZMod (p ^ K)) * x ^ 2 * b⁻¹ +
      (R : ZMod (p ^ K)) * x) else 0
  have key : ∀ b x : ZMod (p ^ (K + 1)), (if IsUnit b ∧ P' x then
      ZMod.stdAddChar ((((p : ℤ) * A : ℤ) : ZMod (p ^ (K + 1))) * b +
        (((p : ℤ) * B : ℤ) : ZMod (p ^ (K + 1))) * x ^ 2 * b⁻¹ +
        (((p : ℤ) * R : ℤ) : ZMod (p ^ (K + 1))) * x) else 0) =
      Φ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) b)
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) x) := by
    intro b x
    have hu := isUnit_castHom_iff (p := p) hK (Nat.le_succ K) b
    simp only [Φ, hP x, hu]
    by_cases hc : IsUnit b ∧ P (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) x)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      have e : (((p : ℤ) * A : ℤ) : ZMod (p ^ (K + 1))) * b +
          (((p : ℤ) * B : ℤ) : ZMod (p ^ (K + 1))) * x ^ 2 * b⁻¹ +
          (((p : ℤ) * R : ℤ) : ZMod (p ^ (K + 1))) * x =
          (p : ZMod (p ^ (K + 1))) * ((A : ZMod (p ^ (K + 1))) * b +
            (B : ZMod (p ^ (K + 1))) * x ^ 2 * b⁻¹ + (R : ZMod (p ^ (K + 1))) * x) := by
        push_cast; ring
      rw [e, stdAddChar_p_mul]
      congr 1
      simp only [map_add, map_mul, map_pow, map_intCast, castHom_inv_of_unit _ b hc.1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  unfold gPar
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ key b x]
  rw [Finset.sum_congr rfl fun b _ ↦ sum_castHom (pow_dvd_pow p (Nat.le_succ K))
    (Φ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ K)) (ZMod (p ^ K)) b))]
  rw [← Finset.mul_sum, sum_castHom (pow_dvd_pow p (Nat.le_succ K)) (fun b ↦ ∑ x, Φ b x),
    card_div_succ]
  simp only [Φ]
  ring

omit hp in
theorem not_isUnit_sq_of {N : ℕ} {b c x : ZMod N} (hb : ¬ IsUnit b) (h : b * c = x ^ 2) :
    ¬ IsUnit x := fun hx ↦ hb (isUnit_of_mul_isUnit_left (h ▸ hx.pow 2))

omit hp in
/-- **Solving for one coordinate**: with `u` a unit, `b u = y` has the one solution `y u⁻¹`. -/
theorem sum_solve {N : ℕ} [NeZero N] (u y : ZMod N) (Q : Prop) [Decidable Q] (hu : Q → IsUnit u)
    (f : ZMod N → ℂ) :
    ∑ b : ZMod N, (if Q ∧ b * u = y then f b else 0) = if Q then f (y * u⁻¹) else 0 := by
  classical
  by_cases hQ : Q
  · have hu' := hu hQ
    have h1 := ZMod.mul_inv_of_unit u hu'
    have h2 := ZMod.inv_mul_of_unit u hu'
    have hiff : ∀ b : ZMod N, (Q ∧ b * u = y) ↔ b = y * u⁻¹ := fun b ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hQ, ?_⟩⟩
      · rw [← h.2]; linear_combination (-b) * h1
      · rw [h]; linear_combination y * h2
    rw [Finset.sum_congr rfl fun b _ ↦ if_congr (hiff b) rfl rfl, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hQ]
  · simp only [hQ, false_and, ↓reduceIte, Finset.sum_const_zero]

open Classical in
/-- **Off the vertex, a unit coordinate fixes the cone point**:
`Hens_K(T) = G(m, n, r; ⊤)(p^K) + G(n, m, r; nonunit)(p^K)`. -/
theorem hensSum_eq_gPar (T : ℤ × ℤ × ℤ) {K : ℕ} (hK : 1 ≤ K) :
    hensSum T p K = gPar T.2.2 T.1 T.2.1 (p ^ K) (fun _ ↦ True) +
      gPar T.1 T.2.2 T.2.1 (p ^ K) (fun x ↦ ¬ IsUnit x) := by
  have hz : hensSum T p K = ∑ b : ZMod (p ^ K), ∑ c : ZMod (p ^ K), ∑ x : ZMod (p ^ K),
      ((if IsUnit b ∧ c * b = x ^ 2 then ZMod.stdAddChar ((T.2.2 : ZMod (p ^ K)) * b +
          (T.1 : ZMod (p ^ K)) * c + (T.2.1 : ZMod (p ^ K)) * x) else 0) +
        (if (IsUnit c ∧ ¬ IsUnit x) ∧ b * c = x ^ 2 then ZMod.stdAddChar
          ((T.2.2 : ZMod (p ^ K)) * b + (T.1 : ZMod (p ^ K)) * c + (T.2.1 : ZMod (p ^ K)) * x)
          else 0)) := by
    unfold hensSum
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    have hA : AllDvd p b.val c.val x.val ↔ (¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit x) := by
      simp only [AllDvd, Int.natCast_dvd_natCast, isUnit_iff_not_dvd hK, not_not]
    dsimp only
    simp only [hA, dvd_coneF_iff, ePh_linT, mul_comm c b]
    have u1 : IsUnit b → IsUnit c → b * c = x ^ 2 → IsUnit x := fun hb hc h ↦
      (isUnit_pow_iff two_ne_zero).mp (h ▸ hb.mul hc)
    have u2 : ¬ IsUnit b → b * c = x ^ 2 → ¬ IsUnit x := fun hb h ↦ not_isUnit_sq_of hb h
    by_cases hb : IsUnit b <;> by_cases hc : IsUnit c <;> by_cases hx : IsUnit x <;>
      by_cases hF : b * c = x ^ 2 <;>
      first
      | exact absurd (u1 hb hc hF) hx
      | exact absurd hx (u2 hb hF)
      | simp [hb, hc, hx, hF]
  rw [hz]
  simp only [Finset.sum_add_distrib]
  congr 1
  · unfold gPar
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_solve b (x ^ 2) (IsUnit b) id]
    simp only [and_true]
    by_cases hb : IsUnit b
    · simp only [hb, ↓reduceIte]; congr 1; ring
    · simp only [hb, ↓reduceIte]
  · unfold gPar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_solve c (x ^ 2) (IsUnit c ∧ ¬ IsUnit x) And.left]
    by_cases hc : IsUnit c ∧ ¬ IsUnit x
    · simp only [hc, ↓reduceIte, not_false_eq_true, and_self]; congr 1; ring
    · simp only [hc, ↓reduceIte]

open Classical in
/-- **Hensel in counting form**: `Hens_{K+1}(pT) = p² Hens_K(T)` for `K ≥ 1`, every `T`, every prime
`p`. -/
theorem hensSum_content (T : ℤ × ℤ × ℤ) {K : ℕ} (hK : 1 ≤ K) :
    hensSum ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) p (K + 1) =
      (p : ℂ) ^ 2 * hensSum T p K := by
  rw [hensSum_eq_gPar _ (by omega : 1 ≤ K + 1), hensSum_eq_gPar T hK]
  dsimp only
  rw [gPar_content T.2.2 T.1 T.2.1 hK (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl),
    gPar_content T.1 T.2.2 T.2.1 hK (fun x ↦ ¬ IsUnit x) (fun x ↦ ¬ IsUnit x)
      (fun x ↦ (isUnit_castHom_iff hK (Nat.le_succ K) x).not.symm)]
  ring

open Classical in
/-- **The multiples of `p`, one level down**: `Z_{pT}(p^{j+1}, p^j) = p³ C_T(j)`. -/
theorem zSum_content_low (T : ℤ × ℤ × ℤ) (j : ℕ) :
    zSum ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) (p ^ (j + 1)) (p ^ j) =
      (p : ℂ) ^ 3 * zSum T (p ^ j) (p ^ j) := by
  let red := ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j))
  let Φ : ZMod (p ^ j) → ZMod (p ^ j) → ZMod (p ^ j) → ℂ := fun b c x ↦
    if b * c = x ^ 2 then ZMod.stdAddChar ((T.2.2 : ZMod (p ^ j)) * b + (T.1 : ZMod (p ^ j)) * c +
      (T.2.1 : ZMod (p ^ j)) * x) else 0
  have hv : ∀ y : ZMod (p ^ (j + 1)), ((y.val : ℤ) : ZMod (p ^ j)) = red y := fun y ↦ by
    simp only [red, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have key : ∀ b c x : ZMod (p ^ (j + 1)),
      (if ((p ^ j : ℕ) : ℤ) ∣ coneF b.val c.val x.val then
        ePh (p ^ (j + 1)) (linT ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) b.val c.val x.val)
        else 0) = Φ (red b) (red c) (red x) := by
    intro b c x
    have hc : ((p ^ j : ℕ) : ℤ) ∣ coneF b.val c.val x.val ↔ red b * red c = red x ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hv, ← hv, ← hv]
      simp only [coneF]; push_cast; rw [sub_eq_zero]
    have hl : ePh (p ^ (j + 1)) (linT ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2)
        b.val c.val x.val) = ZMod.stdAddChar ((T.2.2 : ZMod (p ^ j)) * red b +
          (T.1 : ZMod (p ^ j)) * red c + (T.2.1 : ZMod (p ^ j)) * red x) := by
      have e : linT ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) b.val c.val x.val =
          (p : ℤ) * linT T b.val c.val x.val := by unfold linT; ring
      have hm := ePh_mul_cancel (a := p ^ j) hp.out.ne_zero (linT T b.val c.val x.val)
      rw [show p * p ^ j = p ^ (j + 1) by ring] at hm
      rw [e, hm, ePh_eq_stdAddChar']
      congr 1
      have hv' : ∀ y : ZMod (p ^ (j + 1)), ((y.val : ℕ) : ZMod (p ^ j)) = red y := fun y ↦ by
        simp only [red, ZMod.castHom_apply, ZMod.cast_eq_val]
      simp only [linT]; push_cast; simp only [hv']
    simp only [Φ, hc, hl]
  unfold zSum
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl
    fun x _ ↦ key b c x]
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    sum_castHom (pow_dvd_pow p (Nat.le_succ j)) (Φ (red b) (red c))]
  rw [Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm.trans (congrArg _
    (sum_castHom (pow_dvd_pow p (Nat.le_succ j)) (fun c ↦ ∑ x, Φ (red b) c x)))]
  rw [← Finset.mul_sum, sum_castHom (pow_dvd_pow p (Nat.le_succ j))
    (fun b ↦ ((p ^ (j + 1) / p ^ j : ℕ) : ℂ) * ∑ c, ∑ x, Φ b c x), ← Finset.mul_sum, card_div_succ]
  have hz : ∀ b c x : ZMod (p ^ j), (if ((p ^ j : ℕ) : ℤ) ∣ coneF b.val c.val x.val then
      ePh (p ^ j) (linT T b.val c.val x.val) else 0) = Φ b c x := fun b c x ↦ by
    simp only [Φ, dvd_coneF_iff, ePh_linT]
  simp only [hz]
  ring

open Classical in
/-- **The content step on the cone**: `C_{pT}(j + 2) = p² Hens_{j+1}(T) + p³ C_T(j)`, every `T`,
every prime `p`. -/
theorem zSum_content (T : ℤ × ℤ × ℤ) (j : ℕ) :
    zSum ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) (p ^ (j + 2)) (p ^ (j + 2)) =
      (p : ℂ) ^ 2 * hensSum T p (j + 1) + (p : ℂ) ^ 3 * zSum T (p ^ j) (p ^ j) := by
  rw [zSum_split, hensSum_content T (by omega : 1 ≤ j + 1), zSum_content_low]

open Classical in
/-- At level `p` the Hensel part is the Plücker sum (a multiple of `p` in all three coordinates
has `p² ∣ bc − x²`). -/
theorem hensSum_one (T : ℤ × ℤ × ℤ) : hensSum T p 1 = plSum T (p ^ 1) := by
  unfold hensSum plSum plTerm
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [one_mul]
  change _ = (if plCond (p ^ (0 + 1)) _ _ _ then _ else _)
  rw [plCond_primePow_iff]
  have h2 : AllDvd p v.1.val v.2.1.val v.2.2.val →
      ((p ^ (0 + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := by
    rintro ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨x, hx⟩⟩
    refine ⟨b * c - x ^ 2, ?_⟩
    simp only [coneF, hb, hc, hx]; push_cast; ring
  have hL : T.2.2 * (v.1.val : ℤ) + T.1 * (v.2.1.val : ℤ) + T.2.1 * (v.2.2.val : ℤ) =
      linT T v.1.val v.2.1.val v.2.2.val := rfl
  rw [hL]
  by_cases ha : AllDvd p v.1.val v.2.1.val v.2.2.val
  · simp only [ha, h2 ha, not_true_eq_false, false_and, and_true, and_false, ↓reduceIte]
  · simp only [ha, not_false_eq_true, true_and, false_and, and_true, zero_add]

/-- `C_T(0) = 1`. -/
theorem zSum_one_one (T : ℤ × ℤ × ℤ) : zSum T 1 1 = 1 := by
  unfold zSum
  rw [Fintype.sum_eq_single 0 (fun v hv ↦ absurd (Subsingleton.elim v 0) hv)]
  simp [coneF, linT, ePh]

/-- `S_{pT}(p) = p² − 1`: the form `pT` vanishes mod `p`. -/
theorem plSum_content_prime (T : ℤ × ℤ × ℤ) :
    plSum ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) p = (p : ℂ) ^ 2 - 1 := by
  rw [plSum_prime_veronese]
  have h0 : ∀ a : ℤ, (((p : ℤ) * a : ℤ) : ZMod p) = 0 := fun a ↦ by push_cast; simp
  simp only [h0, zero_mul, add_zero, ↓reduceIte]
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ, ZMod.card]
  push_cast; ring

/-- **The content move at a prime power**, `p ∤ n`, every prime `p`:
`S_{pT}(p^{j+1}) = p² S_T(p^j) + S_{T[g]}(p^{j+1})`, `T[g] = (n, pr, p²m)`; that is,
`L_p(pT, X) = p²X L_p(T, X) + L_p(T[g], X)`. -/
theorem plSum_content (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) (j : ℕ) :
    plSum ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) (p ^ (j + 1)) =
      (p : ℂ) ^ 2 * plSum T (p ^ j) + plSum (T.1, p * T.2.1, p ^ 2 * T.2.2) (p ^ (j + 1)) := by
  obtain ⟨g1, gp, gp2, gp3, gpj⟩ := plSum_sublattice T hn
  set pT : ℤ × ℤ × ℤ := ((p : ℤ) * T.1, (p : ℤ) * T.2.1, (p : ℤ) * T.2.2) with hpT
  have hT : ¬ AllDvd p T.2.2 T.1 T.2.1 := fun h ↦ hn h.2.1
  -- the cone sums of `T` are its unit sums
  have hC : ∀ k, zSum T (p ^ (k + 1)) (p ^ (k + 1)) = uSum T p (p ^ (k + 1)) := fun k ↦
    zSum_top_eq_uSum T hn (pow_succ' p k)
  have hH1 : hensSum T p 1 = uSum T p (p ^ 1) - 1 := by
    rw [hensSum_one]; simp only [pow_one]; exact plSum_prime_eq_uSum T hn
  have hC0 : zSum T (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one T
  have hS1 : plSum T (p ^ 1) = uSum T p (p ^ 1) - 1 := by
    simp only [pow_one]; exact plSum_prime_eq_uSum T hn
  -- `C_{pT}(1) = p²`
  have hCp1 : zSum pT (p ^ 1) (p ^ 1) = (p : ℂ) ^ 2 := by
    simp only [pow_one]; rw [zSum_prime, plSum_content_prime]; ring
  rcases j with _ | _ | _ | j
  · simp only [zero_add, pow_one, pow_zero, plSum_one]
    rw [plSum_content_prime, gp]; ring
  · have h := plSum_climb (p := p) pT 0
    have a1 := hensSum_content (p := p) T (K := 1) le_rfl
    have a2 := zSum_content_low (p := p) T 0
    simp only [zero_add, Nat.reduceAdd, pow_one, pow_zero] at h a1 a2 hC0 hCp1 hH1 hS1 gp2 ⊢
    rw [← hpT] at a1 a2
    linear_combination h + a1 + a2 + (p : ℂ) ^ 3 * hC0 - hCp1 + (p : ℂ) ^ 2 * hH1 -
      (p : ℂ) ^ 2 * hS1 - gp2
  · have h := plSum_climb (p := p) pT 1
    have a1 := hensSum_content (p := p) T (K := 2) (by omega)
    have a2 := zSum_content_low (p := p) T 1
    have a3 := zSum_content (p := p) T 0
    have hH2 := hensSum_eq_uSum T hn 0
    have hC1 := hC 0
    have hS2 := plSum_eq_uSum T hn 0
    simp only [zero_add, Nat.reduceAdd, pow_one, pow_zero] at h a1 a2 a3 hH2 hC1 hS2 hC0 hH1 hS1 ⊢
    rw [← hpT] at a1 a2 a3
    linear_combination h + a1 + a2 - a3 + (p : ℂ) ^ 2 * hH2 + (p : ℂ) ^ 3 * hC1 -
      (p : ℂ) ^ 2 * hH1 - (p : ℂ) ^ 3 * hC0 - (p : ℂ) ^ 2 * hS2 - gp3 - (p : ℂ) ^ 3 * hS1
  · have h := plSum_climb (p := p) pT (j + 2)
    have a1 := hensSum_content (p := p) T (K := j + 3) (by omega)
    have a2 := zSum_content_low (p := p) T (j + 2)
    have a3 := zSum_content (p := p) T (j + 1)
    have hH3 := hensSum_eq_uSum T hn (j + 1)
    have hH2 := hensSum_eq_uSum T hn j
    have hC2 := hC (j + 1)
    have hC1 := hC j
    have hS3 := plSum_eq_uSum T hn (j + 1)
    have hS2 := plSum_eq_uSum T hn j
    have hg := gpj j
    simp only [add_assoc, Nat.reduceAdd] at h a1 a2 a3 hH3 hH2 hC2 hC1 hS3 hS2 hg ⊢
    rw [← hpT] at a1 a2 a3
    linear_combination h + a1 + a2 - a3 + (p : ℂ) ^ 2 * hH3 + (p : ℂ) ^ 3 * hC2 -
      (p : ℂ) ^ 2 * hH2 - (p : ℂ) ^ 3 * hC1 - (p : ℂ) ^ 2 * hS3 - hg - (p : ℂ) ^ 3 * hS2

end Content

end TauTrack.Siegel
