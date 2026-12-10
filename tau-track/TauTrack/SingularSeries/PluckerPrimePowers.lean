module

public import TauTrack.SingularSeries.PluckerSingularSeries

/-!
# S65 F3: the singular series of `E⁽²⁾_k` at prime powers

`S_T(a) = Σ_{(b, c, x) mod a, plCond} e((mb + nc + rx)/a)` (`plSum`, `SingularSeries/PluckerSingularSeries.lean`)
is multiplicative, and `S_T(p) = p·N_p(T) − (p + 1)`. Here we climb the powers of `p`.

Write `F(b, c, x) = bc − x²` (the cone), `ℓ_T(b, c, x) = mb + nc + rx` (the form of `T`) and
`Z(q, d) = Σ_{v mod q, d ∣ F(v)} e(ℓ_T(v)/q)`.

## Main results

* `zSum_eq_zero_of_free_digit`: **a free digit kills the sum**. If `q = p q'`, `d ∣ q'` and `T ≢ 0`
  mod `p`, then `Z(q, d) = 0`: shifting one coordinate by `q'` keeps `d ∣ F` and multiplies the
  character by `e(·/p) ≠ 1`.
* `plSum_climb`: **the climbing identity**, for every `T`, every prime `p` and every `j`:
  `S_T(p^{j+2}) = Hens_{j+2}(T) + Z(p^{j+1}, p^j) − Z(p^{j+1}, p^{j+1})`.
  The Plücker residues mod `p^{j+2}` split into those with `(b, c, x) ≢ 0` mod `p` (`Hens`) and the
  multiples `p·(b′, c′, x′)`, which are the cone mod `p^{j+1}` one level down (`F(pv′) = p²F(v′)`).
* `exists_tangent`, `hensSum_eq_zero`: **Hensel**. If `p ∤ r² − 4nm`, the form `ℓ_T` is never
  proportional to the normal `(c, b, −2x)` of the cone at a point `≢ 0` mod `p`; so a tangent
  direction `u` with `ℓ_T(u) ≢ 0` exists, the shift `v ↦ v + p^{j+1}u` keeps `p^{j+2} ∣ F(v)`, and
  `Hens_{j+2}(T) = 0`.
* `plSum_prime_sq`, `plSum_prime_pow`: **at `p ∤ r² − 4nm`, `S_T(p²) = −(1 + S_T(p))` and
  `S_T(p^j) = 0` for `j ≥ 3`**, every prime `p` (also `p = 2` when `r` is odd);
  `plSum_prime_sq_chi`: `S_T(p²) = −χ_p(r² − 4nm) p` for odd `p`. So the local factor is
  `Σ_j S_T(p^j) X^j = (1 − X)(1 + χ p X) = (1 − X)(1 − p²X²)/(1 − χ p X)` (`plSum_primePow_good`).
* `plSumN_euler`: **the Euler product** `S_T(a) = ∏_{p^k ∥ a} L_p(k)` for every `a` whose prime
  factors are odd and prime to `Δ = r² − 4nm`.
* `plSumN_eq_moebius_mul`: **`S_T = μ ⋆ (μ² · J(Δ | ·) · id)`** on those `a`, in Mathlib's Dirichlet
  algebra (`ArithmeticFunction`). The genus-two singular series is the genus-one rung `μ` (Bell series
  `1 − X`, Ramanujan's sums) composed with the class-number rung `χ_Δ · id` on squarefree numbers
  (`1 + χpX = (1 − p²X²)/(1 − χpX)`); as Dirichlet series
  `Σ S_T(a)a^{−s} = L(s − 1, χ_Δ)/(ζ(s)ζ(2s − 2))` away from `2Δ`, and at `s = k` this is the
  `L(k − 1, χ_D)` of Cohen's `H(k − 1, N)`.

The numbers are checked in `scripts/numerics/siegel_prime_powers_tower.py` (P1, P2).

## Status

Done (30 Nov 2026): all of the above. Open: the bad primes `p ∣ 2Δ` (Kaufhold's `F_p`, where
`Hens` no longer vanishes and the conductor of `Δ` enters), and the analytic assembly (F5–F6).
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-- The cone `F(b, c, x) = bc − x²`. -/
def coneF (b c x : ℤ) : ℤ := b * c - x ^ 2

/-- The linear form of `T = (n, r, m)`: `ℓ_T(b, c, x) = mb + nc + rx`. -/
def linT (T : ℤ × ℤ × ℤ) (b c x : ℤ) : ℤ := T.2.2 * b + T.1 * c + T.2.1 * x

open Classical in
/-- `Z(q, d) = Σ_{v mod q, d ∣ F(v)} e(ℓ_T(v)/q)`. -/
noncomputable def zSum (T : ℤ × ℤ × ℤ) (q : ℕ) [NeZero q] (d : ℕ) : ℂ :=
  ∑ v : ZMod q × ZMod q × ZMod q,
    if (d : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then ePh q (linT T v.1.val v.2.1.val v.2.2.val)
    else 0

/-- `p` divides all three coordinates. -/
def AllDvd (p : ℕ) (b c x : ℤ) : Prop := (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ x

open Classical in
/-- The Hensel part: residues mod `p^j` on the cone with `(b, c, x) ≢ 0` mod `p`. -/
noncomputable def hensSum (T : ℤ × ℤ × ℤ) (p j : ℕ) [NeZero (p ^ j)] : ℂ :=
  ∑ v : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j),
    if ¬ AllDvd p v.1.val v.2.1.val v.2.2.val ∧ ((p ^ j : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val
    then ePh (p ^ j) (linT T v.1.val v.2.1.val v.2.2.val) else 0

/-! ## The character -/

theorem ePh_add (a : ℕ) (s t : ℤ) : ePh a (s + t) = ePh a s * ePh a t := by
  unfold ePh; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ePh_mul_cancel {a k : ℕ} (hk : k ≠ 0) (t : ℤ) : ePh (k * a) (k * t) = ePh a t := by
  unfold ePh; congr 1
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast; field_simp

theorem ePh_ne_one {p : ℕ} (hp : p ≠ 0) {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : ePh p t ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  apply ht
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hn' : 2 * π * I * (t : ℂ) = n * (2 * π * I) * p := (div_eq_iff hp').mp hn
  have e1 : (2 * π * I) * (t : ℂ) = (2 * π * I) * (n * p) := by linear_combination hn'
  have : (t : ℂ) = n * p := mul_left_cancel₀ h2 e1
  exact ⟨n, by exact_mod_cast (by rw [this]; push_cast; ring : (t : ℂ) = (p : ℤ) * n)⟩

/-- **A shift that rotates the summand kills the sum.** -/
theorem sum_eq_zero_of_shift {α : Type*} [AddCommGroup α] [Fintype α] (f : α → ℂ) (w : α) {ζ : ℂ}
    (hζ : ζ ≠ 1) (h : ∀ v, f (v + w) = ζ * f v) : ∑ v, f v = 0 := by
  have h1 : ∑ v, f v = ζ * ∑ v, f v := by
    calc ∑ v, f v = ∑ v, f (v + w) :=
          (Fintype.sum_equiv (Equiv.addRight w) (fun v ↦ f (v + w)) f fun _ ↦ rfl).symm
      _ = ∑ v, ζ * f v := Finset.sum_congr rfl fun v _ ↦ h v
      _ = ζ * ∑ v, f v := (Finset.mul_sum _ _ _).symm
  have : (1 - ζ) * ∑ v, f v = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hζ))

/-- `(y + t).val ≡ y.val + t` modulo `q`. -/
theorem val_add_intCast_modEq {q : ℕ} [NeZero q] (y : ZMod q) (t : ℤ) :
    ((y + (t : ZMod q)).val : ℤ) ≡ y.val + t [ZMOD q] :=
  val_modEq_of_cast _ _ (by push_cast; simp)

theorem coneF_modEq {d : ℕ} {b c x b' c' x' : ℤ} (hb : b ≡ b' [ZMOD d]) (hc : c ≡ c' [ZMOD d])
    (hx : x ≡ x' [ZMOD d]) : coneF b c x ≡ coneF b' c' x' [ZMOD d] := by
  unfold coneF; exact (hb.mul hc).sub (hx.pow 2)

theorem linT_modEq (T : ℤ × ℤ × ℤ) {d : ℕ} {b c x b' c' x' : ℤ} (hb : b ≡ b' [ZMOD d])
    (hc : c ≡ c' [ZMOD d]) (hx : x ≡ x' [ZMOD d]) : linT T b c x ≡ linT T b' c' x' [ZMOD d] := by
  unfold linT; exact ((hb.mul_left _).add (hc.mul_left _)).add (hx.mul_left _)

theorem dvd_iff_of_modEq {d : ℕ} {s t : ℤ} (h : s ≡ t [ZMOD d]) : (d : ℤ) ∣ s ↔ (d : ℤ) ∣ t := by
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun hs ↦ h.symm.trans hs, fun ht ↦ h.trans ht⟩

/-! ## A free digit -/

/-- **A free digit kills the sum**: `Z(pq′, d) = 0` when `d ∣ q′` and `T ≢ 0` mod `p`. -/
theorem zSum_eq_zero_of_free_digit (T : ℤ × ℤ × ℤ) {p q q' d : ℕ} [NeZero q] (hq : q = p * q')
    (hd : d ∣ q') (hT : ¬ AllDvd p T.2.2 T.1 T.2.1) : zSum T q d = 0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq; exact hq0 hq
  have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq; exact hq0 hq
  have hdq : (d : ℤ) ∣ q := by rw [hq]; exact_mod_cast dvd_mul_of_dvd_right hd p
  -- choose the coordinate with `p ∤` its coefficient
  obtain ⟨e₁, e₂, e₃, he⟩ : ∃ e₁ e₂ e₃ : ℤ, ¬ (p : ℤ) ∣ linT T e₁ e₂ e₃ := by
    by_contra hcon
    push Not at hcon
    exact hT ⟨by simpa [linT] using hcon 1 0 0, by simpa [linT] using hcon 0 1 0,
      by simpa [linT] using hcon 0 0 1⟩
  let w : ZMod q × ZMod q × ZMod q := (((q' * e₁ : ℤ) : ZMod q), ((q' * e₂ : ℤ) : ZMod q),
    ((q' * e₃ : ℤ) : ZMod q))
  refine sum_eq_zero_of_shift _ w (ePh_ne_one hp0 he) fun v ↦ ?_
  have h1 := val_add_intCast_modEq v.1 (q' * e₁)
  have h2 := val_add_intCast_modEq v.2.1 (q' * e₂)
  have h3 := val_add_intCast_modEq v.2.2 (q' * e₃)
  simp only [w, Prod.fst_add, Prod.snd_add]
  have hF : coneF (v.1 + ((q' * e₁ : ℤ) : ZMod q)).val (v.2.1 + ((q' * e₂ : ℤ) : ZMod q)).val
      (v.2.2 + ((q' * e₃ : ℤ) : ZMod q)).val ≡ coneF v.1.val v.2.1.val v.2.2.val [ZMOD d] := by
    refine (coneF_modEq (h1.of_dvd hdq) (h2.of_dvd hdq) (h3.of_dvd hdq)).trans ?_
    have hd' : (d : ℤ) ∣ q' := by exact_mod_cast hd
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    have : coneF (v.1.val + q' * e₁) (v.2.1.val + q' * e₂) (v.2.2.val + q' * e₃) -
        coneF v.1.val v.2.1.val v.2.2.val =
        q' * (e₁ * v.2.1.val + e₂ * v.1.val - 2 * e₃ * v.2.2.val + q' * (e₁ * e₂ - e₃ ^ 2)) := by
      unfold coneF; ring
    rw [this]; exact dvd_mul_of_dvd_left hd' _
  have hL : ePh q (linT T (v.1 + ((q' * e₁ : ℤ) : ZMod q)).val
      (v.2.1 + ((q' * e₂ : ℤ) : ZMod q)).val (v.2.2 + ((q' * e₃ : ℤ) : ZMod q)).val) =
      ePh p (linT T e₁ e₂ e₃) * ePh q (linT T v.1.val v.2.1.val v.2.2.val) := by
    rw [ePh_congr hq0 (linT_modEq T h1 h2 h3)]
    have : linT T (v.1.val + q' * e₁) (v.2.1.val + q' * e₂) (v.2.2.val + q' * e₃) =
        linT T v.1.val v.2.1.val v.2.2.val + q' * linT T e₁ e₂ e₃ := by unfold linT; ring
    rw [this, ePh_add, mul_comm]
    congr 1
    rw [hq, mul_comm p q']
    exact_mod_cast ePh_mul_cancel hq'0 _
  have hiff := dvd_iff_of_modEq hF
  rw [hL]
  by_cases hb : (d : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val
  · simp only [hiff.mpr hb, hb, ↓reduceIte]
  · have ha : ¬ (d : ℤ) ∣ coneF (v.1 + ((q' * e₁ : ℤ) : ZMod q)).val
        (v.2.1 + ((q' * e₂ : ℤ) : ZMod q)).val (v.2.2 + ((q' * e₃ : ℤ) : ZMod q)).val :=
      fun h ↦ hb (hiff.mp h)
    simp only [ha, hb, ↓reduceIte, mul_zero]

/-! ## Hensel: the part off the vertex vanishes at good primes -/

section Hensel

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A tangent direction that `T` sees.** At a point `(b, c, x) ≠ 0` of the cone `bc = x²` over
`𝔽_p`, if `r² − 4nm ≠ 0` there is `u` with `c u₁ + b u₂ − 2x u₃ = 0` (tangent to the cone) and
`m u₁ + n u₂ + r u₃ ≠ 0`: the form `ℓ_T` is not proportional to the normal `(c, b, −2x)`. -/
theorem exists_tangent (b c x m n r : ZMod p) (hv : ¬(b = 0 ∧ c = 0 ∧ x = 0)) (hF : b * c = x ^ 2)
    (hD : r ^ 2 - 4 * n * m ≠ 0) :
    ∃ u₁ u₂ u₃ : ZMod p, c * u₁ + b * u₂ - 2 * x * u₃ = 0 ∧ m * u₁ + n * u₂ + r * u₃ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon b (-c) 0 (by ring)
  have h2 := hcon (2 * x) 0 c (by ring)
  have h3 := hcon 0 (2 * x) b (by ring)
  apply hD
  by_cases hc : c = 0
  · have hx : x = 0 := by
      have : x ^ 2 = 0 := by rw [← hF, hc, mul_zero]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hb : b ≠ 0 := fun hb ↦ hv ⟨hb, hc, hx⟩
    have : b ^ 2 * (r ^ 2 - 4 * n * m) = 0 := by
      linear_combination (r * b - 2 * n * x) * h3 - 4 * n * b * h1 - 4 * n ^ 2 * hF
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb)
  · have : c ^ 2 * (r ^ 2 - 4 * n * m) = 0 := by
      linear_combination (r * c - 2 * m * x) * h2 + 4 * m * c * h1 - 4 * m ^ 2 * hF
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hc)

/-- Reduction of a residue mod `q` to `ZMod p`, through its value. -/
def redP (p : ℕ) {q : ℕ} (y : ZMod q) : ZMod p := ((y.val : ℤ) : ZMod p)

theorem redP_add_of_dvd {q : ℕ} [NeZero q] (hpq : (p : ℤ) ∣ q) (y : ZMod q) {t : ℤ}
    (ht : (p : ℤ) ∣ t) : redP p (y + (t : ZMod q)) = redP p y := by
  unfold redP
  have h := (val_add_intCast_modEq y t).of_dvd hpq
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr h]
  push_cast
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr ht, add_zero]

theorem redP_eq_zero_iff {q : ℕ} (y : ZMod q) : redP p y = 0 ↔ (p : ℤ) ∣ y.val := by
  unfold redP; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem allDvd_iff_redP {q : ℕ} (v : ZMod q × ZMod q × ZMod q) :
    AllDvd p v.1.val v.2.1.val v.2.2.val ↔ (redP p v.1, redP p v.2.1, redP p v.2.2) = 0 := by
  simp only [AllDvd, ← redP_eq_zero_iff, Prod.mk_eq_zero]

/-- **The Hensel step on the cone**: moving along a tangent direction by `p^{j+1}` keeps
`p^{j+2} ∣ bc − x²`. -/
theorem coneF_tangent_shift (j : ℕ) {b c x u₁ u₂ u₃ : ℤ} (hg : (p : ℤ) ∣ c * u₁ + b * u₂ - 2 * x * u₃) :
    ((p : ℤ) ^ (j + 2)) ∣ coneF (b + p ^ (j + 1) * u₁) (c + p ^ (j + 1) * u₂) (x + p ^ (j + 1) * u₃)
      - coneF b c x := by
  have : coneF (b + p ^ (j + 1) * u₁) (c + p ^ (j + 1) * u₂) (x + p ^ (j + 1) * u₃) - coneF b c x =
      (p : ℤ) ^ (j + 1) * (c * u₁ + b * u₂ - 2 * x * u₃) + (p : ℤ) ^ (j + 2) * ((p : ℤ) ^ j * (u₁ * u₂ - u₃ ^ 2)) := by
    unfold coneF; ring
  rw [this]
  refine dvd_add ?_ (dvd_mul_right _ _)
  rw [pow_succ]; exact mul_dvd_mul_left _ hg

open Classical in
/-- **Hensel**: if `p ∤ r² − 4nm`, the cone residues mod `p^{j+2}` off the vertex contribute nothing. -/
theorem hensSum_eq_zero (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) (j : ℕ) :
    hensSum T p (j + 2) = 0 := by
  set q := p ^ (j + 2) with hqdef
  have hq0 : q ≠ 0 := NeZero.ne q
  have hpq : (p : ℤ) ∣ (q : ℕ) := by
    rw [hqdef]; push_cast; exact dvd_pow_self _ (by omega)
  have hp0 : p ≠ 0 := hp.out.ne_zero
  let red : ZMod q × ZMod q × ZMod q → ZMod p × ZMod p × ZMod p :=
    fun v ↦ (redP p v.1, redP p v.2.1, redP p v.2.2)
  let g : ZMod q × ZMod q × ZMod q → ℂ := fun v ↦
    if ¬ AllDvd p v.1.val v.2.1.val v.2.2.val ∧ ((q : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val
    then ePh q (linT T v.1.val v.2.1.val v.2.2.val) else 0
  have hsplit : hensSum T p (j + 2) = ∑ w : ZMod p × ZMod p × ZMod p,
      ∑ v : ZMod q × ZMod q × ZMod q, if red v = w then g v else 0 := by
    unfold hensSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, g, q]
  rw [hsplit]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  -- the fibre over `w`
  by_cases hw0 : w = 0
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : red v = w
    · have : AllDvd p v.1.val v.2.1.val v.2.2.val := (allDvd_iff_redP v).mpr (hv.trans hw0)
      simp only [hv, ↓reduceIte, g, this, not_true_eq_false, false_and]
    · simp only [hv, ↓reduceIte]
  by_cases hwF : w.1 * w.2.1 = w.2.2 ^ 2
  swap
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : red v = w
    · have hc : ¬ ((q : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := by
        intro hd
        apply hwF
        have h1 : (p : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := dvd_trans hpq hd
        have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
        rw [← hv]
        simp only [red, redP, coneF] at h2 ⊢
        push_cast at h2 ⊢
        linear_combination h2
      simp only [hv, ↓reduceIte, g, hc, and_false]
    · simp only [hv, ↓reduceIte]
  -- a tangent direction
  have hD' : ((T.2.1 : ZMod p)) ^ 2 - 4 * (T.1 : ZMod p) * (T.2.2 : ZMod p) ≠ 0 := by
    intro h0; apply hD
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h0
  have hw0' : ¬(w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2 = 0) := fun h ↦ hw0 (by simp [Prod.ext_iff, h.1, h.2.1, h.2.2])
  obtain ⟨u₁, u₂, u₃, htan, hlin⟩ := exists_tangent w.1 w.2.1 w.2.2 (T.2.2 : ZMod p) (T.1 : ZMod p)
    (T.2.1 : ZMod p) hw0' hwF hD'
  set U₁ : ℤ := (u₁.val : ℤ)
  set U₂ : ℤ := (u₂.val : ℤ)
  set U₃ : ℤ := (u₃.val : ℤ)
  have hζ : ePh p (linT T U₁ U₂ U₃) ≠ 1 := by
    refine ePh_ne_one hp0 fun hd ↦ hlin ?_
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    simp only [linT, U₁, U₂, U₃] at this
    push_cast at this
    simp only [ZMod.natCast_zmod_val] at this
    linear_combination this
  have hdP : ∀ t : ℤ, (p : ℤ) ∣ (p : ℤ) ^ (j + 1) * t := fun t ↦
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) t
  let sh : ZMod q × ZMod q × ZMod q := ((((p : ℤ) ^ (j + 1) * U₁ : ℤ) : ZMod q),
    (((p : ℤ) ^ (j + 1) * U₂ : ℤ) : ZMod q), (((p : ℤ) ^ (j + 1) * U₃ : ℤ) : ZMod q))
  refine sum_eq_zero_of_shift (fun v ↦ if red v = w then g v else 0) sh hζ fun v ↦ ?_
  have hred : red (v + sh) = red v := by
    simp only [red, sh, Prod.fst_add, Prod.snd_add]
    rw [redP_add_of_dvd hpq _ (hdP _), redP_add_of_dvd hpq _ (hdP _), redP_add_of_dvd hpq _ (hdP _)]
  simp only [hred]
  by_cases hv : red v = w
  swap
  · simp only [hv, ↓reduceIte, mul_zero]
  simp only [hv, ↓reduceIte, g]
  have h1 := val_add_intCast_modEq v.1 ((p : ℤ) ^ (j + 1) * U₁)
  have h2 := val_add_intCast_modEq v.2.1 ((p : ℤ) ^ (j + 1) * U₂)
  have h3 := val_add_intCast_modEq v.2.2 ((p : ℤ) ^ (j + 1) * U₃)
  have hall : AllDvd p (v + sh).1.val (v + sh).2.1.val (v + sh).2.2.val ↔
      AllDvd p v.1.val v.2.1.val v.2.2.val := by
    rw [allDvd_iff_redP, allDvd_iff_redP]
    exact Iff.of_eq (congrArg (· = 0) hred)
  have hg : (p : ℤ) ∣ (v.2.1.val : ℤ) * U₁ + (v.1.val : ℤ) * U₂ - 2 * (v.2.2.val : ℤ) * U₃ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e1 : redP p v.1 = w.1 := congrArg Prod.fst hv
    have e2 : redP p v.2.1 = w.2.1 := congrArg (fun z ↦ z.2.1) hv
    have e3 : redP p v.2.2 = w.2.2 := congrArg (fun z ↦ z.2.2) hv
    simp only [redP] at e1 e2 e3
    simp only [U₁, U₂, U₃]
    push_cast at e1 e2 e3 ⊢
    rw [e1, e2, e3]
    simp only [ZMod.natCast_zmod_val]
    exact htan
  have hcone : (((q : ℕ) : ℤ) ∣ coneF (v + sh).1.val (v + sh).2.1.val (v + sh).2.2.val) ↔
      ((q : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := by
    simp only [sh, Prod.fst_add, Prod.snd_add]
    rw [dvd_iff_of_modEq (coneF_modEq h1 h2 h3)]
    have hqq : ((q : ℕ) : ℤ) = (p : ℤ) ^ (j + 2) := by rw [hqdef]; push_cast; rfl
    rw [hqq]
    have := coneF_tangent_shift (p := p) j hg
    constructor
    · intro h; have := dvd_sub h this; simpa using this
    · intro h; have := dvd_add h this; simpa using this
  have hchar : ePh q (linT T (v + sh).1.val (v + sh).2.1.val (v + sh).2.2.val) =
      ePh p (linT T U₁ U₂ U₃) * ePh q (linT T v.1.val v.2.1.val v.2.2.val) := by
    simp only [sh, Prod.fst_add, Prod.snd_add]
    rw [ePh_congr hq0 (linT_modEq T h1 h2 h3)]
    have : linT T (v.1.val + (p : ℤ) ^ (j + 1) * U₁) (v.2.1.val + (p : ℤ) ^ (j + 1) * U₂)
        (v.2.2.val + (p : ℤ) ^ (j + 1) * U₃) =
        linT T v.1.val v.2.1.val v.2.2.val + ((p ^ (j + 1) : ℕ) : ℤ) * linT T U₁ U₂ U₃ := by
      unfold linT; push_cast; ring
    rw [this, ePh_add, mul_comm]
    congr 1
    rw [hqdef, pow_succ]
    exact ePh_mul_cancel (pow_ne_zero _ hp0) _
  simp only [hall, hcone, hchar, mul_ite, mul_zero]

end Hensel

/-! ## The multiples of `p`: one level down -/

section Climb

variable {p : ℕ} [hp : Fact p.Prime]

/-- `y ↦ p y` from `ZMod p^j` to `ZMod p^{j+1}`, through values. -/
def upP (p j : ℕ) (y : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * y.val : ℕ) : ZMod (p ^ (j + 1)))

/-- `z ↦ z / p` from `ZMod p^{j+1}` to `ZMod p^j`, through values. -/
def downP (p j : ℕ) (z : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((z.val / p : ℕ) : ZMod (p ^ j))

theorem upP_val (j : ℕ) (y : ZMod (p ^ j)) : (upP p j y).val = p * y.val := by
  unfold upP
  apply ZMod.val_cast_of_lt
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hp.out.pos

theorem downP_upP (j : ℕ) (y : ZMod (p ^ j)) : downP p j (upP p j y) = y := by
  unfold downP
  rw [upP_val, Nat.mul_div_cancel_left _ hp.out.pos, ZMod.natCast_zmod_val]

theorem upP_downP (j : ℕ) {z : ZMod (p ^ (j + 1))} (hz : p ∣ z.val) : upP p j (downP p j z) = z := by
  unfold upP downP
  have hlt : z.val / p < p ^ j := by
    rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact ZMod.val_lt z
  rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel' hz, ZMod.natCast_zmod_val]

theorem allDvd_val_iff {q : ℕ} (v : ZMod q × ZMod q × ZMod q) :
    AllDvd p v.1.val v.2.1.val v.2.2.val ↔ p ∣ v.1.val ∧ p ∣ v.2.1.val ∧ p ∣ v.2.2.val := by
  simp only [AllDvd, Int.natCast_dvd_natCast]

open Classical in
/-- **The multiples of `p` mod `p^{j+1}` are `p` times the residues mod `p^j`.** -/
theorem sum_allDvd (j : ℕ) (G : ℤ → ℤ → ℤ → ℂ) :
    ∑ v : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)),
      (if AllDvd p v.1.val v.2.1.val v.2.2.val then G v.1.val v.2.1.val v.2.2.val else 0) =
    ∑ v : ZMod (p ^ j) × ZMod (p ^ j) × ZMod (p ^ j),
      G (p * v.1.val) (p * v.2.1.val) (p * v.2.2.val) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun v ↦ (upP p j v.1, upP p j v.2.1, upP p j v.2.2))
    (fun z ↦ (downP p j z.1, downP p j z.2.1, downP p j z.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, allDvd_val_iff, upP_val]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro z _; simp
  · intro v _; simp only [downP_upP]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, allDvd_val_iff] at hz
    simp only [upP_downP j hz.1, upP_downP j hz.2.1, upP_downP j hz.2.2]
  · intro v _
    simp only [upP_val]; push_cast; rfl

theorem coneF_mul (t b c x : ℤ) : coneF (t * b) (t * c) (t * x) = t ^ 2 * coneF b c x := by
  unfold coneF; ring

theorem linT_mul (T : ℤ × ℤ × ℤ) (t b c x : ℤ) : linT T (t * b) (t * c) (t * x) = t * linT T b c x := by
  unfold linT; ring

open Classical in
/-- **The multiples of `p` on the cone mod `p^{j+1}`, to depth `p^{d+2}`, are `Z(p^j, p^d)`.** -/
theorem sum_allDvd_cone (T : ℤ × ℤ × ℤ) (j d : ℕ) :
    ∑ v : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)),
      (if AllDvd p v.1.val v.2.1.val v.2.2.val then
        (if ((p ^ (d + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
          ePh (p ^ (j + 1)) (linT T v.1.val v.2.1.val v.2.2.val) else 0) else 0) =
    zSum T (p ^ j) (p ^ d) := by
  rw [sum_allDvd j (fun b c x ↦ if ((p ^ (d + 2) : ℕ) : ℤ) ∣ coneF b c x then
    ePh (p ^ (j + 1)) (linT T b c x) else 0)]
  unfold zSum
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hdvd : ((p ^ (d + 2) : ℕ) : ℤ) ∣ coneF (p * v.1.val) (p * v.2.1.val) (p * v.2.2.val) ↔
      ((p ^ d : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := by
    rw [coneF_mul]; push_cast
    rw [pow_add, mul_comm ((p : ℤ) ^ d)]
    exact mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)
  have hch : ePh (p ^ (j + 1)) (linT T (p * v.1.val) (p * v.2.1.val) (p * v.2.2.val)) =
      ePh (p ^ j) (linT T v.1.val v.2.1.val v.2.2.val) := by
    rw [linT_mul, pow_succ']; exact ePh_mul_cancel hp.out.ne_zero _
  simp only [hdvd, hch]

theorem zSum_congr (T : ℤ × ℤ × ℤ) {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') (d : ℕ) :
    zSum T q d = zSum T q' d := by subst h; rfl

open Classical in
/-- **The cone mod `p^{j+2}` = Hensel part + the cone one level down.** -/
theorem zSum_split (T : ℤ × ℤ × ℤ) (j : ℕ) :
    zSum T (p ^ (j + 2)) (p ^ (j + 2)) = hensSum T p (j + 2) + zSum T (p ^ (j + 1)) (p ^ j) := by
  rw [← sum_allDvd_cone T (j + 1) j, hensSum, ← Finset.sum_add_distrib]
  unfold zSum
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases ha : AllDvd p v.1.val v.2.1.val v.2.2.val <;> simp only [ha, not_true_eq_false,
    false_and, true_and, not_false_eq_true, ↓reduceIte, zero_add, add_zero]

/-- The Plücker condition at a prime power. -/
theorem plCond_primePow_iff (k : ℕ) (b c x : ℤ) :
    plCond (p ^ (k + 1)) b c x ↔ ((p ^ (k + 1) : ℕ) : ℤ) ∣ coneF b c x ∧
      ¬(AllDvd p b c x ∧ ((p ^ (k + 2) : ℕ) : ℤ) ∣ coneF b c x) := by
  unfold plCond AllDvd coneF
  refine and_congr_right fun _ ↦ ⟨fun h ⟨⟨hb, hc, hx⟩, hq⟩ ↦ h p hp.out (dvd_pow_self _ (by omega))
    ⟨hb, hc, hx, by push_cast at hq ⊢; rw [← pow_succ]; exact hq⟩, fun h ℓ hℓ hla ⟨hb, hc, hx, hq⟩ ↦ ?_⟩
  have hℓp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp (hℓ.dvd_of_dvd_pow hla)
  subst hℓp
  exact h ⟨⟨hb, hc, hx⟩, by push_cast at hq ⊢; rw [pow_succ]; exact hq⟩

open Classical in
/-- **The climbing identity**: for every `T`, every prime `p` and every `j`,
`S_T(p^{j+2}) = Hens_{j+2}(T) + Z(p^{j+1}, p^j) − Z(p^{j+1}, p^{j+1})`. -/
theorem plSum_climb (T : ℤ × ℤ × ℤ) (j : ℕ) :
    plSum T (p ^ (j + 2)) =
      hensSum T p (j + 2) + zSum T (p ^ (j + 1)) (p ^ j) - zSum T (p ^ (j + 1)) (p ^ (j + 1)) := by
  rw [← sum_allDvd_cone T (j + 1) j, ← sum_allDvd_cone T (j + 1) (j + 1), hensSum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, plSum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold plTerm
  rw [one_mul]
  change (if plCond (p ^ (j + 1 + 1)) _ _ _ then _ else _) = _
  have hc := plCond_primePow_iff (p := p) (j + 1) v.1.val v.2.1.val v.2.2.val
  have h32 : ((p ^ (j + 1 + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val →
      ((p ^ (j + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val := fun h ↦
    dvd_trans (by exact_mod_cast pow_dvd_pow p (by omega)) h
  have hL : T.2.2 * (v.1.val : ℤ) + T.1 * (v.2.1.val : ℤ) + T.2.1 * (v.2.2.val : ℤ) =
      linT T v.1.val v.2.1.val v.2.2.val := rfl
  rw [hL]
  simp only [hc]
  by_cases ha : AllDvd p v.1.val v.2.1.val v.2.2.val <;>
    by_cases h2 : ((p ^ (j + 1 + 1) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val <;>
    by_cases h3 : ((p ^ (j + 1 + 2) : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val <;>
    simp only [ha, h2, h3, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false,
      false_and, ↓reduceIte, zero_add, add_zero, sub_zero, sub_self] <;>
    first | exact absurd (h32 h3) h2 | ring

end Climb

/-! ## Good primes: the local factor `(1 − X)(1 + χ p X)` -/

section Good

variable {p : ℕ} [hp : Fact p.Prime]

theorem ePh_zero (a : ℕ) : ePh a 0 = 1 := by simp [ePh]

/-- `S_T(1) = 1`. -/
theorem plSum_one (T : ℤ × ℤ × ℤ) : plSum T 1 = 1 := by
  unfold plSum plTerm
  rw [Fintype.sum_eq_single 0 (fun v hv ↦ absurd (Subsingleton.elim v 0) hv)]
  have : plCond 1 ((0 : ZMod 1).val) ((0 : ZMod 1).val) ((0 : ZMod 1).val) := by
    refine ⟨by simp, fun ℓ hℓ h1 ↦ absurd (Nat.dvd_one.mp h1) hℓ.ne_one⟩
  simp only [Prod.fst_zero, Prod.snd_zero, this, ↓reduceIte]
  simp [ePh]

open Classical in
/-- **`Z(p, p) = 1 + S_T(p)`**: the cone mod `p` is its vertex plus the Plücker residues. -/
theorem zSum_prime (T : ℤ × ℤ × ℤ) : zSum T p p = 1 + plSum T p := by
  unfold zSum plSum
  have key : ∀ v : ZMod p × ZMod p × ZMod p,
      (if ((p : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val then
        ePh p (linT T v.1.val v.2.1.val v.2.2.val) else 0) =
      (if v = 0 then 1 else 0) + plTerm T p 1 v.1.val v.2.1.val v.2.2.val := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have hpl : ¬ plCond p ((0 : ZMod p).val) ((0 : ZMod p).val) ((0 : ZMod p).val) := by
        rw [plCond_prime_iff]; simp
      have hpl0 : ¬ plCond p 0 0 0 := by simpa using hpl
      simp only [Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, Nat.cast_zero, plTerm, hpl0,
        ↓reduceIte, coneF, linT, mul_zero, add_zero, dvd_refl, zero_pow two_ne_zero, sub_zero,
        dvd_zero, ePh_zero]
    · have hv' : ¬(v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) := fun h ↦ hv (by
        rcases v with ⟨b, c, x⟩; simp only [Prod.mk_eq_zero]; exact h)
      have hiff : ((p : ℕ) : ℤ) ∣ coneF v.1.val v.2.1.val v.2.2.val ↔
          plCond p v.1.val v.2.1.val v.2.2.val := by
        rw [plCond_prime_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [coneF]; push_cast
        simp only [ZMod.natCast_zmod_val, sub_eq_zero, hv', not_false_eq_true, true_and]
      simp only [hv, ↓reduceIte, zero_add, plTerm, one_mul, hiff]
      rfl
  rw [Finset.sum_congr rfl fun v _ ↦ key v, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem not_allDvd_of_disc {T : ℤ × ℤ × ℤ} (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    ¬ AllDvd p T.2.2 T.1 T.2.1 := fun ⟨hm, hn, hr⟩ ↦
  hD (dvd_sub (dvd_pow hr two_ne_zero) (dvd_mul_of_dvd_right hm _))

/-- At `p ∤ r² − 4nm` the top cone sum vanishes from `p²` on. -/
theorem zSum_top_eq_zero (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) (j : ℕ) :
    zSum T (p ^ (j + 2)) (p ^ (j + 2)) = 0 := by
  rw [zSum_split, hensSum_eq_zero T hD j,
    zSum_eq_zero_of_free_digit T (pow_succ' p j) dvd_rfl (not_allDvd_of_disc hD), add_zero]

/-- **`S_T(p²) = −(1 + S_T(p))` at `p ∤ r² − 4nm`** (every prime, also `p = 2` when `r` is odd). -/
theorem plSum_prime_sq (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    plSum T (p ^ 2) = -(1 + plSum T p) := by
  have e0 : zSum T (p ^ (0 + 1)) (p ^ 0) = 0 :=
    zSum_eq_zero_of_free_digit T (q' := 1) (by ring) (by simp) (not_allDvd_of_disc hD)
  have e1 : zSum T (p ^ (0 + 1)) (p ^ (0 + 1)) = 1 + plSum T p := by
    rw [zSum_congr T (show p ^ (0 + 1) = p by ring), show p ^ (0 + 1) = p by ring]
    exact zSum_prime T
  have h := plSum_climb (p := p) T 0
  rw [hensSum_eq_zero T hD 0, e0, e1] at h
  exact h.trans (by ring)

/-- **`S_T(p^j) = 0` for `j ≥ 3` at `p ∤ r² − 4nm`.** -/
theorem plSum_prime_pow (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) (j : ℕ) :
    plSum T (p ^ (j + 3)) = 0 := by
  have e1 : zSum T (p ^ (j + 1 + 1)) (p ^ (j + 1)) = 0 :=
    zSum_eq_zero_of_free_digit T (pow_succ' p (j + 1)) dvd_rfl (not_allDvd_of_disc hD)
  have e2 : zSum T (p ^ (j + 1 + 1)) (p ^ (j + 1 + 1)) = 0 := zSum_top_eq_zero T hD j
  have h := plSum_climb (p := p) T (j + 1)
  rw [hensSum_eq_zero T hD (j + 1), e1, e2] at h
  exact h.trans (by ring)

theorem not_cast_zero_of_disc {T : ℤ × ℤ × ℤ} (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    ¬((T.1 : ZMod p) = 0 ∧ (T.2.1 : ZMod p) = 0 ∧ (T.2.2 : ZMod p) = 0) := by
  rintro ⟨h1, h2, h3⟩
  apply hD
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h1, h2]; ring

theorem disc_cast_ne_zero {T : ℤ × ℤ × ℤ} (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) ≠ 0 := by
  intro h; apply hD; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h

/-- **`S_T(p²) = −χ_p(r² − 4nm) p`** for odd `p ∤ r² − 4nm`. -/
theorem plSum_prime_sq_chi (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2)
    (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    plSum T (p ^ 2) = -((quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) * p) := by
  rw [plSum_prime_sq T hD, plSum_prime T hp2 (not_cast_zero_of_disc hD)]; ring

/-- **The local factor at a good odd prime**: `Σ_j S_T(p^j) X^j = (1 − X)(1 + χ p X)`, i.e.
`S_T(p^j) = 1, χp − 1, −χp, 0, 0, …`. -/
theorem plSum_primePow_good (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2)
    (hD : ¬ (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) (j : ℕ) :
    plSum T (p ^ j) =
      let χ : ℂ := quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2)
      if j = 0 then 1 else if j = 1 then χ * p - 1 else if j = 2 then -(χ * p) else 0 := by
  match j with
  | 0 => simpa using plSum_one T
  | 1 => simpa using plSum_prime T hp2 (not_cast_zero_of_disc hD)
  | 2 => simpa using plSum_prime_sq_chi T hp2 hD
  | j + 3 => simpa using plSum_prime_pow T hD j

end Good

/-! ## The Dirichlet algebra: `S_T = μ ⋆ (μ² χ_Δ id)` at good arguments -/

section Dirichlet

open ArithmeticFunction

/-- `S_T(a)` for every `a : ℕ` (zero at `a = 0`). -/
noncomputable def plSumN (T : ℤ × ℤ × ℤ) (a : ℕ) : ℂ :=
  if h : a = 0 then 0 else @plSum T a ⟨h⟩

theorem plSumN_eq (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] : plSumN T a = plSum T a := by
  simp only [plSumN, NeZero.ne a, ↓reduceDIte]

theorem plSumN_one (T : ℤ × ℤ × ℤ) : plSumN T 1 = 1 := by rw [plSumN_eq, plSum_one]

theorem plSumN_mul (T : ℤ × ℤ × ℤ) {x y : ℕ} (h : Nat.Coprime x y) :
    plSumN T (x * y) = plSumN T x * plSumN T y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [plSumN]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [plSumN]
  haveI : NeZero x := ⟨hx⟩
  haveI : NeZero y := ⟨hy⟩
  rw [plSumN_eq, plSumN_eq, plSumN_eq, plSum_mul T h]

/-- The local factor at a good prime: `1, χp − 1, −χp, 0, 0, …`, with `χ = J(Δ | p)`. -/
noncomputable def localGood (Δ : ℤ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else if k = 1 then (jacobiSym Δ p : ℂ) * p - 1
  else if k = 2 then -((jacobiSym Δ p : ℂ) * p) else 0

/-- The discriminant `Δ = r² − 4nm` of `T = (n, r, m)`. -/
def discT (T : ℤ × ℤ × ℤ) : ℤ := T.2.1 ^ 2 - 4 * T.1 * T.2.2

/-- `a` is good for `T`: every prime factor is odd and prime to `Δ`. -/
def GoodFor (T : ℤ × ℤ × ℤ) (a : ℕ) : Prop := ∀ p ∈ a.primeFactors, p ≠ 2 ∧ ¬ (p : ℤ) ∣ discT T

theorem plSumN_primePow_good (T : ℤ × ℤ × ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : ¬ (p : ℤ) ∣ discT T) (k : ℕ) : plSumN T (p ^ k) = localGood (discT T) p k := by
  haveI := Fact.mk hp
  rw [plSumN_eq, plSum_primePow_good T hp2 hD k]
  have hχ : (quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) =
      (jacobiSym (discT T) p : ℂ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, discT]; push_cast; rfl
  simp only [localGood, hχ]

/-- **The Euler product**: at good `a`, `S_T(a) = ∏_{p^k ∥ a} (1, χp − 1, −χp, 0, …)_k`. -/
theorem plSumN_euler (T : ℤ × ℤ × ℤ) {a : ℕ} (ha : a ≠ 0) (hg : GoodFor T a) :
    plSumN T a = a.factorization.prod fun p k ↦ localGood (discT T) p k := by
  rw [Nat.multiplicative_factorization (plSumN T) (fun x y h ↦ plSumN_mul T h) (plSumN_one T) ha]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp' : p ∈ a.primeFactors := by simpa using hp
  exact plSumN_primePow_good T (Nat.prime_of_mem_primeFactors hp') (hg p hp').1 (hg p hp').2 _

/-- `g(d) = μ(d)² J(Δ | d) d`: the class-number rung, `χ_Δ · id` on squarefree `d`. -/
noncomputable def gChi (Δ : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun d ↦ (moebius d) ^ 2 * jacobiSym Δ d * d, by simp⟩

theorem gChi_apply (Δ : ℤ) (d : ℕ) : gChi Δ d = (moebius d) ^ 2 * jacobiSym Δ d * d := rfl

theorem isMultiplicative_gChi (Δ : ℤ) : (gChi Δ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [gChi_apply, jacobiSym.one_right], fun {m n} hm hn hmn ↦ ?_⟩
  simp only [gChi_apply, isMultiplicative_moebius.map_mul_of_coprime hmn,
    jacobiSym.mul_right' Δ hm hn]
  push_cast; ring

theorem moebius_mul_gChi_primePow (Δ : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (moebius * gChi Δ) (p ^ k) =
      if k = 0 then 1 else if k = 1 then jacobiSym Δ p * p - 1
      else if k = 2 then -(jacobiSym Δ p * p) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y ↦ moebius x * gChi Δ y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hμ : ∀ i, moebius (p ^ i) = if i = 0 then 1 else if i = 1 then -1 else 0 := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [moebius_apply_prime_pow hp hi]; simp [hi]
  have hg : ∀ i, gChi Δ (p ^ i) = if i = 0 then 1 else if i = 1 then jacobiSym Δ p * p else 0 := by
    intro i
    rw [gChi_apply, hμ]
    rcases eq_or_ne i 0 with rfl | hi
    · simp [jacobiSym.one_right]
    rcases eq_or_ne i 1 with rfl | hi1
    · simp
    · simp [hi, hi1]
  have hdiv : ∀ i ∈ Finset.range (k + 1), p ^ k / p ^ i = p ^ (k - i) := fun i hi ↦
    Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hdiv i hi]]
  simp only [hμ, hg]
  match k with
  | 0 => simp
  | 1 => simp [Finset.sum_range_succ]; ring
  | 2 => simp [Finset.sum_range_succ]
  | k + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0; simp
    by_cases h1 : i = 1
    · subst h1; simp [show k + 3 - 1 ≠ 0 by omega, show k + 3 - 1 ≠ 1 by omega]
    · simp [h0, h1]

/-- **`S_T = μ ⋆ (μ² χ_Δ id)` at every good `a`**: the genus-two singular series is the genus-one
rung `μ` (the factor `1 − X`) composed with the class-number rung `χ_Δ · id` on squarefree numbers
(the factor `1 + χpX = (1 − p²X²)/(1 − χpX)`, i.e. `L(s − 1, χ_Δ)/ζ(2s − 2)`). -/
theorem plSumN_eq_moebius_mul (T : ℤ × ℤ × ℤ) {a : ℕ} (ha : a ≠ 0) (hg : GoodFor T a) :
    plSumN T a = ((moebius * gChi (discT T)) a : ℂ) := by
  rw [plSumN_euler T ha hg]
  have hmult : (moebius * gChi (discT T)).IsMultiplicative :=
    isMultiplicative_moebius.mul (isMultiplicative_gChi _)
  rw [Nat.multiplicative_factorization (fun n ↦ ((moebius * gChi (discT T)) n : ℂ))
    (fun x y h ↦ by simp only [hmult.map_mul_of_coprime h, Int.cast_mul]) (by simp [hmult.map_one]) ha]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rw [moebius_mul_gChi_primePow _ hp', localGood]
  split_ifs <;> push_cast <;> try ring

end Dirichlet

end TauTrack.Siegel
