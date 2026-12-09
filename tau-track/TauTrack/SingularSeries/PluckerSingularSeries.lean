module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic

/-!
# The local exponential sums `S_T(a)` of the genus-two singular series, multiplicative (S65, stages F2–F3)

The Plücker points of `Sp₄(ℤ)` with `a = det C ≠ 0` are the triples `(b, c, x)` with `a ∣ bc − x²`
and `(a, b, c, x, (bc − x²)/a)` primitive (`SingularSeries/PluckerRankTwo.lean`). Reduced modulo `a` they give
the exponential sum of the singular series of the Siegel Eisenstein series at `T = (n, r, m)`,

  `S_T(a) = Σ_{(b, c, x) mod a} e((mb + nc + rx)/a)`,

over the residues satisfying `plCond a`. Primitivity is checked prime by prime: a prime `ℓ ∣ a` may not
divide `b, c, x` and `d = (bc − x²)/a` together, and `ℓ ∣ d` is `aℓ ∣ bc − x²`.

* `plCond_shift`, `plCond_congr`: the condition depends only on `(b, c, x)` modulo `a`.
* `plCond_unit`: it is invariant under `(b, c, x) ↦ u(b, c, x)` for `u` prime to `a`.
* `plCond_mul`: **for coprime `a, a'`, `plCond (aa') ↔ plCond a ∧ plCond a'`** (CRT).
* `plSum_mul`: **`S_T(aa') = S_T(a) S_T(a')` for coprime `a, a'`**: the singular series is an Euler
  product, one local factor per prime.
* `plCond_prime_iff`: modulo a prime the condition is the punctured cone `bc = x²`, `(b, c, x) ≠ 0`.
* `veronese_bijective`: **the cone is `𝔽_p^× × ℙ¹(𝔽_p)` by `(λ, (s : t)) ↦ λ(s², t², st)`** (here
  `(λ, t) ↦ λ(1, t², t)` and `(λ, ∞) ↦ λ(0, 1, 0)`). The linear form `mb + nc + rx` pulls back to
  `λ q_T(s, t)` with `q_T = ms² + rst + nt²`, the binary quadratic form of `T` itself.
* `plSum_prime_veronese`: **`S_T(p) = p · N_p(T) − (p + 1)`**, `N_p(T)` the number of zeros of `q_T`
  on `ℙ¹(𝔽_p)`, for every `T` and every prime `p`.
* `proj_zeros_card`, `plSum_prime`: **`S_T(p) = χ_p(r² − 4nm) p − 1`** for `p` odd and `T ≢ 0`: the
  genus-two local factor at `p` is read off the discriminant of the genus-one object `T`.

## Status

Done (30 Nov 2026): all of the above. Open: `S_T(p^j)` for `j ≥ 2` (the script finds
`S_T(p²) = −χp` and `S_T(p^j) = 0` for `j ≥ 3` at `p ∤ 2N`, and Kaufhold's polynomials at the others),
and the analytic side (the unpublished plan of S65, F5–F6). The global formula
`A(T) = c_k det T^{k−3/2} Σ_a S_T(a)a^{−k}` linking these sums to the Fourier coefficients of `E⁽²⁾_k`
is not in Lean; this file and its successors are the local factors only.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-! ## The additive character `t ↦ e(t/a)` on integers -/

/-- `e(t/a) = exp(2πi t/a)`. -/
noncomputable def ePh (a : ℕ) (t : ℤ) : ℂ := cexp (2 * π * I * t / a)

theorem ePh_add_mul {a : ℕ} (ha : a ≠ 0) (t s : ℤ) : ePh a (t + a * s) = ePh a t := by
  unfold ePh
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have : 2 * π * I * ((t + a * s : ℤ) : ℂ) / a = 2 * π * I * t / a + s * (2 * π * I) := by
    push_cast; field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ePh_congr {a : ℕ} (ha : a ≠ 0) {t t' : ℤ} (h : t ≡ t' [ZMOD a]) : ePh a t = ePh a t' := by
  obtain ⟨s, hs⟩ := h.dvd
  rw [show t' = t + a * s by linarith, ePh_add_mul ha]

/-- **The CRT split of the character**: `e(t/(aa')) = e(ut/a) e(vt/a')` when `ua' + va = 1`. -/
theorem ePh_crt {a a' : ℕ} (ha : a ≠ 0) (ha' : a' ≠ 0) {u v : ℤ} (huv : u * a' + v * a = 1)
    (t : ℤ) : ePh (a * a') t = ePh a (u * t) * ePh a' (v * t) := by
  unfold ePh
  rw [← Complex.exp_add]
  congr 1
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h2 : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'
  have huv' : (u : ℂ) * a' + v * a = 1 := by exact_mod_cast huv
  push_cast
  rw [show 2 * π * I * (t : ℂ) / ((a : ℂ) * a') = 2 * π * I * t * (u * a' + v * a) / ((a : ℂ) * a') by
    rw [huv', mul_one]]
  field_simp

/-! ## The Plücker condition modulo `a` -/

/-- `(b, c, x)` is the residue of a Plücker point with `a = det C`: `a ∣ bc − x²`, and no prime
`ℓ ∣ a` divides `b, c, x` and `(bc − x²)/a` together. -/
def plCond (a : ℕ) (b c x : ℤ) : Prop :=
  (a : ℤ) ∣ b * c - x ^ 2 ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a →
    ¬((ℓ : ℤ) ∣ b ∧ (ℓ : ℤ) ∣ c ∧ (ℓ : ℤ) ∣ x ∧ ((a : ℤ) * ℓ) ∣ b * c - x ^ 2)

theorem plCond_shift_imp {a : ℕ} {b c x : ℤ} (h : plCond a b c x) (s t w : ℤ) :
    plCond a (b + a * s) (c + a * t) (x + a * w) := by
  obtain ⟨h1, h2⟩ := h
  set R := b * t + c * s + a * s * t - 2 * x * w - a * w ^ 2
  have hq : (b + a * s) * (c + a * t) - (x + a * w) ^ 2 = (b * c - x ^ 2) + a * R := by
    simp only [R]; ring
  refine ⟨by rw [hq]; exact dvd_add h1 (dvd_mul_right _ _), fun ℓ hℓ hla ⟨hb, hc, hx, hq'⟩ ↦ ?_⟩
  have hla' : (ℓ : ℤ) ∣ a := by exact_mod_cast hla
  have hb' : (ℓ : ℤ) ∣ b := by simpa using dvd_sub hb (dvd_mul_of_dvd_left hla' s)
  have hc' : (ℓ : ℤ) ∣ c := by simpa using dvd_sub hc (dvd_mul_of_dvd_left hla' t)
  have hx' : (ℓ : ℤ) ∣ x := by simpa using dvd_sub hx (dvd_mul_of_dvd_left hla' w)
  have hR : (ℓ : ℤ) ∣ R := by
    simp only [R]
    exact dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_left hb' t) (dvd_mul_of_dvd_left hc' s))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hla' s) t))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx' 2) w)) (dvd_mul_of_dvd_left hla' _)
  apply h2 ℓ hℓ hla ⟨hb', hc', hx', ?_⟩
  have : b * c - x ^ 2 = ((b + a * s) * (c + a * t) - (x + a * w) ^ 2) - a * R := by rw [hq]; ring
  rw [this]
  exact dvd_sub hq' (mul_dvd_mul_left _ hR)

/-- **The condition depends only on the residues modulo `a`.** -/
theorem plCond_shift (a : ℕ) (b c x s t w : ℤ) :
    plCond a (b + a * s) (c + a * t) (x + a * w) ↔ plCond a b c x := by
  refine ⟨fun h ↦ ?_, fun h ↦ plCond_shift_imp h s t w⟩
  have := plCond_shift_imp h (-s) (-t) (-w)
  simpa using this

theorem plCond_congr {a : ℕ} {b c x b' c' x' : ℤ} (hb : b ≡ b' [ZMOD a]) (hc : c ≡ c' [ZMOD a])
    (hx : x ≡ x' [ZMOD a]) : plCond a b c x ↔ plCond a b' c' x' := by
  obtain ⟨s, hs⟩ := hb.dvd
  obtain ⟨t, ht⟩ := hc.dvd
  obtain ⟨w, hw⟩ := hx.dvd
  rw [show b' = b + a * s by linarith, show c' = c + a * t by linarith,
    show x' = x + a * w by linarith, plCond_shift]

/-- **Invariance under units**: `plCond a (ub) (uc) (ux) ↔ plCond a b c x` for `u` prime to `a`. -/
theorem plCond_unit {a : ℕ} {u : ℤ} (hu : IsCoprime u a) (b c x : ℤ) :
    plCond a (u * b) (u * c) (u * x) ↔ plCond a b c x := by
  have hq : u * b * (u * c) - (u * x) ^ 2 = u ^ 2 * (b * c - x ^ 2) := by ring
  rw [plCond, plCond, hq]
  have hu2 : IsCoprime (u ^ 2) (a : ℤ) := hu.pow_left
  refine and_congr ⟨fun h ↦ hu2.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩ ?_
  refine forall_congr' fun ℓ ↦ forall_congr' fun hℓ ↦ forall_congr' fun hla ↦ not_congr ?_
  have hla' : (ℓ : ℤ) ∣ a := by exact_mod_cast hla
  have huℓ : IsCoprime u ℓ := hu.of_isCoprime_of_dvd_right hla'
  have hpℓ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hnd : ¬ (ℓ : ℤ) ∣ u := fun h ↦ hpℓ.not_isUnit (huℓ.isUnit_of_dvd' h (dvd_refl _))
  have key : ∀ y : ℤ, (ℓ : ℤ) ∣ u * y ↔ (ℓ : ℤ) ∣ y := fun y ↦
    ⟨fun h ↦ (hpℓ.dvd_or_dvd h).resolve_left hnd, fun h ↦ dvd_mul_of_dvd_right h u⟩
  have hu2' : IsCoprime (u ^ 2) ((a : ℤ) * ℓ) := (hu.mul_right huℓ).pow_left
  rw [key, key, key]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ hu2'.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩

/-- **CRT for the Plücker condition.** -/
theorem plCond_mul {a a' : ℕ} (h : Nat.Coprime a a') (b c x : ℤ) :
    plCond (a * a') b c x ↔ plCond a b c x ∧ plCond a' b c x := by
  set q := b * c - x ^ 2
  have hcop : IsCoprime (a : ℤ) a' := Nat.isCoprime_iff_coprime.mpr h
  constructor
  · rintro ⟨h1, h2⟩
    have hq : (a : ℤ) ∣ q := dvd_trans ⟨a', by push_cast; ring⟩ h1
    have hq' : (a' : ℤ) ∣ q := dvd_trans ⟨a, by push_cast; ring⟩ h1
    refine ⟨⟨hq, fun ℓ hℓ hla ⟨hb, hc, hx, haℓ⟩ ↦ ?_⟩, ⟨hq', fun ℓ hℓ hla ⟨hb, hc, hx, haℓ⟩ ↦ ?_⟩⟩
    · have hℓa' : IsCoprime ((a : ℤ) * ℓ) a' := by
        refine hcop.mul_left ?_
        have : Nat.Coprime ℓ a' := Nat.Coprime.coprime_dvd_left hla h
        exact Nat.isCoprime_iff_coprime.mpr this
      refine h2 ℓ hℓ (dvd_mul_of_dvd_left hla _) ⟨hb, hc, hx, ?_⟩
      have := hℓa'.mul_dvd haℓ hq'
      convert this using 1; push_cast; ring
    · have hℓa : IsCoprime ((a' : ℤ) * ℓ) a := by
        refine hcop.symm.mul_left ?_
        have : Nat.Coprime ℓ a := Nat.Coprime.coprime_dvd_left hla h.symm
        exact Nat.isCoprime_iff_coprime.mpr this
      refine h2 ℓ hℓ (dvd_mul_of_dvd_right hla _) ⟨hb, hc, hx, ?_⟩
      have := hℓa.mul_dvd haℓ hq
      convert this using 1; push_cast; ring
  · rintro ⟨⟨h1, h2⟩, ⟨h1', h2'⟩⟩
    refine ⟨by push_cast; exact hcop.mul_dvd h1 h1', fun ℓ hℓ hla ⟨hb, hc, hx, hq⟩ ↦ ?_⟩
    rcases (Nat.Prime.dvd_mul hℓ).mp hla with hl | hl
    · exact h2 ℓ hℓ hl ⟨hb, hc, hx, dvd_trans ⟨a', by push_cast; ring⟩ hq⟩
    · exact h2' ℓ hℓ hl ⟨hb, hc, hx, dvd_trans ⟨a, by push_cast; ring⟩ hq⟩

/-! ## The exponential sum `S_T(a)` and its multiplicativity -/

open Classical in
/-- The term of `S_T(a)` twisted by `u`: `[plCond a b c x] e(u(mb + nc + rx)/a)`, `T = (n, r, m)`. -/
noncomputable def plTerm (T : ℤ × ℤ × ℤ) (a : ℕ) (u : ℤ) (b c x : ℤ) : ℂ :=
  if plCond a b c x then ePh a (u * (T.2.2 * b + T.1 * c + T.2.1 * x)) else 0

/-- **`S_T(a) = Σ_{(b, c, x) mod a, plCond} e((mb + nc + rx)/a)`**, `T = (n, r, m)`. -/
noncomputable def plSum (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] : ℂ :=
  ∑ v : ZMod a × ZMod a × ZMod a, plTerm T a 1 v.1.val v.2.1.val v.2.2.val

theorem plTerm_congr (T : ℤ × ℤ × ℤ) {a : ℕ} (ha : a ≠ 0) (u : ℤ) {b c x b' c' x' : ℤ}
    (hb : b ≡ b' [ZMOD a]) (hc : c ≡ c' [ZMOD a]) (hx : x ≡ x' [ZMOD a]) :
    plTerm T a u b c x = plTerm T a u b' c' x' := by
  unfold plTerm
  rw [ePh_congr ha (t' := u * (T.2.2 * b' + T.1 * c' + T.2.1 * x'))
    (((hb.mul_left _).add (hc.mul_left _)).add (hx.mul_left _) |>.mul_left _),
    propext (plCond_congr hb hc hx)]

theorem plTerm_unit (T : ℤ × ℤ × ℤ) {a : ℕ} (ha : a ≠ 0) {u w : ℤ} (hw : IsCoprime w a)
    (huw : u * w ≡ 1 [ZMOD a]) (b c x : ℤ) :
    plTerm T a u (w * b) (w * c) (w * x) = plTerm T a 1 b c x := by
  unfold plTerm
  rw [propext (plCond_unit hw b c x)]
  congr 1
  refine ePh_congr ha ?_
  have : u * (T.2.2 * (w * b) + T.1 * (w * c) + T.2.1 * (w * x)) =
      (u * w) * (T.2.2 * b + T.1 * c + T.2.1 * x) := by ring
  rw [this]
  simpa using huw.mul_right (T.2.2 * b + T.1 * c + T.2.1 * x)

/-- The value of a residue, as an integer, is congruent to any integer with the same residue. -/
theorem val_modEq_of_cast {a : ℕ} [NeZero a] (y : ZMod a) (t : ℤ) (h : (t : ZMod a) = y) :
    (y.val : ℤ) ≡ t [ZMOD a] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [h]; simp

/-- **Twisting by a unit does not change the sum.** -/
theorem sum_plTerm_twist (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] {u : ℤ} (hu : IsCoprime u a) :
    ∑ v : ZMod a × ZMod a × ZMod a, plTerm T a u v.1.val v.2.1.val v.2.2.val = plSum T a := by
  have ha : a ≠ 0 := NeZero.ne a
  obtain ⟨w, s, hws⟩ := hu
  have hwc : IsCoprime w a := ⟨u, s, by linarith⟩
  have huw : u * w ≡ 1 [ZMOD a] := by
    exact Int.modEq_iff_dvd.mpr ⟨s, by linarith⟩
  have hunit : (u : ZMod a) * (w : ZMod a) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ a).mpr huw
    push_cast at this; exact this
  set W : ZMod a := (w : ZMod a)
  let φ : ZMod a × ZMod a × ZMod a → ZMod a × ZMod a × ZMod a := fun v ↦ (W * v.1, W * v.2.1, W * v.2.2)
  have hinj : Function.Injective φ := by
    rintro ⟨b, c, x⟩ ⟨b', c', x'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have hl : ∀ y y' : ZMod a, W * y = W * y' → y = y' := fun y y' hy ↦ by
      have := congrArg ((u : ZMod a) * ·) hy
      simpa [← mul_assoc, hunit] using this
    rw [hl _ _ h.1, hl _ _ h.2.1, hl _ _ h.2.2]
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
  rw [plSum, ← Equiv.sum_comp (Equiv.ofBijective φ hbij)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Equiv.ofBijective_apply, φ]
  have hv : ∀ y : ZMod a, ((W * y).val : ℤ) ≡ w * y.val [ZMOD a] := fun y ↦
    val_modEq_of_cast _ _ (by push_cast; simp [W])
  rw [plTerm_congr T ha u (hv v.1) (hv v.2.1) (hv v.2.2), plTerm_unit T ha hwc huw]

/-- Reduction `ZMod (a a') → ZMod a`. -/
def redL (a a' : ℕ) : ZMod (a * a') →+* ZMod a := ZMod.castHom (dvd_mul_right a a') (ZMod a)
/-- Reduction `ZMod (a a') → ZMod a'`. -/
def redR (a a' : ℕ) : ZMod (a * a') →+* ZMod a' := ZMod.castHom (dvd_mul_left a' a) (ZMod a')

theorem val_redL_modEq {a a' : ℕ} [NeZero a] [NeZero a'] (y : ZMod (a * a')) :
    ((redL a a' y).val : ℤ) ≡ y.val [ZMOD a] := by
  refine val_modEq_of_cast _ _ ?_
  simp only [redL, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem val_redR_modEq {a a' : ℕ} [NeZero a] [NeZero a'] (y : ZMod (a * a')) :
    ((redR a a' y).val : ℤ) ≡ y.val [ZMOD a'] := by
  refine val_modEq_of_cast _ _ ?_
  simp only [redR, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem eq_of_red {a a' : ℕ} [NeZero a] [NeZero a'] (h : Nat.Coprime a a') {y y' : ZMod (a * a')}
    (hl : redL a a' y = redL a a' y') (hr : redR a a' y = redR a a' y') : y = y' := by
  have h1 : (y.val : ℤ) ≡ y'.val [ZMOD a] :=
    (val_redL_modEq y).symm.trans (by rw [hl]; exact val_redL_modEq y')
  have h2 : (y.val : ℤ) ≡ y'.val [ZMOD a'] :=
    (val_redR_modEq y).symm.trans (by rw [hr]; exact val_redR_modEq y')
  have hcop : IsCoprime (a : ℤ) a' := Nat.isCoprime_iff_coprime.mpr h
  have hd : ((a * a' : ℕ) : ℤ) ∣ (y'.val : ℤ) - y.val := by
    push_cast; exact hcop.mul_dvd h1.dvd h2.dvd
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val : ℤ) (y'.val : ℤ) (a * a')).mpr hd
  simpa using this

/-- **`S_T` is multiplicative**: `S_T(aa') = S_T(a) S_T(a')` for coprime `a, a'`. -/
theorem plSum_mul (T : ℤ × ℤ × ℤ) {a a' : ℕ} [NeZero a] [NeZero a'] (h : Nat.Coprime a a') :
    plSum T (a * a') = plSum T a * plSum T a' := by
  have ha : a ≠ 0 := NeZero.ne a
  have ha' : a' ≠ 0 := NeZero.ne a'
  have hcop : IsCoprime (a : ℤ) a' := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨v₀, u₀, huv⟩ := hcop
  -- `u₀ a' + v₀ a = 1`
  have huv' : u₀ * a' + v₀ * a = 1 := by linarith
  have hu : IsCoprime u₀ a := ⟨a', v₀, by linarith⟩
  have hv : IsCoprime v₀ a' := ⟨a, u₀, by linarith⟩
  set F : ZMod a × ZMod a × ZMod a → ℂ := fun w ↦ plTerm T a u₀ w.1.val w.2.1.val w.2.2.val
  set G : ZMod a' × ZMod a' × ZMod a' → ℂ := fun w ↦ plTerm T a' v₀ w.1.val w.2.1.val w.2.2.val
  let πL : ZMod (a * a') × ZMod (a * a') × ZMod (a * a') → ZMod a × ZMod a × ZMod a :=
    fun v ↦ (redL a a' v.1, redL a a' v.2.1, redL a a' v.2.2)
  let πR : ZMod (a * a') × ZMod (a * a') × ZMod (a * a') → ZMod a' × ZMod a' × ZMod a' :=
    fun v ↦ (redR a a' v.1, redR a a' v.2.1, redR a a' v.2.2)
  have hterm : ∀ v : ZMod (a * a') × ZMod (a * a') × ZMod (a * a'),
      plTerm T (a * a') 1 v.1.val v.2.1.val v.2.2.val = F (πL v) * G (πR v) := by
    intro v
    simp only [F, G, πL, πR]
    rw [← plTerm_congr T ha u₀ (val_redL_modEq v.1).symm (val_redL_modEq v.2.1).symm
      (val_redL_modEq v.2.2).symm,
      ← plTerm_congr T ha' v₀ (val_redR_modEq v.1).symm (val_redR_modEq v.2.1).symm
      (val_redR_modEq v.2.2).symm]
    unfold plTerm
    have hc := plCond_mul h (v.1.val : ℤ) v.2.1.val v.2.2.val
    by_cases h1 : plCond a v.1.val v.2.1.val v.2.2.val <;>
      by_cases h2 : plCond a' v.1.val v.2.1.val v.2.2.val
    · have h12 : plCond (a * a') v.1.val v.2.1.val v.2.2.val := hc.mpr ⟨h1, h2⟩
      simp only [h12, h1, h2, ↓reduceIte, one_mul]
      push_cast
      exact ePh_crt ha ha' huv' _
    · have h12 : ¬ plCond (a * a') v.1.val v.2.1.val v.2.2.val := fun h' ↦ h2 (hc.mp h').2
      simp only [h12, h2, ↓reduceIte, mul_zero]
    · have h12 : ¬ plCond (a * a') v.1.val v.2.1.val v.2.2.val := fun h' ↦ h1 (hc.mp h').1
      simp only [h12, h1, ↓reduceIte, zero_mul]
    · have h12 : ¬ plCond (a * a') v.1.val v.2.1.val v.2.2.val := fun h' ↦ h1 (hc.mp h').1
      simp only [h12, h1, ↓reduceIte, zero_mul]
  let PP : ZMod (a * a') × ZMod (a * a') × ZMod (a * a') →
      (ZMod a × ZMod a × ZMod a) × (ZMod a' × ZMod a' × ZMod a') := fun v ↦ (πL v, πR v)
  have hinj : Function.Injective PP := by
    rintro ⟨b, c, x⟩ ⟨b', c', x'⟩ hPP
    simp only [PP, πL, πR, Prod.mk.injEq] at hPP
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hPP
    rw [eq_of_red h h1 h4, eq_of_red h h2 h5, eq_of_red h h3 h6]
  have hcard : Fintype.card (ZMod (a * a') × ZMod (a * a') × ZMod (a * a')) =
      Fintype.card ((ZMod a × ZMod a × ZMod a) × (ZMod a' × ZMod a' × ZMod a')) := by
    simp only [Fintype.card_prod, ZMod.card]; ring
  have hbij : Function.Bijective PP := (Fintype.bijective_iff_injective_and_card PP).mpr ⟨hinj, hcard⟩
  rw [plSum, ← sum_plTerm_twist T a hu, ← sum_plTerm_twist T a' hv, Finset.sum_mul_sum]
  change ∑ v, _ = ∑ i, ∑ j, F i * G j
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.ofBijective PP hbij) _ _ fun v ↦ hterm v

/-! ## The prime values: the Veronese step -/

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- `e(t/p)` is the standard additive character of `ZMod p`. -/
theorem ePh_eq_stdAddChar (t : ℤ) : ePh p t = ZMod.stdAddChar (t : ZMod p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ePh]

theorem intCast_val_zmod (y : ZMod p) : ((y.val : ℤ) : ZMod p) = y := by simp

/-- **Modulo a prime, the Plücker condition is the punctured cone `bc = x²`, `(b, c, x) ≠ 0`.** -/
theorem plCond_prime_iff (b c x : ZMod p) :
    plCond p b.val c.val x.val ↔ ¬(b = 0 ∧ c = 0 ∧ x = 0) ∧ b * c = x ^ 2 := by
  have hdvd : ∀ y : ZMod p, (p : ℤ) ∣ (y.val : ℤ) ↔ y = 0 := fun y ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_val_zmod]
  have hq : (((b.val : ℤ) * c.val - (x.val : ℤ) ^ 2 : ℤ) : ZMod p) = b * c - x ^ 2 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, intCast_val_zmod]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨hb, hc, hx⟩ ↦ h2 p hp.out dvd_rfl
      ⟨(hdvd b).mpr hb, (hdvd c).mpr hc, (hdvd x).mpr hx, ?_⟩, ?_⟩
    · subst hb hc hx; simp
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
      rw [hq] at this
      linear_combination this
  · rintro ⟨h1, h2⟩
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by rw [hq]; linear_combination h2), ?_⟩
    intro ℓ hℓ hlp ⟨hb, hc, hx, _⟩
    have hℓp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp hlp
    subst hℓp
    exact h1 ⟨(hdvd b).mp hb, (hdvd c).mp hc, (hdvd x).mp hx⟩

/-- The punctured cone `{(b, c, x) ≠ 0 : bc = x²}` over `𝔽_p`. -/
def IsCone (v : ZMod p × ZMod p × ZMod p) : Prop :=
  ¬(v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) ∧ v.1 * v.2.1 = v.2.2 ^ 2

/-- **The Veronese parametrisation of the cone**: `(λ, t) ↦ λ(1, t², t)`, `(λ, ∞) ↦ λ(0, 1, 0)`. -/
def veronese (w : {l : ZMod p // l ≠ 0} × Option (ZMod p)) : {v : ZMod p × ZMod p × ZMod p // IsCone v} :=
  match w with
  | (l, none) => ⟨(0, l.1, 0), fun h ↦ l.2 h.2.1, by ring⟩
  | (l, some t) => ⟨(l.1, l.1 * t ^ 2, l.1 * t), fun h ↦ l.2 h.1, by ring⟩

theorem veronese_bijective : Function.Bijective (veronese (p := p)) := by
  constructor
  · rintro ⟨l, _ | t⟩ ⟨l', _ | t'⟩ h <;> have h' := congrArg Subtype.val h <;>
      simp only [veronese, Prod.mk.injEq] at h'
    · exact Prod.ext (Subtype.ext h'.2.1) rfl
    · exact absurd h'.1.symm l'.2
    · exact absurd h'.1 l.2
    · have hl : l = l' := Subtype.ext h'.1
      subst hl
      have := mul_left_cancel₀ l.2 h'.2.2
      rw [this]
  · rintro ⟨⟨b, c, x⟩, hne, hbc⟩
    simp only at hne hbc
    by_cases hb : b = 0
    · have hx : x = 0 := by
        have : x ^ 2 = 0 := by rw [← hbc, hb, zero_mul]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hc : c ≠ 0 := fun hc ↦ hne ⟨hb, hc, hx⟩
      refine ⟨(⟨c, hc⟩, none), Subtype.ext ?_⟩
      simp [veronese, hb, hx]
    · refine ⟨(⟨b, hb⟩, some (x / b)), Subtype.ext ?_⟩
      simp only [veronese]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only
        field_simp
        linear_combination (-1) * hbc
      · simp only
        field_simp

/-- `Σ_{λ ≠ 0} e(λy/p) = p[y = 0] − 1`. -/
theorem sum_units_stdAddChar (y : ZMod p) :
    ∑ l : {l : ZMod p // l ≠ 0}, (ZMod.stdAddChar (l.1 * y) : ℂ) = (if y = 0 then (p : ℂ) else 0) - 1 := by
  classical
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) y
    (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have hsub : ∑ l : {l : ZMod p // l ≠ 0}, (ZMod.stdAddChar (l.1 * y) : ℂ) =
      ∑ l ∈ Finset.univ.erase (0 : ZMod p), (ZMod.stdAddChar (l * y) : ℂ) := by
    exact (Finset.sum_subtype (Finset.univ.erase (0 : ZMod p)) (fun l ↦ by simp)
      (fun l ↦ (ZMod.stdAddChar (l * y) : ℂ))).symm
  rw [hsub, Finset.sum_erase_eq_sub (Finset.mem_univ _), h]
  simp

/-- **The Veronese step**: `S_T(p) = p · N_p(T) − (p + 1)`, where
`N_p(T) = [n ≡ 0] + #{t : m + rt + nt² ≡ 0}` is the number of zeros of the binary form
`ms² + rst + nt²` on `ℙ¹(𝔽_p)`. -/
theorem plSum_prime_veronese (T : ℤ × ℤ × ℤ) :
    plSum T p = (p : ℂ) * ((if (T.1 : ZMod p) = 0 then 1 else 0 : ℕ) +
      (Finset.univ.filter fun t : ZMod p ↦ (T.2.2 : ZMod p) + T.2.1 * t + T.1 * t ^ 2 = 0).card :
        ℕ) - (p + 1) := by
  classical
  set n : ZMod p := (T.1 : ZMod p)
  set r : ZMod p := (T.2.1 : ZMod p)
  set m : ZMod p := (T.2.2 : ZMod p)
  set ψ : ZMod p → ℂ := fun y ↦ (ZMod.stdAddChar y : ℂ)
  -- the sum over the cone
  have h1 : plSum T p = ∑ v : ZMod p × ZMod p × ZMod p,
      if IsCone v then ψ (m * v.1 + n * v.2.1 + r * v.2.2) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold plTerm
    rw [propext (plCond_prime_iff v.1 v.2.1 v.2.2)]
    unfold IsCone
    split_ifs
    · rw [one_mul, ePh_eq_stdAddChar]
      simp only [ψ, m, n, r]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    · rfl
  have h2 : ∑ v : ZMod p × ZMod p × ZMod p, (if IsCone v then ψ (m * v.1 + n * v.2.1 + r * v.2.2) else 0) =
      ∑ v : {v : ZMod p × ZMod p × ZMod p // IsCone v}, ψ (m * v.1.1 + n * v.1.2.1 + r * v.1.2.2) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun v ↦ by simp) _
  have h3 := Equiv.sum_comp (Equiv.ofBijective _ (veronese_bijective (p := p)))
    (fun v : {v : ZMod p × ZMod p × ZMod p // IsCone v} ↦ ψ (m * v.1.1 + n * v.1.2.1 + r * v.1.2.2))
  rw [h1, h2, ← h3, Fintype.sum_prod_type]
  simp only [Equiv.ofBijective_apply, Fintype.sum_option, veronese]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  -- the two orthogonality sums
  have hA : ∑ l : {l : ZMod p // l ≠ 0}, ψ (m * 0 + n * l.1 + r * 0) =
      (if n = 0 then (p : ℂ) else 0) - 1 := by
    rw [← sum_units_stdAddChar n]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [ψ]; congr 1; ring
  have hB : ∀ t : ZMod p, ∑ l : {l : ZMod p // l ≠ 0}, ψ (m * l.1 + n * (l.1 * t ^ 2) + r * (l.1 * t)) =
      (if m + r * t + n * t ^ 2 = 0 then (p : ℂ) else 0) - 1 := fun t ↦ by
    rw [← sum_units_stdAddChar]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [ψ]; congr 1; ring
  rw [hA, Finset.sum_congr rfl fun t _ ↦ hB t, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
  push_cast
  split_ifs <;> ring

/-- **Zeros of a binary quadratic form on `ℙ¹(𝔽_p)`**, `p` odd: for `(n, r, m) ≢ 0`,
`[n = 0] + #{t : m + rt + nt² = 0} = 1 + χ(r² − 4nm)`. -/
theorem proj_zeros_card (hp2 : p ≠ 2) (n r m : ZMod p) (h0 : ¬(n = 0 ∧ r = 0 ∧ m = 0)) :
    (((if n = 0 then 1 else 0 : ℕ) + (Finset.univ.filter fun t : ZMod p ↦ m + r * t + n * t ^ 2 = 0).card :
      ℕ) : ℤ) = 1 + quadraticChar (ZMod p) (r ^ 2 - 4 * n * m) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  by_cases hn : n = 0
  · subst hn
    by_cases hr : r = 0
    · subst hr
      have hm : m ≠ 0 := fun hm ↦ h0 ⟨rfl, rfl, hm⟩
      have : (Finset.univ.filter fun t : ZMod p ↦ m + 0 * t + 0 * t ^ 2 = 0) = ∅ := by
        ext t; simp [hm]
      rw [this]; simp
    · have : (Finset.univ.filter fun t : ZMod p ↦ m + r * t + 0 * t ^ 2 = 0) = {-m / r} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ht; field_simp; linear_combination ht
        · rintro rfl; field_simp; ring
      have hq : quadraticChar (ZMod p) (r ^ 2 - 4 * 0 * m) = 1 := by
        rw [show r ^ 2 - 4 * 0 * m = r ^ 2 by ring]; exact quadraticChar_sq_one' hr
      rw [this, hq]; simp
  · have h4n : (4 : ZMod p) * n ≠ 0 := mul_ne_zero (by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hn
    have hcard : (Finset.univ.filter fun t : ZMod p ↦ m + r * t + n * t ^ 2 = 0).card =
        (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = r ^ 2 - 4 * n * m).card := by
      refine Finset.card_bij' (fun t _ ↦ 2 * n * t + r) (fun y _ ↦ (y - r) / (2 * n)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        linear_combination (4 * n) * ht
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have h2n : (2 : ZMod p) * n ≠ 0 := mul_ne_zero h2 hn
        have : (4 * n) * (m + r * ((y - r) / (2 * n)) + n * ((y - r) / (2 * n)) ^ 2) = 0 := by
          field_simp
          linear_combination 4 * hy
        exact (mul_eq_zero.mp this).resolve_left h4n
      · intro t _
        have h2n : (2 : ZMod p) * n ≠ 0 := mul_ne_zero h2 hn
        field_simp; ring
      · intro y _
        have h2n : (2 : ZMod p) * n ≠ 0 := mul_ne_zero h2 hn
        field_simp; ring
    simp only [hn, ↓reduceIte, hcard, zero_add]
    have := quadraticChar_card_sqrts hchar (r ^ 2 - 4 * n * m)
    rw [Set.toFinset_setOf] at this
    rw [this]; ring

/-- **`S_T(p) = χ_p(r² − 4nm) · p − 1`** for an odd prime `p` not dividing all of `n, r, m`:
the local factor of the genus-two singular series at `p` is read off the discriminant of the
genus-one object `T`. -/
theorem plSum_prime (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2)
    (hT : ¬((T.1 : ZMod p) = 0 ∧ (T.2.1 : ZMod p) = 0 ∧ (T.2.2 : ZMod p) = 0)) :
    plSum T p = (quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) * p - 1 := by
  rw [plSum_prime_veronese]
  have h := proj_zeros_card hp2 (T.1 : ZMod p) (T.2.1 : ZMod p) (T.2.2 : ZMod p) hT
  have h' : (((if (T.1 : ZMod p) = 0 then 1 else 0 : ℕ) +
      (Finset.univ.filter fun t : ZMod p ↦ (T.2.2 : ZMod p) + T.2.1 * t + T.1 * t ^ 2 = 0).card : ℕ) : ℂ) =
      1 + (quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) := by
    exact_mod_cast h
  rw [h']
  ring

end Prime

end TauTrack.Siegel
