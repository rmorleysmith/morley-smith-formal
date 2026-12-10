module

public import TauTrack.Hub.TemperedPencil

/-!
# Hub: the genus-two spinor factor as a pencil over `K⁺`

A Siegel eigenform `F` of degree two and weight `k` has, at a prime `p`, the spinor Euler factor
`Q_p(X) = 1 − λ(p)X + c₂X² − qλ(p)X³ + q²X⁴`, with `q = p^{2k−3}` and
`c₂ = λ(p)² − λ(p²) − p^{2k−4}` (Andrianov). Its reverse is the degree-four Weil-type polynomial
`weil2 q λ(p) c₂` of `Hub/RHPencil.lean` (`spinorEuler_eq`). So the Ramanujan–Petersson conjecture for
`F` at `p` is Hasse's bound for the two roots `β` of `P⁺(Y) = Y² − λ(p)Y + (c₂ − 2q)`
(`rh_spinor_iff`), the same pencil as for curves of genus two.

* `weil2_saitoKurokawa`: if `uv = q`, then
  `weil2 q (a + u + v) (2q + (u + v)a) = (α − u)(α − v)(α² − aα + q)`, and `P⁺(β) = (β − (u + v))(β − a)`.
  For a Saito–Kurokawa lift of `f ∈ S_{2k−2}`, `u = p^{k−1}`, `v = p^{k−2}` and `a = a_f(p)`
  (`spinor_saitoKurokawa`).
* `saitoKurokawa_not_rh`: the lift fails Ramanujan–Petersson at every prime. One root of `P⁺` is
  `p^{k−1} + p^{k−2}`, outside Hasse's interval.
* `saitoKurokawa_rh_cusp`: the other two Satake roots lie on `|α|² = q` exactly when `a_f(p)² ≤ 4q`,
  that is, when Ramanujan holds for `f` (Deligne).
* `hasse_of_quadratic`: a test for Hasse's bound that uses only arithmetic on the coefficients:
  `s² ≥ 4t`, `s² ≤ 8q + 2t` and `4qs² ≤ (4q + t)²` force the roots of `Y² − sY + t` to be real with
  `β² ≤ 4q`.
* `nonLift20_rh_two`, `nonLift20_rh_three`: the weight-20 non-lift is tempered at `p = 2` and `p = 3`.
  The eigenvalues `λ(2) = −840960`, `λ(3) = 346935960` and the coefficients `c₂` come from
  `scripts/numerics/siegel_spinor_pencil.py`, which builds the form from Igusa's generators. Here they
  are inputs; what Lean proves is that these factors satisfy the Riemann hypothesis.
* `chi10_two`, `chi12_three`: the factors of `χ₁₀` at `2` and `χ₁₂` at `3` from the script are the
  Saito–Kurokawa factors of `ΔE₆` and `ΔE₁₀`, and fail the bound.

Credits: Andrianov (1974) for the spinor factor and its rationality; Saito–Kurokawa (Kurokawa 1978,
Maass, Andrianov, Zagier) for the lifts; Kurokawa (1978) for the weight-20 non-lift and its
eigenvalues; Igusa (1962) for the generators; Weissauer (2009) for Ramanujan–Petersson for non-lifts;
Deligne (1974) in genus one.
-/

@[expose] public section

open Complex

namespace TauTrack.Hub

/-- The spinor Euler factor `1 − s₁X + s₂X² − qs₁X³ + q²X⁴`. -/
def spinorEuler (q s₁ s₂ : ℝ) (X : ℂ) : ℂ :=
  1 - s₁ * X + s₂ * X ^ 2 - q * s₁ * X ^ 3 + q ^ 2 * X ^ 4

/-- The spinor factor is `X⁴` times the Weil-type polynomial at `1/X`. -/
theorem spinorEuler_eq (q s₁ s₂ : ℝ) {X : ℂ} (hX : X ≠ 0) :
    spinorEuler q s₁ s₂ X = X ^ 4 * weil2 q s₁ s₂ X⁻¹ := by
  unfold spinorEuler weil2
  field_simp

/-- The `X²` coefficient of the spinor factor from the Hecke eigenvalues `λ(p)`, `λ(p²)`. -/
def spinorC₂ (p : ℝ) (k : ℕ) (l₁ l₂ : ℝ) : ℝ := l₁ ^ 2 - l₂ - p ^ (2 * k - 4)

/-- **Ramanujan–Petersson at `p` is Hasse's bound over `K⁺`.** -/
theorem rh_spinor_iff {q : ℝ} (hq : 0 < q) (s₁ s₂ : ℝ) :
    (∀ α : ℂ, weil2 q s₁ s₂ α = 0 → normSq α = q) ↔
      ∀ β : ℂ, weil2Plus q s₁ s₂ β = 0 → β.im = 0 ∧ β.re ^ 2 ≤ 4 * q :=
  rh_genus_two_iff hq s₁ s₂

/-! ### Saito–Kurokawa lifts -/

theorem weil2_saitoKurokawa {q u v a : ℝ} (huv : u * v = q) (α : ℂ) :
    weil2 q (a + u + v) (2 * q + (u + v) * a) α =
      (α - u) * (α - v) * (α ^ 2 - a * α + q) := by
  have h : (u : ℂ) * v = q := by exact_mod_cast huv
  unfold weil2
  push_cast
  linear_combination (-(α ^ 2) + a * α - q) * h

theorem weil2Plus_saitoKurokawa {q u v a : ℝ} (huv : u * v = q) (β : ℂ) :
    weil2Plus q (a + u + v) (2 * q + (u + v) * a) β = (β - (u + v)) * (β - a) := by
  have h : (u : ℂ) * v = q := by exact_mod_cast huv
  unfold weil2Plus
  push_cast
  ring

/-- **The spinor factor of a Saito–Kurokawa lift**: with `λ(p) = a + p^{k−1} + p^{k−2}`,
`c₂ = 2p^{2k−3} + (p^{k−1} + p^{k−2})a`, the reversed factor is
`(α − p^{k−1})(α − p^{k−2})(α² − aα + p^{2k−3})`. -/
theorem spinor_saitoKurokawa (p : ℝ) {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (α : ℂ) :
    weil2 (p ^ (2 * k - 3)) (a + p ^ (k - 1) + p ^ (k - 2))
        (2 * p ^ (2 * k - 3) + (p ^ (k - 1) + p ^ (k - 2)) * a) α =
      (α - (p ^ (k - 1) : ℝ)) * (α - (p ^ (k - 2) : ℝ)) * (α ^ 2 - a * α + (p ^ (2 * k - 3) : ℝ)) :=
  weil2_saitoKurokawa (by rw [← pow_add]; congr 1; omega) α

/-- **Saito–Kurokawa lifts fail Ramanujan–Petersson at every prime**: `β = p^{k−1} + p^{k−2}` is a
root of `P⁺` outside Hasse's interval. -/
theorem saitoKurokawa_not_rh {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 2 ≤ k) (a : ℝ) :
    ¬ ∀ α : ℂ, weil2 (p ^ (2 * k - 3)) (a + p ^ (k - 1) + p ^ (k - 2))
        (2 * p ^ (2 * k - 3) + (p ^ (k - 1) + p ^ (k - 2)) * a) α = 0 →
        normSq α = p ^ (2 * k - 3) := by
  have hp0 : 0 < p := by linarith
  have huv : p ^ (k - 1) * p ^ (k - 2) = p ^ (2 * k - 3) := by rw [← pow_add]; congr 1; omega
  have hu : p ^ (k - 1) ≠ 0 := (pow_pos hp0 _).ne'
  have hqu : p ^ (2 * k - 3) / p ^ (k - 1) = p ^ (k - 2) := by
    rw [← huv]; field_simp
  have huq : (p ^ (k - 1)) ^ 2 ≠ p ^ (2 * k - 3) := by
    rw [← huv, sq]
    intro h
    have := mul_left_cancel₀ hu h
    have hlt : p ^ (k - 2) < p ^ (k - 1) := pow_lt_pow_right₀ hp (by omega)
    linarith
  refine rh_fails_of_real_pair (pow_pos hp0 _) _ _ hu huq ?_
  rw [hqu, weil2Plus_saitoKurokawa huv]
  push_cast
  ring

/-- **The cusp part of a lift**: the roots of `α² − aα + q` lie on `|α|² = q` exactly when
`a² ≤ 4q`, i.e. when Ramanujan holds for the form `f` that is lifted. -/
theorem saitoKurokawa_rh_cusp {q a : ℝ} :
    a ^ 2 ≤ 4 * q ↔ ∀ α : ℂ, α ^ 2 - a * α + q = 0 → normSq α = q :=
  rh_genus_one_iff

/-! ### A test for Hasse's bound by arithmetic on the coefficients -/

/-- If `s² ≥ 4t`, `s² ≤ 8q + 2t` and `4qs² ≤ (4q + t)²`, every root of `Y² − sY + t` is real with
`β² ≤ 4q`. (The roots `β₁, β₂` are real; `(4q − β₁²)(4q − β₂²) = (4q + t)² − 4qs²` and
`(4q − β₁²) + (4q − β₂²) = 8q + 2t − s²`.) -/
theorem hasse_of_quadratic {q s t : ℝ} (hD : 4 * t ≤ s ^ 2) (hsum : s ^ 2 ≤ 8 * q + 2 * t)
    (hprod : 4 * q * s ^ 2 ≤ (4 * q + t) ^ 2) (β : ℂ) (hβ : β ^ 2 - s * β + t = 0) :
    β.im = 0 ∧ β.re ^ 2 ≤ 4 * q := by
  set d := Real.sqrt (s ^ 2 - 4 * t)
  have hd : d ^ 2 = s ^ 2 - 4 * t := Real.sq_sqrt (by linarith)
  have hfac : (2 * β - (s + d)) * (2 * β - (s - d)) = 0 := by
    have hd' : ((d : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 - 4 * t := by exact_mod_cast hd
    linear_combination 4 * hβ - hd'
  have hreal : ∃ b : ℝ, β = b ∧ b ^ 2 - s * b + t = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · refine ⟨(s + d) / 2, ?_, by nlinarith [hd]⟩
      push_cast; linear_combination h / 2
    · refine ⟨(s - d) / 2, ?_, by nlinarith [hd]⟩
      push_cast; linear_combination h / 2
  obtain ⟨b, rfl, hb⟩ := hreal
  refine ⟨by simp, ?_⟩
  simp only [ofReal_re]
  -- the other root is `s − b`, with `b(s − b) = t`
  set c := s - b
  have hbc : b * c = t := by simp only [c]; linarith
  have hP : (4 * q - b ^ 2) * (4 * q - c ^ 2) ≥ 0 := by
    have : (4 * q - b ^ 2) * (4 * q - c ^ 2) = (4 * q + t) ^ 2 - 4 * q * s ^ 2 := by
      have hs : s = b + c := by simp only [c]; ring
      rw [hs, ← hbc]; ring
    linarith
  have hS : (4 * q - b ^ 2) + (4 * q - c ^ 2) ≥ 0 := by
    have : (4 * q - b ^ 2) + (4 * q - c ^ 2) = 8 * q + 2 * t - s ^ 2 := by
      have hs : s = b + c := by simp only [c]; ring
      rw [hs, ← hbc]; ring
    linarith
  by_contra hneg
  push Not at hneg
  have h1 : 4 * q - b ^ 2 < 0 := by linarith
  have h2 : 4 * q - c ^ 2 ≤ 0 := by
    by_contra h2; push Not at h2; nlinarith
  linarith

/-- Hasse's bound for a spinor factor, from the three inequalities on its coefficients. -/
theorem rh_spinor_of {q s₁ s₂ : ℝ} (hq : 0 < q) (hD : 4 * (s₂ - 2 * q) ≤ s₁ ^ 2)
    (hsum : s₁ ^ 2 ≤ 8 * q + 2 * (s₂ - 2 * q))
    (hprod : 4 * q * s₁ ^ 2 ≤ (4 * q + (s₂ - 2 * q)) ^ 2) :
    ∀ α : ℂ, weil2 q s₁ s₂ α = 0 → normSq α = q := by
  rw [rh_spinor_iff hq]
  intro β hβ
  refine hasse_of_quadratic hD hsum hprod β ?_
  rw [← hβ]; unfold weil2Plus; push_cast; ring

/-! ### Level one: the weight-20 non-lift, `χ₁₀` and `χ₁₂` -/

/-- **The weight-20 non-lift is tempered at `p = 2`**: `λ(2) = −840960`, `c₂ = 390238044160`,
`q = 2³⁷`. -/
theorem nonLift20_rh_two :
    ∀ α : ℂ, weil2 (2 ^ 37) (-840960) 390238044160 α = 0 → normSq α = 2 ^ 37 :=
  rh_spinor_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The weight-20 non-lift is tempered at `p = 3`**: `λ(3) = 346935960`,
`c₂ = 422320965437788470`, `q = 3³⁷`. -/
theorem nonLift20_rh_three :
    ∀ α : ℂ, weil2 (3 ^ 37) 346935960 422320965437788470 α = 0 → normSq α = 3 ^ 37 :=
  rh_spinor_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `χ₁₀` at `p = 2`: `λ(2) = 240 = a + 2⁹ + 2⁸` with `a = a_{ΔE₆}(2) = −528`, and
`c₂ = −143360`. The factor is the Saito–Kurokawa factor, and it fails the bound. -/
theorem chi10_two :
    (∀ α : ℂ, weil2 (2 ^ 17) 240 (-143360) α =
      (α - 512) * (α - 256) * (α ^ 2 + 528 * α + 2 ^ 17)) ∧
    ¬ ∀ α : ℂ, weil2 (2 ^ 17) 240 (-143360) α = 0 → normSq α = 2 ^ 17 := by
  have h := spinor_saitoKurokawa 2 (k := 10) (by norm_num) (-528)
  have hn := saitoKurokawa_not_rh (p := 2) (by norm_num) (k := 10) (by norm_num) (-528)
  constructor
  · intro α
    have := h α
    norm_num at this ⊢
    linear_combination this
  · norm_num at hn ⊢
    exact hn

/-- `χ₁₂` at `p = 3`: `λ(3) = 107352 = a + 3¹¹ + 3¹⁰` with `a = a_{ΔE₁₀}(3) = −128844`, and
`c₂ = −9511731018`. The factor is the Saito–Kurokawa factor, and it fails the bound. -/
theorem chi12_three :
    ¬ ∀ α : ℂ, weil2 (3 ^ 21) 107352 (-9511731018) α = 0 → normSq α = 3 ^ 21 := by
  have hn := saitoKurokawa_not_rh (p := 3) (by norm_num) (k := 12) (by norm_num) (-128844)
  norm_num at hn ⊢
  exact hn

end TauTrack.Hub
