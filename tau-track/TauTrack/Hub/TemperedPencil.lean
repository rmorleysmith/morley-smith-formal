module

public import TauTrack.Hub.RelativePencil

/-!
# Hub: the pencil sorts cusp from Eisenstein

A self-dual Euler factor of degree `2g` and weight `q` (Frobenius on `H¹` of a curve, the Satake
polynomial of a Hecke eigenform, the spinor factor of a Siegel eigenform) is
`X^g P⁺(X + q/X)` (`weilOf`). The Riemann hypothesis for it (Weil, Ramanujan–Petersson) says every
root of `P⁺` is real with `β² ≤ 4q` (`rh_weilOf_iff`). That is Hasse's interval at each real place
of `K⁺`.

* `pencil_root_outside`: a root `β = u + q/u` with `u` real and `u² ≠ q` satisfies `β² > 4q`. A
  real pair `(u, q/u)` off the circle always lands **outside** the interval.
* `eisenstein_not_rh`: the Eisenstein factor `(1 − X)(1 − qX)`, with `β = 1 + q`, fails RH as soon
  as `q ≠ 1`. In genus one this is `σ_{k−1}(p)² > 4p^{k−1}`: Eisenstein series are not tempered.
* `rh_fails_of_real_pair`: in genus two, if the real Weil polynomial `Y² − s₁Y + (s₂ − 2q)` has the
  root `u + q/u` with `u² ≠ q`, then RH fails. This is the Saito–Kurokawa case. There the spinor
  factor of a lift of `f ∈ S_{2k−2}` is `(1 − p^{k−1}X)(1 − p^{k−2}X)(1 − a_f(p)X + p^{2k−3}X²)`,
  with `u = p^{k−1}` and `q = p^{2k−3}`. One root of `P⁺` lies outside and one (`a_f(p)`, by Deligne)
  lies inside.

So inside the Hasse interval is the tempered, cuspidal part; a real root outside is an
Eisenstein or CAP piece. This is the same split as in the counts (`docs/CENTRAL-OBJECT.md` G10): the
order sums are Eisenstein, and cusp forms are what remains. For cusp forms, Ramanujan–Petersson is
Deligne's theorem in genus one and Weissauer's for genus-two non-lifts; neither is in Lean.

Credits: Weil (1948); Ramanujan (1916) and Petersson for the conjecture; Deligne (1974);
Saito–Kurokawa (Kurokawa 1978, Maass, Andrianov, Zagier) for the lifts and their failure of
Ramanujan; Weissauer (2009) for genus two.
-/

@[expose] public section

open Complex

namespace TauTrack.Hub

/-- A real pair `(u, q/u)` off the circle `u² = q` gives `β = u + q/u` outside Hasse's interval. -/
theorem pencil_root_outside {q u : ℝ} (hu : u ≠ 0) (huq : u ^ 2 ≠ q) :
    4 * q < (u + q / u) ^ 2 := by
  have h : (u + q / u) ^ 2 - 4 * q = (u - q / u) ^ 2 := by field_simp; ring
  have hne : u - q / u ≠ 0 := by
    intro h0
    apply huq
    field_simp at h0
    linarith
  have := pow_pos (abs_pos.mpr hne) 2
  rw [sq_abs] at this
  linarith

/-- **Eisenstein factors are not tempered**: `(1 + q)² ≤ 4q` forces `q = 1`. -/
theorem eisenstein_not_rh {q : ℝ} (hq : q ≠ 1) : ¬ (1 + q) ^ 2 ≤ 4 * q := by
  have := pencil_root_outside (q := q) (u := 1) one_ne_zero (by simpa [eq_comm] using hq)
  simp only [div_one] at this
  linarith

/-- In genus one: the Eisenstein Hecke factor `1 − (1 + p^{k−1})X + p^{k−1}X²` fails the
Ramanujan bound. -/
theorem eisenstein_genus_one {q : ℝ} (hq : q ≠ 1) :
    ¬ ∀ α : ℂ, α ^ 2 - ((1 + q : ℝ) : ℂ) * α + (q : ℂ) = 0 → normSq α = q := by
  rw [← rh_genus_one_iff]
  exact eisenstein_not_rh hq

/-- **A real pair breaks RH in genus two** (Saito–Kurokawa). If `u + q/u` is a root of the real
Weil polynomial with `u² ≠ q`, the degree-four factor has a root off the circle `|α|² = q`. -/
theorem rh_fails_of_real_pair {q : ℝ} (hq : 0 < q) (s₁ s₂ : ℝ) {u : ℝ} (hu : u ≠ 0)
    (huq : u ^ 2 ≠ q) (hroot : weil2Plus q s₁ s₂ ((u + q / u : ℝ) : ℂ) = 0) :
    ¬ ∀ α : ℂ, weil2 q s₁ s₂ α = 0 → normSq α = q := by
  rw [rh_genus_two_iff hq]
  intro h
  have := (h _ hroot).2
  simp only [ofReal_re] at this
  exact absurd this (not_le.mpr (pencil_root_outside hu huq))

end TauTrack.Hub
