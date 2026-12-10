module

public import TauTrack.PsiRankinSelberg.PrimitiveSplit

/-!
# The level-`M` Eisenstein series of the unfolding is the twisted series at `Mz`

S69 stage 4(f)(i) (`docs/S69-RANKIN-SELBERG-P.md`). The series unfolded at `Γ₀(M)` is

  `E(z, s) = Σ_{(c, d) ∈ ℤ², M ∣ c} η(d) (c z̄ + d) / Q_z(c, d)^s`   (`shimuraTerm`).

Writing `c = M c'`, the point `z` is replaced by `Mz` (`pf_level`, `qf_level`):
`P_z(M c', d) = P_{Mz}(c', d)` and `Q_z(M c', d) = M Q_{Mz}(c', d)`. So

  `E(z, s) = M^{−s} Σ_{(c', d) ∈ ℤ²} η(d) P_{Mz}(c', d) / Q_{Mz}(c', d)^s
          = M^{−s} · twistSeries (Mz) (r ↦ η(r₂)) s`   (`tsum_shimuraTerm_eq_twistSeries`),

which is stage 3's series with the periodic weight `φ(c', d) = η(d)`, whose continuation and
functional equation are `TwistFE.completedTwist_eq` and its neighbours.
-/

@[expose] public section

open Complex
open scoped UpperHalfPlane

namespace TauTrack.PsiRankinSelberg.ShimuraLink

open TwistTheta PrimitiveSplit

variable {M : ℕ} [NeZero M]

/-- The point `Mz`. -/
noncomputable def scalePt (M : ℕ) [NeZero M] (z : ℍ) : ℍ :=
  ⟨(M : ℂ) * z, by
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    simpa using mul_pos hM z.im_pos⟩

theorem scalePt_re (z : ℍ) : (scalePt M z).re = M * z.re := by
  change ((M : ℂ) * (z : ℂ)).re = _
  simp

theorem scalePt_im (z : ℍ) : (scalePt M z).im = M * z.im := by
  change ((M : ℂ) * (z : ℂ)).im = _
  simp

/-- **`E(z, s) = M^{−s} · twistSeries (Mz) (r ↦ η(r₂)) s`.** -/
theorem tsum_shimuraTerm_eq_twistSeries (z : ℍ) (η : DirichletCharacter ℂ M) (s : ℂ) :
    ∑' v, shimuraTerm z η s v =
      ((M : ℂ) ^ s)⁻¹ * TwistFE.twistSeries (scalePt M z) (fun r ↦ η r.2) s := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let g : ℤ × ℤ → Fin 2 → ℤ := fun p ↦ ![(M : ℤ) * p.1, p.2]
  have hg : Function.Injective g := by
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast NeZero.ne M) h0) h1
  have hsupp : Function.support (shimuraTerm z η s) ⊆ Set.range g := by
    intro v hv
    by_contra hr
    apply hv
    have hndvd : ¬ (M : ℤ) ∣ v 0 := by
      rintro ⟨c, hc⟩
      exact hr ⟨(c, v 1), by ext i; fin_cases i <;> simp [g, hc]⟩
    simp only [shimuraTerm, hndvd, ↓reduceIte]
  rw [← hg.tsum_eq hsupp, TwistFE.twistSeries, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hdvd : (M : ℤ) ∣ g p 0 := by simp [g]
  simp only [shimuraTerm, hdvd, ↓reduceIte]
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast]
  rw [pf_level z (scalePt_re z) (scalePt_im z), qf_level z hM (scalePt_re z) (scalePt_im z),
    Complex.ofReal_mul, Complex.ofReal_mul_cpow hM.le]
  have hMs : ((M : ℝ) : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hM.ne'))
  push_cast
  field_simp

end TauTrack.PsiRankinSelberg.ShimuraLink
