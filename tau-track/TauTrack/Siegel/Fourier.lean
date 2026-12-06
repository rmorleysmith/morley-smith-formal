module

public import TauTrack.Siegel.ThetaForm
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Towards the Fourier expansion of a Siegel modular form: stage A

The Fourier expansion `F(Z) = ∑_T a(T) e^{2πi tr(TZ)}` rests on three facts, proved here.

* `SiegelModularForm.map_add_ci`: **periodicity**, `F(Z + S) = F(Z)` for `S` symmetric integral.
* `SiegelModularForm.map_gU`, `smul_gU_val`: **the `GL(n, ℤ)` law**,
  `F(U Z Uᵀ) = det(V)^k F(Z)` for `V U = 1`.
* `SiegelModularForm.integral_lineFun_eq`: **the contour shift**. For a symmetric integral
  direction `N` and `m ∈ ℤ`, the integral over one period

    `∫₀¹ F(Z + (x + it) N) e^{−2πi m (x + it)} dx`

  does not depend on `t`, as long as `Z + itN` stays in `ℍ_n`. This is Cauchy's theorem on a
  rectangle; the two vertical sides cancel by periodicity
  (`integral_eq_of_periodic_of_differentiableOn`).

With `N` running over the coordinate directions `E_ii` and `E_ij + E_ji`, the third fact says that
the Fourier coefficient of `X ↦ F(X + iY)` at `T` is `a(T) e^{−2π tr(TY)}` with `a(T)`
independent of `Y`. The assembly on the torus `Sym_n(ℝ)/Sym_n(ℤ)` is the next stage.

Batch S4, stage A (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-! ## Translations and unimodular matrices -/

theorem ci_isSymm {S : Matrix n n ℤ} (hS : S.IsSymm) : (ci S).IsSymm := by
  rw [IsSymm, ← ci_transpose, hS.eq]

theorem map_im_ci (S : Matrix n n ℤ) : (ci S).map Complex.im = 0 := by
  ext i j; simp [ci]

/-- `Z + S` is in `ℍ_n` for `S` symmetric integral. -/
theorem isSiegel_add_ci {Z : Matrix n n ℂ} (hZ : IsSiegel Z) {S : Matrix n n ℤ}
    (hS : S.IsSymm) : IsSiegel (Z + ci S) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, hZ.1.eq, (ci_isSymm hS).eq]
  · have h : (Z + ci S).map Complex.im = Z.map Complex.im := by
      ext i j; simp [ci]
    rw [h]
    exact hZ.2

/-- The value of `extend F` at a point of `ℍ_n`. -/
theorem extend_of_isSiegel (F : SiegelUpperHalfSpace n → ℂ) {W : Matrix n n ℂ}
    (h : IsSiegel W) : extend F (fun i j => W i j) = F ⟨W, h⟩ := by
  rw [extend_apply (mem_domain_of_isSiegel h)]
  exact congrArg F (Subtype.ext (symPart_of_isSymm h.1))

/-- **Periodicity**: `F(Z + S) = F(Z)` for `S` symmetric integral. -/
theorem SiegelModularForm.map_add_ci (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n)
    {S : Matrix n n ℤ} (hS : S.IsSymm) :
    F ⟨Z.1 + ci S, isSiegel_add_ci Z.2 hS⟩ = F Z := by
  have h := F.map_smul (gT S hS) Z
  have hden : den (ofInt (gT S hS)).1 Z.1 = 1 := by
    rw [gT, den_ofInt_fromBlocks]; simp
  have hnum : num (ofInt (gT S hS)).1 Z.1 = Z.1 + ci S := by
    rw [gT, num_ofInt_fromBlocks]; simp
  have hpt : ofInt (gT S hS) • Z = ⟨Z.1 + ci S, isSiegel_add_ci Z.2 hS⟩ :=
    Subtype.ext (by rw [smul_val, act, hden, hnum, inv_one, Matrix.mul_one])
  rw [hpt, j, hden, det_one, _root_.one_zpow, one_mul] at h
  exact h

/-- The point `γ·Z` for `γ = (U 0; 0 Vᵀ)` is `U Z Uᵀ`. -/
theorem smul_gU_val (Z : SiegelUpperHalfSpace n) (U V : Matrix n n ℤ) (hVU : V * U = 1) :
    (ofInt (gU U V hVU) • Z).1 = ci U * Z.1 * (ci U)ᵀ := by
  have hden : den (ofInt (gU U V hVU)).1 Z.1 = (ci V)ᵀ := by
    rw [gU, den_ofInt_fromBlocks]; simp [ci_transpose]
  have hnum : num (ofInt (gU U V hVU)).1 Z.1 = ci U * Z.1 := by
    rw [gU, num_ofInt_fromBlocks]; simp
  have hinv : ((ci V)ᵀ)⁻¹ = (ci U)ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_mul, ← ci_mul, hVU, ci_one, transpose_one]
  rw [smul_val, act, hden, hnum, hinv]

/-- **The `GL(n, ℤ)` law**: `F(U Z Uᵀ) = det(V)^k F(Z)` for `V U = 1`. -/
theorem SiegelModularForm.map_gU (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace n)
    (U V : Matrix n n ℤ) (hVU : V * U = 1) :
    F (ofInt (gU U V hVU) • Z) = (V.det : ℂ) ^ k * F Z := by
  have hden : den (ofInt (gU U V hVU)).1 Z.1 = (ci V)ᵀ := by
    rw [gU, den_ofInt_fromBlocks]; simp [ci_transpose]
  rw [F.map_smul, j, hden, det_transpose, det_ci]

/-! ## Cauchy's theorem for a periodic function on a strip -/

/-- For `g` holomorphic on the closed rectangle `[0, 1] × [t₁, t₂]` with `g(1 + iy) = g(iy)`, the
integrals of `g` over the bottom and the top side agree. -/
theorem integral_eq_of_periodic_of_differentiableOn (g : ℂ → ℂ) (t₁ t₂ : ℝ)
    (hg : DifferentiableOn ℂ g (Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc t₁ t₂))
    (hper : ∀ y ∈ Set.uIcc t₁ t₂, g (1 + y * I) = g (y * I)) :
    ∫ x : ℝ in (0 : ℝ)..1, g (x + t₁ * I) = ∫ x : ℝ in (0 : ℝ)..1, g (x + t₂ * I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (t₁ * I) (1 + t₂ * I)
    (by simpa using hg)
  have hv : ∫ y : ℝ in t₁..t₂, g (1 + y * I) = ∫ y : ℝ in t₁..t₂, g (y * I) :=
    intervalIntegral.integral_congr fun y hy => hper y hy
  simp only [mul_I_re, ofReal_im, neg_zero, add_re, one_re, add_zero, mul_I_im, ofReal_re,
    add_im, one_im, zero_add, ofReal_one, ofReal_zero] at h
  rw [hv, add_sub_cancel_right, sub_eq_zero] at h
  exact h

/-! ## The contour shift for a Siegel modular form -/

/-- The function of one complex variable `w ↦ F(Z + wN) e^{−2πi m w}`. -/
noncomputable def lineFun (F : SiegelUpperHalfSpace n → ℂ) (Z : Matrix n n ℂ)
    (N : Matrix n n ℤ) (m : ℤ) (w : ℂ) : ℂ :=
  extend F (fun i j => (Z + w • ci N) i j) * Complex.exp (-(2 * π * I * m * w))

theorem map_im_add_smul_ci (Z : Matrix n n ℂ) (N : Matrix n n ℤ) (w : ℂ) :
    (Z + w • ci N).map Complex.im =
      Z.map Complex.im + w.im • N.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [ci]

theorem isSiegel_add_smul_ci {Z : Matrix n n ℂ} (hZ : Z.IsSymm) {N : Matrix n n ℤ}
    (hN : N.IsSymm) {w : ℂ}
    (hpos : (Z.map Complex.im + w.im • N.map (Int.cast : ℤ → ℝ)).PosDef) :
    IsSiegel (Z + w • ci N) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, transpose_smul, hZ.eq, (ci_isSymm hN).eq]
  · rw [map_im_add_smul_ci]
    exact hpos

/-- `lineFun` is holomorphic at every `w` with `Z + wN ∈ ℍ_n`. -/
theorem differentiableAt_lineFun {F : SiegelUpperHalfSpace n → ℂ} (hF : IsHolomorphic F)
    {Z : Matrix n n ℂ} (hZ : Z.IsSymm) {N : Matrix n n ℤ} (hN : N.IsSymm) (m : ℤ) {w : ℂ}
    (hpos : (Z.map Complex.im + w.im • N.map (Int.cast : ℤ → ℝ)).PosDef) :
    DifferentiableAt ℂ (lineFun F Z N m) w := by
  have hmem := mem_domain_of_isSiegel (isSiegel_add_smul_ci hZ hN hpos)
  have h1 : DifferentiableAt ℂ (extend F) (fun i j => (Z + w • ci N) i j) :=
    hF.differentiableAt (isOpen_domain.mem_nhds hmem)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (fun i j => (Z + w • ci N) i j : n → n → ℂ)) w := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    change DifferentiableAt ℂ (fun w : ℂ => Z i j + w * ci N i j) w
    fun_prop
  have h3 : DifferentiableAt ℂ
      (extend F ∘ fun w : ℂ => (fun i j => (Z + w • ci N) i j : n → n → ℂ)) w :=
    h1.comp w h2
  unfold lineFun
  exact h3.mul (by fun_prop)

/-- `lineFun` has period `1`, where it is defined. -/
theorem SiegelModularForm.lineFun_add_one (F : SiegelModularForm n k) {Z : Matrix n n ℂ}
    (hZ : Z.IsSymm) {N : Matrix n n ℤ} (hN : N.IsSymm) (m : ℤ) {w : ℂ}
    (hpos : (Z.map Complex.im + w.im • N.map (Int.cast : ℤ → ℝ)).PosDef) :
    lineFun F Z N m (1 + w) = lineFun F Z N m w := by
  have hW := isSiegel_add_smul_ci hZ hN hpos
  have e1 : Z + (1 + w) • ci N = (Z + w • ci N) + ci N := by
    rw [add_smul, one_smul]
    abel
  have hexp : Complex.exp (-(2 * π * I * m * (1 + w))) = Complex.exp (-(2 * π * I * m * w)) := by
    have h1 : -(2 * π * I * m * (1 + w)) = -(2 * π * I * m * w) + (-m : ℤ) * (2 * π * I) := by
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold lineFun
  rw [hexp, e1, extend_of_isSiegel F (isSiegel_add_ci hW hN), extend_of_isSiegel F hW]
  exact congrArg (· * _) (F.map_add_ci ⟨Z + w • ci N, hW⟩ hN)

/-- **The contour shift.** For a Siegel modular form `F`, a symmetric integral direction `N` and
`m ∈ ℤ`, the integral over one period
`∫₀¹ F(Z + (x + it)N) e^{−2πi m (x + it)} dx` is the same at `t = t₁` and `t = t₂`, provided
`Im Z + tN` is positive definite for `t` between them. -/
theorem SiegelModularForm.integral_lineFun_eq (F : SiegelModularForm n k) {Z : Matrix n n ℂ}
    (hZ : Z.IsSymm) {N : Matrix n n ℤ} (hN : N.IsSymm) (m : ℤ) {t₁ t₂ : ℝ}
    (hpos : ∀ t ∈ Set.uIcc t₁ t₂,
      (Z.map Complex.im + t • N.map (Int.cast : ℤ → ℝ)).PosDef) :
    ∫ x : ℝ in (0 : ℝ)..1, lineFun F Z N m (x + t₁ * I) =
      ∫ x : ℝ in (0 : ℝ)..1, lineFun F Z N m (x + t₂ * I) := by
  apply integral_eq_of_periodic_of_differentiableOn
  · intro w hw
    have him : w.im ∈ Set.uIcc t₁ t₂ := hw.2
    exact (differentiableAt_lineFun F.holo hZ hN m (hpos _ him)).differentiableWithinAt
  · intro y hy
    refine F.lineFun_add_one hZ hN m ?_
    have him : ((y : ℂ) * I).im = y := by simp
    rw [him]
    exact hpos y hy

end TauTrack.Siegel
