module

public import TauTrack.Manin.LevelN

/-!
# The Hecke relation on a path between cusps, and symbols as functions of the bottom row

S35(k) (`Manin/LevelN.lean`) integrates `T_p f = λ f` along the one path from `0` to `i∞`
(`manin_relation`). To let `T_p` act on Manin symbols one needs it along every path.

* `hecke_cuspIntegral`: for a weight-2 cusp form `f` on `Γ₀(N)` with `T_p f = λ f`, `p ∤ N`, and any
  two cusps `a`, `b`:
  `λ·∫_a^b f = ∑_δ ∫_{δa}^{δb} f`, over the `p + 1` matrices `δ = diag(p, 1)` and `(1 j; 0 p)`.
* `sym_eq_of_bottom_row`: the Manin symbol `∫_{g0}^{g∞} f` depends only on the bottom row `(c : d)`
  of `g` as a point of the projective line over `ℤ/N`.
* `rowMat t = (0 −1; 1 t)`, with bottom row `(1 : t)`; `sym_eq_rowMat` and `sym_eq_one` bring every
  symbol to one of the `N + 1` standard ones when `N` is prime: `(1 : t)` for `t` modulo `N`, and
  `(0 : 1)`, which is `∫₀^{i∞} f`.

The Hecke operator is TauCeti's `heckeTCuspNat`; the proof uses TauCeti's `cuspIntegral_slash` and
`OnePoint.exists_smul_zero_infty_eq`. TauCeti's `ModularSymbols.periodMap_heckeTCuspNat`
(`ModularSymbols/Period/Hecke.lean`) is the corresponding statement for the abstract modular symbols
at level `Γ₁(N)`; `hecke_cuspIntegral` is the case with explicit representatives, on the integrals.

S52 step 2(a) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.ManinSymbols

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

variable {N : ℕ} (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

section Hecke

variable [NeZero N]

/-- **The Hecke relation along any path between cusps**: if `T_p f = λ f` for a prime `p ∤ N`, then
`λ·∫_a^b f = ∑_δ ∫_{δa}^{δb} f` over the `p + 1` Hecke representatives `δ`. -/
theorem hecke_cuspIntegral {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {ev : ℂ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res f) = ev • res f)
    (a b : OnePoint ℚ) :
    ev * cuspIntegral f a b =
      ∑ o : Option (Fin p), cuspIntegral f (heckeRep p o • a) (heckeRep p o • b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [cuspIntegral_same]
  obtain ⟨g, hg, rfl, rfl⟩ := OnePoint.exists_smul_zero_infty_eq hab
  replace hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := hg ▸ one_pos
  have hsum : (⇑f ∣[(2 : ℤ)] diagRep p) + heckeSlashUpperTri 2 p f =
      ∑ o : Option (Fin p), ⇑f ∣[(2 : ℤ)] heckeRep p o := by
    rw [Fintype.sum_option, heckeSlashUpperTri_def]
    rfl
  have hint : ∀ o ∈ (Finset.univ : Finset (Option (Fin p))),
      IntegrableOn (resToImagAxis ((⇑f ∣[(2 : ℤ)] heckeRep p o) ∣[(2 : ℤ)] g)) (Ioi 0) := by
    intro o _
    rw [← SlashAction.slash_mul]
    refine integrableOn_resToImagAxis_slash (Γ := (Gamma0 N).map (mapGL ℝ)) f ?_
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
    exact mul_pos (det_heckeRep_pos hp.pos o) hg
  have hH := congrArg (fun G ↦ cuspIntegral G (g • 𝟎) (g • ∞))
    (slash_diagRep_add_heckeSlashUpperTri f hp hpN hT)
  rw [cuspIntegral_smul, hsum, cuspIntegral_sum _ hint] at hH
  simp only [cuspIntegral_slash _ (det_heckeRep_pos hp.pos _)] at hH
  exact hH.symm

end Hecke

/-! ### Symbols as functions of the bottom row -/

/-- **A Manin symbol depends only on the bottom row modulo `N`, up to scaling**: if the bottom rows
`(c, d)` of `g` and `(c′, d′)` of `h` satisfy `c′d ≡ d′c (mod N)`, the symbols agree. -/
theorem sym_eq_of_bottom_row {g h : SL(2, ℤ)}
    (hrow : (N : ℤ) ∣ h 1 0 * g 1 1 - h 1 1 * g 1 0) : sym f h = sym f g := by
  have hγ : h * g⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h10 : (h * g⁻¹) 1 0 = h 1 0 * g 1 1 - h 1 1 * g 1 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      simp
      ring
    rw [h10]
    exact hrow
  have h' := sym_mul_left f hγ g
  rwa [inv_mul_cancel_right] at h'

/-- The matrix `(0 −1; 1 t)`, with bottom row `(1 : t)`. -/
def rowMat (t : ℤ) : SL(2, ℤ) := ⟨!![0, -1; 1, t], by simp [Matrix.det_fin_two]⟩

@[simp] theorem rowMat_one_zero (t : ℤ) : rowMat t 1 0 = 1 := rfl

@[simp] theorem rowMat_one_one (t : ℤ) : rowMat t 1 1 = t := rfl

/-- A symbol with bottom row `(c : d) = (1 : t)` is the standard symbol of `t`. -/
theorem sym_eq_rowMat {g : SL(2, ℤ)} {t : ℤ} (h : (N : ℤ) ∣ g 1 0 * t - g 1 1) :
    sym f g = sym f (rowMat t) := by
  refine sym_eq_of_bottom_row f ?_
  rw [rowMat_one_zero, rowMat_one_one, mul_one]
  exact h

/-- The standard symbol of `t` depends only on `t` modulo `N`. -/
theorem sym_rowMat_congr {s t : ℤ} (h : (N : ℤ) ∣ s - t) : sym f (rowMat s) = sym f (rowMat t) := by
  refine sym_eq_rowMat f ?_
  rw [rowMat_one_zero, rowMat_one_one, one_mul]
  have := dvd_neg.mpr h
  rwa [neg_sub] at this

/-- A symbol with bottom row `(0 : d)` modulo `N` is `∫₀^{i∞} f`. -/
theorem sym_eq_one {g : SL(2, ℤ)} (h : (N : ℤ) ∣ g 1 0) : sym f g = sym f 1 := by
  refine sym_eq_of_bottom_row f ?_
  simpa using h

/-- The symbol of the identity is the integral from `0` to `i∞`. -/
theorem sym_one : sym f 1 = cuspIntegral f 𝟎 ∞ := by
  rw [LevelN.sym, map_one, one_smul, one_smul]

end TauTrack.ManinSymbols
