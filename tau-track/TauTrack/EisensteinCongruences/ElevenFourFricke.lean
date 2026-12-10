module

public import TauTrack.EisensteinCongruences.ElevenFourEigen
public import TauTrack.ElevenFunctionalEquation.Fricke

/-!
# 11.4.a.a: Fricke eigenvalue `+1` and root number `+1`

The genus-2 side (`docs/LATTICE-WALKS.md` §1). The Saito–Kurokawa lift of a
newform of weight `2k − 2 = 4` exists holomorphically on `Γ₀⁽²⁾(N)` only for `k` even and on
paramodular `K(N)` only when the sign of the functional equation is `−1` (Schmidt, J. Reine Angew.
Math. 604 (2007); as stated in Berger–Klosin, arXiv:2003.11822, §4.2). Here `k = 3`, and:

* `E2_S_smul`: `E₂(−1/u) = u²E₂(u) − (πi/ζ(2))·u` (Mathlib's `E2_slash_action` at `S`).
* `correctedE2_fricke`: **`E₂*(−1/(11z)) = −11z²·E₂*(z)`**: the correction terms cancel, so `E₂*`
  obeys the same law as `g` (`eta11_frickeGL_smul`).
* `fS_fricke`: hence `F(−1/(11z)) = 121z⁴·F(z)` for `F = g²`, `gE₂*` and every `f_s`.
* `normalizedFrickeOperatorCusp_fS`: **the Fricke eigenvalue of 11.4.a.a is `+1`**.
* `frickeCompletedL_fS_four_sub`: **`Λ₁₁(4 − s) = Λ₁₁(s)`**, root number `i⁴·(+1) = +1`
  (TauCeti's functional equation for Fricke eigenvectors, as in
  `ElevenFunctionalEquation/Fricke.lean` at weight 2).

So neither holomorphic Saito–Kurokawa lift exists at level 11 (`k = 3` is odd; the sign is `+1`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex
open scoped MatrixGroups Real

namespace TauTrack.EisensteinCongruences.ElevenFour

open TauTrack TauTrack.ElevenFive

/-- `E₂(−1/u) = u²E₂(u) − (πi/ζ(2))·u`. -/
theorem E2_S_smul (u : ℍ) :
    EisensteinSeries.E2 (S • u) =
      (u : ℂ) ^ 2 * EisensteinSeries.E2 u - (π * I / riemannZeta 2) * u := by
  have h := congrFun (EisensteinSeries.E2_slash_action S) u
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, EisensteinSeries.D2_S,
    smul_eq_mul] at h
  have hd : denom S u = u := by simp [denom, ModularGroup.coe_S]
  rw [hd] at h
  have hu : (u : ℂ) ≠ 0 := ne_zero u
  have hz : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have h2 : EisensteinSeries.E2 (S • u) = (u : ℂ) ^ 2 *
      (EisensteinSeries.E2 u - 1 / (2 * riemannZeta 2) * (2 * π * I / u)) := by
    rw [← h, zpow_neg, zpow_two]
    field_simp
  rw [h2]
  field_simp

/-- **`E₂*(−1/(11z)) = −11z²·E₂*(z)`**. -/
theorem correctedE2_fricke (z : ℍ) :
    correctedE2 11 (frickeGL ℝ 11 • z) = -(11 * (z : ℂ) ^ 2) * correctedE2 11 z := by
  set w : ℍ := (⟨((11 : ℕ) : ℝ), Nat.cast_pos.mpr (NeZero.pos 11)⟩ : {r : ℝ // 0 < r}) • z
  have hw : (w : ℂ) = 11 * z := by
    simp only [w, coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  have hd : div11 w = z := by
    apply UpperHalfPlane.ext
    rw [coe_div11, hw]
    ring
  have hz' : ((scaleGL 11 • z : ℍ) : ℂ) = 11 * z := by
    rw [coe_scaleGL_smul]
    norm_num
  rw [correctedE2_apply, correctedE2_apply, frickeGL_smul_eq_S_smul, scaleGL_smul_S_smul, hd,
    E2_S_smul, E2_S_smul, hw]
  have e : scaleGL 11 • z = w := by
    apply UpperHalfPlane.ext
    rw [hz', hw]
  rw [e]
  generalize EisensteinSeries.E2 w = A
  generalize EisensteinSeries.E2 z = B
  push_cast
  ring

/-- `F(−1/(11z)) = 121z⁴·F(z)` for `F = f_s`. -/
theorem fS_fricke (s : ℂ) (z : ℍ) :
    fS s (frickeGL ℝ 11 • z) = 121 * (z : ℂ) ^ 4 * fS s z := by
  have hg : eta11Form (frickeGL ℝ 11 • z) = -(11 * (z : ℂ) ^ 2) * eta11Form z :=
    eta11_frickeGL_smul z
  simp only [fS, _root_.sub_apply, _root_.smul_apply, ggC_apply, geC_apply, smul_eq_mul, hg,
    correctedE2_fricke]
  ring

/-- `f_s` on `Γ₁(11)`. -/
noncomputable def fS₁ (s : ℂ) : CuspForm ((Gamma1 11).map (mapGL ℝ)) 4 :=
  CuspForm.restrict gamma1_le (fS s)

/-- **The Fricke eigenvalue of `f_s` is `+1`**: `W₁₁ f_s = f_s`. -/
theorem normalizedFrickeOperatorCusp_fS (s : ℂ) :
    normalizedFrickeOperatorCusp 4 (fS₁ s) = (1 : ℂ) • fS₁ s := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ 11).det : ℝ) := val_det_frickeGL_pos
  have hcoe : ⇑(fS₁ s) = ⇑(fS s) := rfl
  have hσ : σ (frickeGL ℝ 11) = .refl ℝ ℂ := by simp only [σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 11) z = 11 * z := by simp [denom]
  have hN : atkinLehnerNormalizer 11 4 = 1 / 11 := by
    rw [atkinLehnerNormalizer_def, show (2 - 4 : ℤ) = -2 by norm_num, zpow_neg, zpow_two,
      ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hN, FunLike.coe_smul, Pi.smul_apply, hcoe, ModularForm.slash_apply,
    fS_fricke, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- **The functional equation of 11.4.a.a, root number `+1`**: `Λ₁₁(4 − s) = Λ₁₁(s)` for the
completed `L`-function `Λ₁₁(s) = 11^{s/2}(2π)^{−s}Γ(s)L(f, s)` of `f_s` (every `s`; at `s = √3`
it is 11.4.a.a). -/
theorem frickeCompletedL_fS_four_sub (s s' : ℂ) :
    CuspForm.frickeCompletedL (fS₁ s) ((11 : ℕ).toPNat (NeZero.pos 11)) (4 - s') =
      CuspForm.frickeCompletedL (fS₁ s) ((11 : ℕ).toPNat (NeZero.pos 11)) s' := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (fS₁ s) (normalizedFrickeOperatorCusp_fS s) s'
  rw [show ((4 : ℤ) : ℂ) = 4 by norm_num] at h
  rw [h]
  have : I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, I_sq]
    norm_num
  simp [this]

end TauTrack.EisensteinCongruences.ElevenFour
