module

public import TauTrack.GrossZagier.QuadraticTwistChar
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import Mathlib.Tactic

/-!
# General Level-`N`, Weight-`2` Atkin–Li Twist Fricke Functional Equation

For any level `N ≥ 1` (`[NeZero N]`), any weight-`2` cusp form
`f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2` satisfying
the Fricke transformation law

  `f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z`

(so `normalizedFrickeOperatorCusp 2 f₁ = (-ε) • f₁` and the functional equation of `f` has root
number `ε`), and any primitive quadratic Dirichlet character `ψ : DirichletCharacter ℂ r`
(`[NeZero r]`, `ψ.IsPrimitive`, `ψ.IsQuadratic`) of modulus coprime to `N`:

1. **Untwisted Fricke functional equation** (`normalizedFricke_of_fricke`,
   `frickeCompletedL_two_sub_of_fricke`, `Λ_two_sub_of_fricke`, `cpow_mul_Λ_two_sub_of_fricke`):
   `(N : ℂ) ^ ((2 - s) / 2) * ModularForm.Λ two_pos f (2 - s) = ε * (N : ℂ) ^ (s / 2) * ModularForm.Λ two_pos f s`.
2. **Atkin–Li matrix identity** (`translate_fricke`): if `(r : ℤ) ∣ N * u * v + 1`, then
   `f ((u / r : ℝ) +ᵥ (frickeGL ℝ (N * r ^ 2) • z)) = -ε * N * r ^ 2 * z ^ 2 * f ((v / r : ℝ) +ᵥ z)`.
3. **Birch sum Fricke transformation** (`birch_fricke`): using the involution `u ↦ -(N * u)⁻¹` on
   `(ZMod r)ˣ`, `birch f ψ (frickeGL ℝ (N * r ^ 2) • z) = -ε * N * r ^ 2 * z ^ 2 * ψ (-N) * birch f ψ z`.
4. **Twist Fricke eigenvalue, functional equation, and central vanishing**
   (`normalizedFricke_twistCuspForm`, `twistCuspForm_Λ_eq`, `twistCuspForm_cpow_mul_Λ_eq`,
    `twistCuspForm_L_one_eq_zero_of_sign_neg_one`):
   for `g := twistCuspForm N f ψ` of level `N * r ^ 2`,
   `((N * r ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * ModularForm.Λ two_pos g (2 - s) = (ε * ψ (-N)) * ((N * r ^ 2 : ℕ) : ℂ) ^ (s / 2) * ModularForm.Λ two_pos g s`,
   and whenever `ε * ψ (-N) = -1` (or more generally `≠ 1`), `ModularForm.L two_pos g 1 = 0`.

## References

* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Inventiones Mathematicae 48 (1978), 221–243.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Theorem 5.10.2.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.GrossZagier.QuadraticTwistChar
open scoped MatrixGroups

namespace TauTrack.GrossZagier.AtkinLiTwist

/-! ## Helper constants and Fricke action on `ℍ` -/

theorem two_pos : (0 : ℤ) < 2 := by norm_num

theorem I_zpow_two : Complex.I ^ (2 : ℤ) = -1 := by
  simp [Complex.I_sq]

theorem coe_frickeGL_smul (L : ℕ) [NeZero L] (z : ℍ) :
    ((frickeGL ℝ L • z : ℍ) : ℂ) = -1 / ((L : ℂ) * z) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [val_det_frickeGL]; exact_mod_cast NeZero.pos L)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_frickeGL]

/-! ## Untwisted Fricke functional equation on `Γ₀(N)` -/

section Untwisted

variable {N : ℕ} [NeZero N]

/-- Restriction of a cusp form on `Γ₀(N)` to `Γ₁(N)`. -/
noncomputable def toGamma1 (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f

omit [NeZero N] in
@[simp]
theorem coe_toGamma1 (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ⇑(toGamma1 f) = ⇑f := rfl

theorem Λ_toGamma1 (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ModularForm.Λ two_pos (toGamma1 f) = ModularForm.Λ two_pos f := by
  rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  rfl

theorem L_toGamma1 (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (s : ℂ) :
    ModularForm.L two_pos (toGamma1 f) s = ModularForm.L two_pos f s := by
  by_cases hs : s = 0
  · subst hs
    rw [ModularForm.L_apply_zero, ModularForm.L_apply_zero]
    rfl
  · rw [ModularForm.L_apply_of_ne_zero _ _ hs, ModularForm.L_apply_of_ne_zero _ _ hs,
      Λ_toGamma1]

/-- **Untwisted Fricke eigenvalue**: if `f(−1/(Nz)) = −ε N z² f(z)`, then
`normalizedFrickeOperatorCusp 2 (toGamma1 f) = (−ε) • toGamma1 f`. -/
theorem normalizedFricke_of_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z) :
    normalizedFrickeOperatorCusp 2 (toGamma1 f) = (-ε) • toGamma1 f := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ N).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ N) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ N) z = (N : ℂ) * z := by simp [denom]
  have hN : atkinLehnerNormalizer N 2 = 1 := by simp [atkinLehnerNormalizer_def]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hN, one_smul, FunLike.coe_smul, Pi.smul_apply, coe_toGamma1,
    ModularForm.slash_apply, hf, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg N)]
  push_cast
  field_simp [hN0, hz]

/-- **Untwisted functional equation (`frickeCompletedL`)**:
`Λ_N(2 − s, f) = ε · Λ_N(s, f)`. -/
theorem frickeCompletedL_two_sub_of_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z) (s : ℂ) :
    CuspForm.frickeCompletedL (toGamma1 f) (N.toPNat (NeZero.pos N)) (2 - s) =
      ε * CuspForm.frickeCompletedL (toGamma1 f) (N.toPNat (NeZero.pos N)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (toGamma1 f) (normalizedFricke_of_fricke f hf) s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num, I_zpow_two] at h
  rw [h]
  ring

/-- **Untwisted functional equation (Mathlib's `ModularForm.Λ`)**:
`Λ(2 − s, f) = ε · N^{s−1} · Λ(s, f)`. -/
theorem Λ_two_sub_of_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z) (s : ℂ) :
    ModularForm.Λ two_pos f (2 - s) = ε * (N : ℂ) ^ (s - 1) * ModularForm.Λ two_pos f s := by
  rw [← Λ_toGamma1]
  have h := CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (toGamma1 f) two_pos (normalizedFricke_of_fricke f hf) s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num, I_zpow_two] at h
  rw [h]
  ring

/-- **Untwisted symmetric functional equation**:
`N^{(2−s)/2} · Λ(2 − s, f) = ε · N^{s/2} · Λ(s, f)`. -/
theorem cpow_mul_Λ_two_sub_of_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z) (s : ℂ) :
    (N : ℂ) ^ ((2 - s) / 2) * ModularForm.Λ two_pos f (2 - s) =
      ε * ((N : ℂ) ^ (s / 2) * ModularForm.Λ two_pos f s) := by
  have h := frickeCompletedL_two_sub_of_fricke f hf s
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ (toGamma1 f) (N.toPNat (NeZero.pos N)) two_pos,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ (toGamma1 f) (N.toPNat (NeZero.pos N)) two_pos,
    show ((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) = N from rfl, Λ_toGamma1] at h
  exact h

end Untwisted

/-! ## Atkin–Li matrix identity for general level `N`, weight `2`, sign `ε` -/

/-- **General Atkin–Li matrix identity**: if `f ∈ S₂(Γ₀(N))` satisfies
`f(−1/(Nz)) = −ε N z² f(z)` and `r ∣ N u v + 1`, then
`f(u/r − 1/(N r² z)) = −ε N r² z² f(v/r + z)`. -/
theorem translate_fricke {N r L : ℕ} [NeZero N] [NeZero r] [NeZero L]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    (hL : L = N * r ^ 2) {u v : ℤ} (huv : (r : ℤ) ∣ (N : ℤ) * u * v + 1) (z : ℍ) :
    f (((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
      -ε * (N : ℂ) * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * f (((v : ℝ) / r) +ᵥ z) := by
  obtain ⟨a, ha⟩ := huv
  set y : ℍ := ((v : ℝ) / r) +ᵥ z with hy
  let γ : SL(2, ℤ) := ⟨!![a, u; (N : ℤ) * v, r], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul]
  have hmem : mapGL ℝ γ ∈ (Gamma0 N).map (mapGL ℝ) := Subgroup.mem_map_of_mem _ hγ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hy0 : (y : ℂ) ≠ 0 := ne_zero y
  have hyc : (y : ℂ) = v / r + z := by rw [hy, coe_vadd]; push_cast; ring
  have hvz : (v : ℂ) + (r : ℂ) * z ≠ 0 := by
    have : (v : ℂ) + (r : ℂ) * z = (r : ℂ) * y := by rw [hyc]; field_simp [hr]
    rw [this]
    exact mul_ne_zero hr hy0
  have e : ∀ i j, ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((!![a, u; (N : ℤ) * v, (r : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j ↦ by
    rw [mapGL_coe_matrix]
    rfl
  have hden : denom (mapGL ℝ γ) ((frickeGL ℝ N • y : ℍ) : ℂ) = r * z / y := by
    rw [UpperHalfPlane.denom, e, e, coe_frickeGL_smul N y]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc]
    push_cast
    field_simp [hN, hr, hvz]
    ring
  have hpt : ((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z) = mapGL ℝ γ • (frickeGL ℝ N • y) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_frickeGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp),
      coe_frickeGL_smul, UpperHalfPlane.num, UpperHalfPlane.denom, e, e, e, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc, hL]
    push_cast
    have hden_ne : (N : ℂ) * (v : ℂ) * (-1 / ((N : ℂ) * ((v : ℂ) / (r : ℂ) + (z : ℂ)))) +
        (r : ℂ) ≠ 0 := by
      have htmp : (N : ℂ) * (v : ℂ) * (-1 / ((N : ℂ) * ((v : ℂ) / (r : ℂ) + (z : ℂ)))) +
          (r : ℂ) = (r : ℂ) * z / y := by
        rw [hyc]
        field_simp [hN, hr, hvz]
        ring
      rw [htmp]
      exact div_ne_zero (mul_ne_zero hr hz) hy0
    field_simp [hN, hr, hz, hvz, hden_ne]
    have haC : (N : ℂ) * (u : ℂ) * (v : ℂ) + 1 = (r : ℂ) * (a : ℂ) := by exact_mod_cast ha
    linear_combination (-(r : ℂ) * z) * haC
  rw [hpt, SlashInvariantForm.slash_action_eqn'' f hmem, hf, hden]
  field_simp [hy0]

/-! ## Involution `u ↦ −(N u)⁻¹` on `(ZMod r)ˣ` -/

section UnitsInvolution

variable {r : ℕ}

/-- The involution `u ↦ −(nU * u)⁻¹` of `(ZMod r)ˣ`. -/
def iota (nU u : (ZMod r)ˣ) : (ZMod r)ˣ := -(nU * u)⁻¹

theorem iota_iota (nU u : (ZMod r)ˣ) : iota nU (iota nU u) = u := by
  rw [iota, iota, mul_neg, inv_neg, neg_neg, mul_inv_rev, inv_inv, mul_comm nU u,
    mul_inv_cancel_right]

/-- `iota nU` as a permutation of `(ZMod r)ˣ`. -/
def iotaEquiv (nU : (ZMod r)ˣ) : Equiv.Perm (ZMod r)ˣ :=
  Function.Involutive.toPerm (iota nU) (iota_iota nU)

theorem unit_mul_iota_add_one (nU u : (ZMod r)ˣ) :
    (nU : ZMod r) * u * (iota nU u : ZMod r) + 1 = 0 := by
  have h : ((nU * u * iota nU u : (ZMod r)ˣ) : ZMod r) = -1 := by
    rw [iota, mul_neg, mul_inv_cancel, Units.val_neg, Units.val_one]
  push_cast at h
  rw [h, neg_add_cancel]

/-- For a quadratic character `χ`, `χ(−(N u)⁻¹) = χ(−N) χ(u)`. -/
theorem apply_iota_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    {nU : (ZMod r)ˣ} {N : ℕ} (hnU : (nU : ZMod r) = N) (u : (ZMod r)ˣ) :
    χ (iota nU u) = χ (-(N : ZMod r)) * χ u := by
  set x : (ZMod r)ˣ := -(nU * u) with hx
  have hxv : (x : ZMod r) = -(N : ZMod r) * u := by
    rw [hx, Units.val_neg, Units.val_mul, hnU]; ring
  have hinv : iota nU u = x⁻¹ := by rw [iota, hx, inv_neg]
  have h1 : χ (iota nU u) * χ x = 1 := by
    rw [hinv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 := apply_mul_self_of_isQuadratic hχ x
  have h3 : χ (iota nU u) = χ x := by
    calc χ (iota nU u) = χ (iota nU u) * (χ x * χ x) := by rw [h2, mul_one]
      _ = χ x := by rw [← mul_assoc, h1, one_mul]
  rw [h3, hxv, map_mul]

end UnitsInvolution

/-! ## The Birch sum and its Fricke transformation -/

section Birch

variable {N r : ℕ} [NeZero N] [NeZero r]

/-- **The Birch sum** `H_{f,ψ}(τ) = ∑_{a mod r} ψ(a) f(τ + a/r)`. -/
noncomputable def birch (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ r) (τ : ℍ) : ℂ :=
  ∑ a : ZMod r, ψ a * f (((a.val : ℝ) / r) +ᵥ τ)

/-- **Fricke transformation of the Birch sum**: for quadratic `ψ` modulo `r` coprime to `N`,
`H_{f,ψ}(−1/(N r² z)) = −ε N r² z² ψ(−N) H_{f,ψ}(z)`. -/
theorem birch_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) {L : ℕ} [NeZero L] (hL : L = N * r ^ 2) (z : ℍ) :
    birch f ψ (frickeGL ℝ L • z) =
      -ε * (N : ℂ) * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ (-(N : ZMod r)) * birch f ψ z := by
  set nU : (ZMod r)ˣ := ZMod.unitOfCoprime N hcop
  have hnU : (nU : ZMod r) = (N : ZMod r) := by simp [nU]
  unfold birch
  rw [sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ (frickeGL ℝ L • z))),
    sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ z))]
  have key : ∀ u : (ZMod r)ˣ,
      ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
        -ε * (N : ℂ) * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ (-(N : ZMod r)) *
          (ψ (iota nU u) * f ((((iota nU u : ZMod r).val : ℝ) / r) +ᵥ z)) := by
    intro u
    have hdvd : (r : ℤ) ∣
        (N : ℤ) * ((u : ZMod r).val : ℤ) * ((iota nU u : ZMod r).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hnU]
      exact unit_mul_iota_add_one nU u
    have h := translate_fricke f hf hL hdvd z
    simp only [Int.cast_natCast] at h
    rw [h, apply_iota_of_isQuadratic hψ hnU]
    have hsq : ψ (-(N : ZMod r)) * ψ (-(N : ZMod r)) = 1 := by
      have := apply_mul_self_of_isQuadratic hψ (-nU)
      rwa [Units.val_neg, hnU] at this
    linear_combination (ε * (N : ℂ) * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ u *
      f ((((iota nU u : ZMod r).val : ℝ) / r) +ᵥ z)) * hsq
  have hsum : ∑ u : (ZMod r)ˣ,
        ψ (iota nU u) * f ((((iota nU u : ZMod r).val : ℝ) / r) +ᵥ z) =
      ∑ u : (ZMod r)ˣ, ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ z) :=
    Fintype.sum_equiv (iotaEquiv nU) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun u _ ↦ key u, ← Finset.mul_sum, hsum]

end Birch

/-! ## The twist `f ⊗ ψ` and its Atkin–Li functional equation -/

section Twist

variable (N : ℕ) [NeZero N] {r : ℕ} [NeZero r]

instance neZero_twistLevel : NeZero (N * r ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne r))⟩

/-- **The twist `f ⊗ ψ = ∑ ψ(n) a(n) qⁿ`** on `Γ₁(N r²)`, via Tau Ceti's `CuspForm.twist`. -/
noncomputable def twistCuspForm (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ r) :
    CuspForm ((Gamma1 (N * r ^ 2)).map (mapGL ℝ)) 2 :=
  CuspForm.twist (ψ : ZMod r → ℂ)
    (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _)
    (by rw [sq]; exact dvd_mul_left _ _)
    (toGamma1 f)

omit [NeZero N] in
@[simp]
theorem qExpansion_twistCuspForm_coeff (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ r) (m : ℕ) :
    (qExpansion 1 (twistCuspForm N f ψ)).coeff m =
      ψ m * (qExpansion 1 f).coeff m := by
  rw [twistCuspForm, CuspForm.qExpansion_twist_coeff]
  rfl

omit [NeZero N] in
/-- For primitive quadratic `ψ`, the twist is a Gauss-sum multiple of the Birch sum:
`(f ⊗ ψ)(τ) = r⁻¹ g(ψ) ψ(−1) H_{f,ψ}(τ)`. -/
theorem twistCuspForm_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic) (τ : ℍ) :
    twistCuspForm N f ψ τ =
      (r : ℂ)⁻¹ * _root_.gaussSum ψ ZMod.stdAddChar * ψ (-1) * birch f ψ τ := by
  rw [twistCuspForm, CuspForm.twist_apply, birch, Finset.mul_sum, Finset.mul_sum, coe_toGamma1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hψ.inv, neg_eq_neg_one_mul, map_mul]
  ring

/-- Pointwise Fricke transformation of `f ⊗ ψ`. -/
theorem twistCuspForm_fricke_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) (z : ℍ) :
    twistCuspForm N f ψ (frickeGL ℝ (N * r ^ 2) • z) =
      -(ε * ψ (-(N : ZMod r))) * ((N * r ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 *
        twistCuspForm N f ψ z := by
  rw [twistCuspForm_apply N f hprim hψ, twistCuspForm_apply N f hprim hψ,
    birch_fricke f hf hψ hcop rfl]
  push_cast
  ring

/-- **Atkin–Li Fricke eigenvalue of `f ⊗ ψ`**:
`W_{N r²}(f ⊗ ψ) = −(ε · ψ(−N)) • (f ⊗ ψ)`. -/
theorem normalizedFricke_twistCuspForm (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) :
    normalizedFrickeOperatorCusp 2 (twistCuspForm N f ψ) =
      (-(ε * ψ (-(N : ZMod r)))) • twistCuspForm N f ψ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ (N * r ^ 2)).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ (N * r ^ 2)) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ (N * r ^ 2)) z = ((N * r ^ 2 : ℕ) : ℂ) * z := by
    simp [denom]
  have hnorm : atkinLehnerNormalizer (N * r ^ 2) 2 = 1 := by
    simp [atkinLehnerNormalizer_def]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hnorm, one_smul, FunLike.coe_smul, Pi.smul_apply, ModularForm.slash_apply,
    twistCuspForm_fricke_apply N f hf hprim hψ hcop, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg (N * r ^ 2))]
  push_cast
  field_simp [hN0, hr0, hz]

/-- **Atkin–Li functional equation (`frickeCompletedL`)**:
`Λ_{N r²}(2 − s, f ⊗ ψ) = (ε · ψ(−N)) · Λ_{N r²}(s, f ⊗ ψ)`. -/
theorem twistCuspForm_frickeCompletedL_eq (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) (s : ℂ) :
    CuspForm.frickeCompletedL (twistCuspForm N f ψ) ((N * r ^ 2).toPNat (NeZero.pos _)) (2 - s) =
      (ε * ψ (-(N : ZMod r))) *
        CuspForm.frickeCompletedL (twistCuspForm N f ψ) ((N * r ^ 2).toPNat (NeZero.pos _)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (twistCuspForm N f ψ) (normalizedFricke_twistCuspForm N f hf hprim hψ hcop) s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num, I_zpow_two] at h
  rw [h]
  ring

/-- **Atkin–Li functional equation (Mathlib's `ModularForm.Λ`)**:
`Λ(2 − s, f ⊗ ψ) = (ε · ψ(−N)) · (N r²)^{s − 1} · Λ(s, f ⊗ ψ)`. -/
theorem twistCuspForm_Λ_eq (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) (s : ℂ) :
    ModularForm.Λ two_pos (twistCuspForm N f ψ) (2 - s) =
      (ε * ψ (-(N : ZMod r))) * ((N * r ^ 2 : ℕ) : ℂ) ^ (s - 1) *
        ModularForm.Λ two_pos (twistCuspForm N f ψ) s := by
  have h := CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (twistCuspForm N f ψ) two_pos (normalizedFricke_twistCuspForm N f hf hprim hψ hcop) s
  rw [show ((2 : ℤ) : ℂ) = 2 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num, I_zpow_two] at h
  rw [h]
  ring

/-- **Atkin–Li symmetric completed functional equation**:
`(N r²)^{(2 − s)/2} · Λ(2 − s, f ⊗ ψ) = (ε · ψ(−N)) · (N r²)^{s/2} · Λ(s, f ⊗ ψ)`. -/
theorem twistCuspForm_cpow_mul_Λ_eq (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {ε : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) (s : ℂ) :
    ((N * r ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * ModularForm.Λ two_pos (twistCuspForm N f ψ) (2 - s) =
      (ε * ψ (-(N : ZMod r))) *
        (((N * r ^ 2 : ℕ) : ℂ) ^ (s / 2) * ModularForm.Λ two_pos (twistCuspForm N f ψ) s) := by
  have h := twistCuspForm_frickeCompletedL_eq N f hf hprim hψ hcop s
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ (twistCuspForm N f ψ)
      ((N * r ^ 2).toPNat (NeZero.pos _)) two_pos,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ (twistCuspForm N f ψ)
      ((N * r ^ 2).toPNat (NeZero.pos _)) two_pos,
    show (((N * r ^ 2).toPNat (NeZero.pos _) : ℕ+) : ℕ) = N * r ^ 2 from rfl] at h
  exact h

/-- **Central vanishing from root number `−1`**: if `ε · ψ(−N) = −1`, then `L(f ⊗ ψ, 1) = 0`. -/
theorem twistCuspForm_L_one_eq_zero_of_sign_neg_one (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {ε : ℂ} (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -ε * (N : ℂ) * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hcop : Nat.Coprime N r) (hsign : ε * ψ (-(N : ZMod r)) = -1) :
    ModularForm.L two_pos (twistCuspForm N f ψ) 1 = 0 := by
  have hz := CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul (twistCuspForm N f ψ)
    two_pos (normalizedFricke_twistCuspForm N f hf hprim hψ hcop) (by
      rw [I_zpow_two]
      have : (-1 : ℂ) * -(ε * ψ (-(N : ZMod r))) = -1 := by rw [hsign]; ring
      rw [this]
      norm_num)
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at hz

end Twist

end TauTrack.GrossZagier.AtkinLiTwist
