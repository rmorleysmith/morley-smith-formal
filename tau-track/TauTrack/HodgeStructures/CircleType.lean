module

public import TauCeti.Geometry.Hodge.DeligneTorus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Fixed by the circle is the same as type `(k, k)`

S47 and S48 call a class a Hodge class when the Deligne circle `h(θ) = cos θ + sin θ·J` fixes it. The classical
definition is: of type `(k, k)` in the Hodge decomposition. On TauCeti's abstract Hodge structures the two agree.

`hs` is a pure Hodge structure of weight `2k` on a complex vector space `W` (TauCeti's `HodgeStructureOn`), with
pieces `H^{p, 2k−p} = hs.piece p`. The real points `S(ℝ) = ℂˣ` of the Deligne torus act on `W` (`hs.deligneAction`): `z`
acts on `H^{p, 2k−p}` by `z^{−p}·z̄^{p−2k}`. The circle is `{z : z·z̄ = 1}`.

* `circleUnit m`: the point `e^{iπ/m}` of the circle; `circleUnit_mul_star`, `circleUnit_zpow`: it lies on the circle,
  and its `m`-th power is `−1`.
* `deligneAction_circle_of_mem`: a point of the circle acts on `H^{p, 2k−p}` by `z^{2(k−p)}`.
* `mem_piece_iff_circle_fixed`: **`x ∈ H^{k,k}` iff every point of the circle fixes `x`.**

S48 stage 13(b) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open TauCeti.DeligneTorus TauCeti.Hodge
open scoped Real

namespace TauTrack.HodgeStructures

/-- The point `e^{iπ/m}` of the unit circle, as a unit of `ℂ`. -/
noncomputable def circleUnit (m : ℤ) : ℂˣ :=
  Units.mk0 (Complex.exp (π * Complex.I / m)) (Complex.exp_ne_zero _)

theorem circleUnit_mul_star (m : ℤ) : circleUnit m * star (circleUnit m) = 1 := by
  apply Units.ext
  simp only [circleUnit, Units.val_mul, Units.val_mk0, Units.coe_star, Complex.star_def, Units.val_one]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : (π : ℂ) * Complex.I / m + (starRingEnd ℂ) (π * Complex.I / m) = 0 := by
    simp
    ring
  rw [h, Complex.exp_zero]

theorem circleUnit_zpow {m : ℤ} (hm : m ≠ 0) : ((circleUnit m ^ m : ℂˣ) : ℂ) = -1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [Units.val_zpow_eq_zpow_val, circleUnit, Units.val_mk0, ← Complex.exp_intCast_mul]
  rw [show (m : ℂ) * (π * Complex.I / m) = π * Complex.I by field_simp]
  exact Complex.exp_pi_mul_I

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {k : ℤ}

/-- A point of the circle acts on `H^{p, 2k−p}` by `z^{2(k−p)}`. -/
theorem deligneAction_circle_of_mem (hs : HodgeStructureOn W ω (2 * k)) {z : ℂˣ} (hz : z * star z = 1)
    {p : ℤ} {x : W} (hx : x ∈ hs.piece p) :
    hs.deligneAction (realPointsMulEquiv.symm z) x = ((z ^ (2 * (k - p)) : ℂˣ) : ℂ) • x := by
  rw [hs.deligneAction_realPointsMulEquiv_symm_apply_of_mem z hx]
  have hstar : star z = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  congr 2
  rw [hstar, inv_zpow', ← zpow_add]
  congr 1
  ring

/-- **Fixed by the circle is the same as type `(k, k)`**: in a pure Hodge structure of weight `2k`, a vector lies
in `H^{k,k}` iff every point of the circle `z·z̄ = 1` of the Deligne torus fixes it. -/
theorem mem_piece_iff_circle_fixed (hs : HodgeStructureOn W ω (2 * k)) {x : W} :
    x ∈ hs.piece k ↔
      ∀ z : ℂˣ, z * star z = 1 → hs.deligneAction (realPointsMulEquiv.symm z) x = x := by
  constructor
  · intro hx z hz
    rw [deligneAction_circle_of_mem hs hz hx, sub_self, mul_zero, zpow_zero, Units.val_one, one_smul]
  · intro h
    have hproj (q : ℤ) (hq : q ≠ k) : hs.proj q x = 0 := by
      have hm : 2 * (k - q) ≠ 0 := by
        intro h0
        apply hq
        omega
      have hz := circleUnit_mul_star (2 * (k - q))
      have hq' := congrArg (hs.proj q) (h (circleUnit (2 * (k - q))) hz)
      have hact : hs.proj q (hs.deligneAction (realPointsMulEquiv.symm (circleUnit (2 * (k - q)))) x) =
          ((circleUnit (2 * (k - q)) ^ (2 * (k - q)) : ℂˣ) : ℂ) • hs.proj q x := by
        have hmem := hs.proj_mem q x
        have hstar : star (circleUnit (2 * (k - q))) = (circleUnit (2 * (k - q)))⁻¹ :=
          eq_inv_of_mul_eq_one_right hz
        rw [HodgeStructureOn.deligneAction_apply, HodgeStructureOn.complexDeligneAction_apply,
          HodgeStructureOn.proj_pieceSMul, characterGroup_apply, complexSplitting_real,
          MulEquiv.apply_symm_apply]
        congr 2
        rw [hstar, inv_zpow', ← zpow_add]
        congr 1
        ring
      rw [hact, circleUnit_zpow hm] at hq'
      have h2 : (2 : ℂ) • hs.proj q x = 0 := by
        have := sub_eq_zero.2 hq'
        rw [neg_one_smul] at this
        rw [two_smul]
        simpa [neg_add_eq_zero, sub_eq_add_neg] using congrArg Neg.neg this
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    refine hs.mem_of_proj_mem fun q => ?_
    by_cases hq : q = k
    · subst hq
      exact hs.proj_mem q x
    · rw [hproj q hq]
      exact zero_mem _

end TauTrack.HodgeStructures
