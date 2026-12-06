module

public import TauTrack.Siegel.SiegelPhiTheta
import Mathlib.Tactic

/-!
# The tower of degrees: the inverse limit of Siegel's Φ, the theta cone, and the genus of birth

Siegel's operator `Φ : M_k^{(n+1)} → M_k^{(n)}` (`SiegelPhiN*.lean`) makes the spaces of Siegel modular forms of a
fixed weight an inverse system `⋯ → M_k^{(m+1)} →Φ M_k^{(m)} → ⋯ → M_k^{(0)}`. To index it by `ℕ` without transporting
forms along `Fin (m + 1) ≃ Fin m ⊕ Fin 1`, the degrees are realised by the type family `tower`, with
`tower (m + 1) = tower m ⊕ Fin 1` by definition, so that `Φ` applies to degree `m + 1` directly.

* `towerLimit k`: **the inverse limit**, the submodule of families `(F_m)_m` with `Φ F_{m+1} = F_m`; `towerLimit.proj`,
  `towerLimit.lift` and `towerLimit.proj_lift`, `towerLimit.lift_unique`: its universal property (a compatible family
  of linear maps factors uniquely through it).
* `thetaLimit`: **the theta cone**: an even unimodular lattice of rank `2w` gives one element of `towerLimit w`,
  `(Θ_L^{(m)})_m`, because `ΦΘ_L^{(m+1)} = Θ_L^{(m)}` (`phi_thetaModularForm`). With `siegelTheta_orthSum`
  (`Θ_{L⊕M} = Θ_LΘ_M` in every degree) the theta maps are multiplicative degree by degree.
* `ker_phiₗ`: **`0 → S_k^{(n+1)} → M_k^{(n+1)} →Φ M_k^{(n)}` is exact**: the kernel of `Φ` is the cusp forms.
* The **genus of birth** of two lattices of the same rank: `phi_thetaDiff` (`Φ(Θ_A − Θ_B) = Θ_A − Θ_B` one degree
  down), `isCusp_thetaDiff_iff` (**the difference in degree `n + 1` is a cusp form iff the theta series agree in
  degree `n`**), `theta_eq_of_theta_eq_succ` and `thetaLimit_eq_of_le` (agreement passes down the tower: the degrees
  of agreement form an initial segment), `isCusp_thetaLimit_sub_succ` (at the first degree of difference, the
  difference is a non-zero cusp form). For `(E₈ ⊕ E₈, D₁₆⁺)` that degree is 4 (S46 stage 3).

S46 stage 8 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Module

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-! ## The tower -/

/-- The index type of degree `m`, with degree `m + 1` literally degree `m` plus one coordinate. -/
abbrev tower : ℕ → Type
  | 0 => Fin 0
  | m + 1 => tower m ⊕ Fin 1

instance instFintypeTower : (m : ℕ) → Fintype (tower m)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | m + 1 => letI := instFintypeTower m; inferInstanceAs (Fintype (tower m ⊕ Fin 1))

instance instDecidableEqTower : (m : ℕ) → DecidableEq (tower m)
  | 0 => inferInstanceAs (DecidableEq (Fin 0))
  | m + 1 => letI := instDecidableEqTower m; inferInstanceAs (DecidableEq (tower m ⊕ Fin 1))

/-! ## The inverse limit of Φ -/

/-- **The inverse limit of the tower** `⋯ → M_k^{(m+1)} →Φ M_k^{(m)} → ⋯`: families of forms, one in each degree, with
`Φ` carrying each to the one below. -/
def towerLimit (k : ℤ) : Submodule ℂ (∀ m, SiegelModularForm (tower m) k) where
  carrier := {f | ∀ m, SiegelModularForm.phi (n := tower m) (f (m + 1)) = f m}
  zero_mem' := fun m => by
    simp only [Pi.zero_apply]
    exact SiegelModularForm.phi_zero
  add_mem' := fun {f g} hf hg m => by
    simp only [Pi.add_apply]
    rw [SiegelModularForm.phi_add, hf m, hg m]
  smul_mem' := fun c f hf m => by
    simp only [Pi.smul_apply]
    rw [SiegelModularForm.phi_smul, hf m]

namespace towerLimit

variable {k : ℤ}

/-- The projection to degree `m`. -/
noncomputable def proj (k : ℤ) (m : ℕ) : towerLimit k →ₗ[ℂ] SiegelModularForm (tower m) k :=
  (LinearMap.proj m).comp (towerLimit k).subtype

theorem phi_proj (f : towerLimit k) (m : ℕ) :
    SiegelModularForm.phi (n := tower m) (proj k (m + 1) f) = proj k m f :=
  f.2 m

/-- **The universal property**: a family of linear maps `V → M_k^{(m)}` compatible with `Φ` factors through the
inverse limit. -/
noncomputable def lift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : ∀ m, V →ₗ[ℂ] SiegelModularForm (tower m) k)
    (hg : ∀ m v, SiegelModularForm.phi (n := tower m) (g (m + 1) v) = g m v) : V →ₗ[ℂ] towerLimit k where
  toFun v := ⟨fun m => g m v, fun m => hg m v⟩
  map_add' v w := by
    ext m : 2
    simp
  map_smul' c v := by
    ext m : 2
    simp

theorem proj_lift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : ∀ m, V →ₗ[ℂ] SiegelModularForm (tower m) k)
    (hg : ∀ m v, SiegelModularForm.phi (n := tower m) (g (m + 1) v) = g m v) (m : ℕ) :
    (proj k m).comp (lift g hg) = g m := by
  ext v
  rfl

theorem lift_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : ∀ m, V →ₗ[ℂ] SiegelModularForm (tower m) k)
    (hg : ∀ m v, SiegelModularForm.phi (n := tower m) (g (m + 1) v) = g m v) (u : V →ₗ[ℂ] towerLimit k)
    (hu : ∀ m, (proj k m).comp u = g m) : u = lift g hg :=
  LinearMap.ext fun v => Subtype.ext (funext fun m =>
    congrArg (fun T : V →ₗ[ℂ] SiegelModularForm (tower m) k => T v) (hu m))

end towerLimit

/-! ## The exact sequence -/

/-- **`0 → S_k^{(n+1)} → M_k^{(n+1)} →Φ M_k^{(n)}` is exact**: the kernel of `Φ` is the space of cusp forms. -/
theorem ker_phiₗ (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) :
    LinearMap.ker (SiegelModularForm.phiₗ n k) = cuspSubmodule (n ⊕ Fin 1) k := by
  ext F
  rw [LinearMap.mem_ker, mem_cuspSubmodule, ← SiegelModularForm.phi_eq_zero_iff_isCusp']
  rfl

/-! ## The theta cone and the genus of birth -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {L' : Submodule ℤ E'} [DiscreteTopology L'] [IsZLattice ℝ L'] {w : ℕ}

/-- **The theta cone**: an even unimodular lattice of rank `2w` is one element `(Θ_L^{(m)})_m` of the inverse limit. -/
noncomputable def thetaLimit (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * w) :
    towerLimit (w : ℤ) :=
  ⟨fun m => thetaModularForm (n := tower m) hL hU hk, fun _ => phi_thetaModularForm hL hU hk⟩

theorem thetaLimit_apply (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * w)
    (m : ℕ) : (thetaLimit hL hU hk).1 m = thetaModularForm (n := tower m) hL hU hk := rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`Φ(Θ_A − Θ_B) = Θ_A − Θ_B` one degree down.** -/
theorem phi_thetaDiff (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * w)
    (hL' : ZLattice.IsEven L') (hU' : ZLattice.IsUnimodular L') (hk' : finrank ℝ E' = 2 * w) :
    (thetaModularForm (n := n ⊕ Fin 1) hL hU hk - thetaModularForm (n := n ⊕ Fin 1) hL' hU' hk').phi =
      thetaModularForm (n := n) hL hU hk - thetaModularForm (n := n) hL' hU' hk' := by
  have h := (SiegelModularForm.phiₗ n (w : ℤ)).map_sub (thetaModularForm (n := n ⊕ Fin 1) hL hU hk)
    (thetaModularForm (n := n ⊕ Fin 1) hL' hU' hk')
  change (SiegelModularForm.phiₗ n (w : ℤ)) _ = _
  rw [h]
  change (thetaModularForm (n := n ⊕ Fin 1) hL hU hk).phi - (thetaModularForm (n := n ⊕ Fin 1) hL' hU' hk').phi = _
  rw [phi_thetaModularForm, phi_thetaModularForm]

/-- **The genus of birth**: the difference of two theta series in degree `n + 1` is a cusp form iff they agree in
degree `n`. -/
theorem isCusp_thetaDiff_iff (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * w)
    (hL' : ZLattice.IsEven L') (hU' : ZLattice.IsUnimodular L') (hk' : finrank ℝ E' = 2 * w) :
    (thetaModularForm (n := n ⊕ Fin 1) hL hU hk - thetaModularForm (n := n ⊕ Fin 1) hL' hU' hk').IsCusp ↔
      thetaModularForm (n := n) hL hU hk = thetaModularForm (n := n) hL' hU' hk' := by
  rw [← SiegelModularForm.phi_eq_zero_iff_isCusp', phi_thetaDiff, sub_eq_zero]

/-- **Agreement passes down the tower.** -/
theorem theta_eq_of_theta_eq_succ (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * w) (hL' : ZLattice.IsEven L') (hU' : ZLattice.IsUnimodular L')
    (hk' : finrank ℝ E' = 2 * w)
    (h : thetaModularForm (n := n ⊕ Fin 1) hL hU hk = thetaModularForm (n := n ⊕ Fin 1) hL' hU' hk') :
    thetaModularForm (n := n) hL hU hk = thetaModularForm (n := n) hL' hU' hk' := by
  have := congrArg SiegelModularForm.phi h
  rwa [phi_thetaModularForm, phi_thetaModularForm] at this

/-- **The degrees of agreement form an initial segment of the tower.** -/
theorem thetaLimit_eq_of_le (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * w)
    (hL' : ZLattice.IsEven L') (hU' : ZLattice.IsUnimodular L') (hk' : finrank ℝ E' = 2 * w) {m m' : ℕ}
    (hm : m ≤ m') (h : (thetaLimit hL hU hk).1 m' = (thetaLimit hL' hU' hk').1 m') :
    (thetaLimit hL hU hk).1 m = (thetaLimit hL' hU' hk').1 m := by
  induction hm with
  | refl => exact h
  | @step m' hle ih =>
    exact ih (theta_eq_of_theta_eq_succ (n := tower m') hL hU hk hL' hU' hk' h)

/-- **At the first degree of difference the difference is a cusp form**: if the theta series agree in degree `m`, their
difference in degree `m + 1` lies in `ker Φ`. -/
theorem isCusp_thetaLimit_sub_succ (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * w) (hL' : ZLattice.IsEven L') (hU' : ZLattice.IsUnimodular L')
    (hk' : finrank ℝ E' = 2 * w) {m : ℕ} (h : (thetaLimit hL hU hk).1 m = (thetaLimit hL' hU' hk').1 m) :
    ((thetaLimit hL hU hk).1 (m + 1) - (thetaLimit hL' hU' hk').1 (m + 1)).IsCusp :=
  (isCusp_thetaDiff_iff (n := tower m) hL hU hk hL' hU' hk').2 h

end TauTrack.Siegel
