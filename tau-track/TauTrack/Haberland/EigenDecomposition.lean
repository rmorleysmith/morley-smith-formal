module

public import TauTrack.Haberland.HeckeSelfAdjoint
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import Mathlib.Tactic

/-!
# The orthogonal decomposition of `H¹_par` into the planes of the eigenforms

For `w` even and positive and `k = w + 2`, let `f` run over TauCeti's basis of `S_k(SL(2, ℤ))` of
normalized Hecke eigenforms (`levelOneNewformBasis`). The plane of `f` in `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`
is the image of `ℂ f × ℂ f` under the Eichler–Shimura isomorphism (`eigenPlane`); `Tₙ` acts on it
by the eigenvalue `a_n(f)`. This file proves:

* `parabolicPairing_eigenPlane_eq_zero_of_ne`: planes of eigenforms with different eigenvalues at a
  prime are orthogonal for the pairing (from the self-adjointness of `Tₚ`,
  `parabolicPairing_heckeParabolic_prime`);
* `exists_prime_coeff_ne`: two distinct newforms of level one differ at some prime (TauCeti's
  strong multiplicity one, `Newform.eq_of_forall_prime_eigenvalue_eq`), so the planes of distinct
  basis vectors are orthogonal (`parabolicPairing_eigenPlane_basis`);
* `iSup_eigenPlane_basis`: the planes span `H¹_par`;
* `parabolicPairing_eigenPlane_nondegenerate`: the pairing restricted to each plane is
  nondegenerate;
* `isSubstructure_eigenPlane_basis`: each plane is a sub-Hodge structure, because the level-one
  eigenforms have real coefficients (`conjForm_levelOneNewformBasis`, from TauCeti's
  `Newform.conj_eq_self_of_χ_eq_one`).

So `H¹_par` is the orthogonal sum of the rank-two planes of the eigenforms, and the polarization
restricts to each: the Hodge realisations of the motives of the eigenforms of level one.

Part of S31(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open HeckeRing.GL2 TauCeti TauTrack.Cohomology
open scoped MatrixGroups ModularForm

namespace TauTrack.Haberland

variable {w : ℕ}

/-- **Planes of eigenforms with different eigenvalues at a prime are orthogonal.** -/
theorem parabolicPairing_eigenPlane_eq_zero_of_ne (hw : Even w) (hw0 : w ≠ 0) {p : ℕ} [NeZero p]
    (hp : p.Prime) {f g : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)} {a b : ℂ}
    (hf : heckeTCuspLevelOne ((w + 2 : ℕ) : ℤ) p f = a • f)
    (hg : heckeTCuspLevelOne ((w + 2 : ℕ) : ℤ) p g = b • g) (hab : a ≠ b)
    {x y : PeriodSpace ℂ w ⧸ eisensteinLine hw} (hx : x ∈ eigenPlane hw hw0 f)
    (hy : y ∈ eigenPlane hw hw0 g) : parabolicPairing hw x y = 0 := by
  have h := parabolicPairing_heckeParabolic_prime hw hw0 hp x y
  rw [heckeParabolic_eigenPlane hw hw0 p hf hx, heckeParabolic_eigenPlane hw hw0 p hg hy,
    map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' : (a - b) * parabolicPairing hw x y = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)

/-- **Two distinct newforms of level one differ at some prime.** -/
theorem exists_prime_coeff_ne {k : ℤ} {f g : Newform 1 k} (h : f ≠ g) :
    ∃ p : ℕ, p.Prime ∧
      (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p ≠
        (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff p := by
  by_contra hcon
  push Not at hcon
  apply h
  refine Newform.eq_of_forall_prime_eigenvalue_eq (Subsingleton.elim f.χ g.χ) fun p hp hp1 ↦ ?_
  rw [← f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨p, hp.pos⟩ hp1,
    ← g.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue g.isNorm ⟨p, hp.pos⟩ hp1]
  exact hcon p hp

/-- **The planes of distinct basis eigenforms are orthogonal.** -/
theorem parabolicPairing_eigenPlane_basis (hw : Even w) (hw0 : w ≠ 0)
    {f g : Newform 1 ((w + 2 : ℕ) : ℤ)} (hfg : f ≠ g)
    {x y : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ eigenPlane hw hw0 (levelOneNewformBasis _ f))
    (hy : y ∈ eigenPlane hw hw0 (levelOneNewformBasis _ g)) : parabolicPairing hw x y = 0 := by
  obtain ⟨p, hp, hne⟩ := exists_prime_coeff_ne hfg
  have : NeZero p := ⟨hp.ne_zero⟩
  exact parabolicPairing_eigenPlane_eq_zero_of_ne hw hw0 hp
    (heckeTCuspLevelOne_levelOneNewformBasis _ p f)
    (heckeTCuspLevelOne_levelOneNewformBasis _ p g) hne hx hy

/-- **The planes of the basis eigenforms span `H¹_par`.** -/
theorem iSup_eigenPlane_basis (hw : Even w) (hw0 : w ≠ 0) :
    ⨆ f : Newform 1 ((w + 2 : ℕ) : ℤ), eigenPlane hw hw0 (levelOneNewformBasis _ f) = ⊤ := by
  set B := levelOneNewformBasis ((w + 2 : ℕ) : ℤ)
  set V := ⨆ f : Newform 1 ((w + 2 : ℕ) : ℤ), eigenPlane hw hw0 (B f)
  have hinl : ⊤ ≤ V.comap ((eichlerShimuraPeriod hw hw0).toLinearMap ∘ₗ
      LinearMap.inl ℂ (CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) (CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ))) := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Submodule.mem_iSup_of_mem f ⟨(1, 0), by simp [planeMap_apply]⟩
  have hinr : ⊤ ≤ V.comap ((eichlerShimuraPeriod hw hw0).toLinearMap ∘ₗ
      LinearMap.inr ℂ (CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) (CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ))) := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Submodule.mem_iSup_of_mem f ⟨(0, 1), by simp [planeMap_apply]⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨u, v⟩, rfl⟩ := (eichlerShimuraPeriod hw hw0).surjective z
  have h : eichlerShimuraPeriod hw hw0 (u, v) =
      eichlerShimuraPeriod hw hw0 (u, 0) + eichlerShimuraPeriod hw hw0 (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h]
  exact V.add_mem (hinl Submodule.mem_top) (hinr Submodule.mem_top)

/-- **The pairing restricted to each plane is nondegenerate.** -/
theorem parabolicPairing_eigenPlane_nondegenerate (hw : Even w) (hw0 : w ≠ 0)
    (f : Newform 1 ((w + 2 : ℕ) : ℤ)) {x : PeriodSpace ℂ w ⧸ eisensteinLine hw}
    (hx : x ∈ eigenPlane hw hw0 (levelOneNewformBasis _ f))
    (h : ∀ y ∈ eigenPlane hw hw0 (levelOneNewformBasis _ f), parabolicPairing hw x y = 0) :
    x = 0 := by
  refine parabolicPairing_separatingLeft hw hw0 x fun y ↦ ?_
  have hy : y ∈ ⨆ g : Newform 1 ((w + 2 : ℕ) : ℤ),
      eigenPlane hw hw0 (levelOneNewformBasis _ g) := by
    rw [iSup_eigenPlane_basis hw hw0]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem g y hy =>
    by_cases hfg : f = g
    · subst hfg
      exact h y hy
    · exact parabolicPairing_eigenPlane_basis hw hw0 hfg hx hy
  | zero => exact map_zero _
  | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

/-! ## Each plane is a sub-Hodge structure -/

/-- **The level-one eigenforms have real coefficients**: `f^c = f` (TauCeti's
`Newform.conj_eq_self_of_χ_eq_one`: the nebentypus is trivial). -/
theorem conjForm_levelOneNewformBasis {k : ℤ} (f : Newform 1 k) :
    conjForm (levelOneNewformBasis k f) = levelOneNewformBasis k f := by
  apply CuspForm.qExpansion_injective one_pos one_mem_strictPeriods_SL
  change UpperHalfPlane.qExpansion 1 ⇑(conjForm (levelOneNewformBasis k f)) =
    UpperHalfPlane.qExpansion 1 ⇑(levelOneNewformBasis k f)
  rw [CuspForm.qExpansion_conj one_pos one_mem_strictPeriods_SL, coe_levelOneNewformBasis_apply,
    ← Newform.qExpansion_conj, Newform.conj_eq_self_of_χ_eq_one f (Subsingleton.elim _ _)]

/-- **Each eigen-plane is a sub-Hodge structure** of the Hodge structure on `H¹_par`. -/
theorem isSubstructure_eigenPlane_basis (hw : Even w) (hw0 : w ≠ 0)
    (f : Newform 1 ((w + 2 : ℕ) : ℤ)) :
    (parabolicHodgeStructure hw hw0).IsSubstructure
      (eigenPlane hw hw0 (levelOneNewformBasis _ f)) :=
  isSubstructure_eigenPlane hw hw0 (conjForm_levelOneNewformBasis f)

end TauTrack.Haberland
