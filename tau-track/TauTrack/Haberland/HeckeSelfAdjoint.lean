module

public import TauTrack.Haberland.Polarization
public import TauCeti.NumberTheory.ModularForms.Petersson.Normal
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import Mathlib.Tactic

/-!
# The Hecke operators are self-adjoint for the polarization

## Level one

TauCeti proves the Petersson adjoint formula `⟪Tₚ f, g⟫ = ⟪f, χ(p)⁻¹ Tₚ g⟫` on `S_k(Γ₁(N), χ)`
for primes `p ∤ N` (`isAdjointPair_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0`). At `N = 1`
the character is trivial, the coset pairing is the integral over `𝒟`
(`peterssonInnerCosets_gamma1_one`), and the level-one Hecke operator is the `Γ₁(1)` one
(TauCeti's `heckeTCuspLevelOne_cuspFormGamma1OneEquiv`), so

**`⟨Tₚ f, g⟩ = ⟨f, Tₚ g⟩`** on `S_k(SL(2, ℤ))`   (`peterssonInner_heckeTCuspLevelOne_prime`).

## The pairing on `H¹_par`

Haberland's formula in the form `{r_f, r̄_g} = −6 (2i)^{w+1} ⟨g, f⟩` (`bracket_conj_eq`), the
isotropy of `H^{k−1,0}` and of its conjugate, and the level-one adjointness above give, for every
even `w > 0` and every prime `p`,

**`{Tₚ x, y} = {x, Tₚ y}`** on `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`
(`parabolicPairing_heckeParabolic_prime`).

This is Paşol–Popa, arXiv 1207.5766, Theorem 1, at primes.

Part of S31(b) in `docs/ROADMAP.md`.
-/

@[expose] public section

open CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2 TauCeti TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.Haberland

variable {k : ℤ}

instance subsingleton_quotient_gamma1_one :
    Subsingleton (SL(2, ℤ) ⧸ (Gamma1 1).withCenter) :=
  ⟨fun a b ↦ by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    rw [QuotientGroup.eq]
    refine Subgroup.le_withCenter _ ?_
    rw [Gamma1_mem]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- At level one the coset Petersson pairing is the integral over `𝒟`. -/
theorem peterssonInnerCosets_gamma1_one (f g : CuspForm 𝒮ℒ k) :
    ((cuspFormGamma1OneEquiv k).symm f).peterssonInnerCosets ((cuspFormGamma1OneEquiv k).symm g) =
      UpperHalfPlane.peterssonInner k ModularGroup.fd f g := by
  rw [_root_.CuspForm.peterssonInnerCosets_def,
    Fintype.sum_subsingleton _ (QuotientGroup.mk 1)]
  simp only [_root_.CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply]
  have hf := slash_SL_eq f (Quotient.out (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ (Gamma1 1).withCenter))⁻¹
  have hg := slash_SL_eq g (Quotient.out (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ (Gamma1 1).withCenter))⁻¹
  exact congrArg₂ (UpperHalfPlane.peterssonInner k ModularGroup.fd) hf hg

/-- **The Hecke operators `Tₚ` are self-adjoint for the Petersson product at level one.** -/
theorem peterssonInner_heckeTCuspLevelOne_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    (f g : CuspForm 𝒮ℒ k) :
    UpperHalfPlane.peterssonInner k ModularGroup.fd (heckeTCuspLevelOne k p f) g =
      UpperHalfPlane.peterssonInner k ModularGroup.fd f (heckeTCuspLevelOne k p g) := by
  obtain ⟨F, rfl⟩ := (cuspFormGamma1OneEquiv k).surjective f
  obtain ⟨G, rfl⟩ := (cuspFormGamma1OneEquiv k).surjective g
  have h := isAdjointPair_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k (χ := 1) hp
    (Nat.coprime_one_right p) ⟨G, G.mem_cuspFormCharSpace_one_level_one⟩
    ⟨F, F.mem_cuspFormCharSpace_one_level_one⟩
  simp only [LinearMap.flip_apply, TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply,
    MonoidHom.one_apply, Units.val_one, inv_one, one_smul] at h
  rw [heckeTCuspLevelOne_cuspFormGamma1OneEquiv, heckeTCuspLevelOne_cuspFormGamma1OneEquiv,
    heckeTCompositeGamma0_prime 1 hp, ← peterssonInnerCosets_gamma1_one,
    ← peterssonInnerCosets_gamma1_one]
  simpa using h.symm

/-! ## The period pairing -/

variable {w : ℕ}

/-- Haberland's formula for any weight index `k = w + 2`. -/
theorem haberland_of_eq (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    6 * (-2 * Complex.I) ^ (w + 1) * UpperHalfPlane.peterssonInner k ModularGroup.fd g f =
      conj (bracket ℂ w (binaryConj w (periodPolynomial hk f)) (periodPolynomial hk g)) := by
  subst hk
  exact haberland hw f g

/-- **The mixed pairing**: `{r_f, r̄_g} = −6 (2i)^{w+1} ⟨g, f⟩`. -/
theorem bracket_conj_eq (hk : k = w + 2) (hw : Even w) (f g : CuspForm 𝒮ℒ k) :
    bracket ℂ w (periodPolynomial hk f) (binaryConj w (periodPolynomial hk g)) =
      -(6 * (2 * Complex.I) ^ (w + 1) * UpperHalfPlane.peterssonInner k ModularGroup.fd g f) := by
  have h := congrArg conj (haberland_of_eq hk hw g f)
  rw [Complex.conj_conj] at h
  rw [bracket_antisymm hw, ← h, map_mul, map_mul, map_pow, map_mul,
    UpperHalfPlane.peterssonInner_conj_symm]
  simp [map_ofNat]

theorem parabolicPairing_diag_conj (hw : Even w) (hw0 : w ≠ 0)
    (f g : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) :
    parabolicPairing hw (eichlerShimuraPeriod hw hw0 (f, f))
        ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (g, g))) =
      -(6 * (2 * Complex.I) ^ (w + 1) *
        UpperHalfPlane.peterssonInner ((w + 2 : ℕ) : ℤ) ModularGroup.fd g f) := by
  rw [parabolicConjugation_diag_mk, eichlerShimuraPeriod_diag, parabolicPairing_mk,
    periodPairing_apply]
  exact bracket_conj_eq (weight_eq w) hw f g

theorem eichlerShimuraPeriod_diag_mem (hw : Even w) (hw0 : w ≠ 0)
    (f : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ)) :
    eichlerShimuraPeriod hw hw0 (f, f) ∈ hodgeF hw hw0 :=
  ⟨_, ⟨f, rfl⟩, rfl⟩

/-- Every class is `[r_a] + conj [r_c]`. -/
theorem exists_eq_diag_add_conj (hw : Even w) (hw0 : w ≠ 0)
    (z : PeriodSpace ℂ w ⧸ eisensteinLine hw) :
    ∃ a c : CuspForm 𝒮ℒ ((w + 2 : ℕ) : ℤ), z = eichlerShimuraPeriod hw hw0 (a, a) +
      (parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (c, c)) := by
  have hmem : z ∈ hodgeF hw hw0 ⊔ hodgeFbar hw hw0 := by
    rw [(isCompl_hodgeF hw hw0).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hu
  rw [← conj_hodgeF] at hv
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hcv⟩ := hv
  exact ⟨a, c, by rw [← hcv]; rfl⟩

/-- **The Hecke operators `Tₚ` are self-adjoint for the pairing on `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`**,
for every even `w > 0` (Paşol–Popa, arXiv 1207.5766, Theorem 1, for primes). -/
theorem parabolicPairing_heckeParabolic_prime (hw : Even w) (hw0 : w ≠ 0) {p : ℕ} [NeZero p]
    (hp : p.Prime) (x y : PeriodSpace ℂ w ⧸ eisensteinLine hw) :
    parabolicPairing hw (heckeParabolic hw hw0 p x) y =
      parabolicPairing hw x (heckeParabolic hw hw0 p y) := by
  obtain ⟨a, c, rfl⟩ := exists_eq_diag_add_conj hw hw0 x
  obtain ⟨b, d, rfl⟩ := exists_eq_diag_add_conj hw hw0 y
  have hT : ∀ f, heckeParabolic hw hw0 p (eichlerShimuraPeriod hw hw0 (f, f)) =
      eichlerShimuraPeriod hw hw0 (heckeTCuspLevelOne ((w + 2 : ℕ) : ℤ) p f,
        heckeTCuspLevelOne ((w + 2 : ℕ) : ℤ) p f) := fun f ↦
    heckeParabolic_eichlerShimuraPeriod hw hw0 p f f
  have hmem := eichlerShimuraPeriod_diag_mem hw hw0
  have h0 : ∀ f g, parabolicPairing hw (eichlerShimuraPeriod hw hw0 (f, f))
      (eichlerShimuraPeriod hw hw0 (g, g)) = 0 := fun f g ↦
    parabolicPairing_hodgeF hw hw0 (hmem f) (hmem g)
  have h0' : ∀ f g, parabolicPairing hw
      ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (f, f)))
      ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (g, g))) = 0 := fun f g ↦
    parabolicPairing_conj_hodgeF hw hw0 (hmem f) (hmem g)
  have hm' : ∀ f g, parabolicPairing hw
      ((parabolicConjugation hw).toEquiv (eichlerShimuraPeriod hw hw0 (g, g)))
      (eichlerShimuraPeriod hw hw0 (f, f)) =
      6 * (2 * Complex.I) ^ (w + 1) *
        UpperHalfPlane.peterssonInner ((w + 2 : ℕ) : ℤ) ModularGroup.fd g f := fun f g ↦ by
    rw [parabolicPairing_antisymm hw, parabolicPairing_diag_conj, neg_neg]
  simp only [map_add, LinearMap.add_apply, heckeParabolic_conj, hT, h0, h0',
    parabolicPairing_diag_conj, hm', zero_add, add_zero]
  rw [peterssonInner_heckeTCuspLevelOne_prime hp d a, peterssonInner_heckeTCuspLevelOne_prime hp c b]

end TauTrack.Haberland
