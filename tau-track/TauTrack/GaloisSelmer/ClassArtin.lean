module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic

/-!
# The Artin map on ideal classes is Galois-equivariant (S74 §3g)

Let `L/F` be an abelian extension of number fields admitting the trivial modulus (unramified at
every place), with `F/ℚ` Galois. TauCeti's ray-class Artin map at the modulus `1`, read on the
class group, is a surjection `classArtin : Cl(F) → Gal(L/F)` whose value at a prime is an
arithmetic Frobenius there (`classArtin_mk0_isArithFrobAt`).

For `τ ∈ Gal(L/ℚ)` restricting to `σ` on `F`, the conjugate `τ a τ⁻¹` of an `F`-automorphism is
again `F`-linear (`conjAut`), and conjugation carries a Frobenius at `Q` to a Frobenius at `τ Q`
(`isArithFrobAt_conjAut`). Since `τ Q` lies over `σ 𝔭` and Frobenius elements are unique at
unramified primes,

  `Art([σ 𝔞]) = τ Art([𝔞]) τ⁻¹`    (`classArtin_mk0_smul`),

first for primes, then for all nonzero ideals by factorisation.

Consequence (`cocycle_eq_zero_of_classGroup_eigen`): a cocycle `z` of `Gal(L/ℚ)` with values in
`κ(χ)`, `χ` a character of `Gal(F/ℚ)`, is additive on `Gal(L/F)`, and `z ∘ Art` is a
`χ`-equivariant additive map `Cl(F) → κ`. If the `χ`-part of the class group is zero in this sense
(Herbrand, `Herbrand.lean`), `z` vanishes on `Gal(L/F)`. This is the class-field-theory step of
Herbrand's direction of the Herbrand–Ribet theorem, in cohomological form.
-/

@[expose] public section

open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped Pointwise nonZeroDivisors

namespace TauTrack.GaloisSelmer

section ClassArtin

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsAbelianGalois F L] (h : IsAdmissibleModulus F L (Modulus.one F))

/-- **The Artin map on ideal classes** `Cl(F) → Gal(L/F)` of an abelian extension admitting the
trivial modulus (for instance, unramified at every place): TauCeti's ray-class Artin map at the
modulus `1`, read on the class group through `oneEquivClassGroup`. -/
noncomputable def classArtin : ClassGroup (𝓞 F) →* Gal(L/F) :=
  (rayClassArtinMap (Modulus.one F) h).comp oneEquivClassGroup.symm.toMonoidHom

theorem classArtin_surjective : Function.Surjective (classArtin h) :=
  (rayClassArtinMap_surjective h).comp oneEquivClassGroup.symm.surjective

theorem classArtin_mk0_isArithFrobAt (I : (Ideal (𝓞 F))⁰) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver I.1] :
    IsArithFrobAt (𝓞 F) (classArtin h (ClassGroup.mk0 I)) Q := by
  set J := integralIdealsPrimeToOneEquiv.symm I
  have hJ : ClassGroup.mk0 I = oneEquivClassGroup (idealClass (Modulus.one F) J) := by
    rw [oneEquivClassGroup_idealClass, Equiv.apply_symm_apply]
  have : Q.LiesOver (J : Ideal (𝓞 F)) := by
    rw [integralIdealsPrimeToOneEquiv_symm_apply_coe]
    exact ‹Q.LiesOver I.1›
  simp only [classArtin, MonoidHom.coe_comp, Function.comp_apply, hJ]
  convert isArithFrobAt_rayClassArtinMap_idealClass h J Q
  exact oneEquivClassGroup.symm_apply_apply _

end ClassArtin

section Conj

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois ℚ F]

theorem restrictNormal_apply_restrictNormal_symm (τ : L ≃ₐ[ℚ] L) (x : F) :
    τ.restrictNormal F (τ.symm.restrictNormal F x) = x := by
  apply (algebraMap F L).injective
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes, AlgEquiv.apply_symm_apply]

variable (F) in
/-- **Conjugating an `F`-automorphism by a `ℚ`-automorphism** of `L`, for `F/ℚ` normal:
`τ a τ⁻¹` is again `F`-linear. -/
noncomputable def conjAut (τ : L ≃ₐ[ℚ] L) (a : L ≃ₐ[F] L) : L ≃ₐ[F] L where
  __ := (τ.symm.toRingEquiv.trans a.toRingEquiv).trans τ.toRingEquiv
  commutes' x := by
    change τ (a (τ.symm (algebraMap F L x))) = algebraMap F L x
    rw [← AlgEquiv.restrictNormal_commutes, AlgEquiv.commutes, ← AlgEquiv.restrictNormal_commutes,
      restrictNormal_apply_restrictNormal_symm]

theorem conjAut_apply (τ : L ≃ₐ[ℚ] L) (a : L ≃ₐ[F] L) (x : L) :
    conjAut F τ a x = τ (a (τ.symm x)) := rfl

theorem restrictScalars_conjAut (τ : L ≃ₐ[ℚ] L) (a : L ≃ₐ[F] L) :
    (conjAut F τ a).restrictScalars ℚ = τ * a.restrictScalars ℚ * τ⁻¹ := by
  ext x
  rfl

theorem restrictNormal_inv (τ : L ≃ₐ[ℚ] L) : (τ.restrictNormal F)⁻¹ = τ⁻¹.restrictNormal F := by
  exact (map_inv (AlgEquiv.restrictNormalHom (K₁ := L) F) τ).symm

theorem inv_smul_algebraMap_ringOfIntegers (τ : L ≃ₐ[ℚ] L) (y : 𝓞 F) :
    τ⁻¹ • algebraMap (𝓞 F) (𝓞 L) y =
      algebraMap (𝓞 F) (𝓞 L) ((τ.restrictNormal F)⁻¹ • y) := by
  apply RingOfIntegers.ext
  have h1 : ((algebraMap (𝓞 F) (𝓞 L) y : 𝓞 L) : L) = algebraMap F L (y : F) := rfl
  have h2 : (((τ.restrictNormal F)⁻¹ • y : 𝓞 F) : F) = (τ.restrictNormal F)⁻¹ (y : F) := rfl
  have h3 : (((τ⁻¹ • algebraMap (𝓞 F) (𝓞 L) y) : 𝓞 L) : L) =
      τ⁻¹ ((algebraMap (𝓞 F) (𝓞 L) y : 𝓞 L) : L) := rfl
  rw [h3, h1, show ((algebraMap (𝓞 F) (𝓞 L) ((τ.restrictNormal F)⁻¹ • y) : 𝓞 L) : L) =
    algebraMap F L (((τ.restrictNormal F)⁻¹ • y : 𝓞 F) : F) from rfl, h2, restrictNormal_inv,
    AlgEquiv.restrictNormal_commutes]

theorem under_pointwise_smul (τ : L ≃ₐ[ℚ] L) (Q : Ideal (𝓞 L)) :
    (τ • Q).under (𝓞 F) = τ.restrictNormal F • Q.under (𝓞 F) := by
  ext y
  rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_algebraMap_ringOfIntegers, Ideal.under_def,
    Ideal.mem_comap]

omit [IsGalois ℚ F] in
theorem natCard_quotient_pointwise_smul (σ : F ≃ₐ[ℚ] F) (P : Ideal (𝓞 F)) :
    Nat.card (𝓞 F ⧸ σ • P) = Nat.card (𝓞 F ⧸ P) :=
  (Nat.card_congr (Ideal.quotientEquiv P (σ • P) (MulSemiringAction.toRingEquiv _ (𝓞 F) σ)
    (Ideal.pointwise_smul_def (a := σ) P)).toEquiv).symm

theorem inv_smul_conjAut_smul (τ : L ≃ₐ[ℚ] L) (a : L ≃ₐ[F] L) (x : 𝓞 L) :
    τ⁻¹ • (conjAut F τ a • x) = a • (τ⁻¹ • x) := by
  apply RingOfIntegers.ext
  change τ.symm (τ (a (τ.symm (x : L)))) = a (τ.symm (x : L))
  rw [AlgEquiv.symm_apply_apply]

/-- **Frobenius elements move under conjugation by `Gal(L/ℚ)`**: if `a` is an arithmetic Frobenius
of `L/F` at `Q`, then `τ a τ⁻¹` is one at `τ Q`. -/
theorem isArithFrobAt_conjAut {a : L ≃ₐ[F] L} {Q : Ideal (𝓞 L)}
    (H : IsArithFrobAt (𝓞 F) a Q) (τ : L ≃ₐ[ℚ] L) :
    IsArithFrobAt (𝓞 F) (conjAut F τ a) (τ • Q) := by
  intro x
  rw [under_pointwise_smul, natCard_quotient_pointwise_smul,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
  have := H (τ⁻¹ • x)
  simpa only [MulSemiringAction.toAlgHom_apply, inv_smul_conjAut_smul] using this

theorem conjAut_mul (τ : L ≃ₐ[ℚ] L) (a b : L ≃ₐ[F] L) :
    conjAut F τ (a * b) = conjAut F τ a * conjAut F τ b := by
  ext x
  simp [conjAut_apply]

theorem conjAut_one (τ : L ≃ₐ[ℚ] L) : conjAut F τ (1 : L ≃ₐ[F] L) = 1 := by
  ext x
  simp [conjAut_apply]

omit [IsGalois ℚ F] in
theorem smul_mem_nonZeroDivisors_ringOfIntegers (σ : F ≃ₐ[ℚ] F) {I : Ideal (𝓞 F)}
    (hI : I ∈ (Ideal (𝓞 F))⁰) : σ • I ∈ (Ideal (𝓞 F))⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero] at hI ⊢
  intro h
  apply hI
  have := congrArg (σ⁻¹ • ·) h
  simpa [smul_smul] using this

end Conj

section Equivariance

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsAbelianGalois F L] [IsGalois ℚ F] (h : IsAdmissibleModulus F L (Modulus.one F))

/-- **The Artin symbol of a moved prime is the conjugated Artin symbol**: for `τ ∈ Gal(L/ℚ)`
restricting to `σ` on `F`, `Art(σ 𝔭) = τ Art(𝔭) τ⁻¹`. -/
theorem classArtin_mk0_smul_of_isPrime (τ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 F)) [P.IsPrime]
    (hP : P ∈ (Ideal (𝓞 F))⁰) :
    classArtin h (ClassGroup.mk0 ⟨τ.restrictNormal F • P,
        smul_mem_nonZeroDivisors_ringOfIntegers _ hP⟩) =
      conjAut F τ (classArtin h (ClassGroup.mk0 ⟨P, hP⟩)) := by
  have hP0 : P ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 hP
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP0
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have hQ : (τ • Q).LiesOver (τ.restrictNormal F • P) :=
    ⟨by rw [under_pointwise_smul, ← Ideal.LiesOver.over (P := Q) (p := P)]⟩
  set I' : (Ideal (𝓞 F))⁰ := ⟨τ.restrictNormal F • P, smul_mem_nonZeroDivisors_ringOfIntegers _ hP⟩
  have : (τ • Q).LiesOver I'.1 := hQ
  have H1 := classArtin_mk0_isArithFrobAt h I' (τ • Q)
  have H2 := isArithFrobAt_conjAut (classArtin_mk0_isArithFrobAt h ⟨P, hP⟩ Q) τ
  have : (τ • Q).LiesOver
      ((integralIdealsPrimeToOneEquiv.symm I' : integralIdealsPrimeTo (Modulus.one F)) :
        Ideal (𝓞 F)) := by
    rw [integralIdealsPrimeToOneEquiv_symm_apply_coe]
    exact hQ
  have : Algebra.IsUnramifiedAt (𝓞 F) (τ • Q) :=
    h.isUnramifiedAt_of_integralIdealsPrimeTo (integralIdealsPrimeToOneEquiv.symm I') (τ • Q)
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt H1 H2

/-- **The Artin map on ideal classes is `Gal(L/ℚ)`-equivariant**: `Art([σ 𝔞]) = τ Art([𝔞]) τ⁻¹`
for every nonzero ideal `𝔞` of `𝓞 F` and every `τ ∈ Gal(L/ℚ)` restricting to `σ`. -/
theorem classArtin_mk0_smul (τ : L ≃ₐ[ℚ] L) (I : (Ideal (𝓞 F))⁰) :
    classArtin h (ClassGroup.mk0 ⟨τ.restrictNormal F • I.1,
        smul_mem_nonZeroDivisors_ringOfIntegers _ I.2⟩) =
      conjAut F τ (classArtin h (ClassGroup.mk0 I)) := by
  obtain ⟨J, hJ⟩ := I
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd hJ (by simp)
  | h₂ u hu =>
    have hu' : u = ⊤ := Ideal.isUnit_iff.1 hu
    subst hu'
    have h1 : ClassGroup.mk0 (⟨⊤, hJ⟩ : (Ideal (𝓞 F))⁰) = 1 :=
      (ClassGroup.mk0_eq_one_iff hJ).2 ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
    have htop : (⟨τ.restrictNormal F • (⊤ : Ideal (𝓞 F)),
        smul_mem_nonZeroDivisors_ringOfIntegers _ hJ⟩ : (Ideal (𝓞 F))⁰) = ⟨⊤, hJ⟩ :=
      Subtype.ext (show τ.restrictNormal F • (⊤ : Ideal (𝓞 F)) = ⊤ by
        rw [Ideal.pointwise_smul_def, Ideal.map_top])
    simp only [htop, h1, map_one, conjAut_one]
  | h₃ J p hJ' hp ih =>
    have hp0 : p ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hp.ne_zero
    have hJ0 : J ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hJ'
    have : p.IsPrime := Ideal.isPrime_of_prime hp
    have hsplit : (⟨p * J, hJ⟩ : (Ideal (𝓞 F))⁰) = ⟨p, hp0⟩ * ⟨J, hJ0⟩ := rfl
    have hsplit' : (⟨τ.restrictNormal F • ((⟨p * J, hJ⟩ : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)),
        smul_mem_nonZeroDivisors_ringOfIntegers _ hJ⟩ : (Ideal (𝓞 F))⁰) =
        ⟨τ.restrictNormal F • p, smul_mem_nonZeroDivisors_ringOfIntegers _ hp0⟩ *
          ⟨τ.restrictNormal F • J, smul_mem_nonZeroDivisors_ringOfIntegers _ hJ0⟩ :=
      Subtype.ext (smul_mul' _ p J)
    rw [hsplit', hsplit, map_mul, map_mul, map_mul, map_mul, classArtin_mk0_smul_of_isPrime h τ p hp0,
      ih hJ0, conjAut_mul]

omit [IsAbelianGalois F L] in
theorem restrictNormal_one' : (1 : L ≃ₐ[ℚ] L).restrictNormal F = 1 :=
  map_one (AlgEquiv.restrictNormalHom (K₁ := L) F)

omit [IsAbelianGalois F L] in
theorem restrictNormal_mul' (g k : L ≃ₐ[ℚ] L) :
    (g * k).restrictNormal F = g.restrictNormal F * k.restrictNormal F :=
  map_mul (AlgEquiv.restrictNormalHom (K₁ := L) F) g k

omit [IsAbelianGalois F L] in
theorem restrictNormal_restrictScalars (a : L ≃ₐ[F] L) :
    (a.restrictScalars ℚ).restrictNormal F = 1 := by
  ext x
  apply (algebraMap F L).injective
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
  rfl

omit [IsAbelianGalois F L] in
theorem restrictNormalHom_apply' (τ : L ≃ₐ[ℚ] L) :
    AlgEquiv.restrictNormalHom F τ = τ.restrictNormal F := rfl

include h in
/-- **A cocycle of `Gal(L/ℚ)` vanishes on `Gal(L/F)` if the matching eigenspace of `Cl(F)` does.**
Let `z` be a cocycle of `Gal(L/ℚ)` with values in `κ(χ)`, `χ` a character of `Gal(F/ℚ)`. On
`Gal(L/F)` it is additive, and through the Artin map it becomes a `χ`-equivariant additive map
`Cl(F) → κ` (`classArtin_mk0_smul`). If every such map is zero, `z` vanishes on `Gal(L/F)`, since
the Artin map is onto. -/
theorem cocycle_eq_zero_of_classGroup_eigen [Normal ℚ L] {κ : Type} [CommRing κ] (χ : (F ≃ₐ[ℚ] F) →* κˣ)
    (z : (L ≃ₐ[ℚ] L) → κ) (hz : ∀ g k, z (g * k) = z g + (χ (g.restrictNormal F) : κ) * z k)
    (hHerb : ∀ f : Additive (ClassGroup (𝓞 F)) →+ κ,
      (∀ (σ : F ≃ₐ[ℚ] F) (I : (Ideal (𝓞 F))⁰),
        f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          χ σ * f (Additive.ofMul (ClassGroup.mk0 I))) → f = 0)
    (a : L ≃ₐ[F] L) : z (a.restrictScalars ℚ) = 0 := by
  have hz1 : z 1 = 0 := by
    have := hz 1 1
    rw [mul_one, restrictNormal_one', map_one, Units.val_one, one_mul, left_eq_add] at this
    exact this
  have hadd (a b : L ≃ₐ[F] L) :
      z ((a * b).restrictScalars ℚ) = z (a.restrictScalars ℚ) + z (b.restrictScalars ℚ) := by
    have : (a * b).restrictScalars ℚ = a.restrictScalars ℚ * b.restrictScalars ℚ := rfl
    rw [this, hz, restrictNormal_restrictScalars, map_one, Units.val_one, one_mul]
  have hconj (τ : L ≃ₐ[ℚ] L) (a : L ≃ₐ[F] L) :
      z ((conjAut F τ a).restrictScalars ℚ) =
        (χ (τ.restrictNormal F) : κ) * z (a.restrictScalars ℚ) := by
    rw [restrictScalars_conjAut, hz, hz, restrictNormal_mul', restrictNormal_restrictScalars,
      mul_one]
    have h0 := hz τ τ⁻¹
    rw [mul_inv_cancel, hz1] at h0
    linear_combination -h0
  let f : Additive (ClassGroup (𝓞 F)) →+ κ :=
    { toFun := fun c ↦ z ((classArtin h (Additive.toMul c)).restrictScalars ℚ)
      map_zero' := by simp only [toMul_zero, map_one]; exact hz1
      map_add' := fun c d ↦ by simp only [toMul_add, map_mul, hadd] }
  have hf : f = 0 := by
    refine hHerb f fun σ I ↦ ?_
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) (E := L) σ
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, restrictNormalHom_apply']
    rw [classArtin_mk0_smul h τ I, hconj]
  obtain ⟨c, rfl⟩ := classArtin_surjective h a
  exact DFunLike.congr_fun hf (Additive.ofMul c)

end Equivariance

end TauTrack.GaloisSelmer
