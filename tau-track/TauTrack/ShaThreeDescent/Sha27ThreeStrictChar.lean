module

public import TauTrack.ShaThreeDescent.Sha27ThreeStrict

/-!
# A class of `Sel_φ,{3}` is a cubic character killing every local inertia group

S56, Ш[3] batch (stage E2). `G_ℚ` acts trivially on `E(ℚˢ)[φ] = {O, T, −T}`
(B1c, `smul_kerCoeff_phi27`), so TauCeti's `H1EquivOfSmulEqSelf` identifies
`H¹(ℚ, E[φ])` with the continuous homomorphisms `χ : G_ℚ → E[φ] ≅ ℤ/3`. For a class `c` of the
strict Selmer group `Sel_φ,{3}`, the character `χ_c` is trivial on the image of the inertia group
of `ℚ_v` under `τ_v : G_{ℚ_v} → G_ℚ`, for every prime `v`:

* the restriction of `c` to `ℚ_v` is unramified (E1), so its further restriction to inertia `I_v`
  is `0` in `H¹(I_v, E(ℚ_vˢ)[φ])`;
* `G_{ℚ_v}` acts trivially on `E(ℚ_vˢ)[φ]` too, since the base change
  `E(ℚˢ)[φ] → E(ℚ_vˢ)[φ]` is bijective (both have three points); so in `H¹(I_v, ·)` a class is `0`
  exactly when its cocycle is, and the cocycle at `g ∈ I_v` is the base change of `χ_c(τ_v g)`.

The picture: `χ_c` cuts out a cyclic cubic field (or `ℚ`) in which no prime ramifies. Stages E3–E4
turn this into `χ_c = 1` by Minkowski's theorem.

## Main results

* `kerCoeffBaseChange_phi27_bijective`, `smul_kerCoeff_baseChange_phi27`.
* `strictChar`: `c ↦ χ_c`.
* `strictChar_apply_inertia`: `χ_c(τ_v g) = 1` for `g` in the inertia group of `ℚ_v`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-- **The base change `E(ℚˢ)[φ] → E(Lˢ)[φ]` is bijective** for every field `L ⊇ ℚ` of
characteristic 0. -/
theorem kerCoeffBaseChange_phi27_bijective (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (phi27.kerCoeffBaseChange τ) := by
  have hinj : Function.Injective (phi27.kerCoeffBaseChange τ) := fun x y h ↦ by
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange] at this
    exact pointCoeffBaseChange_injective _ τ this
  have hdL : (phi27.baseChange L).degree = 3 := (Isogeny.degree_map _ _).trans degree_phi27
  have h1 := (phi27.isSeparable_dual_and_self_iff.2 (by rw [degree_phi27]; norm_num)).2
  have h2 := ((phi27.baseChange L).isSeparable_dual_and_self_iff.2
    (by rw [hdL]; norm_num)).2
  have : Finite (Hom.ofIsogeny (phi27.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [Isogeny.natCard_kerCoeff_eq_degree, hdL]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [Isogeny.natCard_kerCoeff_eq_degree, Isogeny.natCard_kerCoeff_eq_degree, degree_phi27, hdL]

/-- **`G_L` acts trivially on `E(Lˢ)[φ]`**: its points are base changes of rational ones. -/
theorem smul_kerCoeff_baseChange_phi27 (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (P : (Hom.ofIsogeny (phi27.baseChange L)).KerCoeff) : g • P = P := by
  obtain ⟨Q, rfl⟩ := (kerCoeffBaseChange_phi27_bijective L τ).2 P
  rw [← phi27.kerCoeffBaseChange_smul τ, smul_kerCoeff_phi27]

/-- **`c ↦ χ_c`**: a class of `H¹(ℚ, E[φ])` as a continuous homomorphism `G_ℚ → E[φ]`. -/
noncomputable abbrev strictChar :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff ≃+
      Additive (ContinuousMonoidHom (AbsoluteGaloisGroup ℚ)
        (Multiplicative (Hom.ofIsogeny phi27).KerCoeff)) :=
  H1EquivOfSmulEqSelf smul_kerCoeff_phi27

variable {τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion}

/-- **`χ_c` kills the inertia group of every prime** for `c ∈ Sel_φ,{3}`. -/
theorem strictChar_apply_inertia
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) {g : AbsoluteGaloisGroup (v.adicCompletion ℚ)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ)) :
    Additive.toMul (strictChar c) (absoluteGaloisGroupMap (τ (.inl v)) g) = 1 := by
  induction c using QuotientAddGroup.induction_on with
  | H f =>
  have h := kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer hc v
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1, unramifiedH1_def,
    AddMonoidHom.mem_ker] at h
  have h' := h
  erw [explicitMap1_mk] at h'
  rw [explicitRes1_mk] at h'
  have htriv : ∀ (s : separableClosureInertiaSubgroup (v.adicCompletion ℚ))
      (m : (Hom.ofIsogeny (phi27.baseChange (v.adicCompletion ℚ))).KerCoeff), s • m = m :=
    fun s m ↦ smul_kerCoeff_baseChange_phi27 _ (τ (.inl v)) (s : AbsoluteGaloisGroup _) m
  have h2 := congrArg (H1EquivOfSmulEqSelf htriv) h'
  rw [H1EquivOfSmulEqSelf_mk, map_zero] at h2
  have h3 := DFunLike.congr_fun (congrArg Additive.toMul h2) ⟨g, hg⟩
  rw [Z1EquivOfSmulEqSelf_apply] at h3
  have h4 : phi27.kerCoeffBaseChange (τ (.inl v))
      ((f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny phi27).KerCoeff)
        (absoluteGaloisGroupMap (τ (.inl v)) g)) = 0 := by
    simpa [cocyclesMap1_apply] using h3
  have h5 : (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny phi27).KerCoeff)
      (absoluteGaloisGroupMap (τ (.inl v)) g) = 0 :=
    (kerCoeffBaseChange_phi27_bijective _ (τ (.inl v))).1 (by rw [h4, map_zero])
  rw [strictChar]
  erw [H1EquivOfSmulEqSelf_mk smul_kerCoeff_phi27, Z1EquivOfSmulEqSelf_apply smul_kerCoeff_phi27, h5]
  rfl

end TauTrack.ShaThreeDescent.Sha27Three
