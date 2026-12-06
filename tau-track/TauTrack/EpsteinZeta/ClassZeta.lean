module

public import TauTrack.EpsteinZeta.PlanarLattice
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
public import TauCeti.NumberTheory.LFunctions.Hecke.Orthogonality
import Mathlib.Tactic

/-!
# Partial zeta functions of an imaginary quadratic field are Epstein zeta functions

Let `K` be an imaginary quadratic field, `w` the number of its roots of unity, `d_K` its
discriminant. For a non-zero integral ideal `J`, the ideal class of `J⁻¹` has partial zeta function
`ζ(s, c) = ∑_{𝔟 ∈ c} N(𝔟)^{−s}` (TauCeti's Dirichlet series of `rayClassCoeff (Modulus.one K) c`).

* `fundamentalCone_eq`: Mathlib's fundamental cone is the mixed space minus the points of norm
  zero (the unit group is finite), so TauCeti's lattice-point formula for `ζ(s, c)` is a sum over
  all non-zero points of the lattice of `J`.
* `partialZeta J`, `partialZeta_eq_LSeries`: **`ζ(s, c) = N(J)^s / w · Z_J(s)`** for `Re s > 1`,
  with `Z_J` the Epstein zeta function of the ideal lattice; the right side is defined for every
  `s` (S41's continuation) and holomorphic off `s = 1` (`differentiableAt_partialZeta`).
* `tendsto_partialZeta_residue`: the residue at `s = 1` is **`2π / (w √|d_K|)`**, the same for
  every class.
* `completedPartialZeta J`, `completedPartialZeta_one_sub`: **`ξ(1 − s, c) = ξ(s, c)`** for
  `ξ(s, c) = (√|d_K| / 2π)^s Γ(s) ζ(s, c)` (`completedPartialZeta_eq`): each class has its own
  functional equation, from `completedEpstein_one_sub`.
* `dedekindZeta_eq_sum_partialZeta`: `ζ_K = ∑_c ζ(·, c)`.
* `classL rep χ`, `classL_eq_LSeries`, `differentiableAt_classL`, `completedClassL_one_sub`,
  `tendsto_classL_residue_of_ne_one`: for a character `χ` of the class group,
  **`L(s, χ) = ∑_c χ(c) ζ(s, c)`** continues to `ℂ ∖ {1}`, its completion is symmetric under
  `s ↦ 1 − s`, and for `χ ≠ 1` the pole at `s = 1` cancels.

TauCeti's `main` branch has the functional equation of the partial zeta function of every ideal
class of every number field (`completedPartialZeta_one_sub`). This file is the imaginary quadratic
case at the pin used here, by the Epstein route.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Filter Set NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  TauCeti TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions TauCeti.GlobalNumberFields
  TauTrack.EpsteinZeta
open scoped Real Topology Classical nonZeroDivisors

namespace TauTrack.EpsteinZeta

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-! ## The fundamental cone -/

theorem card_infinitePlace (h2 : Module.finrank ℚ K = 2) :
    Fintype.card (InfinitePlace K) = 1 := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    nrComplexPlaces_eq_one h2]

/-- In an imaginary quadratic field a point of the mixed space has norm zero only if it is zero. -/
theorem norm_ne_zero_iff (h2 : Module.finrank ℚ K = 2) {x : mixedSpace K} :
    mixedEmbedding.norm x ≠ 0 ↔ x ≠ 0 := by
  rw [← mixedInner_self_eq_norm h2]
  constructor
  · rintro h rfl
    exact h (mixedInner_zero_right 0)
  · exact fun h ↦ (mixedInner_self_pos K h).ne'

/-- **The fundamental cone of an imaginary quadratic field** is the mixed space minus the points
of norm zero: there are no units of infinite order to divide by. -/
theorem fundamentalCone_eq (h2 : Module.finrank ℚ K = 2) :
    fundamentalCone K = {x | mixedEmbedding.norm x ≠ 0} := by
  have hrank : Units.rank K = 0 := by rw [Units.rank, card_infinitePlace h2]
  have : IsEmpty (Fin (Units.rank K)) := by
    rw [hrank]
    infer_instance
  ext x
  simp only [fundamentalCone, Set.mem_sdiff, Set.mem_preimage, ZSpan.mem_fundamentalDomain,
    Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and]

/-- The non-zero points of the lattice of `J` are the points of Mathlib's `idealSet`. -/
noncomputable def idealSetEquivNonzero (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    {x : idealLattice K (FractionalIdeal.mk0 K J) // x ≠ 0} ≃ idealSet K J where
  toFun x := ⟨(x.1 : mixedSpace K), by
    rw [idealSet, fundamentalCone_eq h2]
    exact ⟨(norm_ne_zero_iff h2).mpr fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
  invFun a := ⟨⟨(a : mixedSpace K), a.2.2⟩, fun h ↦ by
    have ha := a.2.1
    rw [fundamentalCone_eq h2] at ha
    exact (norm_ne_zero_iff h2).mp ha (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum over `idealSet` is the Epstein zeta function of the ideal lattice. -/
theorem tsum_idealSet_eq_epsteinZeta (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰)
    (s : ℂ) :
    ∑' a : idealSet K J, ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-s) =
      epsteinZeta (idealLattice K (FractionalIdeal.mk0 K J)) s := by
  rw [epsteinZeta_def]
  refine ((idealSetEquivNonzero h2 J).tsum_eq _).symm.trans (tsum_congr fun x ↦ ?_)
  rw [mixedInner_self_eq_norm h2]
  rfl

/-! ## The partial zeta function of a class -/

/-- **The partial zeta function of the ideal class of `J⁻¹`, continued to `ℂ`**:
`N(J)^s / w · Z_J(s)`, with `Z_J` the continued Epstein zeta function of the lattice of `J`. -/
noncomputable def partialZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s / torsionOrder K *
    epsteinCont (idealLattice K (FractionalIdeal.mk0 K J)) s

/-- **`ζ(s, c) = N(J)^s / w · Z_J(s)` for `Re s > 1`**, where `c` is the class of `J⁻¹`. -/
theorem partialZeta_eq_LSeries (h2 : Module.finrank ℚ K = 2)
    {c : RayClassGroup (Modulus.one K)} (J : (Ideal (𝓞 K))⁰)
    (hJ : idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J) = c⁻¹) {s : ℂ}
    (hs : 1 < s.re) :
    partialZeta J s = LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s := by
  rw [LSeries_rayClassCoeff_one_eq_tsum_idealSet J hJ hs, tsum_idealSet_eq_epsteinZeta h2,
    partialZeta, epsteinCont_eq _ (by rwa [halfRank_eq_one h2])]

omit [IsTotallyComplex K] in
theorem absNorm_ne_zero (J : (Ideal (𝓞 K))⁰) : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'

omit [IsTotallyComplex K] in
/-- The continued partial zeta function is holomorphic off `s = 1`. -/
theorem differentiableAt_partialZeta (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) {s : ℂ}
    (hs : s ≠ 1) : DifferentiableAt ℂ (partialZeta J) s := by
  have hk : s ≠ ((halfRank K : ℝ) : ℂ) := by rwa [halfRank_eq_one h2, ofReal_one]
  exact ((differentiableAt_id.const_cpow (Or.inl (absNorm_ne_zero J))).div_const _).mul
    (differentiableAt_epsteinCont _ hk)

/-- The covolume of the lattice of an integral ideal: `N(J) √|d_K| / 2`. -/
theorem covolume_idealLattice_mk0 (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K J)) =
      Ideal.absNorm (J : Ideal (𝓞 K)) * √|(discr K : ℝ)| / 2 := by
  rw [covolume_idealLattice_imagQuad h2, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm]
  simp

/-- **The residue of every partial zeta function at `s = 1` is `2π / (w √|d_K|)`.** -/
theorem tendsto_partialZeta_residue (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) :
    Tendsto (fun s : ℂ ↦ (s - 1) * partialZeta J s) (𝓝[≠] 1)
      (𝓝 (2 * π / (torsionOrder K * √|(discr K : ℝ)|))) := by
  have hk : halfRank K = 1 := halfRank_eq_one h2
  have h := tendsto_epsteinCont_residue (idealLattice K (FractionalIdeal.mk0 K J))
  rw [hk, ofReal_one, cpow_one, Gamma_one, inv_one, mul_one] at h
  have hN := absNorm_ne_zero J
  have hc : Tendsto (fun s : ℂ ↦ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s / torsionOrder K)
      (𝓝[≠] 1) (𝓝 ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (1 : ℂ) / torsionOrder K)) :=
    (((continuous_id.const_cpow (Or.inl hN)).div_const _).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hd : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hval : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (1 : ℂ) / torsionOrder K *
      ((π : ℂ) * (ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K J)) : ℂ)⁻¹) =
        2 * π / (torsionOrder K * √|(discr K : ℝ)|) := by
    rw [cpow_one, covolume_idealLattice_mk0 h2]
    push_cast
    field_simp
  rw [← hval]
  refine (hc.mul h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [partialZeta]
  ring

/-! ## The functional equation of each class -/

/-- **The completed partial zeta function** `ξ(s, c) = covol(J)^s / w · Λ_J(s)`, equal to
`(√|d_K| / 2π)^s Γ(s) ζ(s, c)` (`completedPartialZeta_eq`). -/
noncomputable def completedPartialZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  (ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K J)) : ℂ) ^ s / torsionOrder K *
    completedEpstein (idealLattice K (FractionalIdeal.mk0 K J)) s

/-- **Each ideal class has its own functional equation**: `ξ(1 − s, c) = ξ(s, c)`. -/
theorem completedPartialZeta_one_sub (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰)
    {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedPartialZeta J (1 - s) = completedPartialZeta J s := by
  set V := ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K J)) with hV_def
  have hV : 0 < V := ZLattice.covolume_pos (idealLattice K (FractionalIdeal.mk0 K J))
  have hV0 : (V : ℂ) ≠ 0 := ofReal_ne_zero.mpr hV.ne'
  have hVs : (V : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hV0 h.1
  have h1 : (V : ℂ) ^ (1 - s) = (V : ℂ) / (V : ℂ) ^ s := by rw [cpow_sub _ _ hV0, cpow_one]
  have h2' : ((V ^ 2 : ℝ) : ℂ) ^ s = (V : ℂ) ^ s * (V : ℂ) ^ s := by
    rw [sq, ofReal_mul, mul_cpow_ofReal_nonneg hV.le hV.le]
  rw [completedPartialZeta, completedPartialZeta, ← hV_def,
    completedEpstein_one_sub _ h2 hs hs1, ← hV_def, h1, h2']
  field_simp

/-- **`ξ(s, c) = (√|d_K| / 2)^s π^{−s} Γ(s) ζ(s, c)`** away from the poles of `Γ`. -/
theorem completedPartialZeta_eq (h2 : Module.finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) :
    completedPartialZeta J s =
      ((√|(discr K : ℝ)| / 2 : ℝ) : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s * partialZeta J s := by
  have hN : (0 : ℝ) ≤ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ √|(discr K : ℝ)| / 2 := by positivity
  rw [completedPartialZeta, partialZeta, completedEpstein_eq_cont _ hs,
    covolume_idealLattice_mk0 h2,
    show (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * √|(discr K : ℝ)| / 2 =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * (√|(discr K : ℝ)| / 2) by ring,
    ofReal_mul, mul_cpow_ofReal_nonneg hN hd, ofReal_natCast]
  ring

/-! ## Sums over the class group -/

omit [IsTotallyComplex K] in
/-- Every ideal class is the class of the inverse of an integral ideal. -/
theorem exists_classRep :
    ∃ rep : RayClassGroup (Modulus.one K) → (Ideal (𝓞 K))⁰,
      ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹ := by
  choose f hf using fun c : RayClassGroup (Modulus.one K) ↦
    idealClass_surjective (Modulus.one K) c⁻¹
  exact ⟨fun c ↦ integralIdealsPrimeToOneEquiv (f c), fun c ↦ by simp [hf]⟩

variable [Fintype (RayClassGroup (Modulus.one K))]
  (rep : RayClassGroup (Modulus.one K) → (Ideal (𝓞 K))⁰)

/-- **`ζ_K(s) = ∑_c ζ(s, c)`** for `Re s > 1`, each term an Epstein zeta function. -/
theorem dedekindZeta_eq_sum_partialZeta (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = ∑ c, partialZeta (rep c) s := by
  rw [← sum_LSeries_rayClassCoeff_one hs]
  exact Finset.sum_congr rfl fun c _ ↦ (partialZeta_eq_LSeries h2 (rep c) (hrep c) hs).symm

/-- **The L-function of a class group character, continued**: `∑_c χ(c) ζ(s, c)`. -/
noncomputable def classL (χ : RayClassCharacter (Modulus.one K)) (s : ℂ) : ℂ :=
  ∑ c, ((χ c : ℂˣ) : ℂ) * partialZeta (rep c) s

/-- **`L(s, χ) = ∑_c χ(c) ζ(s, c)`** is the L-series of `χ` for `Re s > 1`. -/
theorem classL_eq_LSeries (h2 : Module.finrank ℚ K = 2)
    (hrep : ∀ c, idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (rep c)) = c⁻¹)
    (χ : RayClassCharacter (Modulus.one K)) {s : ℂ} (hs : 1 < s.re) :
    classL rep χ s =
      LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [← sum_mul_LSeries_rayClassCoeff χ hs]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [partialZeta_eq_LSeries h2 (rep c) (hrep c) hs]

omit [IsTotallyComplex K] in
/-- The continued class group L-function is holomorphic off `s = 1`. -/
theorem differentiableAt_classL (h2 : Module.finrank ℚ K = 2)
    (χ : RayClassCharacter (Modulus.one K)) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (classL rep χ) s := by
  unfold classL
  exact DifferentiableAt.fun_sum fun c _ ↦
    (differentiableAt_const _).mul (differentiableAt_partialZeta h2 (rep c) hs)

/-- **The completed class group L-function** `∑_c χ(c) ξ(s, c)`. -/
noncomputable def completedClassL (χ : RayClassCharacter (Modulus.one K)) (s : ℂ) : ℂ :=
  ∑ c, ((χ c : ℂˣ) : ℂ) * completedPartialZeta (rep c) s

/-- **The functional equation of a class group L-function**: `ξ(1 − s, χ) = ξ(s, χ)`. -/
theorem completedClassL_one_sub (h2 : Module.finrank ℚ K = 2)
    (χ : RayClassCharacter (Modulus.one K)) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedClassL rep χ (1 - s) = completedClassL rep χ s :=
  Finset.sum_congr rfl fun c _ ↦ by rw [completedPartialZeta_one_sub h2 (rep c) hs hs1]

/-- The residue of `L(s, χ)` at `s = 1` is `(∑_c χ(c)) · 2π / (w √|d_K|)`. -/
theorem tendsto_classL_residue (h2 : Module.finrank ℚ K = 2)
    (χ : RayClassCharacter (Modulus.one K)) :
    Tendsto (fun s : ℂ ↦ (s - 1) * classL rep χ s) (𝓝[≠] 1)
      (𝓝 ((∑ c, ((χ c : ℂˣ) : ℂ)) * (2 * π / (torsionOrder K * √|(discr K : ℝ)|)))) := by
  rw [Finset.sum_mul]
  have h : Tendsto (fun s : ℂ ↦ ∑ c, ((χ c : ℂˣ) : ℂ) * ((s - 1) * partialZeta (rep c) s))
      (𝓝[≠] 1) (𝓝 (∑ c, ((χ c : ℂˣ) : ℂ) * (2 * π / (torsionOrder K * √|(discr K : ℝ)|)))) :=
    tendsto_finsetSum _ fun c _ ↦ (tendsto_partialZeta_residue h2 (rep c)).const_mul _
  refine h.congr fun s ↦ ?_
  rw [classL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **For `χ ≠ 1` the pole of `L(s, χ)` at `s = 1` cancels.** -/
theorem tendsto_classL_residue_of_ne_one (h2 : Module.finrank ℚ K = 2)
    {χ : RayClassCharacter (Modulus.one K)} (hχ : χ ≠ 1) :
    Tendsto (fun s : ℂ ↦ (s - 1) * classL rep χ s) (𝓝[≠] 1) (𝓝 0) := by
  have hsum : ∑ c, ((χ c : ℂˣ) : ℂ) = 0 := by
    have hne : (Units.coeHom ℂ).comp χ ≠ 1 := fun h ↦ hχ (MonoidHom.ext fun c ↦ Units.ext (by
      simpa using DFunLike.congr_fun h c))
    simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) hne
  have h := tendsto_classL_residue rep h2 χ
  rwa [hsum, zero_mul] at h

end TauTrack.EpsteinZeta
