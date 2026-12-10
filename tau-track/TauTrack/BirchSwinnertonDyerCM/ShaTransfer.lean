module

public import TauTrack.ParityDescent.Sha27Two
public import TauTrack.BirchSwinnertonDyerCM.Curve27Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# `Ш` under a change of variables; `Ш(27a3)[2] = 0` for the curve itself

A change of variables `C` with `C • W₁ = W₂` is an isogeny of degree one (TauCeti's
`variableChangeIsogeny`), with inverse the isogeny of `C⁻¹`; the induced maps on Shafarevich–Tate
groups (TauCeti's `shafarevichTateMap`) are then inverse to each other.

* `shaEquivOfVariableChange`: `Ш(W₁/ℚ) ≃+ Ш(W₂/ℚ)`.
* `sha_torsionBy_two_E27Q`: **`Ш(E/ℚ)[2] = 0`** for `E : y² + y = x³` as TauCeti's BSD statement
  reads it (`E27Q`), from the model `y² = x³ + 1/4` (`sha_torsionBy_two_curve27a3Model`).
* `natCard_sha_E27Q`: `#Ш(E/ℚ) = #Ш(model)`, so the input of `birchSwinnertonDyer_27a3_of_sha` may be
  checked on the model.

S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny

namespace TauTrack.BirchSwinnertonDyerCM.ShaTransfer

open TauTrack.ParityDescent

variable {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]

omit [W₁.IsElliptic] [W₂.IsElliptic] in
theorem hom_comp_eq_id (C : VariableChange ℚ) (h : C • W₁ = W₂) (h' : C⁻¹ • W₂ = W₁) :
    (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ h')).comp
      (Hom.ofIsogeny (variableChangeIsogeny C h)) = Hom.id W₁.toAffine := by
  rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]

section General

variable {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
  (τ : ∀ i, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (L i))

/-- **`Ш` is invariant under a change of variables**, for any family of local conditions. -/
noncomputable def shafarevichTateGroupEquiv (C : VariableChange ℚ) (h : C • W₁ = W₂) :
    W₁.shafarevichTateGroup τ ≃+ W₂.shafarevichTateGroup τ :=
  have h' : C⁻¹ • W₂ = W₁ := by rw [← h, inv_smul_smul]
  have h'' : C⁻¹⁻¹ • W₁ = W₂ := by rw [inv_inv, h]
  { toFun := (Hom.ofIsogeny (variableChangeIsogeny C h)).shafarevichTateMap τ
    invFun := (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ h')).shafarevichTateMap τ
    left_inv := fun c ↦ by
      have := congrArg (fun F ↦ F.shafarevichTateMap τ c) (hom_comp_eq_id C h h')
      rw [Hom.shafarevichTateMap_comp, Hom.shafarevichTateMap_id] at this
      exact this
    right_inv := fun c ↦ by
      have e : variableChangeIsogeny C⁻¹⁻¹ h'' = variableChangeIsogeny C h := by
        congr 1
        exact inv_inv C
      have := congrArg (fun F ↦ F.shafarevichTateMap τ c) (hom_comp_eq_id C⁻¹ h' h'')
      rw [e, Hom.shafarevichTateMap_comp, Hom.shafarevichTateMap_id] at this
      exact this
    map_add' := map_add _ }

end General

/-- `Ш(W₁/ℚ) ≃+ Ш(W₂/ℚ)` for `C • W₁ = W₂`. -/
noncomputable def shaEquivOfVariableChange (C : VariableChange ℚ) (h : C • W₁ = W₂) :
    W₁.sha ≃+ W₂.sha :=
  let τ : ∀ v : TauCeti.GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion := fun _ ↦ IsSepClosed.lift
  (AddEquiv.addSubgroupCongr (W₁.sha_eq_shafarevichTateGroup τ)).trans
    ((shafarevichTateGroupEquiv τ C h).trans
      (AddEquiv.addSubgroupCongr (W₂.sha_eq_shafarevichTateGroup τ).symm))

theorem torsionBy_sha_eq_bot_of_variableChange (C : VariableChange ℚ) (h : C • W₁ = W₂) (n : ℕ)
    (h2 : AddSubgroup.torsionBy W₂.sha n = ⊥) : AddSubgroup.torsionBy W₁.sha n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  let e := shaEquivOfVariableChange C h
  have hc' : e c ∈ AddSubgroup.torsionBy W₂.sha n := by
    rw [AddSubgroup.torsionBy.nsmul_iff] at hc ⊢
    rw [← map_nsmul, hc, map_zero]
  rw [h2, AddSubgroup.mem_bot] at hc'
  exact e.injective (hc'.trans (map_zero e).symm)

/-- **`Ш(E/ℚ)[2] = 0`** for `E : y² + y = x³` (27a3). -/
theorem sha_torsionBy_two_E27Q : AddSubgroup.torsionBy E27Q.sha 2 = ⊥ :=
  torsionBy_sha_eq_bot_of_variableChange TauTrack.ParityDescent.variableChange27
    TauTrack.ParityDescent.variableChange27_smul 2 Descent27.sha_torsionBy_two_curve27a3Model

/-- `#Ш(E/ℚ) = #Ш(model)`. -/
theorem natCard_sha_E27Q :
    Nat.card E27Q.sha = Nat.card TauTrack.ParityDescent.curve27a3Model.sha :=
  Nat.card_congr (shaEquivOfVariableChange TauTrack.ParityDescent.variableChange27
    TauTrack.ParityDescent.variableChange27_smul).toEquiv

end TauTrack.BirchSwinnertonDyerCM.ShaTransfer
