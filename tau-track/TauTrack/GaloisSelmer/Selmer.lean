module

public import TauTrack.GaloisSelmer.RibetContinuous
public import TauTrack.GaloisSelmer.RibetOrdinary
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology

/-!
# Selmer subgroups of `H¹(G_{K,S}, k(ψ))`, and the Ribet class in them

Step 3 (d′) of S74 (`docs/S74-GALOIS-SELMER.md`). The local conditions of §3a–§3b cut out a subgroup of
the finite group `H¹(G_{K,S}, k(ψ))` of §3d, and the Ribet class lies in it. The point is that one
lattice serves every place at once: Ribet's lemma picks the lattice before any place is looked at,
and the local criteria hold for every lattice with the given diagonal reduction.

* `charLocalRes ψ ι`: restriction `H¹(G, κ(ψ)) → H¹(D, κ(ψ ∘ ι))` along a continuous `ι : D → G`
  (TauCeti's `explicitMap1`); `charLocalRes_mk_eq_zero_iff`: it kills a class iff the restricted
  cocycle is a coboundary.
* **`selmerH1 ψ ι L`**: the classes whose restriction at every `v` lies in `L v`; monotone in `L`,
  `⊤` for relaxed conditions everywhere, finite inside a finite `H¹` (`finite_selmerH1_galoisGroupS`).
* `H0_charMod_eq_bot`, **`unramifiedH1_charMod_eq_bot`**: `H¹_ur(K_v, κ(ψ)) = 0` when `ψ` is
  nontrivial on `G_{K_v}`, from TauCeti's `#H¹_ur = #H⁰` (`natCard_unramifiedH1_eq_natCard_H0`);
  so unramified and strict conditions agree there (`mem_unramifiedH1_charMod_iff`).
* `charLocalRes_mem_unramifiedH1_of_not_mem`: classes of `G_{K,S}` are unramified at `v ∉ S`
  (TauCeti's `localToGaloisGroupS_eq_one_of_mem_inertia`).
* Local criteria on a fixed lattice `σ = P⁻¹ ρ P` with the diagonal reduction of `ρ`:
  `resSplit_comp_of_hasOrdinaryLine` (an ordinary line at `ℓ`, §3b) and
  `resSplit_comp_of_frobCriterion` (unipotent inertia and `ψ(Frob) ∉ {1, q}` at `q`, §3). Both
  hypotheses have witnesses: `hasOrdinaryLine_of_lower`, `frobCriterion_of_unramified`.
* **`ribet_class_selmer`**: for `ρ` continuous and unramified outside `S`, the lattice of Ribet's
  lemma gives a nonzero continuous class of `G_{K,S}` whose restriction along any `ι` vanishes iff
  the reduction of `σ ∘ ι` splits.
* **`ribet_class_mem_selmerH1`**: with TauCeti's decomposition maps `G_{K_v} → G_{K,S}`
  (`localToGaloisGroupS`), if at each place the condition is relaxed, or `v ∉ S` and it contains
  `H¹_ur`, or `ρ_S` has an ordinary line, or the Frobenius criterion holds, then the class lies in
  the Selmer group.

For the examples (`5.4.a.a` mod 13, `11.4.a.a` mod 61, `S = {q, ℓ}`): the `χ̄⁻³` class lies in the
group strict at `ℓ` (ordinary line, cited shape) and relaxed at `q`; the `χ̄³` class lies in the
group strict at `q` (Frobenius criterion, `q³ ≢ 1`) and relaxed at `ℓ`. At `q`, with
`ψ(Frob_q) ≠ 1`, "unramified" and "strict" are the same condition. The bridge from `ρ_f` (cited)
to the hypotheses here is S74 §4 (e).

Classical: Selmer structures and `H¹_f` (Bloch–Kato 1990; Mazur–Rubin, *Kolyvagin systems*,
2004, Def. 2.1.1 `[memory]`); `#H¹_ur = #H⁰` for finite modules (Serre, *Galois cohomology*,
II.5.5; Milne, ADT I.2.6 `[memory]`).
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology IsDedekindDomain NumberField
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology ValuativeRel
open scoped NumberField Pointwise

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## Local restriction and the Selmer subgroup -/

section selmer

variable {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u} [Field κ]
variable {D : Type u} [Group D] [TopologicalSpace D]

/-- `κ(ψ ∘ ι)` is a continuous `D`-module when `κ(ψ)` is a continuous `G`-module. -/
instance continuousSMul_charMod_comp {ψ : G →* κ} [ContinuousSMul G (CharMod ψ)]
    (ι : D →ₜ* G) : ContinuousSMul D (CharMod (ψ.comp (ι : D →* G))) := by
  constructor
  have h : Continuous fun p : D × CharMod ψ ↦ ι p.1 • p.2 :=
    continuous_smul.comp (ι.continuous.prodMap continuous_id)
  have hid : Continuous fun p : D × CharMod (ψ.comp (ι : D →* G)) ↦
      ((p.1, (id p.2 : CharMod ψ)) : D × CharMod ψ) :=
    continuous_fst.prodMk ((continuous_of_discreteTopology
      (f := (id : CharMod (ψ.comp (ι : D →* G)) → CharMod ψ))).comp continuous_snd)
  exact (continuous_of_discreteTopology
    (f := (id : CharMod ψ → CharMod (ψ.comp (ι : D →* G))))).comp (h.comp hid)

/-- **Restriction along a local map** `ι : D → G`: `H¹(G, κ(ψ)) → H¹(D, κ(ψ ∘ ι))`. -/
noncomputable def charLocalRes (ψ : G →* κ) [ContinuousSMul G (CharMod ψ)] (ι : D →ₜ* G) :
    H1 G (CharMod ψ) →+ H1 D (CharMod (ψ.comp (ι : D →* G))) :=
  explicitMap1 G (CharMod ψ) D (CharMod (ψ.comp (ι : D →* G))) ι
    (AddMonoidHom.id κ) continuous_of_discreteTopology fun _ _ ↦ rfl

variable {ψ : G →* κ} [ContinuousSMul G (CharMod ψ)]

theorem charLocalRes_mk (ι : D →ₜ* G) (z : Z1 G (CharMod ψ)) :
    charLocalRes ψ ι (z : H1 G (CharMod ψ)) =
      (cocyclesMap1 G (CharMod ψ) D (CharMod (ψ.comp (ι : D →* G))) ι (AddMonoidHom.id κ)
        continuous_of_discreteTopology (fun _ _ ↦ rfl) z : H1 D _) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ z

/-- **A local restriction vanishes iff the restricted cocycle is a coboundary.** -/
theorem charLocalRes_mk_eq_zero_iff (ι : D →ₜ* G) (z : Z1 G (CharMod ψ)) :
    charLocalRes ψ ι (z : H1 G (CharMod ψ)) = 0 ↔
      ∃ x : κ, ∀ d, z.1 (ι d) = (ψ (ι d) * x - x : κ) := by
  rw [charLocalRes_mk, H1pi_eq_zero_iff, mem_B1_iff]
  have hval : ∀ d : D,
      (cocyclesMap1 G (CharMod ψ) D (CharMod (ψ.comp (ι : D →* G))) ι (AddMonoidHom.id κ)
        continuous_of_discreteTopology (fun _ _ ↦ rfl) z : D → CharMod (ψ.comp (ι : D →* G))) d =
      z.1 (ι d) := fun d ↦
    (congrFun (coe_cocyclesMap1 G (CharMod ψ) D (CharMod (ψ.comp (ι : D →* G))) ι
      (AddMonoidHom.id κ) continuous_of_discreteTopology (fun _ _ ↦ rfl) z) d).trans
      (cochainsMap1_apply _ _ _ _)
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun d ↦ (hval d ▸ hx d).symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, fun d ↦ (hval d).trans (hx d) |>.symm⟩⟩

variable {V : Type*} {Dv : V → Type u} [∀ v, Group (Dv v)] [∀ v, TopologicalSpace (Dv v)]

variable (ψ) in
/-- **The Selmer subgroup** of `H¹(G, κ(ψ))` cut out by local conditions `L v ⊆ H¹(D_v, κ(ψ ∘ ι_v))`
along local maps `ι_v : D_v → G`: the classes whose every local restriction lies in `L v`. -/
noncomputable def selmerH1 (ι : ∀ v, Dv v →ₜ* G)
    (L : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))) :
    AddSubgroup (H1 G (CharMod ψ)) :=
  ⨅ v, (L v).comap (charLocalRes ψ (ι v))

theorem mem_selmerH1_iff {ι : ∀ v, Dv v →ₜ* G}
    {L : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))}
    {c : H1 G (CharMod ψ)} : c ∈ selmerH1 ψ ι L ↔ ∀ v, charLocalRes ψ (ι v) c ∈ L v := by
  rw [selmerH1, AddSubgroup.mem_iInf]
  rfl

theorem selmerH1_mono {ι : ∀ v, Dv v →ₜ* G}
    {L L' : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))}
    (h : ∀ v, L v ≤ L' v) : selmerH1 ψ ι L ≤ selmerH1 ψ ι L' :=
  fun _ hc ↦ mem_selmerH1_iff.2 fun v ↦ h v (mem_selmerH1_iff.1 hc v)

@[simp]
theorem selmerH1_top (ι : ∀ v, Dv v →ₜ* G) : selmerH1 ψ ι (fun _ ↦ ⊤) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_selmerH1_iff.2 fun _ ↦ AddSubgroup.mem_top _

instance finite_selmerH1 [Finite (H1 G (CharMod ψ))] (ι : ∀ v, Dv v →ₜ* G)
    (L : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))) :
    Finite (selmerH1 ψ ι L) :=
  Subtype.finite

end selmer

/-! ## Unramified classes at a finite place -/

section unramified

variable {κ : Type u} [Field κ]

/-- **`H⁰(G, κ(ψ)) = 0`** when `ψ` is nontrivial. -/
theorem H0_charMod_eq_bot {G : Type u} [Group G] [TopologicalSpace G] {ψ : G →* κ}
    (h : ∃ g, ψ g ≠ 1) : H0 G (CharMod ψ) = ⊥ := by
  obtain ⟨g, hg⟩ := h
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have hx' : ψ g * (show κ from x) = (show κ from x) := hx g
  have : (ψ g - 1) * (show κ from x) = 0 := by rw [sub_mul, one_mul, hx', sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hg)

variable {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv]

/-- **`H¹_ur(K_v, κ(ψ)) = 0` when `ψ` is nontrivial on `G_{K_v}`**, from TauCeti's
`#H¹_ur = #H⁰` (`natCard_unramifiedH1_eq_natCard_H0`). -/
theorem unramifiedH1_charMod_eq_bot [Finite κ] {ψ : AbsoluteGaloisGroup Kv →* κ}
    [ContinuousSMul (AbsoluteGaloisGroup Kv) (CharMod ψ)] (h : ∃ g, ψ g ≠ 1) :
    unramifiedH1 Kv (CharMod ψ) = ⊥ := by
  have hcard := natCard_unramifiedH1_eq_natCard_H0 Kv (CharMod ψ)
  rw [H0_charMod_eq_bot h, AddSubgroup.card_bot] at hcard
  exact AddSubgroup.eq_bot_of_card_eq _ hcard

/-- **Unramified iff locally trivial** for a nontrivial `ψ` on `G_{K_v}`. -/
theorem mem_unramifiedH1_charMod_iff [Finite κ] {ψ : AbsoluteGaloisGroup Kv →* κ}
    [ContinuousSMul (AbsoluteGaloisGroup Kv) (CharMod ψ)] (h : ∃ g, ψ g ≠ 1)
    {c : H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)} : c ∈ unramifiedH1 Kv (CharMod ψ) ↔ c = 0 := by
  rw [unramifiedH1_charMod_eq_bot h, AddSubgroup.mem_bot]

end unramified

/-! ## Local criteria on a fixed lattice -/

section lattice

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type u} [Group G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- Coboundaries of `κ(ψ)`, unbundled. -/
theorem mem_coboundaries₁_charRep_iff {κ : Type u} [Field κ] {ψ : G →* κ} (f : G → κ) :
    f ∈ coboundaries₁ (charRep.{u} ψ) ↔ ∃ x, ∀ g, f g = ψ g * x - x := by
  rw [← isCoboundary₁_charMod_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun g ↦ (hx g).symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun g ↦ (hx g).symm⟩⟩

/-- **An ordinary line at a place**: `ρ ∘ ι` fixes a line `O w`, with eigencharacter `ε`, and the
reduction of `ε` differs from `ā` somewhere. -/
def HasOrdinaryLine (ρ : G →* M₂) {H : Type*} [Group H] (ι : H →* G) : Prop :=
  ∃ w : Fin 2 → O, w ≠ 0 ∧ ∃ ε : H → O, (∀ h, ρ (ι h) *ᵥ w = ε h • w) ∧
    ∃ t, residue O (ε t) ≠ residue O (ρ (ι t) 0 0)

/-- **The ordinary line splits every lattice.** For any lattice `σ = P⁻¹ ρ P` with the same
diagonal reduction, an ordinary line of `ρ ∘ ι` splits the reduction of `σ ∘ ι`. -/
theorem resSplit_comp_of_hasOrdinaryLine (hϖ : Irreducible ϖ) {ρ σ : G →* M₂} {P : M₂}
    (hP : P.det ≠ 0) (hρσ : ∀ g, ρ g * P = P * σ g) (hσ : ∀ g, ϖ ∣ σ g 1 0)
    (h00 : ∀ g, residue O (σ g 0 0) = residue O (ρ g 0 0)) {H : Type*} [Group H] {ι : H →* G}
    (hord : HasOrdinaryLine ρ ι) : ResSplit (σ.comp ι) := by
  obtain ⟨w, hw, ε, he, ht⟩ := hord
  obtain ⟨n, w', hw', hprim⟩ := exists_eq_pow_smul_primitive hϖ (adjugate_mulVec_ne_zero hP hw)
  have he' : ∀ h, (σ.comp ι) h *ᵥ w' = ε h • w' := by
    intro h
    have h1 := adjugate_mulVec_eigen hP (hρσ (ι h)) (he h)
    rw [hw', mulVec_smul, smul_comm] at h1
    exact smul_right_injective _ (pow_ne_zero n hϖ.ne_zero) h1
  refine resSplit_of_eigenvector hϖ (σ.comp ι) (fun h ↦ hσ (ι h)) hprim he' ?_
  obtain ⟨t, ht⟩ := ht
  exact ⟨t, by rw [MonoidHom.comp_apply, h00 (ι t)]; exact ht⟩

/-- **Witness for `HasOrdinaryLine`**: a lower-triangular local shape whose diagonal characters
differ mod `ϖ` somewhere has the ordinary line `O e₁`. -/
theorem hasOrdinaryLine_of_lower {ρ : G →* M₂} {H : Type*} [Group H] {ι : H →* G}
    (h01 : ∀ h, ρ (ι h) 0 1 = 0) (ht : ∃ t, residue O (ρ (ι t) 1 1) ≠ residue O (ρ (ι t) 0 0)) :
    HasOrdinaryLine ρ ι := by
  refine ⟨![0, 1], fun h ↦ by simpa using congrFun h 1, fun h ↦ ρ (ι h) 1 1, fun h ↦ ?_, ht⟩
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h01]

section frob

variable {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv]

/-- **The Frobenius criterion at a place `v ∤ ℓ`**: `ρ ∘ ι` kills wild inertia and is unipotent
on inertia, and some arithmetic Frobenius lift has `ψ(Frob) ∉ {1, q}`, `ψ = ā/d̄`. -/
structure FrobCriterion (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (ι : Field.absoluteGaloisGroup Kv →* G) : Prop where
  wild : ∀ g ∈ wildInertiaSubgroup Kv, ρ (ι g) = 1
  unipotent : ∀ t ∈ inertiaSubgroup Kv, (ρ (ι t) - 1) ^ 2 = 0
  frob : ∃ σF, IsArithFrobeniusLift Kv σF ∧ extChar hϖ ρ hc (ι σF) ≠ 1 ∧
    extChar hϖ ρ hc (ι σF) ≠ Nat.card 𝓀[Kv]

/-- **The Frobenius criterion splits every lattice.** For any lattice `σ = P⁻¹ ρ P` with the same
diagonal reduction and `ρ ∘ ι` continuous, the Frobenius criterion splits the reduction of
`σ ∘ ι`: the cocycle vanishes on inertia (`law_eq_zero_of_frob`), so it is a coboundary on
`G_{K_v}` (`law_vanish_inertia_iff_coboundary`). -/
theorem resSplit_comp_of_frobCriterion (hϖ : Irreducible ϖ) {ρ σ : G →* M₂} {P : M₂}
    (hP : P.det ≠ 0) (hρσ : ∀ g, ρ g * P = P * σ g) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (hσ : ∀ g, ϖ ∣ σ g 1 0)
    (hdiag : ∀ g, residue O (σ g 0 0) = residue O (ρ g 0 0) ∧
      residue O (σ g 1 1) = residue O (ρ g 1 1))
    {ι : Field.absoluteGaloisGroup Kv →* G}
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (ρ.comp ι) m : Set (Field.absoluteGaloisGroup Kv)))
    (hF : FrobCriterion hϖ ρ hc ι) : ResSplit (σ.comp ι) := by
  obtain ⟨hw, hu, σF, hσF, hF1, hFq⟩ := hF
  have hψ : ∀ g, extChar hϖ ρ hc g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, (hdiag g).1, (hdiag g).2]
  have hσ' : ∀ h, ϖ ∣ (σ.comp ι) h 1 0 := fun h ↦ hσ (ι h)
  have hψ' : ∀ h, ((extChar hϖ ρ hc).comp ι) h =
      resA (σ.comp ι) h * (resD (σ.comp ι) h)⁻¹ := fun h ↦ hψ (ι h)
  rw [← extFun_mem_coboundaries₁_iff hϖ (σ.comp ι) hσ' hψ', mem_coboundaries₁_charRep_iff]
  have hlaw := cocycleLaw_of_mem (extFun_mem_cocycles₁ hϖ (σ.comp ι) hσ' hψ')
  have hcl : IsLocallyConstant (extFun (σ.comp ι)) :=
    isLocallyConstant_extFun hϖ hP (fun g ↦ hρσ (ι g)) (hU _ (mul_ne_zero hϖ.ne_zero hP))
  have hψl : IsLocallyConstant ((extChar hϖ ρ hc).comp ι) :=
    isLocallyConstant_extChar hϖ (ρ.comp ι) (fun g ↦ hc (ι g)) (hU ϖ hϖ.ne_zero)
  refine (law_vanish_inertia_iff_coboundary hlaw hcl hψl hσF hF1
    fun t ht ↦ extChar_eq_one_of_unipotent hϖ ρ hc (hu t ht)).1 fun t ht ↦ ?_
  refine law_eq_zero_of_frob hlaw (extChar_eq_one_of_unipotent hϖ ρ hc (hu t ht))
    (F := σF) (q := Nat.card 𝓀[Kv]) ?_ hFq
  have hrel := map_frob_conj_eq_pow (ρ.comp ι) (fun g hg ↦ hw g hg) hσF ht
  have hx := conj_eq_of_eq hP (ρ := ρ.comp ι) (σ := σ.comp ι) (fun g ↦ hρσ (ι g))
    (x := σF * t * σF⁻¹) (y := t ^ Nat.card 𝓀[Kv]) (by rw [hrel, map_pow])
  unfold extFun resB resD
  rw [hx]

/-- **Witness for `FrobCriterion`**: an unramified local shape with `ψ(Frob) ∉ {1, q}`. -/
theorem frobCriterion_of_unramified (hϖ : Irreducible ϖ) {ρ : G →* M₂} (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {ι : Field.absoluteGaloisGroup Kv →* G} (hI : ∀ t ∈ inertiaSubgroup Kv, ρ (ι t) = 1)
    {σF : Field.absoluteGaloisGroup Kv} (hσF : IsArithFrobeniusLift Kv σF)
    (h1 : extChar hϖ ρ hc (ι σF) ≠ 1) (hq : extChar hϖ ρ hc (ι σF) ≠ Nat.card 𝓀[Kv]) :
    FrobCriterion hϖ ρ hc ι where
  wild g hg := hI g (wildInertiaSubgroup_le_inertiaSubgroup Kv hg)
  unipotent t ht := by rw [hI t ht, sub_self, sq, mul_zero]
  frob := ⟨σF, hσF, h1, hq⟩

end frob

end lattice

/-! ## On `G_{K,S}`: unramified outside `S` -/

section galoisS

variable (K : Type u) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

local notation "G_KS" => galoisGroupS K (SeparableClosure K) S


/-- **Every class of `G_{K,S}` is unramified outside `S`**: at `v ∉ S` the decomposition map kills
inertia, so the restriction lies in `H¹_ur(K_v, κ(ψ))`. -/
theorem charLocalRes_mem_unramifiedH1_of_not_mem {κ : Type u} [Field κ] {ψ : G_KS →* κ}
    [ContinuousSMul G_KS (CharMod ψ)] {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (c : H1 G_KS (CharMod ψ)) :
    charLocalRes ψ (localToGaloisGroupS K S v τ) c ∈ unramifiedH1 (v.adicCompletion K)
      (CharMod (ψ.comp (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS))) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [mem_unramifiedH1_iff, charLocalRes_mk, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨0, fun t ↦ ?_⟩
  rw [smul_zero, sub_zero]
  have h1 := congrFun (coe_cocyclesMap1 (AbsoluteGaloisGroup (v.adicCompletion K))
    (CharMod (ψ.comp (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)))
    (separableClosureInertiaSubgroup (v.adicCompletion K))
    (CharMod (ψ.comp (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)))
    (ContinuousMonoidHom.subgroupSubtype _) (AddMonoidHom.id _)
    continuous_of_discreteTopology (fun _ _ ↦ rfl)
    (cocyclesMap1 G_KS (CharMod ψ) (AbsoluteGaloisGroup (v.adicCompletion K))
      (CharMod (ψ.comp (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)))
      (localToGaloisGroupS K S v τ) (AddMonoidHom.id κ)
      continuous_of_discreteTopology (fun _ _ ↦ rfl) z)) t
  have h2 := (congrFun (coe_cocyclesMap1 G_KS (CharMod ψ) (AbsoluteGaloisGroup (v.adicCompletion K))
    (CharMod (ψ.comp (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)))
    (localToGaloisGroupS K S v τ) (AddMonoidHom.id κ)
    continuous_of_discreteTopology (fun _ _ ↦ rfl) z) t.1).trans
    (cochainsMap1_apply _ _ _ _)
  rw [h1, cochainsMap1_apply, AddMonoidHom.id_apply]
  change (0 : CharMod _) = _
  rw [show (ContinuousMonoidHom.subgroupSubtype
      (separableClosureInertiaSubgroup (v.adicCompletion K)) :
      _ →* AbsoluteGaloisGroup (v.adicCompletion K)) t = t.1 from rfl, h2]
  change (0 : CharMod ψ) = z.1 (localToGaloisGroupS K S v τ t.1)
  rw [localToGaloisGroupS_eq_one_of_mem_inertia K hv τ t.2, map_one_of_mem_Z1 z.2]

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "G_K" => AbsoluteGaloisGroup K

/-- **The Selmer group of `G_{K,S}` is finite** for `S` finite and `k` finite. -/
theorem finite_selmerH1_galoisGroupS [Finite (ResidueField O)] (hSfin : S.Finite)
    (ψ : G_KS →* ResidueField O) [ContinuousSMul G_KS (CharMod ψ)] {V : Type*}
    {Dv : V → Type u} [∀ v, Group (Dv v)] [∀ v, TopologicalSpace (Dv v)] (ι : ∀ v, Dv v →ₜ* G_KS)
    (L : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G_KS))))) :
    Finite (selmerH1 ψ ι L) := by
  have := finite_H1_charMod K S hSfin ψ
  infer_instance

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem dvd_galRepS_one_zero {ρ : G_K →* M₂} (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) (h : G_KS) : ϖ ∣ galRepS K S ρ hS h 1 0 := by
  obtain ⟨g, rfl⟩ := resS_surjective K S h
  rw [galRepS_resS]
  exact hc g

/-- `k(ā/d̄)` of `ρ_S` is a continuous `G_{K,S}`-module when `ρ` is continuous. -/
theorem continuousSMul_charMod_galRepS (hϖ : Irreducible ϖ) {ρ : G_K →* M₂}
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K))
    (hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0) :
    ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)) :=
  continuousSMul_charMod
    (isOpen_ker_extChar hϖ _ hcS (isOpen_congrSubgroup_galRepS K S ρ hS (hU ϖ hϖ.ne_zero)))

/-- **One lattice for every place.** The lattice of Ribet's lemma for `ρ_S` gives a nonzero
continuous class of `G_{K,S}` whose restriction along any local map `ι` vanishes exactly when the
reduction of `σ ∘ ι` splits. The lattice is chosen once, before any place. -/
theorem ribet_class_selmer (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K))
    (hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0)
    [ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))] {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G_KS →* M₂), P.det ≠ 0 ∧ (∀ h, galRepS K S ρ hS h * P = P * σ h) ∧
      (∀ h, ϖ ∣ σ h 1 0 ∧ residue O (σ h 0 0) = residue O (galRepS K S ρ hS h 0 0) ∧
        residue O (σ h 1 1) = residue O (galRepS K S ρ hS h 1 1)) ∧
      ∃ z : Z1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)),
        z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ≠ 0 ∧
        ∀ {D : Type u} [Group D] [TopologicalSpace D] (ι : D →ₜ* G_KS),
          charLocalRes _ ι (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) = 0 ↔
            ResSplit (σ.comp (ι : D →* G_KS)) := by
  have hspanS : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
      Submodule.span O (Set.range (galRepS K S ρ hS)) := by
    rw [galRepS, range_descend]
    exact hspan
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ (galRepS K S ρ hS) hcS hb hspanS
  have hσ : ∀ g, ϖ ∣ σ g 1 0 := fun g ↦ (hdiag g).1
  have hψ : ∀ g, extChar hϖ (galRepS K S ρ hS) hcS g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, (hdiag g).2.1, (hdiag g).2.2]
  have hUS : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (galRepS K S ρ hS) m : Set G_KS) :=
    fun m hm ↦ isOpen_congrSubgroup_galRepS K S ρ hS (hU m hm)
  have hloc := isLocallyConstant_extFun hϖ hP hρσ (hUS _ (mul_ne_zero hϖ.ne_zero hP))
  refine ⟨P, σ, hP, hρσ, hdiag, contExtCocycle hϖ σ hσ hψ hloc, rfl,
    fun h ↦ hns ((H1pi_contExtCocycle_eq_zero_iff hϖ σ hσ hψ hloc).1 h), fun {D} _ _ ι ↦ ?_⟩
  have hψ' : ∀ d, ((extChar hϖ (galRepS K S ρ hS) hcS).comp (ι : D →* G_KS)) d =
      resA (σ.comp (ι : D →* G_KS)) d * (resD (σ.comp (ι : D →* G_KS)) d)⁻¹ := fun d ↦ hψ (ι d)
  rw [charLocalRes_mk_eq_zero_iff, ← extFun_mem_coboundaries₁_iff hϖ (σ.comp (ι : D →* G_KS))
    (fun d ↦ hσ (ι d)) hψ', mem_coboundaries₁_charRep_iff]
  rfl

/-- **The Ribet class in a Selmer group.** Fix decomposition maps `ι_v : G_{K_v} → G_{K,S}` and
local conditions `L v`. Suppose at each finite place `v` one of:
* `L v` is everything (relaxed);
* `v ∉ S` and `L v` contains the unramified classes;
* `ρ_S ∘ ι_v` has an ordinary line (`HasOrdinaryLine`);
* `ρ_S ∘ ι_v` satisfies the Frobenius criterion (`FrobCriterion`, on Mathlib's `G_{K_v}`, through
  TauCeti's `absoluteGaloisGroupRestrictEquiv`).

Then one lattice gives a nonzero continuous class of `G_{K,S}` in the Selmer group `H¹_L`. -/
theorem ribet_class_mem_selmerH1 (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K))
    (hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0)
    [ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))] {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (L : ∀ v : HeightOneSpectrum (𝓞 K), AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion K))
      (CharMod ((extChar hϖ (galRepS K S ρ hS) hcS).comp
        (localToGaloisGroupS K S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)))))
    (hL : ∀ v, L v = ⊤ ∨ (v ∉ S ∧ unramifiedH1 (v.adicCompletion K) _ ≤ L v) ∨
      HasOrdinaryLine (galRepS K S ρ hS)
        (localToGaloisGroupS K S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS) ∨
      FrobCriterion hϖ (galRepS K S ρ hS) hcS
        (((localToGaloisGroupS K S v (τ v)).comp
          (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) :
            Field.absoluteGaloisGroup (v.adicCompletion K) →ₜ*
              AbsoluteGaloisGroup (v.adicCompletion K))) :
          Field.absoluteGaloisGroup (v.adicCompletion K) →* G_KS)) :
    ∃ (P : M₂) (σ : G_KS →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS K S g)) ∧
      ∃ z : Z1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)),
        z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ≠ 0 ∧
        (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ∈
          selmerH1 _ (fun v ↦ localToGaloisGroupS K S v (τ v)) L := by
  obtain ⟨P, σ, hP, hρσ, hdiag, z, hz, hz0, hres⟩ :=
    ribet_class_selmer K S hϖ ρ hS hU hcS hb hspan
  refine ⟨P, σ, hP, fun g ↦ by rw [← hρσ, galRepS_resS], z, hz, hz0,
    mem_selmerH1_iff.2 fun v ↦ ?_⟩
  rcases hL v with h | ⟨hv, h⟩ | h | h
  · rw [h]
    exact AddSubgroup.mem_top _
  · exact h (charLocalRes_mem_unramifiedH1_of_not_mem K S hv (τ v) _)
  · rw [(hres _).2 (resSplit_comp_of_hasOrdinaryLine hϖ hP hρσ (fun g ↦ (hdiag g).1)
      (fun g ↦ (hdiag g).2.1) h)]
    exact zero_mem _
  · set ι' := (localToGaloisGroupS K S v (τ v)).comp
      (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →ₜ*
          AbsoluteGaloisGroup (v.adicCompletion K))
    have hUS : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (galRepS K S ρ hS) m : Set G_KS) :=
      fun m hm ↦ isOpen_congrSubgroup_galRepS K S ρ hS (hU m hm)
    have hU' : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ((galRepS K S ρ hS).comp
        (ι' : Field.absoluteGaloisGroup (v.adicCompletion K) →* G_KS)) m :
          Set (Field.absoluteGaloisGroup (v.adicCompletion K))) :=
      fun m hm ↦ (hUS m hm).preimage ι'.continuous
    have hsplit' := resSplit_comp_of_frobCriterion hϖ hP hρσ hcS (fun g ↦ (hdiag g).1)
      (fun g ↦ (hdiag g).2) hU' h
    have hsplit : ResSplit (σ.comp
        (localToGaloisGroupS K S v (τ v) : AbsoluteGaloisGroup (v.adicCompletion K) →* G_KS)) :=
      resSplit_comp_of_surjective
        (π := (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) :
          Field.absoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup (v.adicCompletion K)))
        (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).surjective hsplit'
    rw [(hres _).2 hsplit]
    exact zero_mem _

end galoisS

end TauTrack.GaloisSelmer
