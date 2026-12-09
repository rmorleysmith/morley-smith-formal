module

public import TauTrack.LatticeWalks.RibetWalk
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# From a non-split lattice to a class in `H¹(G, k(ā/d̄))`

Step 3 of the Galois strand (an unpublished working note, `docs/S74-GALOIS-SELMER.md`). Let
`O` be a discrete valuation ring with uniformiser `ϖ` and residue field `k`, `G` a group, and
`σ : G → M₂(O)` multiplicative with upper-triangular reduction `σ̄ = (ā b̄; 0 d̄)`.

* `resA`, `resD`, `resB`: `ā`, `d̄`, `b̄`. `ā` and `d̄` are characters with values in `kˣ`
  (`resA_mul`, `resD_mul`, `resD_ne_zero`), and `b̄(gh) = ā(g)b̄(h) + b̄(g)d̄(h)` (`resB_mul`).
* `charRep ψ`: the one-dimensional representation `k(ψ)` of a character `ψ : G → k`, as a Mathlib
  `Rep`. `extChar` is `ψ = ā/d̄`, `extCharSwap` is `d̄/ā`.
* **`extFun_mem_cocycles₁`**: `c(g) = b̄(g)/d̄(g)` is a 1-cocycle of `k(ā/d̄)`.
* **`extFun_mem_coboundaries₁_iff`, `H1π_extCocycle_eq_zero_iff`**: its class in `H¹(G, k(ā/d̄))`
  vanishes iff the reduction splits (`ResSplit`, `LatticeWalks/RibetWalk.lean`).
* **`ribet_class`, `ribet_class_swap`, `ribet_class_both`**: with `ribet_lemma`, a nonzero
  class in `H¹(G, k(ā/d̄))`, and in `H¹(G, k(d̄/ā))` for the other order, both when
  `K[ρ(G)] = M₂(K)`. The characters are those of `ρ` itself.
* **`extFun_eq_of_dvd`**: the cocycle of the lattice `P O²` sees `ρ` only modulo `ϖ · det P`
  (`dvd_sub_of_conj`). So it is inflated from the image of `G` in `GL₂(O/ϖ det P)`.
* `conj_eq_one`, `extFun_mul_of_eq_one`, `extFun_eq_zero_of_eq_one`: where `ρ` is trivial (on
  inertia at a prime where `ρ` is unramified), every lattice is trivial and the cocycle vanishes and
  is constant on cosets.
* `congrSubgroup`, `extFun_mul_of_mem_congrSubgroup`, **`isLocallyConstant_extFun`**: the cocycle is
  constant on cosets of `{g : ρ(g) ≡ 1 mod ϖ det P}`, so locally constant when that subgroup is
  open (`ρ` continuous): a continuous cocycle into the discrete `k`.

Classical: the passage from a non-split extension of characters to a class in `H¹` is standard
(Ribet 1976, §2; Mazur–Wiles; see Bellaïche–Chenevier 2009, §1.5 `[memory]`). Here the cohomology is
Mathlib's `groupCohomology.H1`, abstract (not continuous) group cohomology; continuity is the
statement `isLocallyConstant_extFun`.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology
open scoped Pointwise

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type u} [Group G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- The one-dimensional representation `κ(ψ)` of a character `ψ : G →* κ`. -/
noncomputable abbrev charRep {κ : Type u} [Field κ] (ψ : G →* κ) : Rep.{u} κ G :=
  Rep.of ((algebraMap κ (Module.End κ κ) : κ →* Module.End κ κ).comp ψ)

theorem charRep_ρ_apply {κ : Type u} [Field κ] (ψ : G →* κ) (g : G) (x : κ) :
    (charRep ψ).ρ g x = ψ g * x := by
  change (algebraMap κ (Module.End κ κ) (ψ g)) x = _
  rw [Module.algebraMap_end_apply, smul_eq_mul]

/-! ## The diagonal characters and the extension function -/

/-- `ā(g)`, `d̄(g)`, `b̄(g)`: residues of the entries `(0,0)`, `(1,1)`, `(0,1)`. -/
noncomputable def resA (σ : G →* M₂) (g : G) : ResidueField O := residue O (σ g 0 0)
noncomputable def resD (σ : G →* M₂) (g : G) : ResidueField O := residue O (σ g 1 1)
noncomputable def resB (σ : G →* M₂) (g : G) : ResidueField O := residue O (σ g 0 1)

theorem resA_mul (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g h : G) :
    resA σ (g * h) = resA σ g * resA σ h := by
  simp only [resA, map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add,
    residue_eq_zero_of_dvd hϖ (hc h), mul_zero, add_zero]

theorem resD_mul (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g h : G) :
    resD σ (g * h) = resD σ g * resD σ h := by
  simp only [resD, map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add,
    residue_eq_zero_of_dvd hϖ (hc g), zero_mul, zero_add]

/-- `b̄(gh) = ā(g)b̄(h) + b̄(g)d̄(h)`. -/
theorem resB_mul (σ : G →* M₂) (g h : G) :
    resB σ (g * h) = resA σ g * resB σ h + resB σ g * resD σ h := by
  simp only [resA, resB, resD, map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add]

theorem resA_one (σ : G →* M₂) : resA σ 1 = 1 := by simp [resA]
theorem resD_one (σ : G →* M₂) : resD σ 1 = 1 := by simp [resD]

theorem resD_ne_zero (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g : G) :
    resD σ g ≠ 0 := by
  intro h
  have := resD_mul hϖ σ hc g g⁻¹
  rw [mul_inv_cancel, resD_one, h, zero_mul] at this
  exact one_ne_zero this

theorem resA_ne_zero (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g : G) :
    resA σ g ≠ 0 := by
  intro h
  have := resA_mul hϖ σ hc g g⁻¹
  rw [mul_inv_cancel, resA_one, h, zero_mul] at this
  exact one_ne_zero this

/-- **The character `ψ = ā/d̄`** of an upper-triangular reduction. -/
noncomputable def extChar (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) :
    G →* ResidueField O where
  toFun g := resA σ g * (resD σ g)⁻¹
  map_one' := by simp [resA_one, resD_one]
  map_mul' g h := by
    simp only [resA_mul hϖ σ hc, resD_mul hϖ σ hc, mul_inv]
    ring

theorem extChar_apply (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g : G) :
    extChar hϖ σ hc g = resA σ g * (resD σ g)⁻¹ := rfl

/-- **The character `ψ' = d̄/ā`**, for the other order. -/
noncomputable def extCharSwap (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) :
    G →* ResidueField O where
  toFun g := resD σ g * (resA σ g)⁻¹
  map_one' := by simp [resA_one, resD_one]
  map_mul' g h := by
    simp only [resA_mul hϖ σ hc, resD_mul hϖ σ hc, mul_inv]
    ring

theorem extCharSwap_apply (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) (g : G) :
    extCharSwap hϖ σ hc g = resD σ g * (resA σ g)⁻¹ := rfl

/-- **The extension function** `c(g) = b̄(g)/d̄(g)`. -/
noncomputable def extFun (σ : G →* M₂) (g : G) : ResidueField O := resB σ g * (resD σ g)⁻¹

/-- **The cocycle law.** For any character `ψ` equal to `ā/d̄` of `σ`, `c(gh) = ψ(g)c(h) + c(g)`. -/
theorem extFun_mem_cocycles₁ (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹) :
    extFun σ ∈ cocycles₁ (charRep ψ) := by
  rw [mem_cocycles₁_iff]
  intro g h
  rw [charRep_ρ_apply, hψ, extFun, extFun, extFun, resB_mul, resD_mul hϖ σ hc]
  have hg := resD_ne_zero hϖ σ hc g
  have hh := resD_ne_zero hϖ σ hc h
  field_simp

/-- **Coboundary iff split.** -/
theorem extFun_mem_coboundaries₁_iff (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹) :
    extFun σ ∈ coboundaries₁ (charRep.{u} ψ) ↔ ResSplit σ := by
  unfold coboundaries₁ ResSplit
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, fun g ↦ ?_⟩
    have := congrFun hx g
    rw [d₀₁_hom_apply, charRep_ρ_apply, hψ, extFun] at this
    have hg := resD_ne_zero hϖ σ hc g
    field_simp at this
    simp only [resA, resB, resD] at this
    linear_combination -this
  · rintro ⟨x, hx⟩
    refine ⟨-x, funext fun g ↦ ?_⟩
    rw [d₀₁_hom_apply, charRep_ρ_apply, hψ, extFun]
    have hg := resD_ne_zero hϖ σ hc g
    field_simp
    simp only [resA, resB, resD]
    linear_combination -(hx g)

/-- The extension function as a cocycle of `κ(ψ)`. -/
noncomputable def extCocycle (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹) :
    cocycles₁ (charRep.{u} ψ) :=
  ⟨extFun σ, extFun_mem_cocycles₁ hϖ σ hc hψ⟩

/-- **The class vanishes iff the reduction splits.** -/
theorem H1π_extCocycle_eq_zero_iff (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹) :
    H1π (charRep.{u} ψ) (extCocycle hϖ σ hc hψ) = 0 ↔ ResSplit σ := by
  rw [H1π_eq_zero_iff]
  exact extFun_mem_coboundaries₁_iff hϖ σ hc hψ

/-! ## Ribet's lemma, read in `H¹` -/

/-- **Ribet's lemma gives a nonzero class in `H¹(G, k(ā/d̄))`.** Under the hypotheses of
`ribet_lemma`, some lattice `P O²` has extension function `c(g) = b̄(g)/d̄(g)` a cocycle of the
character `ā/d̄` of `ρ`, with nonzero class. -/
theorem ribet_class (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 := by
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ ρ hc hb hspan
  have hσ : ∀ g, ϖ ∣ σ g 1 0 := fun g ↦ (hdiag g).1
  have hψ : ∀ g, extChar hϖ ρ hc g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, (hdiag g).2.1, (hdiag g).2.2]
  exact ⟨P, σ, hP, hρσ, extCocycle hϖ σ hσ hψ, rfl,
    fun h ↦ hns ((H1π_extCocycle_eq_zero_iff hϖ σ hσ hψ).mp h)⟩

/-- **The other order: a nonzero class in `H¹(G, k(d̄/ā))`**, from `ribet_lemma_swap`. -/
theorem ribet_class_swap (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (1 : Fin 2) (0 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extCharSwap hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extCharSwap hϖ ρ hc)) z ≠ 0 := by
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma_swap hϖ ρ hc hb hspan
  have hσ : ∀ g, ϖ ∣ σ g 1 0 := fun g ↦ (hdiag g).1
  have hψ : ∀ g, extCharSwap hϖ ρ hc g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extCharSwap_apply, resA, resD, resA, resD, (hdiag g).2.1, (hdiag g).2.2]
  exact ⟨P, σ, hP, hρσ, extCocycle hϖ σ hσ hψ, rfl,
    fun h ↦ hns ((H1π_extCocycle_eq_zero_iff hϖ σ hσ hψ).mp h)⟩

/-- **Both twists**, when the `O`-span of `ρ(G)` has full rank (`K[ρ(G)] = M₂(K)`). -/
theorem ribet_class_both (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0) (hspan : ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ)) :
    (∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), H1π _ z ≠ 0) ∧
      (∃ z : cocycles₁ (charRep.{u} (extCharSwap hϖ ρ hc)), H1π _ z ≠ 0) := by
  obtain ⟨-, -, -, -, z, -, hz⟩ := ribet_class hϖ ρ hc hb (hspan _)
  obtain ⟨-, -, -, -, z', -, hz'⟩ := ribet_class_swap hϖ ρ hc hb (hspan _)
  exact ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩

/-! ## The class sees `ρ` only modulo `ϖ · det P` -/

omit [IsDiscreteValuationRing O] in
/-- If `ρ(g) ≡ ρ(g′)` modulo `ϖ · det P`, then `σ(g) ≡ σ(g′)` modulo `ϖ`, for `ρ g · P = P · σ g`. -/
theorem dvd_sub_of_conj {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) {g g' : G} (hgg : ∀ i j, ϖ * P.det ∣ ρ g i j - ρ g' i j)
    (i j : Fin 2) : ϖ ∣ σ g i j - σ g' i j := by
  set M : M₂ := Matrix.of fun i j ↦ (hgg i j).choose
  have hD : ρ g - ρ g' = (ϖ * P.det) • M := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
    exact (hgg i j).choose_spec
  have h1 : P * (σ g - σ g') = (ρ g - ρ g') * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h, h]
  have key : P.det • (σ g - σ g') = (ϖ * P.det) • (P.adjugate * (M * P)) := by
    calc P.det • (σ g - σ g') = P.adjugate * (P * (σ g - σ g')) := by
          rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = P.adjugate * ((ρ g - ρ g') * P) := by rw [h1]
      _ = _ := by rw [hD, Matrix.smul_mul, Matrix.mul_smul]
  have := congrFun (congrFun key i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at this
  exact ⟨(P.adjugate * (M * P)) i j, mul_left_cancel₀ hP (by rw [this]; ring)⟩

theorem residue_eq_of_dvd_sub (hϖ : Irreducible ϖ) {x y : O} (h : ϖ ∣ x - y) :
    residue O x = residue O y := by
  rw [← sub_eq_zero, ← map_sub]
  exact residue_eq_zero_of_dvd hϖ h

/-- **The class is cut out by `ρ` modulo `ϖ · det P`**: if `ρ(g) ≡ ρ(g′)` there, then `c(g) = c(g′)`
(and the diagonal characters agree). So the cocycle is inflated from the image of `G` in
`GL₂(O/ϖ det P)`; in particular it is unramified wherever `ρ` is. -/
theorem extFun_eq_of_dvd (hϖ : Irreducible ϖ) {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) {g g' : G} (hgg : ∀ i j, ϖ * P.det ∣ ρ g i j - ρ g' i j) :
    extFun σ g = extFun σ g' ∧ resA σ g = resA σ g' ∧ resD σ g = resD σ g' := by
  have e := fun i j ↦ residue_eq_of_dvd_sub hϖ (dvd_sub_of_conj hP h hgg i j)
  simp only [extFun, resA, resB, resD, e, and_self]

omit [IsDiscreteValuationRing O] in
/-- Where `ρ` is trivial, so is `ρ` on every lattice. -/
theorem conj_eq_one {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0) (h : ∀ g, ρ g * P = P * σ g)
    {n : G} (hn : ρ n = 1) : σ n = 1 :=
  cancel_left hP (by rw [← h, hn, Matrix.one_mul, Matrix.mul_one])

/-- **Inflation.** If `ρ(n) = 1`, then `c(n) = 0` and `c(gn) = c(g)`: the cocycle of every lattice is
constant on cosets of the kernel of `ρ`. -/
theorem extFun_mul_of_eq_one {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) {n : G} (hn : ρ n = 1) (g : G) :
    extFun σ (g * n) = extFun σ g := by
  rw [extFun, extFun, resB, resD, resB, resD, map_mul, conj_eq_one hP h hn, Matrix.mul_one]

theorem extFun_eq_zero_of_eq_one {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) {n : G} (hn : ρ n = 1) : extFun σ n = 0 := by
  simp [extFun, resB, conj_eq_one hP h hn]

/-! ## The congruence subgroup and continuity -/

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem dvd_mul_entry {m : O} {A B : M₂} (hA : ∀ i j, m ∣ A i j) (i j : Fin 2) :
    m ∣ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_left (hA i l) _

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem dvd_mul_entry' {m : O} {A B : M₂} (hB : ∀ i j, m ∣ B i j) (i j : Fin 2) :
    m ∣ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hB l j) _

/-- **The congruence subgroup** `{g : ρ(g) ≡ 1 mod m}`. -/
def congrSubgroup (ρ : G →* M₂) (m : O) : Subgroup G where
  carrier := {g | ∀ i j, m ∣ (ρ g - 1) i j}
  one_mem' := by simp
  mul_mem' {g h} hg hh i j := by
    have e : ρ (g * h) - 1 = (ρ g - 1) * ρ h + (ρ h - 1) := by
      rw [map_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e, Matrix.add_apply]
    exact dvd_add (dvd_mul_entry hg i j) (hh i j)
  inv_mem' {g} hg i j := by
    have e : ρ g⁻¹ - 1 = -(ρ g⁻¹ * (ρ g - 1)) := by
      rw [Matrix.mul_sub, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]; abel
    rw [e, Matrix.neg_apply, dvd_neg]
    exact dvd_mul_entry' hg i j

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem mem_congrSubgroup {ρ : G →* M₂} {m : O} {g : G} :
    g ∈ congrSubgroup ρ m ↔ ∀ i j, m ∣ (ρ g - 1) i j := Iff.rfl

/-- **The cocycle is constant on cosets of the congruence subgroup modulo `ϖ · det P`.** -/
theorem extFun_mul_of_mem_congrSubgroup (hϖ : Irreducible ϖ) {ρ σ : G →* M₂} {P : M₂}
    (hP : P.det ≠ 0) (h : ∀ g, ρ g * P = P * σ g) {n : G}
    (hn : n ∈ congrSubgroup ρ (ϖ * P.det)) (g : G) : extFun σ (g * n) = extFun σ g := by
  refine (extFun_eq_of_dvd hϖ hP h fun i j ↦ ?_).1
  have e : ρ (g * n) - ρ g = ρ g * (ρ n - 1) := by
    rw [map_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [← Matrix.sub_apply, e]
  exact dvd_mul_entry' hn i j

/-- **Continuity.** If the congruence subgroup modulo `ϖ · det P` is open (for instance `ρ`
continuous for the `ϖ`-adic topology), the cocycle is locally constant, so continuous into the
discrete residue field. -/
theorem isLocallyConstant_extFun [TopologicalSpace G] [IsTopologicalGroup G]
    (hϖ : Irreducible ϖ) {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) (hU : IsOpen (congrSubgroup ρ (ϖ * P.det) : Set G)) :
    IsLocallyConstant (extFun σ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨g • (congrSubgroup ρ (ϖ * P.det) : Set G), hU.leftCoset g,
    ⟨1, (congrSubgroup ρ (ϖ * P.det)).one_mem, by simp⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  show extFun σ (g * n) = extFun σ g
  exact extFun_mul_of_mem_congrSubgroup hϖ hP h hn g

end TauTrack.GaloisSelmer
