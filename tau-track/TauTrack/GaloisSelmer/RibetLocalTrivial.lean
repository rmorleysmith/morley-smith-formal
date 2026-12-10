module

public import TauTrack.GaloisSelmer.RibetLocalGalois
public import Mathlib.NumberTheory.Bernoulli

/-!
# Locally trivial at `q` iff unramified at `q`

Step 3 (b′) of S74 (`docs/S74-GALOIS-SELMER.md`). At a place `v ∤ ℓ` where the character `ψ` of the
Ribet class is unramified and `ψ(Frob_v) ≠ 1`, the restriction of the class to the decomposition
group is zero exactly when the class vanishes on inertia: `H¹_ur(G_{K_v}, k(ψ)) = 0` when
`ψ(Frob) ≠ 1`.

* `law_inv`, `lawKernel`: the zero set of a cocycle is a subgroup.
* `law_sub_coboundary`, **`law_eq_coboundary_of_mem_sup`**: if `c` vanishes on a subgroup `J` where
  `ψ = 1` and `ψ(F) ≠ 1`, then `c = d x` on `⟨F⟩ ⊔ J`, with `x = c(F)/(ψ(F) − 1)`.
* **`law_vanish_iff_coboundary`**: for locally constant `c`, `ψ` and `⟨F⟩ ⊔ J` dense, `c` vanishes
  on `J` iff `c` is a coboundary on all of `G`.
* **`law_vanish_inertia_iff_coboundary`**: the local Galois case, with TauCeti's
  `topologicalClosure_zpowers_sup_inertiaSubgroup` (a Frobenius lift and inertia generate `G_{K_v}`
  topologically).
* `extChar_eq_one_of_mem_congrSubgroup`, `isLocallyConstant_extChar`: `ψ = ā/d̄` is locally
  constant.
* `resCocycle`, `H1π_resCocycle_eq_zero_iff`: restriction of a cocycle along `ι : H → G`.
* **`ribet_class_res_eq_zero_iff_unramified`**: for a decomposition map `ι` with `ρ ∘ ι` continuous
  and unipotent on inertia and `ψ(ι σ_F) ≠ 1`, the nonzero Ribet class restricts to zero in
  `H¹(G_{K_v}, k(ψ))` iff it vanishes on `ι(I_v)`.
* **`ribet_class_res_eq_zero_at_place`**: if also `ψ(ι σ_F) ≠ q` (and `ρ ∘ ι` kills wild inertia),
  the restriction is zero.
* `examples_frob_ne_one`, `not_dvd_bernoulli_four_num`: for `(q, ℓ) = (5, 13)` and `(11, 61)`,
  `q³ ≢ 1`, so both `χ̄^{±3}` classes have `ψ(Frob_q) ≠ 1`; and `ℓ ∤ num(B₄) = −1`.

So for `5.4.a.a` mod 13 and `11.4.a.a` mod 61: the `χ̄³` class is locally trivial at `q`, and the
`χ̄⁻³` class is locally trivial at `q` iff it is unramified at `q`. That it is in fact ramified is
argued in `docs/S74-GALOIS-SELMER.md` from Fontaine–Laffaille at `ℓ` and Herbrand's theorem
(`ℓ ∤ B₄`), which are cited, not formalised.

Classical: `H¹_ur(K_v, M) = M/(Frob − 1)M` for unramified `M` (Serre, *Galois cohomology*,
II.5.5; Neukirch–Schmidt–Wingberg (7.2.15)) `[memory]`. Here only the cocycle computation is used.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology
open TauCeti ValuativeRel
open scoped Pointwise

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## Cocycles that vanish on a subgroup -/

section law

variable {κ : Type*} [Field κ] {G : Type*} [Group G] {ψ : G →* κ} {c : G → κ}

theorem law_inv (hc : ∀ g h, c (g * h) = ψ g * c h + c g) (g : G) :
    c g⁻¹ = -(ψ g⁻¹ * c g) := by
  have := hc g⁻¹ g
  rw [inv_mul_cancel, law_one hc] at this
  linear_combination -this

/-- **The zero set of a cocycle is a subgroup.** -/
def lawKernel (hc : ∀ g h, c (g * h) = ψ g * c h + c g) : Subgroup G where
  carrier := {g | c g = 0}
  one_mem' := law_one hc
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [hc, ha, hb, mul_zero, add_zero]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [law_inv hc, ha, mul_zero, neg_zero]

/-- Subtracting a coboundary keeps the cocycle law. -/
theorem law_sub_coboundary (hc : ∀ g h, c (g * h) = ψ g * c h + c g) (x : κ) (g h : G) :
    c (g * h) - (ψ (g * h) * x - x) = ψ g * (c h - (ψ h * x - x)) + (c g - (ψ g * x - x)) := by
  rw [hc, map_mul]
  ring

/-- **On `⟨F⟩ ⊔ J` the cocycle is the coboundary of `c(F)/(ψ(F) − 1)`**, when `c` vanishes on `J`,
`ψ = 1` on `J` and `ψ(F) ≠ 1`. -/
theorem law_eq_coboundary_of_mem_sup (hc : ∀ g h, c (g * h) = ψ g * c h + c g) {F : G}
    {J : Subgroup G} (hF : ψ F ≠ 1) (hψJ : ∀ t ∈ J, ψ t = 1) (hcJ : ∀ t ∈ J, c t = 0) {g : G}
    (hg : g ∈ Subgroup.zpowers F ⊔ J) :
    c g = ψ g * (c F / (ψ F - 1)) - c F / (ψ F - 1) := by
  set x := c F / (ψ F - 1) with hx
  have hle : Subgroup.zpowers F ⊔ J ≤
      lawKernel (c := fun g ↦ c g - (ψ g * x - x)) (law_sub_coboundary hc x) := by
    refine sup_le ?_ fun t ht ↦ ?_
    · rw [Subgroup.zpowers_le]
      show c F - (ψ F * x - x) = 0
      have h1 : ψ F - 1 ≠ 0 := sub_ne_zero.mpr hF
      rw [show ψ F * x - x = (ψ F - 1) * x by ring, hx, mul_div_cancel₀ _ h1, sub_self]
    · show c t - (ψ t * x - x) = 0
      rw [hcJ t ht, hψJ t ht]
      ring
  exact sub_eq_zero.mp (hle hg)

/-- **Vanishing on `J` iff a coboundary**, for locally constant `c` and `ψ` and `⟨F⟩ ⊔ J` dense. -/
theorem law_vanish_iff_coboundary [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : ∀ g h, c (g * h) = ψ g * c h + c g) (hcl : IsLocallyConstant c)
    (hψl : IsLocallyConstant ψ) {F : G} {J : Subgroup G} (hF : ψ F ≠ 1)
    (hψJ : ∀ t ∈ J, ψ t = 1) (htop : (Subgroup.zpowers F ⊔ J).topologicalClosure = ⊤) :
    (∀ t ∈ J, c t = 0) ↔ ∃ x, ∀ g, c g = ψ g * x - x := by
  constructor
  · intro hcJ
    refine ⟨c F / (ψ F - 1), fun g ↦ ?_⟩
    set x := c F / (ψ F - 1)
    have hcl' : IsClosed {g | c g - (ψ g * x - x) = 0} :=
      (hcl.comp₂ hψl fun a b ↦ a - (b * x - x)).isClosed_fiber 0
    have hsub : ((Subgroup.zpowers F ⊔ J : Subgroup G) : Set G) ⊆
        {g | c g - (ψ g * x - x) = 0} := fun g hg ↦
      sub_eq_zero.mpr (law_eq_coboundary_of_mem_sup hc hF hψJ hcJ hg)
    have hg : g ∈ ((Subgroup.zpowers F ⊔ J).topologicalClosure : Set G) := by
      rw [htop]
      exact Set.mem_univ g
    rw [Subgroup.topologicalClosure_coe] at hg
    exact sub_eq_zero.mp (closure_minimal hsub hcl' hg)
  · rintro ⟨x, hx⟩ t ht
    rw [hx, hψJ t ht]
    ring

end law

/-! ## On the local Galois group -/

section localGalois

variable {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv]

/-- **`H¹_ur = 0` when `ψ(Frob) ≠ 1`**: a locally constant cocycle of an unramified character with
`ψ(σ_F) ≠ 1` vanishes on inertia iff it is a coboundary on `G_{K_v}`. -/
theorem law_vanish_inertia_iff_coboundary {κ : Type*} [Field κ]
    {ψ : Field.absoluteGaloisGroup Kv →* κ} {c : Field.absoluteGaloisGroup Kv → κ}
    (hc : ∀ g h, c (g * h) = ψ g * c h + c g) (hcl : IsLocallyConstant c)
    (hψl : IsLocallyConstant ψ) {σF : Field.absoluteGaloisGroup Kv}
    (hσF : IsArithFrobeniusLift Kv σF) (hF : ψ σF ≠ 1)
    (hψI : ∀ t ∈ inertiaSubgroup Kv, ψ t = 1) :
    (∀ t ∈ inertiaSubgroup Kv, c t = 0) ↔ ∃ x, ∀ g, c g = ψ g * x - x :=
  law_vanish_iff_coboundary hc hcl hψl hF hψI
    (IsArithFrobeniusLift.topologicalClosure_zpowers_sup_inertiaSubgroup hσF)

end localGalois

/-! ## The character is locally constant -/

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

section char

variable {G : Type u} [Group G]

theorem extChar_eq_one_of_mem_congrSubgroup (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {n : G} (hn : n ∈ congrSubgroup ρ ϖ) : extChar hϖ ρ hc n = 1 := by
  have h0 : residue O (ρ n 0 0) = 1 := by
    have := residue_eq_zero_of_dvd hϖ (hn 0 0)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_eq_zero] at this
  have h1 : residue O (ρ n 1 1) = 1 := by
    have := residue_eq_zero_of_dvd hϖ (hn 1 1)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_eq_zero] at this
  rw [extChar_apply, resA, resD, h0, h1, inv_one, mul_one]

/-- **`ψ = ā/d̄` is locally constant** when the congruence subgroup mod `ϖ` is open. -/
theorem isLocallyConstant_extChar [TopologicalSpace G] [IsTopologicalGroup G]
    (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (hU : IsOpen (congrSubgroup ρ ϖ : Set G)) : IsLocallyConstant (extChar hϖ ρ hc) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨g • (congrSubgroup ρ ϖ : Set G), hU.leftCoset g,
    ⟨1, (congrSubgroup ρ ϖ).one_mem, by simp⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  show extChar hϖ ρ hc (g * n) = extChar hϖ ρ hc g
  rw [map_mul, extChar_eq_one_of_mem_congrSubgroup hϖ ρ hc hn, mul_one]

end char

/-! ## Restriction of a cocycle -/

section res

variable {κ : Type u} [Field κ] {G : Type u} [Group G] {H : Type u} [Group H]

/-- **Restriction of a 1-cocycle along `ι : H → G`.** -/
noncomputable def resCocycle (ι : H →* G) {ψ : G →* κ} (z : cocycles₁ (charRep.{u} ψ)) :
    cocycles₁ (charRep.{u} (ψ.comp ι)) :=
  ⟨fun h ↦ z (ι h), by
    rw [mem_cocycles₁_iff]
    intro g h
    have := (mem_cocycles₁_iff (A := charRep.{u} ψ) z).1 z.2 (ι g) (ι h)
    rw [charRep_ρ_apply] at this
    rw [charRep_ρ_apply, MonoidHom.comp_apply, map_mul]
    exact this⟩

theorem resCocycle_apply (ι : H →* G) {ψ : G →* κ} (z : cocycles₁ (charRep.{u} ψ)) (h : H) :
    resCocycle ι z h = z (ι h) := rfl

/-- **The restricted class vanishes iff the restricted cocycle is a coboundary.** -/
theorem H1π_resCocycle_eq_zero_iff (ι : H →* G) {ψ : G →* κ} (z : cocycles₁ (charRep.{u} ψ)) :
    H1π (charRep.{u} (ψ.comp ι)) (resCocycle ι z) = 0 ↔
      ∃ x, ∀ h, z (ι h) = ψ (ι h) * x - x := by
  rw [H1π_eq_zero_iff]
  unfold coboundaries₁
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun h ↦ ?_⟩
    have := congrFun hx h
    rw [d₀₁_hom_apply, charRep_ρ_apply] at this
    exact this.symm
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun h ↦ ?_⟩
    rw [d₀₁_hom_apply, charRep_ρ_apply]
    exact (hx h).symm

end res

/-! ## The Ribet class at a place: locally trivial iff unramified -/

section place

variable {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv]
variable {G : Type u} [Group G]

/-- **Locally trivial iff unramified.** Let `ι : G_{K_v} → G` be a decomposition map with `ρ ∘ ι`
continuous (congruence subgroups open) and unipotent on inertia, and `σ_F` an arithmetic Frobenius
lift with `ψ(ι σ_F) ≠ 1`, `ψ = ā/d̄`. Then the nonzero Ribet class of `ribet_class` restricts to zero
in `H¹(G_{K_v}, k(ψ))` iff its cocycle vanishes on `ι(I_v)`. -/
theorem ribet_class_res_eq_zero_iff_unramified (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ι : Field.absoluteGaloisGroup Kv →* G)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (ρ.comp ι) m : Set (Field.absoluteGaloisGroup Kv)))
    (hu : ∀ t ∈ inertiaSubgroup Kv, (ρ (ι t) - 1) ^ 2 = 0)
    {σF : Field.absoluteGaloisGroup Kv} (hσF : IsArithFrobeniusLift Kv σF)
    (hF1 : extChar hϖ ρ hc (ι σF) ≠ 1) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧
        (H1π (charRep.{u} ((extChar hϖ ρ hc).comp ι)) (resCocycle ι z) = 0 ↔
          ∀ t ∈ inertiaSubgroup Kv, z (ι t) = 0) := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0⟩ := ribet_class hϖ ρ hc hb hspan
  refine ⟨P, σ, hP, hρσ, z, hz, hz0, ?_⟩
  have hc' : ∀ g, ϖ ∣ (ρ.comp ι) g 1 0 := fun g ↦ hc (ι g)
  have hψl : IsLocallyConstant ((extChar hϖ ρ hc).comp ι) :=
    isLocallyConstant_extChar hϖ (ρ.comp ι) hc' (hU ϖ hϖ.ne_zero)
  have hcl : IsLocallyConstant fun g ↦ z (ι g) := by
    have hρσ' : ∀ g, (ρ.comp ι) g * P = P * (σ.comp ι) g := fun g ↦ hρσ (ι g)
    have := isLocallyConstant_extFun hϖ hP hρσ'
      (hU _ (mul_ne_zero hϖ.ne_zero hP))
    have e : (fun g ↦ z (ι g)) = extFun (σ.comp ι) := funext fun g ↦ by
      show (⇑z) (ι g) = _
      rw [hz]
      rfl
    rw [e]
    exact this
  have hlaw : ∀ g h, z (ι (g * h)) = (extChar hϖ ρ hc).comp ι g * z (ι h) + z (ι g) := by
    intro g h
    rw [map_mul]
    exact cocycleLaw_of_mem z.2 (ι g) (ι h)
  rw [H1π_resCocycle_eq_zero_iff,
    law_vanish_inertia_iff_coboundary (c := fun g ↦ z (ι g)) hlaw hcl hψl hσF hF1
      fun t ht ↦ extChar_eq_one_of_unipotent hϖ ρ hc (hu t ht)]
  rfl

/-- **Locally trivial when `ψ(Frob) ∉ {1, q}`.** With also `ρ ∘ ι` trivial on wild inertia and
`ψ(ι σ_F) ≠ q`, the nonzero Ribet class restricts to zero in `H¹(G_{K_v}, k(ψ))`. -/
theorem ribet_class_res_eq_zero_at_place (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ι : Field.absoluteGaloisGroup Kv →* G)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (ρ.comp ι) m : Set (Field.absoluteGaloisGroup Kv)))
    (hw : ∀ g ∈ wildInertiaSubgroup Kv, ρ (ι g) = 1)
    (hu : ∀ t ∈ inertiaSubgroup Kv, (ρ (ι t) - 1) ^ 2 = 0)
    {σF : Field.absoluteGaloisGroup Kv} (hσF : IsArithFrobeniusLift Kv σF)
    (hF1 : extChar hϖ ρ hc (ι σF) ≠ 1) (hF : extChar hϖ ρ hc (ι σF) ≠ Nat.card 𝓀[Kv]) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧
        H1π (charRep.{u} ((extChar hϖ ρ hc).comp ι)) (resCocycle ι z) = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0, hiff⟩ :=
    ribet_class_res_eq_zero_iff_unramified hϖ ρ hc hb hspan ι hU hu hσF hF1
  refine ⟨P, σ, hP, hρσ, z, hz, hz0, hiff.mpr fun t ht ↦ ?_⟩
  -- the Frobenius criterion on the same cocycle
  have hlaw := cocycleLaw_of_mem z.2
  refine law_eq_zero_of_frob hlaw (extChar_eq_one_of_unipotent hϖ ρ hc (hu t ht))
    (F := ι σF) (q := Nat.card 𝓀[Kv]) ?_ hF
  show (⇑z) (ι σF * ι t * (ι σF)⁻¹) = (⇑z) (ι t ^ Nat.card 𝓀[Kv])
  rw [hz]
  unfold extFun resB resD
  have hrel := map_frob_conj_eq_pow (ρ.comp ι) (fun g hg ↦ hw g hg) hσF ht
  simp only [MonoidHom.comp_apply, map_mul, map_inv] at hrel
  rw [conj_eq_of_eq hP hρσ (x := ι σF * ι t * (ι σF)⁻¹) (y := ι t ^ Nat.card 𝓀[Kv])
    (by rw [map_mul, map_mul, hrel, map_pow])]

end place

/-! ## The numerical inputs for the two examples -/

/-- `q⁻³ ≠ 1` iff `q³ ≠ 1`. -/
theorem inv_pow_three_ne_one_iff {k : Type*} [Field k] {x : k} :
    (x ^ 3)⁻¹ ≠ 1 ↔ x ^ 3 ≠ 1 := by
  rw [Ne, inv_eq_one]

/-- In characteristic `ℓ`, `q³ ≠ 1` unless `ℓ ∣ q³ − 1`. -/
theorem natCast_pow_three_ne_one {k : Type*} [Field k] (ℓ : ℕ) [CharP k ℓ] {q : ℕ}
    (h : ¬ (ℓ : ℤ) ∣ (q : ℤ) ^ 3 - 1) : (q : k) ^ 3 ≠ 1 := by
  intro hq
  apply h
  rw [← CharP.intCast_eq_zero_iff k ℓ]
  push_cast
  rw [hq, sub_self]

/-- **`ψ(Frob_q) ≠ 1` for both twists in both examples**: `13 ∤ 5³ − 1` and `61 ∤ 11³ − 1`. -/
theorem examples_frob_ne_one : ¬ (13 : ℤ) ∣ 5 ^ 3 - 1 ∧ ¬ (61 : ℤ) ∣ 11 ^ 3 - 1 := by
  norm_num

/-- **The arithmetic input to Herbrand's theorem at `k = 4`**: `num(B₄) = −1`, so no prime divides
it. -/
theorem not_dvd_bernoulli_four_num {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ (ℓ : ℤ) ∣ (bernoulli 4).num := by
  rw [bernoulli_four, show ((-30⁻¹ : ℚ)).num = -1 by norm_num, Int.dvd_neg]
  intro h
  exact hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end TauTrack.GaloisSelmer
