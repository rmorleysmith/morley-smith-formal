module

public import TauCeti.Geometry.Hodge.Mixed.Bigrading
public import TauCeti.Geometry.Hodge.Mixed.Prod
public import TauTrack.MixedHodge.PointExtension
public import TauTrack.Siegel.Hodge
import Mathlib.Tactic

/-!
# Extensions of `ℤ(m)` by a mixed Hodge structure, on TauCeti's `MixedHodgeStructure`

`MixedHodge/PointExtension.lean` describes a point of a torus as an extension `E_z` through its period map. This file builds the
same object as a mixed Hodge structure in TauCeti's sense (weight filtration over `ℚ`, Hodge filtration over `ℂ`,
purity of every graded piece).

**The twist.** Let `X` be a mixed Hodge structure and `g` a complex automorphism of `X_ℂ` that acts trivially on the
weight-graded pieces: `(g − 1)W_k ⊂ W_{k−1}`. Then `(W, g·F)` is again a mixed Hodge structure (`twist`). The proof
moves Deligne's bigrading `I^{p,q}` of `X` by `g` and uses TauCeti's `ofIsHodgeBigrading`.

**The extension.** For `ζ ∈ W_{−2m−1}X_ℂ` the shear `(x, c) ↦ (x + c·ζ, c)` of `X_ℂ × ℂ` acts trivially on the graded
pieces of `X × ℤ(m)`. Its twist is `extension X m ζ`, an extension of `ℤ(m)` by `X`:

* `extension_WQ`: the weight filtration is that of the product.
* `mem_extension_F`: `(x, c) ∈ F^p` iff `x − c·ζ ∈ F^pX` and (`c = 0` when `p > −m`). For `m = 0`, `p = 0`:
  `F⁰` is the kernel of the twisted period map `(x, c) ↦ [x] − c·[ζ]` with values in `X_ℂ/F⁰`.
* `shearC_map_F_iff`: the shear by `μ` carries the Hodge filtration of `extension X m ζ` into that of
  `extension X m ζ'` iff `ζ' − ζ − μ ∈ F^{−m}X`.
* `exists_shear_iff_isExtIso`: for **integral** `μ`, such a shear exists iff the extensions `E_z`, `E_{z'}` of
  `MixedHodge/PointExtension.lean` are isomorphic, where `z, z'` are the classes of `ζ, ζ'` in `X_ℂ/F^{−m}` and the period map is
  `X_ℤ → X_ℂ/F^{−m}`.
* `extensionInl`, `extensionSnd`: the maps `X → extension X m ζ → ℤ(m)` are morphisms in TauCeti's sense, with
  composite zero.
* `shearC_rational_split`: **a torsion class splits over `ℚ`**: if `n·ζ` is integral modulo `F^{−m}`, the shear by the
  rational vector `−l/n` carries `F` of `extension X m ζ` into `F` of the split extension. TauCeti's morphisms are
  rational maps, so in its category these extensions are trivial; the integral statement is the one above.
* `siegelExtension Z ζ`: the example. For every `Z ∈ ℍ_n` and `ζ ∈ ℂ^{2n}`, the extension of `ℤ(−1)` by `H¹` of the
  torus `ℂⁿ/(ℤⁿ + Zℤⁿ)` (weights 1 and 2); `mem_siegelExtension_F_one` describes its `F¹`.

`tateMHS m` is the Tate structure through the public constructor `ofPure` (TauCeti's `tateMixed m` is the same
object; its body is not exposed).

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open TauCeti.Hodge

namespace TauTrack.MixedHodge

universe u v w

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-! ### Twisting a mixed Hodge structure -/

/-- A complex automorphism **acts trivially on the weight-graded pieces**: `(g − 1)W_k ⊂ W_{k−1}`. -/
def ActsTriviallyOnGraded (X : MixedHodgeStructure hℚ hℂ) (g : Vℂ ≃ₗ[ℂ] Vℂ) : Prop :=
  ∀ k, ∀ x ∈ X.WC k, g x - x ∈ X.WC (k - 1)

namespace ActsTriviallyOnGraded

variable {X : MixedHodgeStructure hℚ hℂ} {g : Vℂ ≃ₗ[ℂ] Vℂ}

theorem map_WC_le (hg : ActsTriviallyOnGraded X g) (k : ℤ) :
    (X.WC k).map (g : Vℂ →ₗ[ℂ] Vℂ) ≤ X.WC k := by
  rintro _ ⟨x, hx, rfl⟩
  have h := X.WC_monotone (show k - 1 ≤ k by omega) (hg k x hx)
  have h2 : g x = (g x - x) + x := by abel
  rw [LinearEquiv.coe_coe, h2]
  exact add_mem h hx

theorem le_map_WC (hg : ActsTriviallyOnGraded X g) (k : ℤ) :
    X.WC k ≤ (X.WC k).map (g : Vℂ →ₗ[ℂ] Vℂ) := by
  obtain ⟨m, hm⟩ := X.WC_bot
  rcases le_total k m with hkm | hmk
  · have h : X.WC k = ⊥ := eq_bot_mono (X.WC_monotone hkm) hm
    rw [h]
    exact bot_le
  · induction k, hmk using Int.leInduction with
    | base =>
      rw [hm]
      exact bot_le
    | succ n hmn ih =>
      intro x hx
      have hw : g x - x ∈ X.WC n := by
        have h := hg (n + 1) x hx
        rwa [add_sub_cancel_right] at h
      obtain ⟨w', hw', hgw'⟩ := ih hw
      refine ⟨x - w', sub_mem hx (X.WC_monotone (show n ≤ n + 1 by omega) hw'), ?_⟩
      rw [LinearEquiv.coe_coe] at hgw'
      rw [LinearEquiv.coe_coe, map_sub, hgw']
      abel

/-- `g` maps each step of the weight filtration onto itself. -/
theorem map_WC_eq (hg : ActsTriviallyOnGraded X g) (k : ℤ) :
    (X.WC k).map (g : Vℂ →ₗ[ℂ] Vℂ) = X.WC k :=
  le_antisymm (hg.map_WC_le k) (hg.le_map_WC k)

/-- **Deligne's bigrading moved by `g` is a Hodge bigrading for `(W, g·F)`.** -/
theorem isHodgeBigrading (hg : ActsTriviallyOnGraded X g) :
    IsHodgeBigrading hℚ hℂ X.WQ (fun p => (X.F p).map (g : Vℂ →ₗ[ℂ] Vℂ))
      (fun pq => (X.deligneSplittingFamily pq).map (g : Vℂ →ₗ[ℂ] Vℂ)) where
  iSupIndep :=
    X.isHodgeBigrading_deligneSplittingFamily.iSupIndep.map_orderIso (Submodule.orderIsoMapComap g)
  rationalToComplexSubmodule_eq_iSup k := by
    have h := X.isHodgeBigrading_deligneSplittingFamily.rationalToComplexSubmodule_eq_iSup k
    have h2 := hg.map_WC_eq k
    rw [MixedHodgeStructure.WC_def] at h2
    rw [← h2, h]
    simp only [Submodule.map_iSup]
  F_eq_iSup p := by
    rw [X.isHodgeBigrading_deligneSplittingFamily.F_eq_iSup p]
    simp only [Submodule.map_iSup]
  map_latticeConj_le pq := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hI := X.isHodgeBigrading_deligneSplittingFamily
    have hxW : x ∈ X.WC (pq.1 + pq.2) := hI.le_rationalToComplexSubmodule le_rfl hx
    have h1 : g x - x ∈ X.WC (pq.1 + pq.2 - 1) := hg _ x hxW
    have h2 : latticeConj hℂ (g x - x) ∈ X.WC (pq.1 + pq.2 - 1) := by
      rw [← X.WC_conj (pq.1 + pq.2 - 1)]
      exact Submodule.mem_map_of_mem h1
    have h3 := hI.map_latticeConj_le pq (Submodule.mem_map_of_mem hx)
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h3
    have hyW : y ∈ X.WC (pq.1 + pq.2) :=
      hI.le_rationalToComplexSubmodule (show pq.swap.1 + pq.swap.2 ≤ pq.1 + pq.2 by simp [add_comm]) hy
    have h4 : g y - y ∈ X.WC (pq.1 + pq.2 - 1) := hg _ y hyW
    refine Submodule.mem_sup.2 ⟨g y, Submodule.mem_map_of_mem hy,
      w + latticeConj hℂ (g x - x) - (g y - y), sub_mem (add_mem hw h2) h4, ?_⟩
    rw [LinearEquiv.coe_coe, map_sub, ← hyw]
    abel

end ActsTriviallyOnGraded

/-- **The twist of a mixed Hodge structure** by an automorphism acting trivially on the weight-graded pieces: the
same weight filtration, and the Hodge filtration `g·F`. -/
noncomputable def twist (X : MixedHodgeStructure hℚ hℂ) (g : Vℂ ≃ₗ[ℂ] Vℂ)
    (hg : ActsTriviallyOnGraded X g) : MixedHodgeStructure hℚ hℂ :=
  MixedHodgeStructure.ofIsHodgeBigrading hg.isHodgeBigrading X.WQ_top X.WQ_bot
    (by
      obtain ⟨p, hp⟩ := X.F_top
      refine ⟨p, eq_top_iff.2 fun x _ => ?_⟩
      exact ⟨g.symm x, by rw [hp]; exact Submodule.mem_top, g.apply_symm_apply x⟩)
    (by
      obtain ⟨p, hp⟩ := X.F_bot
      exact ⟨p, by rw [hp, Submodule.map_bot]⟩)

@[simp]
theorem twist_WQ (X : MixedHodgeStructure hℚ hℂ) (g : Vℂ ≃ₗ[ℂ] Vℂ) (hg : ActsTriviallyOnGraded X g) :
    (twist X g hg).WQ = X.WQ :=
  MixedHodgeStructure.ofIsHodgeBigrading_WQ _ _ _ _ _

@[simp]
theorem twist_F (X : MixedHodgeStructure hℚ hℂ) (g : Vℂ ≃ₗ[ℂ] Vℂ) (hg : ActsTriviallyOnGraded X g)
    (p : ℤ) : (twist X g hg).F p = (X.F p).map (g : Vℂ →ₗ[ℂ] Vℂ) := by
  rw [twist, MixedHodgeStructure.ofIsHodgeBigrading_F]

/-! ### The shear and the extension -/

/-- The complex shear `(x, c) ↦ (x + c·ζ, c)` of `X_ℂ × ℂ`. -/
def shearC (ζ : Vℂ) : (Vℂ × ℂ) ≃ₗ[ℂ] (Vℂ × ℂ) where
  toFun x := (x.1 + x.2 • ζ, x.2)
  invFun x := (x.1 - x.2 • ζ, x.2)
  map_add' x y := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    · rfl
  map_smul' c x := by
    ext
    · simp [smul_add, mul_smul]
    · rfl
  left_inv x := by simp
  right_inv x := by simp

@[simp]
theorem shearC_apply (ζ : Vℂ) (x : Vℂ × ℂ) : shearC ζ x = (x.1 + x.2 • ζ, x.2) :=
  rfl

@[simp]
theorem shearC_symm_apply (ζ : Vℂ) (x : Vℂ × ℂ) : (shearC ζ).symm x = (x.1 - x.2 • ζ, x.2) :=
  rfl

/-- The Tate structure `ℤ(m)` (weight `−2m`, type `(−m, −m)`) as a mixed Hodge structure. -/
noncomputable abbrev tateMHS (m : ℤ) :
    MixedHodgeStructure (Vℤ := ℤ) (Vℚ := ℚ) (Vℂ := ℂ) (IsBaseChange.linearMap ℤ ℚ)
      isBaseChange_tateLatticeMap :=
  MixedHodgeStructure.ofPure _ _ (tate m)

section Extension

variable (X : MixedHodgeStructure hℚ hℂ)

/-- The complexified weight filtration of a product is the product. -/
theorem prod_WC {V'ℤ V'ℚ V'ℂ : Type*} [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
    [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
    {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ} (Y : MixedHodgeStructure h'ℚ h'ℂ) (k : ℤ) :
    (X.prod Y).WC k = (X.WC k).prod (Y.WC k) := by
  rw [MixedHodgeStructure.WC_def, MixedHodgeStructure.prod_WQ, rationalToComplexSubmodule_prod]

/-- For `ζ ∈ W_{−2m−1}`, the shear by `ζ` acts trivially on the weight-graded pieces of `X × ℤ(m)`. -/
theorem actsTriviallyOnGraded_shearC (m : ℤ) {ζ : Vℂ} (hζ : ζ ∈ X.WC (-2 * m - 1)) :
    ActsTriviallyOnGraded (X.prod (tateMHS m)) (shearC ζ) := by
  intro k x hx
  rw [prod_WC] at hx ⊢
  have hdiff : shearC ζ x - x = (x.2 • ζ, 0) := by
    ext <;> simp
  rw [hdiff, Submodule.mem_prod]
  refine ⟨?_, zero_mem _⟩
  rcases lt_or_ge k (-2 * m) with hk | hk
  · have hT : (tateMHS m).WC k = ⊥ :=
      MixedHodgeStructure.ofPure_WC_eq_bot_of_lt _ _ (tate m) hk
    have hx2 : x.2 = 0 := by
      have h := (Submodule.mem_prod.1 hx).2
      rwa [hT, Submodule.mem_bot] at h
    rw [hx2, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (X.WC_monotone (show -2 * m - 1 ≤ k - 1 by omega) hζ)

/-- **The extension of `ℤ(m)` by `X` attached to `ζ ∈ W_{−2m−1}X_ℂ`**, a mixed Hodge structure on `X_ℤ × ℤ`. -/
noncomputable def extension (m : ℤ) (ζ : Vℂ) (hζ : ζ ∈ X.WC (-2 * m - 1)) :
    MixedHodgeStructure
      (IsBaseChange.prodMap ιℚ (Algebra.linearMap ℤ ℚ) hℚ (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap ιℂ tateLatticeMap hℂ isBaseChange_tateLatticeMap) :=
  twist (X.prod (tateMHS m)) (shearC ζ) (actsTriviallyOnGraded_shearC X m hζ)

variable {X} {m : ℤ} {ζ ζ' : Vℂ} {hζ : ζ ∈ X.WC (-2 * m - 1)} {hζ' : ζ' ∈ X.WC (-2 * m - 1)}

/-- The weight filtration of the extension is that of the product `X × ℤ(m)`. -/
theorem extension_WQ (k : ℤ) :
    (extension X m ζ hζ).WQ k = (X.WQ k).prod ((tateMHS m).WQ k) := by
  rw [extension, twist_WQ, MixedHodgeStructure.prod_WQ]

/-- **The Hodge filtration of the extension**: `(x, c) ∈ F^p` iff `x − c·ζ ∈ F^pX`, and `c = 0` when `p > −m`. -/
theorem mem_extension_F {p : ℤ} {x : Vℂ × ℂ} :
    x ∈ (extension X m ζ hζ).F p ↔ x.1 - x.2 • ζ ∈ X.F p ∧ (-m < p → x.2 = 0) := by
  rw [extension, twist_F, Submodule.mem_map_equiv, MixedHodgeStructure.prod_F, Submodule.mem_prod,
    shearC_symm_apply, MixedHodgeStructure.ofPure_F, tate_F]
  refine and_congr_right fun _ => ?_
  by_cases h : p ≤ -m
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

/-- At the step `p = −m` the Hodge filtration is the kernel of the twisted period map. -/
theorem mem_extension_F_neg {x : Vℂ × ℂ} :
    x ∈ (extension X m ζ hζ).F (-m) ↔ x.1 - x.2 • ζ ∈ X.F (-m) := by
  rw [mem_extension_F]
  exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' (lt_irrefl _)⟩⟩

/-- The lift `(ζ, 1)` of the generator lies in `F^{−m}`. -/
theorem lift_mem_extension_F : ((ζ, 1) : Vℂ × ℂ) ∈ (extension X m ζ hζ).F (-m) := by
  rw [mem_extension_F_neg]
  simp

/-- **Shears between extensions.** The shear by `μ` carries the Hodge filtration of `extension X m ζ` into that of
`extension X m ζ'` iff `ζ' − ζ − μ ∈ F^{−m}X`. -/
theorem shearC_map_F_iff (μ : Vℂ) :
    (∀ p, ∀ x ∈ (extension X m ζ hζ).F p, shearC μ x ∈ (extension X m ζ' hζ').F p) ↔
      ζ' - ζ - μ ∈ X.F (-m) := by
  constructor
  · intro h
    have h2 := mem_extension_F_neg.1 (h (-m) _ (lift_mem_extension_F (hζ := hζ)))
    simp only [shearC_apply, one_smul] at h2
    have h3 : ζ' - ζ - μ = -(ζ + μ - ζ') := by abel
    rw [h3]
    exact neg_mem h2
  · intro h p x hx
    rw [mem_extension_F] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, hx2⟩
    by_cases hp : -m < p
    · have h0 := hx2 hp
      simp only [shearC_apply, h0, zero_smul, add_zero, sub_zero] at hx1 ⊢
      exact hx1
    · have hF := X.F_antitone (not_lt.1 hp) h
      have h3 : (shearC μ x).1 - (shearC μ x).2 • ζ' = (x.1 - x.2 • ζ) - x.2 • (ζ' - ζ - μ) := by
        simp only [shearC_apply, smul_sub]
        abel
      rw [h3]
      exact sub_mem hx1 (Submodule.smul_mem _ _ hF)

/-! ### The extension as a sequence in TauCeti's category -/

/-- **The inclusion `X → extension X m ζ`**, a morphism of mixed Hodge structures. -/
noncomputable def extensionInl (X : MixedHodgeStructure hℚ hℂ) (m : ℤ) (ζ : Vℂ)
    (hζ : ζ ∈ X.WC (-2 * m - 1)) : MixedHodgeStructure.Hom X (extension X m ζ hζ) where
  toRatLinearMap := LinearMap.inl ℚ Vℚ ℚ
  map_mem_WQ k x hx := by
    rw [extension_WQ]
    exact ⟨hx, zero_mem _⟩
  map_mem_F p x hx := by
    have h := MixedHodgeStructure.inl_toLinearMap X (tateMHS m)
    rw [MixedHodgeStructure.Hom.toLinearMap_def, MixedHodgeStructure.inl_toRatLinearMap] at h
    rw [h, mem_extension_F]
    simpa using hx

/-- **The projection `extension X m ζ → ℤ(m)`**, a morphism of mixed Hodge structures. -/
noncomputable def extensionSnd (X : MixedHodgeStructure hℚ hℂ) (m : ℤ) (ζ : Vℂ)
    (hζ : ζ ∈ X.WC (-2 * m - 1)) : MixedHodgeStructure.Hom (extension X m ζ hζ) (tateMHS m) where
  toRatLinearMap := LinearMap.snd ℚ Vℚ ℚ
  map_mem_WQ k x hx := by
    rw [extension_WQ] at hx
    exact hx.2
  map_mem_F p x hx := by
    have h := MixedHodgeStructure.snd_toLinearMap X (tateMHS m)
    rw [MixedHodgeStructure.Hom.toLinearMap_def, MixedHodgeStructure.snd_toRatLinearMap] at h
    rw [h, MixedHodgeStructure.ofPure_F, tate_F]
    have h2 := (mem_extension_F.1 hx).2
    by_cases hp : p ≤ -m
    · simp [hp]
    · simpa [hp] using h2 (not_le.1 hp)

/-- The composite `X → extension → ℤ(m)` is zero on rational vectors. -/
theorem extensionSnd_comp_extensionInl (X : MixedHodgeStructure hℚ hℂ) (m : ℤ) (ζ : Vℂ)
    (hζ : ζ ∈ X.WC (-2 * m - 1)) :
    (extensionSnd X m ζ hζ).toRatLinearMap ∘ₗ (extensionInl X m ζ hζ).toRatLinearMap = 0 :=
  LinearMap.snd_comp_inl ℚ Vℚ ℚ

/-- **Torsion classes split over `ℚ`.** If `n·ζ` is an integral vector modulo `F^{−m}` (`n ≠ 0`), the shear by the
rational vector `−l/n` carries the Hodge filtration of `extension X m ζ` into that of the split extension
`extension X m 0`. The shear is not integral unless `n = ±1`. -/
theorem shearC_rational_split {n : ℤ} (hn : n ≠ 0) {l : Vℤ} (h : (n : ℂ) • ζ - ιℂ l ∈ X.F (-m)) :
    ∀ p, ∀ x ∈ (extension X m ζ hζ).F p,
      shearC (-((n : ℂ)⁻¹ • ιℂ l)) x ∈ (extension X m 0 (zero_mem _)).F p := by
  rw [shearC_map_F_iff]
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h2 : (0 : Vℂ) - ζ - -((n : ℂ)⁻¹ • ιℂ l) = -((n : ℂ)⁻¹ • ((n : ℂ) • ζ - ιℂ l)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn', one_smul]
    abel
  rw [h2]
  exact neg_mem (Submodule.smul_mem _ _ h)

end Extension

/-! ### The link with the period-map model -/

section Link

variable (X : MixedHodgeStructure hℚ hℂ) (m : ℤ)

/-- The period map of `X` at the step `−m`: `X_ℤ → X_ℂ / F^{−m}`. -/
noncomputable def periodMap : Vℤ →+ Vℂ ⧸ X.F (-m) :=
  ((X.F (-m)).mkQ.toAddMonoidHom).comp ιℂ.toAddMonoidHom

variable {X m} {ζ ζ' : Vℂ} {hζ : ζ ∈ X.WC (-2 * m - 1)} {hζ' : ζ' ∈ X.WC (-2 * m - 1)}

/-- **The two classifications agree.** An integral shear from `extension X m ζ` to `extension X m ζ'` respecting
the Hodge filtrations exists iff the extensions `E_z`, `E_{z'}` of the period-map model are isomorphic, `z, z'`
being the classes of `ζ, ζ'` modulo `F^{−m}`. -/
theorem exists_shear_iff_isExtIso :
    (∃ μ : Vℤ, ∀ p, ∀ x ∈ (extension X m ζ hζ).F p, shearC (ιℂ μ) x ∈ (extension X m ζ' hζ').F p) ↔
      ∃ φ, IsExtIso (periodMap X m) ((X.F (-m)).mkQ ζ) ((X.F (-m)).mkQ ζ') φ := by
  rw [exists_isExtIso_iff]
  refine exists_congr fun μ => ?_
  rw [shearC_map_F_iff, periodMap]
  simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
    Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have h : ζ' - ζ - ιℂ μ = -(ιℂ μ - (ζ' - ζ)) := by abel
  rw [h, neg_mem_iff]

end Link

/-! ### The example: the torus of `Z ∈ ℍ_n` -/

section Siegel

open TauCeti TauTrack.Siegel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `H¹` of the torus `ℂⁿ/(ℤⁿ + Zℤⁿ)` as a mixed Hodge structure, pure of weight 1. -/
noncomputable abbrev siegelMHS (Z : SiegelUpperHalfSpace n) :
    MixedHodgeStructure (StandardWeightOne.isBaseChange_latticeToRational n)
      (StandardWeightOne.isBaseChange_latticeToComplex n) :=
  MixedHodgeStructure.ofPure _ _ (siegelHodgeStructure Z)

/-- **For every `Z ∈ ℍ_n` and every `ζ ∈ ℂ^{2n}`: the extension of `ℤ(−1)` by `H¹` of the torus of `Z`**, a mixed
Hodge structure on `ℤ^{2n} × ℤ` with weights 1 and 2. -/
noncomputable def siegelExtension (Z : SiegelUpperHalfSpace n) (ζ : StandardWeightOne.ComplexSpace n) :
    MixedHodgeStructure
      (IsBaseChange.prodMap (StandardWeightOne.latticeToRational n) (Algebra.linearMap ℤ ℚ)
        (StandardWeightOne.isBaseChange_latticeToRational n) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap (StandardWeightOne.latticeToComplex n) tateLatticeMap
        (StandardWeightOne.isBaseChange_latticeToComplex n) isBaseChange_tateLatticeMap) :=
  extension (siegelMHS Z) (-1) ζ (by
    rw [MixedHodgeStructure.ofPure_WC_eq_top_of_le _ _ (siegelHodgeStructure Z) (by norm_num)]
    exact Submodule.mem_top)

/-- Its `F¹` is the kernel of the twisted period map: `(x, c) ∈ F¹` iff `x − c·ζ ∈ F¹H¹`. -/
theorem mem_siegelExtension_F_one {Z : SiegelUpperHalfSpace n} {ζ : StandardWeightOne.ComplexSpace n}
    {x : StandardWeightOne.ComplexSpace n × ℂ} :
    x ∈ (siegelExtension Z ζ).F 1 ↔ x.1 - x.2 • ζ ∈ (siegelHodgeStructure Z).F 1 := by
  rw [siegelExtension, mem_extension_F, MixedHodgeStructure.ofPure_F]
  simp

end Siegel

end TauTrack.MixedHodge
