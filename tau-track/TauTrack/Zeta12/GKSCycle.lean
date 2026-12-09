module

public import TauCeti.AlgebraicGeometry.Chow.Pushforward

/-!
# The Gross–Kudla–Schoen cycle on `C × C × C`, at the level of cycles

S68, construction sheet `docs/CS-GKS-TRIPLE.md`, item C2a. Let `C` be a separated, quasi-compact
scheme locally of finite type over a field `k`, with a `k`-point `e`. On `C³ = C ×_k C ×_k C` the
seven pieces of the modified diagonal are the images of `C` under

`d₁₂₃ = (x, x, x)`, `d₁₂ = (x, x, e)`, `d₁₃ = (x, e, x)`, `d₂₃ = (e, x, x)`,
`d₁ = (x, e, e)`, `d₂ = (e, x, e)`, `d₃ = (e, e, x)`,

and for an `n`-cycle `α` on `C` (for a curve, `n = 1` and `α = [C]`)

`Δ_GKS(α) = d₁₂₃* α − d₁₂* α − d₁₃* α − d₂₃* α + d₁* α + d₂* α + d₃* α ∈ Z_n(C³)`,

with TauCeti's pushforward of cycles over a field (`Chow.cyclesMap`).

* `gks`: the cycle.
* `cyclesMap_pt_eq_zero`: pushing forward along the constant map to `e` kills `n`-cycles for
  `n ≠ 0`, since the map factors through `Spec k`, whose only point has dimension 0.
* `cyclesMap_pr₁_gks`, `cyclesMap_pr₂_gks`, `cyclesMap_pr₃_gks`: each projection `C³ → C` sends
  `Δ_GKS(α)` to zero, at the level of cycles.
* `cyclesMap_pr₁₂_gks`, `cyclesMap_pr₁₃_gks`, `cyclesMap_pr₂₃_gks`: so does each projection
  `C³ → C²`.

These six vanishings are the part of Gross–Schoen's homological triviality that holds already for
cycles. The rest, that the `H¹ ⊗ H¹ ⊗ H¹` component of the class vanishes too, needs a cycle class
map, which no library has; its computation in a Künneth model is `Zeta12/GKSKunneth.lean`. For the
forced zero of `H³(E_i × E_ρ²)` the curve is `X₀(864)` mapped to `E_i × E_ρ × E_ρ`, and the cycle
is the pushforward of `gks` along that map: modular parametrisations are not in the libraries.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry Chow

universe u

namespace TauTrack.Zeta12.GKSCycle

/-- A separated scheme over a field is quasi-separated. -/
theorem quasiSeparatedSpace_of_isSeparated (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] : QuasiSeparatedSpace X :=
  (quasiSeparated_iff_quasiSeparatedSpace (X ↘ Spec (.of k))).mp inferInstance

variable (k : Type u) [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
  (e : Spec (.of k) ⟶ C) [e.IsOver (Spec (.of k))]

/-- `C ×_k C`. -/
noncomputable abbrev C2 : Scheme.{u} := pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k))

/-- `C ×_k C` over `k` through the first factor. -/
noncomputable instance : (C2 k C).Over (Spec (.of k)) := ⟨pullback.fst _ _ ≫ (C ↘ Spec (.of k))⟩

/-- `C ×_k (C ×_k C)`. -/
noncomputable abbrev C3 : Scheme.{u} := pullback (C ↘ Spec (.of k)) (C2 k C ↘ Spec (.of k))

/-- `C³` over `k` through the first factor. -/
noncomputable instance : (C3 k C).Over (Spec (.of k)) := ⟨pullback.fst _ _ ≫ (C ↘ Spec (.of k))⟩

/-- The constant map to the base point `e`. -/
noncomputable def pt : C ⟶ C := (C ↘ Spec (.of k)) ≫ e

instance : (pt k C e).IsOver (Spec (.of k)) := by
  unfold pt; infer_instance

theorem pt_over : pt k C e ≫ (C ↘ Spec (.of k)) = C ↘ Spec (.of k) := comp_over _ _

variable {k C} in
/-- The map `x ↦ (a x, b x, c x)` into `C³` for three maps over `k`. -/
noncomputable def tri (a b c : C ⟶ C) [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
    [c.IsOver (Spec (.of k))] : C ⟶ C3 k C :=
  pullback.lift a (pullback.lift b c (by rw [comp_over, comp_over]))
    (by
      change _ = _ ≫ pullback.fst _ _ ≫ _
      rw [pullback.lift_fst_assoc, comp_over, comp_over])

section Tri

variable {k C} (a b c : C ⟶ C) [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
  [c.IsOver (Spec (.of k))]

instance : (tri (k := k) a b c).IsOver (Spec (.of k)) where
  comp_over := by
    change _ ≫ pullback.fst _ _ ≫ _ = _
    rw [tri, pullback.lift_fst_assoc, comp_over]

end Tri

/-- The three projections `C³ → C`. -/
noncomputable def pr₁ : C3 k C ⟶ C := pullback.fst _ _
noncomputable def pr₂ : C3 k C ⟶ C := pullback.snd _ _ ≫ pullback.fst _ _
noncomputable def pr₃ : C3 k C ⟶ C := pullback.snd _ _ ≫ pullback.snd _ _

instance : (pr₁ k C).IsOver (Spec (.of k)) := ⟨rfl⟩

instance : (pr₂ k C).IsOver (Spec (.of k)) where
  comp_over := by
    change _ = pullback.fst _ _ ≫ _
    rw [pr₂, Category.assoc]
    exact pullback.condition.symm

instance : (pr₃ k C).IsOver (Spec (.of k)) where
  comp_over := by
    change _ = pullback.fst _ _ ≫ _
    rw [pr₃, Category.assoc,
      ← (pullback.condition : pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫ _ = _)]
    exact pullback.condition.symm

section Tri

variable {k C} (a b c : C ⟶ C) [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
  [c.IsOver (Spec (.of k))]

@[simp] theorem tri_pr₁ : tri (k := k) a b c ≫ pr₁ k C = a := pullback.lift_fst _ _ _

@[simp] theorem tri_pr₂ : tri (k := k) a b c ≫ pr₂ k C = b := by
  rw [tri, pr₂, pullback.lift_snd_assoc, pullback.lift_fst]

@[simp] theorem tri_pr₃ : tri (k := k) a b c ≫ pr₃ k C = c := by
  rw [tri, pr₃, pullback.lift_snd_assoc, pullback.lift_snd]

end Tri

/-- The pair map `C³ → C²`, `p ↦ (u p, v p)`. -/
noncomputable def pair {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (u v : Y ⟶ C)
    [u.IsOver (Spec (.of k))] [v.IsOver (Spec (.of k))] : Y ⟶ C2 k C :=
  pullback.lift u v (by rw [comp_over, comp_over])

instance {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (u v : Y ⟶ C) [u.IsOver (Spec (.of k))]
    [v.IsOver (Spec (.of k))] : (pair k C u v).IsOver (Spec (.of k)) where
  comp_over := by
    change _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pair, pullback.lift_fst_assoc, comp_over]

theorem comp_pair {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : X ⟶ Y) (u v : Y ⟶ C) [u.IsOver (Spec (.of k))] [v.IsOver (Spec (.of k))]
    [(f ≫ u).IsOver (Spec (.of k))] [(f ≫ v).IsOver (Spec (.of k))] :
    f ≫ pair k C u v = pair k C (f ≫ u) (f ≫ v) := by
  apply pullback.hom_ext <;> simp [pair]

theorem pair_congr {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {u u' v v' : Y ⟶ C}
    [u.IsOver (Spec (.of k))] [v.IsOver (Spec (.of k))] [u'.IsOver (Spec (.of k))]
    [v'.IsOver (Spec (.of k))] (hu : u = u') (hv : v = v') : pair k C u v = pair k C u' v' := by
  subst hu; subst hv; rfl

/-- The three projections `C³ → C²`. -/
noncomputable def pr₁₂ : C3 k C ⟶ C2 k C := pair k C (pr₁ k C) (pr₂ k C)
noncomputable def pr₁₃ : C3 k C ⟶ C2 k C := pair k C (pr₁ k C) (pr₃ k C)
noncomputable def pr₂₃ : C3 k C ⟶ C2 k C := pair k C (pr₂ k C) (pr₃ k C)

instance : (pr₁₂ k C).IsOver (Spec (.of k)) := by unfold pr₁₂; infer_instance
instance : (pr₁₃ k C).IsOver (Spec (.of k)) := by unfold pr₁₃; infer_instance
instance : (pr₂₃ k C).IsOver (Spec (.of k)) := by unfold pr₂₃; infer_instance

section Tri

variable {k C} (a b c : C ⟶ C) [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
  [c.IsOver (Spec (.of k))]

theorem tri_pr₁₂ : tri (k := k) a b c ≫ pr₁₂ k C = pair k C a b :=
  (comp_pair k C _ _ _).trans (pair_congr k C (tri_pr₁ a b c) (tri_pr₂ a b c))

theorem tri_pr₁₃ : tri (k := k) a b c ≫ pr₁₃ k C = pair k C a c :=
  (comp_pair k C _ _ _).trans (pair_congr k C (tri_pr₁ a b c) (tri_pr₃ a b c))

theorem tri_pr₂₃ : tri (k := k) a b c ≫ pr₂₃ k C = pair k C b c :=
  (comp_pair k C _ _ _).trans (pair_congr k C (tri_pr₂ a b c) (tri_pr₃ a b c))

end Tri

/-- The seven pieces. -/
noncomputable def d₁₂₃ : C ⟶ C3 k C := tri (𝟙 C) (𝟙 C) (𝟙 C)
noncomputable def d₁₂ : C ⟶ C3 k C := tri (𝟙 C) (𝟙 C) (pt k C e)
noncomputable def d₁₃ : C ⟶ C3 k C := tri (𝟙 C) (pt k C e) (𝟙 C)
noncomputable def d₂₃ : C ⟶ C3 k C := tri (pt k C e) (𝟙 C) (𝟙 C)
noncomputable def d₁ : C ⟶ C3 k C := tri (𝟙 C) (pt k C e) (pt k C e)
noncomputable def d₂ : C ⟶ C3 k C := tri (pt k C e) (𝟙 C) (pt k C e)
noncomputable def d₃ : C ⟶ C3 k C := tri (pt k C e) (pt k C e) (𝟙 C)

instance : (d₁₂₃ k C).IsOver (Spec (.of k)) := by unfold d₁₂₃; infer_instance
instance : (d₁₂ k C e).IsOver (Spec (.of k)) := by unfold d₁₂; infer_instance
instance : (d₁₃ k C e).IsOver (Spec (.of k)) := by unfold d₁₃; infer_instance
instance : (d₂₃ k C e).IsOver (Spec (.of k)) := by unfold d₂₃; infer_instance
instance : (d₁ k C e).IsOver (Spec (.of k)) := by unfold d₁; infer_instance
instance : (d₂ k C e).IsOver (Spec (.of k)) := by unfold d₂; infer_instance
instance : (d₃ k C e).IsOver (Spec (.of k)) := by unfold d₃; infer_instance

section Finite

variable [LocallyOfFiniteType (C ↘ Spec (.of k))] [IsSeparated (C ↘ Spec (.of k))] [CompactSpace C]
  [QuasiSeparatedSpace C]

instance : LocallyOfFiniteType (C2 k C ↘ Spec (.of k)) := by
  show LocallyOfFiniteType (pullback.fst _ _ ≫ _); infer_instance

instance : IsSeparated (C2 k C ↘ Spec (.of k)) := by
  show IsSeparated (pullback.fst _ _ ≫ _); infer_instance

instance : LocallyOfFiniteType (C3 k C ↘ Spec (.of k)) := by
  show LocallyOfFiniteType (pullback.fst _ _ ≫ _); infer_instance

instance : IsSeparated (C3 k C ↘ Spec (.of k)) := by
  show IsSeparated (pullback.fst _ _ ≫ _); infer_instance

instance : QuasiSeparatedSpace (C2 k C) :=
  quasiSeparatedSpace_of_isSeparated k (C2 k C)

instance : QuasiSeparatedSpace (C3 k C) :=
  quasiSeparatedSpace_of_isSeparated k (C3 k C)

/-- **The Gross–Kudla–Schoen cycle** of an `n`-cycle `α` on `C` (for a curve: `n = 1`, `α = [C]`). -/
noncomputable def gks {n : ℤ} (α : cyclesOfDimension C n) : cyclesOfDimension (C3 k C) n :=
  cyclesMap k (d₁₂₃ k C) α - cyclesMap k (d₁₂ k C e) α - cyclesMap k (d₁₃ k C e) α
    - cyclesMap k (d₂₃ k C e) α + cyclesMap k (d₁ k C e) α + cyclesMap k (d₂ k C e) α
    + cyclesMap k (d₃ k C e) α

/-! ### Pushforward along maps that factor through `Spec k` -/

variable {k C}

/-- `Spec k` has no cycles of non-zero dimension: its only point has dimension 0. -/
theorem cyclesOfDimension_spec_eq_bot {n : ℤ} (hn : n ≠ 0) :
    cyclesOfDimension (Spec (.of k)) n = ⊥ := by
  rw [eq_bot_iff]
  intro α hα
  rw [AddSubgroup.mem_bot]
  have hpts : pointsOfDimension (Spec (.of k)) n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hx
    have h0 : Order.height x = 0 :=
      Order.height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim x y).le
    rw [h0] at hm
    have : m = 0 := by exact_mod_cast hm.symm
    exact hn (by rw [← hmn, this]; rfl)
  have hsupp := mem_cyclesOfDimension_iff.mp hα
  rw [hpts] at hsupp
  refine Function.locallyFinsuppWithin.ext fun x ↦ ?_
  show α x = 0
  by_contra hx
  exact Set.notMem_empty x (hsupp hx)

/-- Proof-irrelevant transport of the pushforward along an equality of morphisms. -/
theorem cyclesMap_congr {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    {f g : X ⟶ Y} [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))] [QuasiCompact f]
    [QuasiCompact g] (h : f = g) {n : ℤ} (α : cyclesOfDimension X n) :
    cyclesMap k f α = cyclesMap k g α := by
  subst h; rfl

/-- A map over `k` that factors through `Spec k` kills cycles of non-zero dimension. -/
theorem cyclesMap_eq_zero_of_factors {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [CompactSpace X] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [QuasiCompact f] (s : Spec (.of k) ⟶ Y)
    [s.IsOver (Spec (.of k))] [QuasiCompact s] (hf : f = (X ↘ Spec (.of k)) ≫ s)
    {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension X n) : cyclesMap k f α = 0 := by
  rw [cyclesMap_congr hf, cyclesMap_comp]
  have : cyclesMap k (X ↘ Spec (.of k)) α = 0 := by
    have h : ((cyclesMap k (X ↘ Spec (.of k)) α : cyclesOfDimension (Spec (.of k)) n) :
        AlgebraicCycle (Spec (.of k)) ℤ) ∈ (⊥ : AddSubgroup (AlgebraicCycle (Spec (.of k)) ℤ)) := by
      rw [← cyclesOfDimension_spec_eq_bot hn]
      exact (cyclesMap k (X ↘ Spec (.of k)) α).property
    exact Subtype.ext (AddSubgroup.mem_bot.mp h)
  rw [AddMonoidHom.comp_apply, this, map_zero]

variable (k C)

omit [IsSeparated (C ↘ Spec (.of k))] in
theorem cyclesMap_pt_eq_zero {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pt k C e) α = 0 :=
  cyclesMap_eq_zero_of_factors _ e rfl hn α

/-! ### The projections kill `Δ_GKS` -/

omit [QuasiSeparatedSpace C] in
/-- Pushing `Δ_GKS` forward along `g` gives the alternating sum of the seven composites. -/
theorem cyclesMap_gks {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (g : C3 k C ⟶ Y) [g.IsOver (Spec (.of k))]
    [QuasiCompact g] {n : ℤ} (α : cyclesOfDimension C n) :
    cyclesMap k g (gks k C e α) =
      cyclesMap k (d₁₂₃ k C ≫ g) α - cyclesMap k (d₁₂ k C e ≫ g) α
        - cyclesMap k (d₁₃ k C e ≫ g) α - cyclesMap k (d₂₃ k C e ≫ g) α
        + cyclesMap k (d₁ k C e ≫ g) α + cyclesMap k (d₂ k C e ≫ g) α
        + cyclesMap k (d₃ k C e ≫ g) α := by
  simp only [gks, map_add, map_sub, cyclesMap_comp, AddMonoidHom.comp_apply]

theorem cyclesMap_pr₁_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₁ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₁ _ _ _), cyclesMap_congr (tri_pr₁ _ _ _),
    cyclesMap_congr (tri_pr₁ _ _ _), cyclesMap_congr (tri_pr₁ _ _ _),
    cyclesMap_congr (tri_pr₁ _ _ _), cyclesMap_congr (tri_pr₁ _ _ _),
    cyclesMap_congr (tri_pr₁ _ _ _)]
  simp only [cyclesMap_pt_eq_zero k C e hn]
  abel

theorem cyclesMap_pr₂_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₂ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₂ _ _ _), cyclesMap_congr (tri_pr₂ _ _ _),
    cyclesMap_congr (tri_pr₂ _ _ _), cyclesMap_congr (tri_pr₂ _ _ _),
    cyclesMap_congr (tri_pr₂ _ _ _), cyclesMap_congr (tri_pr₂ _ _ _),
    cyclesMap_congr (tri_pr₂ _ _ _)]
  simp only [cyclesMap_pt_eq_zero k C e hn]
  abel

theorem cyclesMap_pr₃_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₃ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₃ _ _ _), cyclesMap_congr (tri_pr₃ _ _ _),
    cyclesMap_congr (tri_pr₃ _ _ _), cyclesMap_congr (tri_pr₃ _ _ _),
    cyclesMap_congr (tri_pr₃ _ _ _), cyclesMap_congr (tri_pr₃ _ _ _),
    cyclesMap_congr (tri_pr₃ _ _ _)]
  simp only [cyclesMap_pt_eq_zero k C e hn]
  abel

omit [QuasiSeparatedSpace C] in
theorem cyclesMap_pair_pt_eq_zero {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pair k C (pt k C e) (pt k C e)) α = 0 :=
  cyclesMap_eq_zero_of_factors _ (pair k C e e) (comp_pair k C _ e e).symm hn α

theorem cyclesMap_pr₁₂_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₁₂ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₁₂ _ _ _), cyclesMap_congr (tri_pr₁₂ _ _ _),
    cyclesMap_congr (tri_pr₁₂ _ _ _), cyclesMap_congr (tri_pr₁₂ _ _ _),
    cyclesMap_congr (tri_pr₁₂ _ _ _), cyclesMap_congr (tri_pr₁₂ _ _ _),
    cyclesMap_congr (tri_pr₁₂ _ _ _), cyclesMap_pair_pt_eq_zero k C e hn]
  abel

theorem cyclesMap_pr₁₃_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₁₃ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₁₃ _ _ _), cyclesMap_congr (tri_pr₁₃ _ _ _),
    cyclesMap_congr (tri_pr₁₃ _ _ _), cyclesMap_congr (tri_pr₁₃ _ _ _),
    cyclesMap_congr (tri_pr₁₃ _ _ _), cyclesMap_congr (tri_pr₁₃ _ _ _),
    cyclesMap_congr (tri_pr₁₃ _ _ _), cyclesMap_pair_pt_eq_zero k C e hn]
  abel

theorem cyclesMap_pr₂₃_gks {n : ℤ} (hn : n ≠ 0) (α : cyclesOfDimension C n) :
    cyclesMap k (pr₂₃ k C) (gks k C e α) = 0 := by
  rw [cyclesMap_gks]
  simp only [d₁₂₃, d₁₂, d₁₃, d₂₃, d₁, d₂, d₃]
  rw [cyclesMap_congr (tri_pr₂₃ _ _ _), cyclesMap_congr (tri_pr₂₃ _ _ _),
    cyclesMap_congr (tri_pr₂₃ _ _ _), cyclesMap_congr (tri_pr₂₃ _ _ _),
    cyclesMap_congr (tri_pr₂₃ _ _ _), cyclesMap_congr (tri_pr₂₃ _ _ _),
    cyclesMap_congr (tri_pr₂₃ _ _ _), cyclesMap_pair_pt_eq_zero k C e hn]
  abel

end Finite

end TauTrack.Zeta12.GKSCycle
