module

public import TauTrack.Descent.Rank389
public import TauTrack.Descent.Rank5077
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Tower
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.GroupTheory.Index.NSmul
public import Mathlib.Tactic
import TauCeti.FieldTheory.SquareClassGroup.Real

/-!
# S51 stage 9(e)(i): `Ш[2]` from an explicit Selmer count

TauCeti defines the Shafarevich–Tate group `W.sha` of an elliptic curve over a number field `K`
as the classes in `H¹(G_K, E(Kˢ))` that vanish at every completion, finite and infinite, and
proves that the `2`-descent sequence

`0 → E(K)/2E(K) → Sel₂(τ) → Ш[2] → 0`

is exact, where `Sel₂(τ)` is the cohomological `2`-Selmer group at all places. It also identifies
the cohomological `2`-Selmer group at the finite places of `𝓞 K` and at a family `Loc` of fields
with the explicit group `selmerGroup₂ (𝓞 K) Loc` of square classes in `(K[X]/(f))ˣ`.

This file joins the two. At all places the cohomological group is the intersection of the one at
the finite places and the one at the infinite places (`selmerGroup_place_eq_inf`), so its order is
the order of the explicit group with `Loc` the infinite completions
(`card_selmerGroup_two_place`). If that order is at most `2^r · #E(K)[2] = #(E(K)/2E(K))`, the
Kummer map onto `Sel₂` is a bijection, and exactness forces `Ш[2] = 0`
(`sha_torsionBy_two_eq_bot`). The exact descent identity
`#Sel₂ = 2^r · #E(K)[2] · #Ш[2]` is `card_selmerGroup₂_eq`.

The explicit counts of stage 9(d) hold for every auxiliary family `Loc`, so they give
`Ш(389a1)[2] = 0` and `Ш(5077a1)[2] = 0` for the short models of 389a1 and 5077a1.

## Main results

* `TauTrack.Descent.ShaTwo.card_selmerGroup₂_eq`: `#Sel₂ = 2^r · #E(K)[2] · #Ш(E/K)[2]`.
* `TauTrack.Descent.ShaTwo.sha_torsionBy_two_eq_bot`: an explicit count `#Sel₂ ≤ 2^r · #E(K)[2]`
  gives `Ш(E/K)[2] = 0`.
* `TauTrack.Descent.sha_torsionBy_two_curve389Model`, `TauTrack.Descent.sha_torsionBy_two_curve5077Model`:
  `Ш[2] = 0` for 389a1 and 5077a1.
* `TauTrack.Descent.sha_torsionBy_two_curve37Model`: `Ш[2] = 0` for the short model of 37a1, from
  the count `#Sel₂ ≤ 2` made at `ℝ` (`Descent/Rank37.lean`), carried through the tower `ℚ → ℚ_∞ → ℝ`
  (`ShaTwo.card_selmerGroup₂_le_of_tower`).
* `TauTrack.Descent.two_nsmul_ne_point37`, `TauTrack.Descent.eq_zero_or_eq_point37`: on that model
  `(0, 1/2) ∉ 2E(ℚ)`, and its class generates `E(ℚ)/2E(ℚ)`.

S51 stages 9(e)(i), 9(e)(ii) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open NumberField IsDedekindDomain TauCeti TauCeti.GlobalNumberFields Module
open scoped NumberField

namespace TauTrack.Descent

namespace ShaTwo

variable {K : Type*} [Field K] [NumberField K]

/-- The completion of `K` at an infinite place `w`: the entry at `.inr w` of TauCeti's family
`Place.Completion` of all completions, which is `w.Completion`. The separate name fixes its field
and algebra instances as those of `Place.Completion`; matching them against the instances that
instance search finds on `w.Completion` directly is a slow unification. -/
def InfCompletion (w : InfinitePlace K) : Type _ := Place.Completion (K := K) (.inr w)

noncomputable instance (w : InfinitePlace K) : Field (InfCompletion w) :=
  Place.instFieldCompletion (.inr w)

noncomputable instance (w : InfinitePlace K) : Algebra K (InfCompletion w) :=
  Place.instAlgebraCompletion (.inr w)

variable (W : WeierstrassCurve K)

/-- **The `m`-Selmer group at all places is the intersection** of the one at the finite places
(the adic completions of `K` at the height-one primes of `𝓞 K`) and the one at the infinite
places. -/
theorem selmerGroup_place_eq_inf
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) (m : ℕ) :
    W.selmerGroup τ m =
      W.selmerGroup (L := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
          (fun v ↦ τ (.inl v)) m ⊓
        W.selmerGroup (L := InfCompletion) (fun w ↦ τ (.inr w)) m := by
  refine le_antisymm (le_inf (W.selmerGroup_le_comp τ m Sum.inl)
    (W.selmerGroup_le_comp τ m Sum.inr)) fun c hc => ?_
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 hc
  have h1' := (W.mem_shafarevichTateGroup_iff _).1 ((W.mem_selmerGroup_iff _ m).1 h1)
  have h2' := (W.mem_shafarevichTateGroup_iff _).1 ((W.mem_selmerGroup_iff _ m).1 h2)
  refine (W.mem_selmerGroup_iff τ m).2 ((W.mem_shafarevichTateGroup_iff τ).2 ?_)
  rintro (v | w)
  · exact h1' v
  · exact h2' w

omit [NumberField K] in
/-- **Selmer groups along towers of local fields.** If each field `G j` of a second family lies
over the field `F (σ j)` of the first, compatibly with `K`, then a class that is Selmer for the
first family is Selmer for the second: restriction is transitive in the tower
`K → F (σ j) → G j` (TauCeti's `pointRes_pointRes_eq_zero_iff`). -/
theorem selmerGroup_le_of_tower {ι κ : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    [∀ i, Algebra K (F i)] {G : κ → Type*} [∀ j, Field (G j)] [∀ j, Algebra K (G j)]
    (σ : κ → ι) [∀ j, Algebra (F (σ j)) (G j)] [∀ j, IsScalarTower K (F (σ j)) (G j)]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (F i))
    (τ'' : ∀ j, SeparableClosure K →ₐ[K] SeparableClosure (G j)) (m : ℕ) :
    W.selmerGroup τ m ≤ W.selmerGroup τ'' m := fun c hc ↦ by
  have h := (W.mem_shafarevichTateGroup_iff τ).1 ((W.mem_selmerGroup_iff τ m).1 hc)
  refine (W.mem_selmerGroup_iff τ'' m).2 ((W.mem_shafarevichTateGroup_iff τ'').2 fun j ↦ ?_)
  exact (W.pointRes_pointRes_eq_zero_iff (τ (σ j)) IsSepClosed.lift (τ'' j)).1
    (by rw [h (σ j), map_zero])

variable [W.IsElliptic] [W.toAffine.IsCharNeTwoNF]

/-- **The cohomological `2`-Selmer group at all places has the order of the explicit one**, the
explicit local conditions being those at the infinite completions. -/
theorem card_selmerGroup_two_place (h2 : IsUnit ((2 : ℕ) : K))
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card (W.selmerGroup τ 2) =
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) := by
  rw [selmerGroup_place_eq_inf W τ 2]
  exact Nat.card_congr (W.selmerGroupTwoMulEquivSelmerGroup₂ h2 (𝓞 K)
    InfCompletion (fun v ↦ τ (.inl v)) (fun w ↦ τ (.inr w))).toEquiv

/-- **Explicit `2`-Selmer groups along towers.** If each field `G j` lies over the completion of
`K` at an infinite place `σ j`, then the explicit `2`-Selmer group at the infinite completions is no
larger than the one at the family `G`. For `K = ℚ` and `G = ℝ`, this carries a count made with
the real cut (`mem_localCondition_real_iff`) to TauCeti's completion at the infinite place. -/
theorem card_selmerGroup₂_le_of_tower (h2 : IsUnit ((2 : ℕ) : K)) {κ : Type*} {G : κ → Type*}
    [∀ j, Field (G j)] [∀ j, Algebra K (G j)] (σ : κ → InfinitePlace K)
    [∀ j, Algebra (InfCompletion (σ j)) (G j)] [∀ j, IsScalarTower K (InfCompletion (σ j)) (G j)] :
    Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) ≤
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) G) := by
  let τV : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) := fun _ ↦ IsSepClosed.lift
  let τI : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure (InfCompletion w) :=
    fun _ ↦ IsSepClosed.lift
  let τG : ∀ j, SeparableClosure K →ₐ[K] SeparableClosure (G j) := fun _ ↦ IsSepClosed.lift
  have hle : W.selmerGroup τV 2 ⊓ W.selmerGroup τI 2 ≤ W.selmerGroup τV 2 ⊓ W.selmerGroup τG 2 :=
    inf_le_inf_left _ (selmerGroup_le_of_tower W σ τI τG 2)
  have : Finite ↥(W.selmerGroup τV 2 ⊓ W.selmerGroup τG 2) := by
    have := W.finite_selmerGroup 2 τV
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective inf_le_left)
  calc Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K)))
      = Nat.card ↥(W.selmerGroup τV 2 ⊓ W.selmerGroup τI 2) :=
        (Nat.card_congr
          (W.selmerGroupTwoMulEquivSelmerGroup₂ h2 (𝓞 K) InfCompletion τV τI).toEquiv).symm
    _ ≤ Nat.card ↥(W.selmerGroup τV 2 ⊓ W.selmerGroup τG 2) :=
        Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hle)
    _ = Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) G) :=
        Nat.card_congr (W.selmerGroupTwoMulEquivSelmerGroup₂ h2 (𝓞 K) G τV τG).toEquiv

omit [W.toAffine.IsCharNeTwoNF] in
/-- The order of `E(K)/2E(K)` is `2^r · #E(K)[2]`. -/
theorem card_quotient_two [DecidableEq K] :
    Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range) =
      2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
  have := WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
  exact AddSubgroup.index_range_nsmul_of_fg W.toAffine.Point 2

/-- **The `2`-descent identity** `#Sel₂ = 2^r · #E(K)[2] · #Ш(E/K)[2]`, with `Sel₂` the explicit
`2`-Selmer group at the infinite completions. -/
theorem card_selmerGroup₂_eq [DecidableEq K] (h2 : IsUnit ((2 : ℕ) : K)) :
    Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) =
      2 ^ finrank ℤ W.toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker *
        Nat.card (AddSubgroup.torsionBy W.sha 2) := by
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have hsha : W.sha = W.shafarevichTateGroup τ := W.sha_eq_shafarevichTateGroup τ
  rw [← card_selmerGroup_two_place W h2 τ, ← card_quotient_two W, hsha]
  set f := W.selmerShaMap τ 2
  set g := W.kummerSelmerMap τ h2
  have hex : f.ker = g.range := by
    ext c
    exact W.exact_kummerSelmerMap_selmerShaMap τ h2 c
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (W.selmerShaMap_surjective τ h2)).toEquiv, hex,
    Nat.card_congr (AddMonoidHom.ofInjective (W.kummerSelmerMap_injective τ h2)).toEquiv.symm]
  rfl

/-- **An explicit Selmer count gives `Ш[2] = 0`**: if the explicit `2`-Selmer group at the
infinite completions has order at most `2^r · #E(K)[2]`, then `Ш(E/K)[2] = 0`. -/
theorem sha_torsionBy_two_eq_bot [DecidableEq K] (h2 : IsUnit ((2 : ℕ) : K))
    (h : Nat.card (W.toAffine.selmerGroup₂ (𝓞 K) (InfCompletion (K := K))) ≤
      2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker) :
    AddSubgroup.torsionBy W.sha 2 = ⊥ := by
  have : Finite (AddSubgroup.torsionBy W.sha 2) := W.finite_torsionBy_sha 2
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have := W.finite_selmerGroup_place 2 τ
  -- `E(K)/2E(K)` injects into the finite Selmer group, so its order is positive
  have := Finite.of_injective _ (W.kummerSelmerMap_injective τ h2)
  have hpos : 0 < 2 ^ finrank ℤ W.toAffine.Point *
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
    rw [← card_quotient_two W]
    exact Nat.card_pos
  rw [card_selmerGroup₂_eq W h2] at h
  have h1 : Nat.card (AddSubgroup.torsionBy W.sha 2) ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rwa [mul_one]) hpos
  have : Subsingleton (AddSubgroup.torsionBy W.sha 2) := Finite.card_le_one_iff_subsingleton.1 h1
  exact AddSubgroup.eq_bot_of_subsingleton _

end ShaTwo

/-! ### `Ш[2] = 0` for 37a1, 389a1 and 5077a1 -/

/-- **`Ш(37a1)[2] = 0`**, for the short model `y² = x³ − x + 1/4` of 37a1. The count `#Sel₂ ≤ 2` of
stage 9(c) is made at `ℝ`, with the real cut; restriction through the tower `ℚ → ℚ_∞ → ℝ` carries
it to TauCeti's completion `ℚ_∞` at the infinite place, and `2 = 2¹ · 1`. -/
theorem sha_torsionBy_two_curve37Model : AddSubgroup.torsionBy curve37Model.sha 2 = ⊥ := by
  let _ : Algebra (ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).toAlgebra
  have : IsScalarTower ℚ (ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  refine (ShaTwo.card_selmerGroup₂_le_of_tower _ (isUnit_iff_ne_zero.2 (by norm_num))
    (G := fun _ : Unit ↦ ℝ) (fun _ ↦ Rat.infinitePlace)).trans ?_
  rw [finrank_point_curve37Model, card_ker_nsmul_two_curve37Model]
  exact card_selmerGroup₂_curve37Model_le_two

/-- **`Ш(389a1)[2] = 0`**, for the short model `y² = x³ + x² − 2x + 1/4` of 389a1: the explicit
count `#Sel₂ = 4 = 2² · 1` leaves no room for `Ш[2]`. -/
theorem sha_torsionBy_two_curve389Model : AddSubgroup.torsionBy curve389Model.sha 2 = ⊥ := by
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_curve389Model_eq_four, finrank_point_curve389Model,
    card_ker_nsmul_two_curve389Model]
  norm_num

/-- **`Ш(5077a1)[2] = 0`**, for the short model `y² = x³ − 7x + 25/4` of 5077a1: the explicit
count `#Sel₂ = 8 = 2³ · 1` leaves no room for `Ш[2]`. -/
theorem sha_torsionBy_two_curve5077Model : AddSubgroup.torsionBy curve5077Model.sha 2 = ⊥ := by
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_curve5077Model_eq_eight, finrank_point_curve5077Model,
    card_ker_nsmul_two_curve5077Model]
  norm_num

/-! ### The generator class of 37a1 -/

/-- The middle real root `e ≈ 0.270` of `x³ − x + 1/4`, in `[1/4, 3/8]`. -/
theorem exists_middle_root_curve37Model : ∃ e : ℝ,
    (curve37Model.baseChange ℝ).toAffine.f.eval e = 0 ∧ 0 < e ∧ e < 1 / 2 := by
  have hP := f_baseChange_real
  obtain ⟨e, he, heP⟩ : ∃ e ∈ Set.Icc (1 / 4 : ℝ) (3 / 8),
      (curve37Model.baseChange ℝ).toAffine.f.eval e = 0 := by
    have h := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8)
      ((curve37Model.baseChange ℝ).toAffine.f.continuous.continuousOn)
    refine h ⟨?_, ?_⟩ <;> simp only [hP] <;> norm_num
  exact ⟨e, heP, by linarith [he.1], by linarith [he.2]⟩

theorem nonsingular_point37 : curve37Model.toAffine.Nonsingular 0 (1 / 2) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  norm_num

/-- The point `(0, 1/2)` of the model, which is `(0, 0)` on 37a1 under `y ↦ y − 1/2`. -/
noncomputable def point37 : curve37Model.toAffine.Point := .some _ _ nonsingular_point37

/-- **`(0, 1/2) ∉ 2E(ℚ)`.** The descent class `μ(0, 1/2) = [0 − T]` takes the sign of `−e < 0` at
the middle real root `e` of `x³ − x + 1/4`, so it is not a square, while `μ` kills `2E(ℚ)`. -/
theorem two_nsmul_ne_point37 (Q : curve37Model.toAffine.Point) : 2 • Q ≠ point37 := by
  intro hQ
  obtain ⟨e, he, he0, -⟩ := exists_middle_root_curve37Model
  have h1 : curve37Model.toAffine.μX 0 = 1 := by
    have h := curve37Model.toAffine.μ₀_two_nsmul Q
    rwa [hQ, point37, WeierstrassCurve.Affine.μ₀_some] at h
  have h2 := congrArg (fun m ↦ (curve37Model.baseChange ℝ).toAffine.evalM he
    (curve37Model.toAffine.localRes ℝ m)) h1
  simp only [map_one, WeierstrassCurve.Affine.localRes_μX, map_zero] at h2
  rw [WeierstrassCurve.Affine.evalM_μX_of_ne _ he (by linarith : (0 : ℝ) ≠ e),
    TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real, Units.val_mk0] at h2
  linarith

/-- **The class of `(0, 1/2)` generates `E(ℚ)/2E(ℚ)`**, which has order `2¹ · 1 = 2`: every class
is `0` or the class of `(0, 1/2)`. -/
theorem eq_zero_or_eq_point37
    (x : curve37Model.toAffine.Point ⧸ (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).range) :
    x = 0 ∨ x = (point37 : curve37Model.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).range) := by
  have hcard : Nat.card (curve37Model.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).range) = 2 := by
    rw [ShaTwo.card_quotient_two, finrank_point_curve37Model, card_ker_nsmul_two_curve37Model]
    norm_num
  have hne : (point37 : curve37Model.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).range) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
    rintro ⟨Q, hQ⟩
    exact two_nsmul_ne_point37 Q (by rwa [nsmulAddMonoidHom_apply] at hQ)
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : curve37Model.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).range)).1 hcard
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((huniq x hx).trans (huniq _ hne).symm)

end TauTrack.Descent
