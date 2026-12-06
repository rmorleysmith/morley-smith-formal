module

public import TauTrack.Manin.Level11Order
import Mathlib.Tactic

/-!
# A point of a complex torus as an extension

Let `H` be a lattice (`H₁` of a complex torus `A`) with its **period map** `p : H → L` into the complex vector space
`L = H_ℂ/F⁰` (the Lie algebra of `A`); so `A = L/p(H)`. For an elliptic curve `ℂ/Λ`: `H = Λ`, `L = ℂ`, `p` the
inclusion.

For `z ∈ L` the **extension `E_z`** of `ℤ` by `H` is the lattice `H × ℤ` with

* the weight filtration `W₋₁ = H × 0 ⊂ W₀ = H × ℤ`, with graded pieces `H` (weight `−1`) and `ℤ` (weight `0`);
* the period map `p_z (h, n) = p h − n·z`, whose kernel after complexification is the Hodge filtration `F⁰`.

An **isomorphism of extensions** `E_z → E_{z'}` is an isomorphism of the lattices that is the identity on `H` and on
the quotient `ℤ`, and respects the period maps. This file proves, for any `p`:

* `exists_isExtIso_iff`: **`E_z ≅ E_{z'}` iff `z' − z ∈ p(H)`.** So the extensions are classified by `L/p(H) = A`: a
  point of the torus is an extension class. (Carlson's theorem in this case; the general statement is `[memory]`.)
* `exists_lift_iff`: **`E_z` has an integral class in `F⁰` lifting the generator of `ℤ` iff `z ∈ p(H)`**: a Hodge
  class exists exactly when the extension is trivial.
* `comp_eq_iff_ker`: the link with the Hodge filtration: a map that is the identity on `H_ℂ` carries `F⁰` into `F⁰`
  iff it respects the period maps (linear algebra over any commutative ring).
* `cusp_extension_split_iff`: **at level 11, the extension attached to `k` times the cusp class `(0) − (∞)` splits
  iff `5 ∣ k`** (from S35(g)): the torsion point of order 5 as an extension of order 5.

Batch S48 (`docs/batches/S48-progress.md`).
-/

@[expose] public section

namespace TauTrack.MixedHodge

section General

variable {H L : Type*} [AddCommGroup H] [AddCommGroup L]

/-- The period map of the extension `E_z`: `(h, n) ↦ p h − n·z`. -/
def perExt (p : H →+ L) (z : L) : H × ℤ →+ L :=
  p.comp (AddMonoidHom.fst H ℤ) - (zmultiplesHom L z).comp (AddMonoidHom.snd H ℤ)

@[simp]
theorem perExt_apply (p : H →+ L) (z : L) (x : H × ℤ) : perExt p z x = p x.1 - x.2 • z := by
  simp [perExt]

/-- An isomorphism of extensions `E_z → E_{z'}`: the identity on `H` and on the quotient `ℤ`, compatible with the
period maps. -/
structure IsExtIso (p : H →+ L) (z z' : L) (φ : H × ℤ ≃+ H × ℤ) : Prop where
  /-- `φ` is the identity on the sub-object `H`. -/
  sub : ∀ h : H, φ (h, 0) = (h, 0)
  /-- `φ` induces the identity on the quotient `ℤ`. -/
  quot : ∀ x : H × ℤ, (φ x).2 = x.2
  /-- `φ` respects the period maps (equivalently, the Hodge filtrations: `comp_eq_iff_ker`). -/
  per : ∀ x : H × ℤ, perExt p z' (φ x) = perExt p z x

/-- The shear `(h, n) ↦ (h + n·μ, n)`: the change of the integral splitting by `μ ∈ H`. -/
def shear (μ : H) : H × ℤ ≃+ H × ℤ where
  toFun x := (x.1 + x.2 • μ, x.2)
  invFun x := (x.1 - x.2 • μ, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
    · rfl

/-- **Extensions of `ℤ` by `H` are classified by `L/p(H)`**: `E_z ≅ E_{z'}` iff `z' − z` is a period. -/
theorem exists_isExtIso_iff (p : H →+ L) (z z' : L) :
    (∃ φ, IsExtIso p z z' φ) ↔ z' - z ∈ p.range := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨(φ (0, 1)).1, ?_⟩
    have h := hφ.per (0, 1)
    rw [perExt_apply, perExt_apply, hφ.quot] at h
    simp only [one_smul, map_zero, zero_sub] at h
    calc p (φ (0, 1)).1 = (p (φ (0, 1)).1 - z') + z' := by abel
      _ = z' - z := by rw [h]; abel
  · rintro ⟨μ, hμ⟩
    refine ⟨shear μ, ⟨fun h => by simp [shear], fun x => rfl, fun x => ?_⟩⟩
    simp only [perExt_apply, shear, AddEquiv.coe_mk, Equiv.coe_fn_mk, map_add, map_zsmul, hμ, smul_sub]
    abel

/-- `E_z` is split (isomorphic to `E₀`) iff `z` is a period. -/
theorem exists_isExtIso_zero_iff (p : H →+ L) (z : L) : (∃ φ, IsExtIso p z 0 φ) ↔ z ∈ p.range := by
  rw [exists_isExtIso_iff, zero_sub, neg_mem_iff]

/-- **A Hodge class exists iff the extension is trivial**: there is an integral class lifting the generator of `ℤ`
and killed by the period map (so lying in `F⁰`) exactly when `z` is a period. -/
theorem exists_lift_iff (p : H →+ L) (z : L) :
    (∃ x : H × ℤ, x.2 = 1 ∧ perExt p z x = 0) ↔ z ∈ p.range := by
  constructor
  · rintro ⟨x, hx, h⟩
    rw [perExt_apply, hx, one_smul, sub_eq_zero] at h
    exact ⟨x.1, h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(h, 1), rfl, by simp⟩

/-! ### The group of extension classes -/

/-- **The class of the extension `E_z`**: the image of `z` in `L ⧸ p(H)`, the torus. -/
def extClass (p : H →+ L) : L →+ L ⧸ p.range :=
  QuotientAddGroup.mk' p.range

/-- Every point of the torus `L ⧸ p(H)` is the class of an extension. -/
theorem extClass_surjective (p : H →+ L) : Function.Surjective (extClass p) :=
  QuotientAddGroup.mk'_surjective _

/-- **Two extensions are isomorphic iff they have the same class.** -/
theorem extClass_eq_iff (p : H →+ L) (z z' : L) :
    extClass p z = extClass p z' ↔ ∃ φ, IsExtIso p z z' φ := by
  rw [exists_isExtIso_iff, extClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq, neg_add_eq_sub]

/-- The class vanishes iff `z` is a period, iff the extension carries a Hodge class (`exists_lift_iff`). -/
theorem extClass_eq_zero_iff (p : H →+ L) (z : L) : extClass p z = 0 ↔ z ∈ p.range :=
  QuotientAddGroup.eq_zero_iff z

/-- **The Baer sum is the sum of the points**: on a common lift `n` of the quotient, the period maps of `E_z` and
`E_{z'}` add up to the period map of `E_{z + z'}`. -/
theorem perExt_add (p : H →+ L) (z z' : L) (h h' : H) (n : ℤ) :
    perExt p z (h, n) + perExt p z' (h', n) = perExt p (z + z') (h + h', n) := by
  simp only [perExt_apply, map_add, smul_add]
  abel

end General

/-! ### The link with the Hodge filtration -/

section Filtration

variable {R : Type*} [CommRing R] {Mc Lc : Type*} [AddCommGroup Mc] [Module R Mc] [AddCommGroup Lc]
  [Module R Lc]

/-- Let `P`, `P'` be two period maps on `M_ℂ` that agree on `H_ℂ` and are onto `L` already from `H_ℂ`, and let `φ` be
the identity on `H_ℂ`. Then `φ` carries `F⁰ = ker P` into `ker P'` iff `P' ∘ φ = P`. So "respects the period maps"
in `IsExtIso` is the same as "respects the Hodge filtrations". -/
theorem comp_eq_iff_ker (Hc : Submodule R Mc) (P P' : Mc →ₗ[R] Lc) (φ : Mc →ₗ[R] Mc)
    (hφ : ∀ x ∈ Hc, φ x = x) (hP : ∀ x ∈ Hc, P' x = P x) (hsurj : ∀ y, ∃ x ∈ Hc, P x = y) :
    (∀ x, P x = 0 → P' (φ x) = 0) ↔ ∀ x, P' (φ x) = P x := by
  constructor
  · intro hker x
    obtain ⟨h, hh, hPh⟩ := hsurj (P x)
    have h0 := hker (x - h) (by rw [map_sub, hPh, sub_self])
    rw [map_sub, map_sub, hφ h hh, hP h hh, hPh, sub_eq_zero] at h0
    exact h0
  · intro h x hx
    rw [h, hx]

end Filtration

/-! ### Level 11: the cusp class as an extension of order 5 -/

section LevelEleven

open TauTrack.Manin TauCeti TauCeti.ModularSymbols OnePoint

/-- **The extension attached to `k·((0) − (∞))` on `X₀(11)` splits iff `5 ∣ k`.** Here `H = Λ_f` is the period
lattice of `f = η(z)²η(11z)²`, and the point is `k·I₀`, `I₀ = ∫₀^∞ f`. -/
theorem cusp_extension_split_iff (k : ℤ) :
    (∃ φ, IsExtIso periodLattice11.subtype
      ((k : ℂ) * cuspIntegral eta11Form ((0 : ℚ) : OnePoint ℚ) ∞) 0 φ) ↔ 5 ∣ k := by
  rw [exists_isExtIso_zero_iff, AddSubgroup.range_subtype]
  exact int_mul_mem_periodLattice11_iff k

/-- **The extension class of the cusp `(0) − (∞)` has order exactly 5** in `ℂ/Λ_f`. -/
theorem addOrderOf_extClass_cusp :
    addOrderOf (extClass periodLattice11.subtype
      (cuspIntegral eta11Form ((0 : ℚ) : OnePoint ℚ) ∞)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine addOrderOf_eq_prime ?_ ?_
  · rw [← map_nsmul, extClass_eq_zero_iff, AddSubgroup.range_subtype]
    have h := (int_mul_mem_periodLattice11_iff 5).2 (dvd_refl 5)
    simpa [nsmul_eq_mul] using h
  · rw [Ne, extClass_eq_zero_iff, AddSubgroup.range_subtype]
    intro h
    have h1 := (int_mul_mem_periodLattice11_iff 1).1 (by simpa using h)
    norm_num at h1

end LevelEleven

end TauTrack.MixedHodge
