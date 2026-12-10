module

public import TauTrack.GaloisSelmer.RibetLocal
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# A witness for the Steinberg shape

The local hypotheses of `ribet_class_unramified_at` (S74 step 3 (b)) are the Steinberg shape of
`ρ_f` at a prime `q ∥ N`: `ρ` is unipotent on inertia (`hu : (ρ t − 1)² = 0`), a Frobenius `F`
acts on `ρ(I)` by `q`-th powers (`hrel`), and the character of the Ribet class has `ψ(F) ≠ q`
(`hF`). This file shows that these hypotheses hold together, with nontrivial monodromy, for an
explicit representation.

* `iwahoriRep ϖ`: the units of the Iwahori monoid `{M : ϖ ∣ M₁₀}` acting on `O²`.
* `lowerUnit`, `diagUnit`, `upperUnit`: the units `(1 0; y 1)` with `ϖ ∣ y`, `(1 0; 0 u)`, and
  `(1 1; 0 1)`.
* **`steinberg_shape_witness`**: for `t = (1 0; ϖ 1)` and `F = (1 0; 0 q)`, with `q` a unit of `O`
  and `q̄² ≠ 1`, every hypothesis of `ribet_class_unramified_at` holds on `I = ⟨t⟩`, and
  `ρ t ≠ 1`. The residual character at `F` is `ψ(F) = q̄⁻¹`, the order found at a Steinberg prime.
* **`steinberg_shape_ribet`**: so `ribet_class_unramified_at` produces a nonzero class vanishing on
  `⟨t⟩`.
* `steinberg_shape_witness_padic`: the arithmetic hypotheses hold for `O = ℤ_[5]`, `q = 2`.

The matrices are Tate's: `t` is the image of a generator of tame inertia, `F t F⁻¹ = t^q` is the
relation `Frob · σ · Frob⁻¹ = σ^q` of the tame quotient (Iwasawa; Serre, *Local Fields*, IV §2),
and the lower-left entry is the monodromy `N`.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- The units of the Iwahori monoid acting on `O²` through the inclusion. -/
noncomputable abbrev iwahoriRep (ϖ : O) : (iwahori ϖ)ˣ →* M₂ :=
  (iwahori ϖ).subtype.comp (Units.coeHom _)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem iwahoriRep_dvd (ϖ : O) (g : (iwahori ϖ)ˣ) : ϖ ∣ iwahoriRep ϖ g 1 0 := (g : iwahori ϖ).2

/-- `(1 0; y 1)` with `ϖ ∣ y`, a unit of the Iwahori monoid. -/
def lowerUnit (y : O) (hy : ϖ ∣ y) : (iwahori ϖ)ˣ where
  val := ⟨lowerMat y, show ϖ ∣ lowerMat y 1 0 by simpa [lowerMat] using hy⟩
  inv := ⟨lowerMat (-y), show ϖ ∣ lowerMat (-y) 1 0 by simpa [lowerMat] using hy⟩
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]

/-- `(1 0; 0 u)` for a unit `u`, a unit of the Iwahori monoid. -/
def diagUnit (ϖ : O) (w : Oˣ) : (iwahori ϖ)ˣ where
  val := ⟨!![1, 0; 0, (w : O)], show ϖ ∣ !![1, 0; 0, (w : O)] 1 0 by simp⟩
  inv := ⟨!![1, 0; 0, ((w⁻¹ : Oˣ) : O)], show ϖ ∣ !![1, 0; 0, ((w⁻¹ : Oˣ) : O)] 1 0 by simp⟩
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `(1 1; 0 1)`, a unit of the Iwahori monoid. -/
def upperUnit (ϖ : O) : (iwahori ϖ)ˣ where
  val := ⟨!![1, 1; 0, 1], show ϖ ∣ !![(1 : O), 1; 0, 1] 1 0 by simp⟩
  inv := ⟨!![1, -1; 0, 1], show ϖ ∣ !![(1 : O), -1; 0, 1] 1 0 by simp⟩
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem lowerMat_sub_one_sq (y : O) : (lowerMat y - 1) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, sq, Matrix.mul_apply, Fin.sum_univ_two]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem lowerMat_mul_lowerMat (y z : O) : lowerMat y * lowerMat z = lowerMat (y + z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, Matrix.mul_apply, Fin.sum_univ_two]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem lowerMat_zero : lowerMat (0 : O) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem lowerMat_pow (y : O) (n : ℕ) : lowerMat y ^ n = lowerMat (n * y) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]
  | succ n ih => rw [pow_succ, ih, lowerMat_mul_lowerMat]; push_cast; ring_nf

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- A unit acting by `(1 0; y 1)` acts by `(1 0; ky 1)` through its `k`-th power, `k ∈ ℤ`. -/
theorem iwahoriRep_zpow_of_eq_lowerMat {g : (iwahori ϖ)ˣ} {y : O}
    (hg : iwahoriRep ϖ g = lowerMat y) (k : ℤ) : iwahoriRep ϖ (g ^ k) = lowerMat (k * y) := by
  have hinv : iwahoriRep ϖ g⁻¹ = lowerMat (-y) := by
    calc iwahoriRep ϖ g⁻¹ = iwahoriRep ϖ g⁻¹ * (lowerMat y * lowerMat (-y)) := by
          rw [lowerMat_mul_lowerMat, add_neg_cancel, lowerMat_zero, Matrix.mul_one]
      _ = lowerMat (-y) := by
          rw [← Matrix.mul_assoc, ← hg, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  induction k using Int.induction_on with
  | zero => simp [lowerMat_zero]
  | succ n ih =>
    rw [zpow_add_one, map_mul, ih, hg, lowerMat_mul_lowerMat]
    push_cast; ring_nf
  | pred n ih =>
    rw [zpow_sub_one, map_mul, ih, hinv, lowerMat_mul_lowerMat]
    push_cast; ring_nf

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- `(1 0; 0 w) (1 0; y 1) (1 0; 0 w)⁻¹ = (1 0; wy 1)`. -/
theorem iwahoriRep_conj_lowerUnit (w : Oˣ) {y : O} (hy : ϖ ∣ y) :
    iwahoriRep ϖ (diagUnit ϖ w * lowerUnit y hy * (diagUnit ϖ w)⁻¹) = lowerMat (w * y) := by
  change !![1, 0; 0, (w : O)] * lowerMat y * !![1, 0; 0, ((w⁻¹ : Oˣ) : O)] = lowerMat (w * y)
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Steinberg shape is consistent.** For the units of the Iwahori monoid, `t = (1 0; ϖ 1)`,
`I = ⟨t⟩` and `F = (1 0; 0 q)`, with `q` a unit of `O` and `q̄² ≠ 1`, every hypothesis of
`ribet_class_unramified_at` holds (`hc`, `hspan` with `b = 1`, `hu`, `hrel`, `hF`), and `ρ t ≠ 1`:
the monodromy is nonzero. -/
theorem steinberg_shape_witness (hϖ : Irreducible ϖ) {q : ℕ} (hq : IsUnit (q : O))
    (hq2 : (q : ResidueField O) ^ 2 ≠ 1) :
    (∀ g, ϖ ∣ iwahoriRep ϖ g 1 0) ∧ iwahoriRep ϖ (lowerUnit ϖ dvd_rfl) ≠ 1 ∧
      (1 : O) • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
        Submodule.span O (Set.range (iwahoriRep ϖ)) ∧
      (∀ t ∈ (Subgroup.zpowers (lowerUnit ϖ dvd_rfl) : Set (iwahori ϖ)ˣ),
        (iwahoriRep ϖ t - 1) ^ 2 = 0) ∧
      (∀ t ∈ (Subgroup.zpowers (lowerUnit ϖ dvd_rfl) : Set (iwahori ϖ)ˣ),
        iwahoriRep ϖ (diagUnit ϖ hq.unit * t * (diagUnit ϖ hq.unit)⁻¹) = iwahoriRep ϖ t ^ q) ∧
      extChar hϖ (iwahoriRep ϖ) (iwahoriRep_dvd ϖ) (diagUnit ϖ hq.unit) ≠ q := by
  have hL : iwahoriRep ϖ (lowerUnit ϖ dvd_rfl) = lowerMat ϖ := rfl
  refine ⟨iwahoriRep_dvd ϖ, fun h ↦ hϖ.ne_zero ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hL, lowerMat] using congrFun (congrFun h 1) 0
  · have hU : (1 : O) • single (0 : Fin 2) (1 : Fin 2) (1 : O) =
        iwahoriRep ϖ (upperUnit ϖ) - iwahoriRep ϖ 1 := by
      change _ = !![(1 : O), 1; 0, 1] - 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_fin_two]
    rw [hU]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    rw [iwahoriRep_zpow_of_eq_lowerMat hL k]
    exact lowerMat_sub_one_sq _
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← conj_zpow, iwahoriRep_zpow_of_eq_lowerMat (iwahoriRep_conj_lowerUnit _ dvd_rfl) k,
      iwahoriRep_zpow_of_eq_lowerMat hL k, lowerMat_pow, IsUnit.unit_spec]
    ring_nf
  · have hres : (q : ResidueField O) ≠ 0 := by
      have := (hq.map (residue O)).ne_zero
      rwa [map_natCast] at this
    rw [extChar_apply]
    change residue O 1 * (residue O ((hq.unit : Oˣ) : O))⁻¹ ≠ q
    rw [IsUnit.unit_spec, map_one, one_mul, map_natCast]
    intro h
    apply hq2
    calc (q : ResidueField O) ^ 2 = q * q := sq _
      _ = q * (q : ResidueField O)⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hres

/-- **Ribet's class at a Steinberg place, on the witness.** On the Iwahori units with
`I = ⟨(1 0; ϖ 1)⟩` and `F = (1 0; 0 q)`, `ribet_class_unramified_at` gives a nonzero class of
`H¹(G, κ(ψ))` vanishing on `I`. -/
theorem steinberg_shape_ribet (hϖ : Irreducible ϖ) {q : ℕ} (hq : IsUnit (q : O))
    (hq2 : (q : ResidueField O) ^ 2 ≠ 1) :
    ∃ (P : M₂) (σ : (iwahori ϖ)ˣ →* M₂), P.det ≠ 0 ∧ (∀ g, iwahoriRep ϖ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ (iwahoriRep ϖ) (iwahoriRep_dvd ϖ))),
        ⇑z = extFun σ ∧ H1π (charRep.{u} (extChar hϖ (iwahoriRep ϖ) (iwahoriRep_dvd ϖ))) z ≠ 0 ∧
        ∀ t ∈ (Subgroup.zpowers (lowerUnit ϖ dvd_rfl) : Set (iwahori ϖ)ˣ), z t = 0 := by
  obtain ⟨-, -, hspan, hu, hrel, hF⟩ := steinberg_shape_witness hϖ hq hq2
  exact ribet_class_unramified_at hϖ (iwahoriRep ϖ) (iwahoriRep_dvd ϖ) one_ne_zero hspan _ _ q
    hu hrel hF

section padic

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The arithmetic hypotheses hold for `O = ℤ_[5]`, `ϖ = 5`, `q = 2`: `2` is a unit and
`2² = 4 ≠ 1` in `𝔽₅`. -/
theorem steinberg_shape_witness_padic :
    IsUnit ((2 : ℕ) : ℤ_[5]) ∧ ((2 : ℕ) : ResidueField ℤ_[5]) ^ 2 ≠ 1 := by
  refine ⟨(IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg PadicInt.residueField h
    rw [map_natCast, map_natCast, map_zero] at this
    exact absurd this (by decide)
  · have := congrArg PadicInt.residueField h
    rw [map_pow, map_natCast, map_one] at this
    exact absurd this (by decide)

end padic

end TauTrack.GaloisSelmer
