module

public import TauTrack.LatticeWalks.OddOrder
public import TauTrack.ParityDescent.FermatCubes
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The `2`-torsion of `E_ρ : y² + y = x³` and Ribet's lemma at `2`

Lattice walks (`docs/LATTICE-WALKS.md` §12), the link of §11 with the `ℚ(ζ₁₂)` table made formal for the
curve `27a3` (`curve27a3` of S52), which has complex multiplication by `ℤ[ρ]`.

* `neg_some_eq_self_iff`: **a point `(x, y)` of `y² + y = x³` has order two iff `4x³ + 1 = 0`**,
  over every field; then `2y + 1 = 0`. The identity behind it is `4x³ + 1 = (2y + 1)²` on the curve.
* `not_cube_rat`, `irreducible_twoCubic`: `−1/4` is not a rational cube (the `2`-adic valuation `−2`
  is prime to `3`), so `X³ + 1/4` is irreducible over `ℚ`.
* `galActionHom_twoCubic_bijective`, `card_gal_twoCubic`: **over `ℚ` the Galois group of the
  `2`-torsion is `S₃`**, of order `6` (one real root, two non-real; Mathlib's
  `galActionHom_bijective_of_prime_degree'`).
* `not_cube_K3`, `card_gal_twoCubic_K3`, `gal_K3_root`: **over `ℚ(ζ₃) = ℚ(√−3)` the Galois group is
  cyclic of order `3`**, and every automorphism multiplies each root by a cube root of unity of
  `ℚ(ζ₃)`: it acts on the `2`-torsion as an automorphism `[η] : (x, y) ↦ (ηx, y)` of the curve. The
  norm turns a cube root of `−1/4` into a rational cube root of `1/16`; Mathlib's Kummer theory
  (`autEquivZmod`, `autEquivRootsOfUnity_smul`) gives the group and the roots of unity.
* `add_cm`, `cMat`: `(x, y) + (ηx, y) = (η²x, y)` on the points of order two, so `[η]` has matrix
  `c = [[0, 1], [1, 1]]` on `E[2]` in the basis `(P, [η]P)`; `c² = c + 1`, and `c³ = 1` in
  characteristic `2` (`cMat_mul_self`, `cMat_pow_three`). Its commutant is `{a + b c}`
  (`mul_cMat_comm_iff`).
* `eq_one_of_comm_cMat`, `not_two_dvd_card`: in characteristic `2` the commutant of `c` has no
  involution, so a finite group acting through it (with multiplier in `kˣ`) has odd order
  (Cauchy).
* `isotropic_ribet_cm_two`: **Ribet's lemma at `2` for a plane with complex multiplication by
  `ℤ[ρ]`**: if the residual plane action commutes with `c`, the lattice of `isotropic_ribet_co`
  has non-split reduction (through `isotropic_ribet_galois` of `OddOrder`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauTrack.ParityDescent

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace TauTrack.LatticeWalks.RhoTwoTorsion

/-! ## The points of order two -/

section Curve

variable {F : Type*} [Field F]

theorem equation_iff' (x y : F) :
    (curve27a3.baseChange F).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one]
  constructor <;> intro h <;> linear_combination h

theorem negY_eq (x y : F) : (curve27a3.baseChange F).toAffine.negY x y = -y - 1 := by
  simp [negY, WeierstrassCurve.baseChange]

/-- On `y² + y = x³`, `4x³ + 1 = (2y + 1)²`. -/
theorem four_cube_add_one {x y : F} (h : y ^ 2 + y = x ^ 3) : 4 * x ^ 3 + 1 = (2 * y + 1) ^ 2 := by
  linear_combination -4 * h

/-- **The points of order two of `y² + y = x³`**: `−(x, y) = (x, y)` iff `4x³ + 1 = 0`, over every
field. -/
theorem neg_some_eq_self_iff {x y : F} (h : (curve27a3.baseChange F).toAffine.Nonsingular x y) :
    -Point.some x y h = Point.some x y h ↔ 4 * x ^ 3 + 1 = 0 := by
  rw [Point.neg_some, Point.some.injEq, negY_eq, four_cube_add_one ((equation_iff' x y).1 h.1)]
  constructor
  · rintro ⟨-, hy⟩
    have h0 : 2 * y + 1 = 0 := by linear_combination -hy
    rw [h0]
    ring
  · intro h0
    have h1 : 2 * y + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    exact ⟨rfl, by linear_combination -h1⟩

/-- On a point of order two, `2y + 1 = 0`. -/
theorem two_y_add_one {x y : F} (h : (curve27a3.baseChange F).toAffine.Nonsingular x y)
    (h2 : -Point.some x y h = Point.some x y h) : 2 * y + 1 = 0 := by
  have h0 := (neg_some_eq_self_iff h).1 h2
  rw [four_cube_add_one ((equation_iff' x y).1 h.1)] at h0
  exact pow_eq_zero_iff two_ne_zero |>.mp h0

/-- `[η] : (x, y) ↦ (ηx, y)` maps the curve to itself when `η³ = 1`. -/
theorem equation_cm {x y η : F} (hη : η ^ 3 = 1) (h : y ^ 2 + y = x ^ 3) :
    y ^ 2 + y = (η * x) ^ 3 := by
  rw [mul_pow, hη, one_mul, h]

/-- **Complex multiplication on the `2`-torsion.** Let `η² + η + 1 = 0` with `η ≠ 1`, and let
`(x, y)` have `x ≠ 0` and `2y + 1 = 0` (a point of order two). Then the three points of order two
are `(x, y)`, `(ηx, y)`, `(η²x, y)`, and `(x, y) + (ηx, y) = (η²x, y)`. So in the basis
`(P, [η]P)` of `E[2]`, `[η]` sends `P ↦ [η]P` and `[η]P ↦ [η²]P = P + [η]P`: its matrix is
`cMat = [[0, 1], [1, 1]]`. -/
theorem add_cm [DecidableEq F] {x y η : F} (hx : x ≠ 0) (hy : 2 * y + 1 = 0)
    (hη : η ^ 2 + η + 1 = 0) (hη1 : η ≠ 1) (h₁ : (curve27a3.baseChange F).toAffine.Nonsingular x y)
    (h₂ : (curve27a3.baseChange F).toAffine.Nonsingular (η * x) y)
    (h₃ : (curve27a3.baseChange F).toAffine.Nonsingular (η ^ 2 * x) y) :
    Point.some x y h₁ + Point.some (η * x) y h₂ = Point.some (η ^ 2 * x) y h₃ := by
  have hne : x ≠ η * x := by
    intro h
    apply hη1
    have h0 : (1 - η) * x = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hx)).symm
  rw [Point.add_of_X_ne hne, Point.some.injEq, slope_of_X_ne hne, sub_self, zero_div]
  simp only [addX, addY, negAddY, negY, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃,
    map_zero, map_one]
  constructor
  · linear_combination (-x) * hη
  · linear_combination -hy

end Curve

/-! ## Over `ℚ`: the Galois group is `S₃` -/

/-- A rational number whose `2`-adic valuation is prime to `3` is not a cube. -/
theorem rat_pow_three_ne {q : ℚ} (hq : ¬ (3 : ℤ) ∣ padicValRat 2 q) (r : ℚ) : r ^ 3 ≠ q := by
  intro h
  apply hq
  rw [← h, padicValRat.pow]
  exact ⟨padicValRat 2 r, by push_cast; ring⟩

theorem padicValRat_two_inv_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k)⁻¹ = -k := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [padicValRat.inv, padicValRat.pow, h2, mul_one]

/-- `−1/4` is not a rational cube. -/
theorem not_cube_rat (b : ℚ) : b ^ 3 ≠ -1 / 4 := by
  refine rat_pow_three_ne ?_ b
  rw [show (-1 / 4 : ℚ) = -((2 : ℚ) ^ 2)⁻¹ by norm_num, padicValRat.neg,
    padicValRat_two_inv_pow]
  decide

/-- `1/16` is not a rational cube. -/
theorem not_cube_rat_sixteenth (b : ℚ) : b ^ 3 ≠ 1 / 16 := by
  refine rat_pow_three_ne ?_ b
  rw [show (1 / 16 : ℚ) = ((2 : ℚ) ^ 4)⁻¹ by norm_num, padicValRat_two_inv_pow]
  decide

/-- The cubic of the `x`-coordinates of the points of order two, `X³ + 1/4`. -/
noncomputable abbrev twoCubic : ℚ[X] := X ^ 3 - C (-1 / 4 : ℚ)

theorem irreducible_twoCubic : Irreducible twoCubic :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three not_cube_rat

theorem natDegree_twoCubic : twoCubic.natDegree = 3 := natDegree_X_pow_sub_C _

/-- **Over `ℚ`, the Galois group of the `2`-torsion of `y² + y = x³` is all of `S₃`**: its action
on the three complex roots of `X³ + 1/4` is bijective onto their permutations. -/
theorem galActionHom_twoCubic_bijective : Function.Bijective (Gal.galActionHom twoCubic ℂ) := by
  have hC : Fintype.card (twoCubic.rootSet ℂ) = 3 := by
    rw [card_rootSet_eq_natDegree irreducible_twoCubic.separable (IsAlgClosed.splits _),
      natDegree_twoCubic]
  have hR : Fintype.card (twoCubic.rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [mem_rootSet] at ha hb
    simp only [map_sub, map_pow, aeval_X, aeval_C] at ha hb
    ext
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective (sub_eq_zero.mp ha.2 |>.trans
      (sub_eq_zero.mp hb.2).symm)
  exact Gal.galActionHom_bijective_of_prime_degree' irreducible_twoCubic
    (by rw [natDegree_twoCubic]; exact Nat.prime_three) (by omega) (by omega)

/-- **The Galois group of the `2`-torsion over `ℚ` has order `6`.** -/
theorem card_gal_twoCubic : Nat.card twoCubic.Gal = 6 := by
  rw [Nat.card_congr (Equiv.ofBijective _ galActionHom_twoCubic_bijective), Nat.card_perm]
  have hC : Fintype.card (twoCubic.rootSet ℂ) = 3 := by
    rw [card_rootSet_eq_natDegree irreducible_twoCubic.separable (IsAlgClosed.splits _),
      natDegree_twoCubic]
  rw [Nat.card_eq_fintype_card, hC]
  rfl

/-! ## Over `ℚ(ζ₃) = ℚ(√−3)`: the Galois group is cyclic of order `3` -/

/-- `ℚ(ζ₃) = ℚ(√−3)`, the fixed field of the `χ₋₃` row. -/
abbrev K3 : Type := CyclotomicField 3 ℚ

instance : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

theorem finrank_K3 : Module.finrank ℚ K3 = 2 := by
  rw [IsCyclotomicExtension.finrank K3 (cyclotomic.irreducible_rat (n := 3) (by norm_num)),
    Nat.totient_prime Nat.prime_three]

/-- **`−1/4` is not a cube in `ℚ(√−3)`**: its norm would make `1/16` a rational cube. -/
theorem not_cube_K3 (b : K3) : b ^ 3 ≠ algebraMap ℚ K3 (-1 / 4) := by
  intro h
  have hn := congrArg (Algebra.norm ℚ) h
  rw [map_pow, Algebra.norm_algebraMap, finrank_K3] at hn
  exact not_cube_rat_sixteenth _ (hn.trans (by norm_num))

theorem irreducible_twoCubic_K3 :
    Irreducible (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three not_cube_K3

/-- **Over `ℚ(√−3)` the Galois group of the `2`-torsion is cyclic of order `3`** (Kummer theory:
`ℚ(√−3)` contains the cube roots of unity). -/
noncomputable def galK3Equiv :
    (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]).Gal ≃* Multiplicative (ZMod 3) :=
  autEquivZmod irreducible_twoCubic_K3 _ (IsCyclotomicExtension.zeta_spec 3 ℚ K3)

theorem card_gal_twoCubic_K3 : Nat.card (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]).Gal = 3 := by
  rw [Nat.card_congr galK3Equiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card]

/-- `ℚ(√−3)` contains a primitive cube root of unity. -/
theorem primitiveRoots_K3_nonempty : (primitiveRoots 3 K3).Nonempty :=
  ⟨_, (mem_primitiveRoots (by norm_num)).2 (IsCyclotomicExtension.zeta_spec 3 ℚ K3)⟩

/-- **Over `ℚ(√−3)` every automorphism of the `2`-torsion field multiplies all three roots of
`X³ + 1/4` by one cube root of unity `η ∈ ℚ(√−3)`**: on the points of order two `(α, −1/2)` it is
the complex multiplication `[η] : (x, y) ↦ (ηx, y)` (`equation_cm`, `add_cm`). -/
theorem gal_K3_root (σ : (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]).Gal) :
    ∃ η : K3, η ^ 3 = 1 ∧
      ∀ α : (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]).SplittingField,
        α ^ 3 = algebraMap K3 _ (algebraMap ℚ K3 (-1 / 4)) → σ α = algebraMap K3 _ η * α := by
  set u := autEquivRootsOfUnity primitiveRoots_K3_nonempty irreducible_twoCubic_K3
    (X ^ 3 - C (algebraMap ℚ K3 (-1 / 4)) : K3[X]).SplittingField σ
  refine ⟨((u : K3ˣ) : K3), ?_, fun α hα => ?_⟩
  · exact (mem_rootsOfUnity' _ _).1 u.2
  · refine (autEquivRootsOfUnity_smul primitiveRoots_K3_nonempty irreducible_twoCubic_K3 _ hα
      σ).symm.trans ?_
    rw [← Algebra.smul_def]
    rfl

/-! ## The matrix of complex multiplication on `E[2]`, and Ribet's lemma at `2` -/

section Matrix

open Matrix

variable (k : Type*) [CommRing k]

/-- The matrix of `[η]` on `E_ρ[2]` in the basis `(P, [η]P)` (`add_cm`): `[[0, 1], [1, 1]]`. -/
def cMat : Matrix (Fin 2) (Fin 2) k := !![0, 1; 1, 1]

/-- `c² = c + 1`, over every commutative ring. -/
theorem cMat_mul_self : cMat k * cMat k = cMat k + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `c³ = 1` in characteristic `2`. -/
theorem cMat_pow_three (h2 : (2 : k) = 0) : cMat k ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cMat, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination h2

variable {k}

/-- **The commutant of `c`**: `M c = c M` iff `M = [[a, b], [b, a + b]]`, i.e. `M = a + b c`. -/
theorem mul_cMat_comm_iff (M : Matrix (Fin 2) (Fin 2) k) :
    M * cMat k = cMat k * M ↔ M 1 0 = M 0 1 ∧ M 1 1 = M 0 0 + M 0 1 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [cMat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    exact ⟨h00.symm, by linear_combination -h01⟩
  · rintro ⟨h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination h10
      | linear_combination -h10
      | linear_combination -h11
      | linear_combination h11 - h10

/-- **The commutant of `c` has no involutions in characteristic `2`**: if `M c = c M` and
`M² = 1`, then `M = 1`. (Writing `M = a + b c`, `M² = a² + b² + b² c`, so `b = 0` and
`(a − 1)² = 0`.) -/
theorem eq_one_of_comm_cMat {k : Type*} [Field k] (h2 : (2 : k) = 0)
    {M : Matrix (Fin 2) (Fin 2) k} (hc : M * cMat k = cMat k * M) (hM : M * M = 1) : M = 1 := by
  obtain ⟨h10, h11⟩ := (mul_cMat_comm_iff M).1 hc
  have f00 := congrFun (congrFun hM 0) 0
  have f01 := congrFun (congrFun hM 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at f00 f01
  have hb : M 0 1 = 0 := by
    have : M 0 1 ^ 2 = 0 := by
      linear_combination f01 - M 0 1 * h11 - M 0 0 * M 0 1 * h2
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have ha : M 0 0 = 1 := by
    have : (M 0 0 - 1) ^ 2 = 0 := by
      linear_combination f00 - M 0 1 * h10 - M 0 1 * hb + (1 - M 0 0) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, h10, h11]

/-- In characteristic `2` a unit with `m² = 1` is `1`. -/
theorem units_eq_one_of_mul_self {k : Type*} [Field k] (h2 : (2 : k) = 0) {m : kˣ}
    (hm : m * m = 1) : m = 1 := by
  have h : (m : k) * m = 1 := by rw [← Units.val_mul, hm, Units.val_one]
  have : ((m : k) - 1) ^ 2 = 0 := by linear_combination h + (1 - (m : k)) * h2
  exact Units.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-- **A finite group with no element of order two has odd order** (Cauchy). -/
theorem not_two_dvd_card {Γ : Type*} [Group Γ] [Finite Γ] (h : ∀ γ : Γ, γ * γ = 1 → γ = 1) :
    ¬ 2 ∣ Nat.card Γ := by
  intro h2
  have := Fact.mk Nat.prime_two
  obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have h1 : γ = 1 := h γ (by rw [← sq, ← hγ, pow_orderOf_eq_one])
  rw [h1, orderOf_one] at hγ
  exact absurd hγ (by norm_num)

end Matrix

section Ribet

open IsLocalRing Matrix TauTrack.LatticeWalks.SiegelWalk TauTrack.LatticeWalks.IsotropicWalk
  TauTrack.LatticeWalks.CoisoWalk TauTrack.LatticeWalks.OddOrder

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {W : Type*} [Fintype W] [DecidableEq W] {H : Type*} [Group H]

/-- **Ribet's lemma at `2` for an isotropic plane with complex multiplication by `ℤ[ρ]`**, Galois
form. Let the residue field be finite of characteristic `2`, the plane two-dimensional, and the
residual action on it commute with `c = [[0, 1], [1, 1]]`, the matrix of `[ρ]` on `E_ρ[2]`
(`add_cm`). Then the lattice of `isotropic_ribet_co` has **non-split** reduction: the residual
image of the plane and the multiplier has odd order, because neither the commutant `k[c]` nor
`kˣ` contains an involution in characteristic `2` (`eq_one_of_comm_cMat`). Over `ℚ(√−3)` the
Galois action on `E_ρ[2]` is of this kind (`gal_K3_root`). -/
theorem isotropic_ribet_cm_two (hϖ : Irreducible ϖ) [Finite (ResidueField O)]
    (hchar : ringChar (ResidueField O) = 2)
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : H →* Matrix (Fin 2 ⊕ (W ⊕ Fin 2)) (Fin 2 ⊕ (W ⊕ Fin 2)) O) (ν : H →* Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤)
    (hcm : ∀ g, (ρ g).toBlocks₁₁.map (residue O) * cMat _ =
      cMat _ * (ρ g).toBlocks₁₁.map (residue O)) :
    ∃ (e : ℕ) (P : Matrix (Fin 2 ⊕ (W ⊕ Fin 2)) (Fin 2 ⊕ (W ⊕ Fin 2)) O)
      (σ : H →* Matrix (Fin 2 ⊕ (W ⊕ Fin 2)) (Fin 2 ⊕ (W ⊕ Fin 2)) O),
      IsotropicRibetCoAt ϖ J₀ ρ ν e P σ ∧ ¬ ResSplit σ := by
  have h2 : (2 : ResidueField O) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := ResidueField O)
    rw [hchar] at this
    exact_mod_cast this
  refine isotropic_ribet_galois hϖ K hJ₀ hJt hJd ρ ν hsym hc h ?_
  rw [hchar]
  refine not_two_dvd_card fun ⟨γ, g, hg⟩ hγ => ?_
  subst hg
  have e := congrArg Subtype.val hγ
  simp only [Subgroup.coe_mul, Subgroup.coe_one, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_one, Prod.snd_one] at e
  obtain ⟨e1, e2⟩ := e
  have hM := congrArg Units.val e1
  rw [Units.val_mul, Units.val_one] at hM
  have hM1 := eq_one_of_comm_cMat h2 (hcm g) hM
  have hm1 := units_eq_one_of_mul_self h2 e2
  ext : 1
  exact Prod.ext (Units.ext hM1) hm1

end Ribet

end TauTrack.LatticeWalks.RhoTwoTorsion
