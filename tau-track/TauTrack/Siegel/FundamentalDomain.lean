module

public import TauTrack.Siegel.DegreeOne
public import TauTrack.Siegel.Generators
public import TauTrack.Systole.Basic
public import TauTrack.Orbifold.Triangle
import Mathlib.Tactic

/-!
# Siegel's fundamental domain, defined geometrically

The standard fundamental domain `𝒟 = {|z| ≥ 1, |Re z| ≤ 1/2}` of `SL(2, ℤ)` (Mathlib's
`ModularGroup.fd`) has one condition for each kind of generator. `|Re z| ≤ 1/2` picks a
representative for the translations `T : z ↦ z + 1`. `|z| ≥ 1` is the condition for the inversion
`S : z ↦ −1/z`. It says that `Im` cannot be increased, because `Im(γz) = Im z / |cz + d|²`. Siegel's
fundamental domain `F_n` of `Sp(2n, ℤ)` on `ℍ_n` (Siegel 1939; Klingen's book, §I.2) has the same
three parts, one for each family of standard generators (`Generators.lean`):

* **height** (`HeightReduced`), for `J = (0 −1; 1 0)` and everything it generates:
  `|det(CZ + D)| ≥ 1` for every `γ ∈ Sp(2n, ℤ)`. Since
  **`det Im(γZ) = det Im Z / |det(CZ + D)|²`** (`height_smul`), this says exactly that
  `det Im Z` is largest on the orbit (`heightReduced_iff`). With `γ = J` it gives `|det Z| ≥ 1`
  (`one_le_normSq_det`).
* **Minkowski reduction** (`MinkowskiReduced`), for `(U 0; 0 U⁻ᵀ)`, `U ∈ GL(n, ℤ)`, which acts by
  `Z ↦ U Z Uᵀ` (`smul_gU_val'`), so `Y ↦ U Y Uᵀ` on `Y = Im Z` (`im_smul_gU`): `Y` is
  Minkowski-reduced, that is, each `y_kk` is least among the values `gᵀ Y g` of integral vectors
  `g` with `gcd(g_k, …, g_{n−1}) = 1`, and `y_{k,k+1} ≥ 0`.
* **shear** (`ShearReduced`), for `(1 S; 0 1)`, `S` integral symmetric, which acts by
  `Z ↦ Z + S` (`smul_gT_val`): `|Re z_ij| ≤ 1/2` for every entry. Every point can be sheared
  into this cube (`exists_shearReduced`).

`siegelFD n` is the intersection.

**Genus one.** `toSiegel_mem_siegelFD_iff`: `F_1` is exactly Mathlib's `𝒟`. Minkowski reduction is
empty in rank one. The height condition is `|cz + d| ≥ 1` for every `(c, d) ≠ (0, 0)`; `γ = S`
gives `|z| ≥ 1`, and conversely `|m + nz|² ≥ 1` on `𝒟` (`Systole/Basic.lean`).

**The shear picture** (`mem_fd_iff_shear`). `𝒟` is the image of the half-strip
`[−1/2, 1/2] × [0, ∞)` under the shear `(u, v) ↦ (u, √(1 − u²) + v)`. This is the parametrisation
that Haberland's formula integrates over (`Haberland/ShearGreen.lean`, `Haberland/BoundaryGreen.lean`,
truncated at height `T`).

**The simplicial picture.**
* `mem_fd_iff_triangle`: `𝒟` is two copies of the triangle `Δ` with vertices `i`, `ρ`, `∞`,
  namely `Δ` and its mirror image under `σ₁(z) = −z̄`. The sides of `Δ` are the mirrors of the three
  reflections `σ₁, σ₂, σ₃` of `Orbifold/Triangle.lean`.
* `I_mem_triangle`, `rho_mem_triangle`, `I_on_mirrors`, `rho_on_mirrors`: the finite vertices lie
  on `Δ`, each on two mirrors. The cusp is the third vertex.
* `exists_triangleAction_mem_triangle`: every point of `ℍ` is moved into `Δ` by the `(2, 3, ∞)`
  Coxeter group acting by `σ₁, σ₂, σ₃`. This is the covering half of S30(b).
* `negConj_mem_siegelFD`: in every genus, the anti-holomorphic involution `Z ↦ −Z̄` maps `F_n` to
  itself. It conjugates `γ = (A B; C D)` to `(A −B; −C D)` (`flipSp`), and
  `|det(C(−Z̄) + D)| = |det(−CZ + D)|`. It is the genus-`n` form of `σ₁`. The extended group
  `Sp(2n, ℤ) ⋊ ⟨Z ↦ −Z̄⟩` acts with half of `F_n` as its fundamental domain, just as `PGL(2, ℤ)`
  does with `Δ` in genus one (this is a statement only, not proved here).

## Status (29 Nov 2026)

* Proved, in `HeightMax.lean`: every orbit meets `F_n` (`exists_smul_mem_siegelFD`).
* Open: `F_n` is cut out by finitely many height inequalities (Siegel 1939). The missing input
  is Minkowski's bound `y₁₁ ⋯ y_nn ≤ c_n det Y` for reduced `Y`. With it, `height < 1` at a
  reduced `Z` bounds the bottom rows `(C D)`. Medium hard; not yet tried.
* Open: two interior points of `F_n` in one orbit differ by `±1`. This needs the finiteness
  above and an argument that the strict inequalities pin down `γ`. Hard; not tried.
* Not proved, stated only: half of `F_n` is a fundamental domain for `Sp(2n, ℤ) ⋊ ⟨Z ↦ −Z̄⟩`.

TauCeti's `IsMinkowskiReduced` (`LinearAlgebra/IntegralLattice/PosDef/Reduction.lean`, pin 522d48f) is
the same condition for integral lattices with integer norms. ROADMAP rows S58(f), S9(c), S30.
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups ComplexOrder ComplexConjugate Modular

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The height `det Im Z` -/

/-- The height `det Im Z` of a point of `ℍ_n`. -/
noncomputable def height (Z : SiegelUpperHalfSpace n) : ℝ := (Z.1.map Complex.im).det

theorem height_pos (Z : SiegelUpperHalfSpace n) : 0 < height Z := Z.2.2.det_pos

theorem det_cx_real (A : Matrix n n ℝ) : (cx A).det = (A.det : ℂ) := by
  rw [cx_eq, ← RingHom.map_det]; rfl

theorem det_imH {Z : Matrix n n ℂ} (hZ : Z.IsSymm) : (imH Z).det = ((Z.map Complex.im).det : ℂ) := by
  rw [imH_of_isSymm hZ, det_cx_real]

/-- **`det Im(MZ) = det Im Z / |det(CZ + D)|²`.** -/
theorem height_smul (M : symplecticGroup n ℝ) (Z : SiegelUpperHalfSpace n) :
    height (M • Z) = height Z / Complex.normSq (j M.1 Z.1) := by
  have h := congrArg det (imH_act M.2 Z.2)
  have hsymm : (M • Z).1.IsSymm := (M • Z).2.1
  rw [← smul_val] at h
  rw [det_mul, det_mul, det_conjTranspose, det_nonsing_inv, det_imH hsymm, det_imH Z.2.1,
    Ring.inverse_eq_inv'] at h
  have hj : j M.1 Z.1 ≠ 0 := j_ne_zero M.2 Z.2
  have hN : (Complex.normSq (j M.1 Z.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hj).ne'
  apply Complex.ofReal_injective
  rw [height, h, Complex.ofReal_div, height, ← Complex.mul_conj, star_inv₀]
  simp only [j, Complex.star_def]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-! ## The three conditions -/

/-- **The height condition**: `|det(CZ + D)| ≥ 1` for every `γ ∈ Sp(2n, ℤ)`. -/
def HeightReduced (Z : SiegelUpperHalfSpace n) : Prop :=
  ∀ γ : symplecticGroup n ℤ, 1 ≤ Complex.normSq (j (ofInt γ).1 Z.1)

/-- The height condition says that `det Im Z` is largest on the orbit of `Z`. -/
theorem heightReduced_iff (Z : SiegelUpperHalfSpace n) :
    HeightReduced Z ↔ ∀ γ : symplecticGroup n ℤ, height (ofInt γ • Z) ≤ height Z := by
  refine forall_congr' fun γ ↦ ?_
  have hN : 0 < Complex.normSq (j (ofInt γ).1 Z.1) :=
    Complex.normSq_pos.mpr (j_ne_zero (ofInt γ).2 Z.2)
  rw [height_smul, div_le_iff₀ hN, le_mul_iff_one_le_right (height_pos Z)]

/-- **Minkowski reduction** of a real symmetric matrix (Minkowski 1905): `y_kk ≤ gᵀ Y g` for every
integral `g` with `gcd(g_k, …, g_{m−1}) = 1`, and `y_{k,k+1} ≥ 0`. -/
def MinkowskiReduced {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ (k : Fin m) (g : Fin m → ℤ), (Finset.Ici k).gcd g = 1 →
      Y k k ≤ (fun i ↦ (g i : ℝ)) ⬝ᵥ (Y *ᵥ fun i ↦ (g i : ℝ))) ∧
    ∀ k l : Fin m, l.1 = k.1 + 1 → 0 ≤ Y k l

/-- **The shear condition**: `|Re z_ij| ≤ 1/2` for every entry. -/
def ShearReduced (Z : SiegelUpperHalfSpace n) : Prop :=
  ∀ i j, |(Z.1 i j).re| ≤ 1 / 2

/-- **Siegel's fundamental domain** `F_n`: height, Minkowski reduction, shear. -/
def siegelFD (m : ℕ) : Set (SiegelUpperHalfSpace (Fin m)) :=
  {Z | HeightReduced Z ∧ MinkowskiReduced (Z.1.map Complex.im) ∧ ShearReduced Z}

/-! ## The generators and the three conditions -/

theorem cx_map_int (A : Matrix n n ℤ) : cx (A.map (Int.cast : ℤ → ℝ)) = A.map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [cx]

theorem ofInt_val (γ : symplecticGroup n ℤ) :
    (ofInt γ).1 = γ.1.map (Int.cast : ℤ → ℝ) := rfl

/-- **The shear** `(1 S; 0 1)` acts by `Z ↦ Z + S`. -/
theorem smul_gT_val (S : Matrix n n ℤ) (hS : S.IsSymm) (Z : SiegelUpperHalfSpace n) :
    (ofInt (gT S hS) • Z).1 = Z.1 + S.map (Int.cast : ℤ → ℂ) := by
  rw [smul_val, ofInt_val, gT, act, num, den]
  simp only [fromBlocks_map, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, cx_map_int]
  simp

/-- Every point can be sheared into the cube `|Re z_ij| ≤ 1/2`. -/
theorem exists_shearReduced (Z : SiegelUpperHalfSpace n) :
    ∃ (S : Matrix n n ℤ) (hS : S.IsSymm), ShearReduced (ofInt (gT S hS) • Z) := by
  let S : Matrix n n ℤ := Matrix.of fun i j ↦ -round (Z.1 i j).re
  have hS : S.IsSymm := by
    ext i j
    simp only [S, transpose_apply, of_apply]
    rw [show Z.1 j i = Z.1 i j from congrFun (congrFun Z.2.1 i) j]
  refine ⟨S, hS, fun i j ↦ ?_⟩
  rw [smul_gT_val, Matrix.add_apply, Matrix.map_apply]
  simp only [S, Matrix.of_apply]
  rw [Complex.add_re, Complex.intCast_re, Int.cast_neg, ← sub_eq_add_neg]
  exact abs_sub_round _

/-- **`J = (0 −1; 1 0)`** has `det(CZ + D) = det Z`. -/
theorem j_gJ (Z : Matrix n n ℂ) : j (ofInt (gJ : symplecticGroup n ℤ)).1 Z = Z.det := by
  rw [j, ofInt_val, gJ, den]
  simp only [fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, cx_map_int]
  simp

/-- On `F_n`, `|det Z| ≥ 1`: the height condition for `J`. -/
theorem one_le_normSq_det {Z : SiegelUpperHalfSpace n} (hZ : HeightReduced Z) :
    1 ≤ Complex.normSq Z.1.det := by
  simpa [j_gJ] using hZ gJ

theorem map_cast_mul_inv {U V : Matrix n n ℤ} (hVU : V * U = 1) :
    ((Vᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (Uᵀ).map (Int.cast : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : Uᵀ * Vᵀ = 1 := by rw [← transpose_mul, hVU, transpose_one]
  ext i j
  have := congrArg (Int.cast : ℤ → ℂ) (congrArg (fun M : Matrix n n ℤ ↦ M i j) h)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at this ⊢
  push_cast at this
  exact this

theorem act_gU (U V : Matrix n n ℤ) (hVU : V * U = 1) (W : Matrix n n ℂ) :
    act (ofInt (gU U V hVU)).1 W =
      U.map (Int.cast : ℤ → ℂ) * W * (Uᵀ).map (Int.cast : ℤ → ℂ) := by
  rw [ofInt_val, gU, act, num, den]
  simp only [fromBlocks_map, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, cx_map_int, Matrix.map_zero _ (Int.cast_zero), cx_zero, Matrix.zero_mul,
    zero_add, add_zero]
  rw [map_cast_mul_inv hVU]

/-- **`(U 0; 0 U⁻ᵀ)` acts by `Z ↦ U Z Uᵀ`.** -/
theorem smul_gU_val' (U V : Matrix n n ℤ) (hVU : V * U = 1) (Z : SiegelUpperHalfSpace n) :
    (ofInt (gU U V hVU) • Z).1 =
      U.map (Int.cast : ℤ → ℂ) * Z.1 * (Uᵀ).map (Int.cast : ℤ → ℂ) := by
  rw [smul_val]; exact act_gU U V hVU _

theorem im_intMat_mul_mul (A B : Matrix n n ℤ) (Z : Matrix n n ℂ) :
    (A.map (Int.cast : ℤ → ℂ) * Z * B.map (Int.cast : ℤ → ℂ)).map Complex.im =
      A.map (Int.cast : ℤ → ℝ) * Z.map Complex.im * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
  ring

/-- On imaginary parts, `GL(n, ℤ)` acts by `Y ↦ U Y Uᵀ`: Minkowski reduction picks a
representative. -/
theorem im_smul_gU (U V : Matrix n n ℤ) (hVU : V * U = 1) (Z : SiegelUpperHalfSpace n) :
    (ofInt (gU U V hVU) • Z).1.map Complex.im =
      U.map (Int.cast : ℤ → ℝ) * Z.1.map Complex.im * (Uᵀ).map (Int.cast : ℤ → ℝ) := by
  rw [smul_gU_val', im_intMat_mul_mul]

/-! ## Genus one: `F_1 = 𝒟` -/

open DegreeOne in
theorem minkowskiReduced_one (Y : Matrix (Fin 1) (Fin 1) ℝ) : MinkowskiReduced Y := by
  refine ⟨fun k g hg ↦ ?_, fun k l hkl ↦ by omega⟩
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  have hI : Finset.Ici (0 : Fin 1) = {0} := by ext x; simp [Subsingleton.elim x 0]
  rw [hI, Finset.gcd_singleton, ← Int.abs_eq_normalize] at hg
  have h1 : ((g 0 : ℝ)) ^ 2 = 1 := by
    have : (g 0) ^ 2 = 1 := by rw [← sq_abs, hg, one_pow]
    exact_mod_cast this
  simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have e : (g 0 : ℝ) * (Y 0 0 * g 0) = Y 0 0 * (g 0 : ℝ) ^ 2 := by ring
  rw [e, h1, mul_one]

open DegreeOne in
/-- **`F_1` is Mathlib's fundamental domain `𝒟`.** -/
theorem toSiegel_mem_siegelFD_iff (z : ℍ) : toSiegel z ∈ siegelFD 1 ↔ z ∈ 𝒟 := by
  have hshear : ShearReduced (toSiegel z) ↔ |z.re| ≤ 1 / 2 := by
    refine ⟨fun h ↦ by simpa using h 0 0, fun h i j ↦ by simpa using h⟩
  simp only [siegelFD, Set.mem_ofPred_eq, hshear, minkowskiReduced_one, true_and]
  constructor
  · rintro ⟨hH, hre⟩
    refine ⟨?_, hre⟩
    have := hH (spOf ModularGroup.S)
    rw [j_spOf, ModularGroup.denom_apply] at this
    simpa [ModularGroup.S] using this
  · rintro hz
    refine ⟨fun γ ↦ ?_, hz.2⟩
    obtain ⟨g, rfl⟩ := exists_spOf γ
    rw [j_spOf, ModularGroup.denom_apply]
    have hp : ((g 1 1 : ℤ), (g 1 0 : ℤ)) ≠ 0 := by
      intro h
      simp only [Prod.mk_eq_zero] at h
      have hdet := g.det_coe
      rw [det_fin_two, h.1, h.2] at hdet
      simp at hdet
    have := TauTrack.Systole.one_le_normSq_of_mem_fd hz hp
    simpa [add_comm] using this

/-! ## The shear picture of `𝒟` -/

/-- **`𝒟` is the shear of a half-strip**: `z ∈ 𝒟` iff `z = u + (√(1 − u²) + v) i` with
`|u| ≤ 1/2` and `v ≥ 0`. -/
theorem mem_fd_iff_shear (z : ℍ) :
    z ∈ 𝒟 ↔ |z.re| ≤ 1 / 2 ∧ √(1 - z.re ^ 2) ≤ z.im := by
  have hfd : z ∈ 𝒟 ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1 / 2 := Iff.rfl
  rw [hfd, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hy := z.im_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, Real.sqrt_le_iff.mpr ⟨hy.le, by nlinarith⟩⟩
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    have hu : z.re ^ 2 ≤ 1 := by
      have := abs_le.mp h2; nlinarith
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - z.re ^ 2)
    nlinarith [Real.sqrt_nonneg (1 - z.re ^ 2)]

/-! ## The simplicial picture: two triangles -/

/-- The triangle `Δ` with vertices `i`, `ρ`, `∞`: `−1/2 ≤ Re z ≤ 0`, `|z| ≥ 1`. Its sides are the
mirrors of `σ₃` (`Re z = −1/2`), `σ₁` (`Re z = 0`) and `σ₂` (`|z| = 1`). -/
def triangle : Set ℍ := {z | -1 / 2 ≤ z.re ∧ z.re ≤ 0 ∧ 1 ≤ Complex.normSq (z : ℂ)}

/-- **`𝒟 = Δ ∪ σ₁(Δ)`.** -/
theorem mem_fd_iff_triangle (z : ℍ) : z ∈ 𝒟 ↔ z ∈ triangle ∨ Orbifold.refl₁ z ∈ triangle := by
  have hfd : z ∈ 𝒟 ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ 1 / 2 := Iff.rfl
  have hr : (Orbifold.refl₁ z).re = -z.re := by
    change ((Orbifold.refl₁ z : ℂ)).re = -(z : ℂ).re
    rw [Orbifold.coe_refl₁]; simp
  have hn : Complex.normSq (Orbifold.refl₁ z : ℂ) = Complex.normSq (z : ℂ) := by
    simp [Orbifold.coe_refl₁]
  simp only [triangle, Set.mem_ofPred_eq, hr, hn, hfd, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases le_total z.re 0 with h | h
    · exact Or.inl ⟨by linarith, h, h1⟩
    · exact Or.inr ⟨by linarith, by linarith, h1⟩
  · rintro (⟨h2, h3, h1⟩ | ⟨h2, h3, h1⟩)
    · exact ⟨h1, by linarith, by linarith⟩
    · exact ⟨h1, by linarith, by linarith⟩

/-- `ρ = e^{2πi/3} = −1/2 + (√3/2) i`. -/
noncomputable def rho : ℍ :=
  ⟨-1 / 2 + (√3 / 2 : ℝ) * Complex.I, by
    simp⟩

theorem I_mem_triangle : UpperHalfPlane.I ∈ triangle := by
  norm_num [triangle]

theorem rho_mem_triangle : rho ∈ triangle := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp [rho], by simp [rho]; norm_num, ?_⟩
  simp only [rho, UpperHalfPlane.coe_mk, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  norm_num
  nlinarith [h3]

/-- `ρ` lies on two mirrors: `Re ρ = −1/2` (`σ₃`) and `|ρ| = 1` (`σ₂`). -/
theorem rho_on_mirrors : Orbifold.refl₃ rho = rho ∧ Orbifold.refl₂ rho = rho := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨(Orbifold.refl₃_eq_self_iff _).mpr (by simp [rho]), (Orbifold.refl₂_eq_self_iff _).mpr ?_⟩
  simp only [rho, UpperHalfPlane.coe_mk, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  norm_num
  nlinarith [h3]

/-- `i` lies on two mirrors: `Re i = 0` (`σ₁`) and `|i| = 1` (`σ₂`). -/
theorem I_on_mirrors : Orbifold.refl₁ UpperHalfPlane.I = UpperHalfPlane.I ∧
    Orbifold.refl₂ UpperHalfPlane.I = UpperHalfPlane.I :=
  ⟨(Orbifold.refl₁_eq_self_iff _).mpr (by simp), (Orbifold.refl₂_eq_self_iff _).mpr (by simp)⟩

/-- **The triangle meets every orbit of the `(2, 3, ∞)` Coxeter group** (the covering half of
"`Δ` is a fundamental domain for the reflection group"): move `z` into `𝒟` by `SL(2, ℤ)`, which acts
through the Coxeter group, then, if needed, reflect by `σ₁`. -/
theorem exists_triangleAction_mem_triangle (z : ℍ) :
    ∃ w : Orbifold.triangleCoxeterMatrix.Group, Orbifold.triangleAction w z ∈ triangle := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨w, hw⟩ := Orbifold.exists_triangleAction_eq_smul g
  rcases (mem_fd_iff_triangle _).mp hg with h | h
  · exact ⟨w, by rw [hw]; exact h⟩
  · refine ⟨Orbifold.triangleCoxeterMatrix.simple 0 * w, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Orbifold.triangleAction_simple, hw]
    simpa using h

/-! ## The reflection `Z ↦ −Z̄` in every genus -/

theorem isSiegel_negConj {W : Matrix n n ℂ} (hW : IsSiegel W) :
    IsSiegel (-W.map (starRingEnd ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_neg, ← Matrix.transpose_map, hW.1.eq]
  · have : (-W.map (starRingEnd ℂ)).map Complex.im = W.map Complex.im := by
      ext i j; simp
    rw [this]; exact hW.2

/-- `Z ↦ −Z̄` on `ℍ_n`, the genus-`n` form of `σ₁`. -/
noncomputable def negConj (Z : SiegelUpperHalfSpace n) : SiegelUpperHalfSpace n :=
  ⟨-Z.1.map (starRingEnd ℂ), isSiegel_negConj Z.2⟩

@[simp] theorem negConj_val (Z : SiegelUpperHalfSpace n) :
    (negConj Z).1 = -Z.1.map (starRingEnd ℂ) := rfl

/-- `(A B; C D) ↦ (A −B; −C D)`, conjugation by `diag(1, −1)`. -/
def flipSp (γ : symplecticGroup n ℤ) : symplecticGroup n ℤ :=
  ⟨fromBlocks γ.1.toBlocks₁₁ (-γ.1.toBlocks₁₂) (-γ.1.toBlocks₂₁) γ.1.toBlocks₂₂, by
    have h : fromBlocks γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂ ∈
        symplecticGroup n ℤ := by rw [fromBlocks_toBlocks]; exact γ.2
    obtain ⟨r1, r2, r3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
    refine SymplecticGroup.fromBlocks_mem_iff.mpr ⟨?_, ?_, ?_⟩
    · simp [r1]
    · simp [r2]
    · simpa using r3⟩

theorem j_negConj (γ : symplecticGroup n ℤ) (Z : SiegelUpperHalfSpace n) :
    j (ofInt γ).1 (negConj Z).1 = starRingEnd ℂ (j (ofInt (flipSp γ)).1 Z.1) := by
  simp only [j, den, ofInt_val, flipSp, fromBlocks_map, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, negConj_val]
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp [cx, Matrix.mul_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- **`Z ↦ −Z̄` maps `F_n` to itself.** -/
theorem negConj_mem_siegelFD {m : ℕ} {Z : SiegelUpperHalfSpace (Fin m)} (hZ : Z ∈ siegelFD m) :
    negConj Z ∈ siegelFD m := by
  obtain ⟨hH, hM, hS⟩ := hZ
  have him : (negConj Z).1.map Complex.im = Z.1.map Complex.im := by ext i j; simp
  refine ⟨fun γ ↦ ?_, by rw [him]; exact hM, fun i j ↦ ?_⟩
  · rw [j_negConj, Complex.normSq_conj]; exact hH (flipSp γ)
  · simpa using hS i j

end TauTrack.Siegel
