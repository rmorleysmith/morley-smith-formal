module

public import TauTrack.Hub.FrameBlocks

/-!
# Glued energies: genus one inside every eigenline, and the glue

An energy `E` whose characteristic polynomial has an integer root `n` but which is not a block sum is
*glued*: with `u` a primitive eigenvector (`Eu = nu`) and `c = uᴴu`, the lattice `ℤ[i]^g` contains
`ℤ[i]u ⊕ u^⊥` with quotient `ℤ[i]/c`, and `c > 1` exactly when `E` is not a block sum along `u`. This file
proves, in every genus:

* `map_star_mulVec`: `M̄ v̄ = conj(Mv)`;
* `frame_mulVec_eigen`: for `E𝒱 = 𝒱Ē` and `Eu = nu` with `n` real, **`𝒱ū` is again in the
  `n`-eigenspace**; `exists_frame_eigen`: so `𝒱ū = αu` when that eigenspace is `R·u`;
* `frame_eigen_norm`, `IsFrame.eigen_norm`: **`αᾱ = n(n + 4)`**: every frame restricts on an eigenline
  to a genus-one frame of the eigenvalue (block or glued, any genus);
* `frame_eigen_dotProduct`: `uᴴ(𝒱y) = α·(uᵀy)`, so `𝒱` carries the conjugate complement into `u^⊥`;
* `glue_dvd_sub`: **if `U` is the scalar `ζ₁` on `u` and `ζ₂` on `u^⊥`, and `u` is primitive, then
  `uᴴu ∣ ζ₁ − ζ₂`**: scalars on the two pieces agree modulo the glue;
* `eq_of_glue_dvd`, `glued_unit_scalar`: **for `uᴴu ≥ 3` two units of `ℤ[i]` congruent modulo `uᴴu` are
  equal**, so a unit acting by scalars on the pieces of a glued lattice is a single scalar. This is why
  glued energies lose the units `(i, 1)` that make the parity ratio `¼` on blocks;
* `one_add_I_not_glued`: **for `c ≥ 2`, `1 + i ≢ rζ (mod c)` for every `r ∈ ℤ`, `ζ ∈ μ₄`**: the prime
  over 2 is a non-trivial class in `(ℤ[i]/c)^×/((ℤ/c)^×μ₄) = Pic(ℤ[ci])`, the class that flips the parity of
  frame orbits (CS-FRAMES §11.13).
-/

@[expose] public section

namespace TauTrack.Hub.SiegelCayley

open Matrix

section Eigenline

variable {R : Type*} [CommRing R] [StarRing R] {g : Type*} [Fintype g]

theorem map_star_mulVec (M : Matrix g g R) (v : g → R) : M.map star *ᵥ star v = star (M *ᵥ v) := by
  ext i
  simp [mulVec, dotProduct, star_sum, star_mul']

/-- **`𝒱ū` lies in the `n`-eigenspace** when `E𝒱 = 𝒱Ē`, `Eu = nu` and `n` is real. -/
theorem frame_mulVec_eigen {E V : Matrix g g R} {u : g → R} {n : R} (hn : star n = n)
    (hEV : E * V = V * E.map star) (hu : E *ᵥ u = n • u) :
    E *ᵥ (V *ᵥ star u) = n • (V *ᵥ star u) := by
  rw [mulVec_mulVec, hEV, ← mulVec_mulVec, map_star_mulVec, hu, star_smul, hn, mulVec_smul]

theorem exists_frame_eigen {E V : Matrix g g R} {u : g → R} {n : R} (hn : star n = n)
    (hEV : E * V = V * E.map star) (hu : E *ᵥ u = n • u)
    (heig : ∀ x : g → R, E *ᵥ x = n • x → ∃ a : R, x = a • u) : ∃ α : R, V *ᵥ star u = α • u :=
  heig _ (frame_mulVec_eigen hn hEV hu)

/-- `uᴴ(𝒱y) = α·(uᵀy)`: a symmetric `𝒱` with `𝒱ū = αu` maps `{y : uᵀy = 0}` into `u^⊥`. -/
theorem frame_eigen_dotProduct {V : Matrix g g R} {u : g → R} {α : R} (hVt : Vᵀ = V)
    (hα : V *ᵥ star u = α • u) (y : g → R) : star u ⬝ᵥ (V *ᵥ y) = α * (u ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hVt, hα, smul_dotProduct, smul_eq_mul]

/-- **Genus one inside every eigenline.** If `𝒱` is symmetric with `𝒱𝒱ᴴ = E(E + 4)`, `Eu = nu`
(`u ≠ 0`) and `𝒱ū = αu`, then `αᾱ = n(n + 4)`. -/
theorem frame_eigen_norm [DecidableEq g] [IsDomain R] {E V : Matrix g g R} {u : g → R} {n α : R}
    (hVt : Vᵀ = V) (hVV : V * Vᴴ = E * (E + 4)) (hu : E *ᵥ u = n • u)
    (hu0 : u ≠ 0) (hα : V *ᵥ star u = α • u) : α * star α = n * (n + 4) := by
  have hVH : Vᴴ = V.map star := by rw [conjTranspose, hVt]
  have h1 : Vᴴ *ᵥ u = star α • star u := by
    rw [hVH, ← star_star u, map_star_mulVec, hα, star_smul, star_star]
  have h2 : (V * Vᴴ) *ᵥ u = (α * star α) • u := by
    rw [← mulVec_mulVec, h1, mulVec_smul, hα, smul_smul, mul_comm]
  have h4 : (E + 4) *ᵥ u = (n + 4) • u := by
    rw [add_mulVec, hu, add_smul, ofNat_mulVec]
  have h3 : (E * (E + 4)) *ᵥ u = (n * (n + 4)) • u := by
    rw [← mulVec_mulVec, h4, mulVec_smul, hu, smul_smul, mul_comm]
  rw [hVV, h3] at h2
  have h5 : (α * star α - n * (n + 4)) • u = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h5 with h | h
  · exact (sub_eq_zero.mp h)
  · exact absurd h hu0

/-- **Scalars on the two pieces agree modulo the glue.** If `U` acts by `ζ₁` on `u` and by `ζ₂` on
`u^⊥ = {x : uᴴx = 0}`, and `u` is primitive (`uᴴx = 1`, `y·u = 1` for some `x`, `y`), then
`uᴴu ∣ ζ₁ − ζ₂`. -/
theorem glue_dvd_sub {U : Matrix g g R} {u x y : g → R} {ζ₁ ζ₂ : R} (h1 : U *ᵥ u = ζ₁ • u)
    (h2 : ∀ z : g → R, star u ⬝ᵥ z = 0 → U *ᵥ z = ζ₂ • z) (hx : star u ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ u = 1) : star u ⬝ᵥ u ∣ ζ₁ - ζ₂ := by
  set c := star u ⬝ᵥ u
  have hz : star u ⬝ᵥ (c • x - u) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hx, smul_eq_mul, mul_one, sub_self]
  have key : (ζ₁ - ζ₂) • u = c • (U *ᵥ x - ζ₂ • x) := by
    have := h2 _ hz
    rw [mulVec_sub, mulVec_smul, h1] at this
    rw [sub_smul, smul_sub, smul_comm c ζ₂ x]
    linear_combination (norm := module) -this
  refine ⟨y ⬝ᵥ (U *ᵥ x - ζ₂ • x), ?_⟩
  have := congrArg (fun v => y ⬝ᵥ v) key
  simp only [dotProduct_smul, hy, smul_eq_mul, mul_one] at this
  exact this

/-- For a frame of an energy over `ℤ[i]` and an integer eigenvalue `n`: `𝒱ū` is an `n`-eigenvector. -/
theorem IsFrame.mulVec_eigen [DecidableEq g] {E V : Matrix g g GaussianInt} (hV : IsFrame E V) {u : g → GaussianInt}
    {n : ℤ} (hu : E *ᵥ u = (n : GaussianInt) • u) :
    E *ᵥ (V *ᵥ star u) = (n : GaussianInt) • (V *ᵥ star u) :=
  frame_mulVec_eigen (star_intCast n) hV.2.1 hu

/-- **Every frame is a genus-one frame on each integral eigenline:** `𝒱ū = αu` gives `|α|² = n(n + 4)`. -/
theorem IsFrame.eigen_norm [DecidableEq g] {E V : Matrix g g GaussianInt} (hV : IsFrame E V)
    {u : g → GaussianInt} {n : ℤ} (hu : E *ᵥ u = (n : GaussianInt) • u) (hu0 : u ≠ 0) {α : GaussianInt}
    (hα : V *ᵥ star u = α • u) : α * star α = n * (n + 4) :=
  frame_eigen_norm hV.1 hV.2.2.1 hu hu0 hα

end Eigenline

section Gaussian

theorem re_sq_add_im_sq_of_unit {ζ : GaussianInt} (h : ζ * star ζ = 1) :
    ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
  have := congrArg Zsqrtd.re h
  simp [Zsqrtd.re_star, Zsqrtd.im_star] at this
  linarith

theorem abs_le_one_of_unit {ζ : GaussianInt} (h : ζ * star ζ = 1) :
    |ζ.re| ≤ 1 ∧ |ζ.im| ≤ 1 := by
  have e := re_sq_add_im_sq_of_unit h
  have h1 : ζ.re * ζ.re ≤ 1 := by nlinarith [mul_self_nonneg ζ.im]
  have h2 : ζ.im * ζ.im ≤ 1 := by nlinarith [mul_self_nonneg ζ.re]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- **Two units of `ℤ[i]` congruent modulo `c ≥ 3` are equal.** -/
theorem eq_of_glue_dvd {c : ℤ} (hc : 3 ≤ c) {ζ₁ ζ₂ : GaussianInt} (h1 : ζ₁ * star ζ₁ = 1)
    (h2 : ζ₂ * star ζ₂ = 1) (h : (c : GaussianInt) ∣ ζ₁ - ζ₂) : ζ₁ = ζ₂ := by
  obtain ⟨a1, b1'⟩ := abs_le_one_of_unit h1
  obtain ⟨a2, b2'⟩ := abs_le_one_of_unit h2
  rw [abs_le] at a1 a2 b1' b2'
  rw [Zsqrtd.intCast_dvd] at h
  obtain ⟨hre, him⟩ := h
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub] at hre him
  have b1 : |ζ₁.re - ζ₂.re| < c := by rw [abs_lt]; constructor <;> linarith
  have b2 : |ζ₁.im - ζ₂.im| < c := by rw [abs_lt]; constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd hre b1
  have := Int.eq_zero_of_abs_lt_dvd him b2
  ext <;> omega

/-- **A unit acting by scalars on the pieces of a glued lattice is one scalar** (`uᴴu ≥ 3`). -/
theorem glued_unit_scalar {g : Type*} [Fintype g] {U : Matrix g g GaussianInt} {u x y : g → GaussianInt}
    {ζ₁ ζ₂ : GaussianInt} {c : ℤ} (hc : 3 ≤ c) (huu : star u ⬝ᵥ u = c) (hζ₁ : ζ₁ * star ζ₁ = 1)
    (hζ₂ : ζ₂ * star ζ₂ = 1) (h1 : U *ᵥ u = ζ₁ • u)
    (h2 : ∀ z : g → GaussianInt, star u ⬝ᵥ z = 0 → U *ᵥ z = ζ₂ • z) (hx : star u ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ u = 1) : ζ₁ = ζ₂ :=
  eq_of_glue_dvd hc hζ₁ hζ₂ (huu ▸ glue_dvd_sub h1 h2 hx hy)

/-- **The prime over 2 is not glued away.** For `c ≥ 2`, `1 + i ≢ rζ (mod c)` for `r ∈ ℤ`, `ζ ∈ μ₄`: the
class of `1 + i` in `(ℤ[i]/c)^×/((ℤ/c)^×μ₄)` is non-trivial. -/
theorem one_add_I_not_glued {c : ℤ} (hc : 2 ≤ c) (r : ℤ) {ζ : GaussianInt} (hζ : ζ * star ζ = 1) :
    ¬ (c : GaussianInt) ∣ ⟨1, 1⟩ - r * ζ := by
  intro h
  have e := re_sq_add_im_sq_of_unit hζ
  rw [Zsqrtd.intCast_dvd] at h
  obtain ⟨hre, him⟩ := h
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast] at hre him
  have hz : ζ.re = 0 ∨ ζ.im = 0 := by
    by_contra hne
    push Not at hne
    have : 1 ≤ ζ.re * ζ.re := by nlinarith [mul_self_pos.mpr hne.1]
    have : 1 ≤ ζ.im * ζ.im := by nlinarith [mul_self_pos.mpr hne.2]
    linarith
  rcases hz with hz | hz
  · rw [hz] at hre
    have : c ∣ 1 := by simpa using hre
    have := Int.le_of_dvd one_pos this
    omega
  · rw [hz] at him
    have : c ∣ 1 := by simpa using him
    have := Int.le_of_dvd one_pos this
    omega

end Gaussian

end TauTrack.Hub.SiegelCayley
