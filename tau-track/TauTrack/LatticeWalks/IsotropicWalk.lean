module

public import TauTrack.LatticeWalks.KlingenWalk

/-!
# Ribet's lemma for the parabolic of an isotropic `r`-plane

Lattice walks (`docs/LATTICE-WALKS.md` §7, `docs/PROOF-OUTLINES.md`), after `LatticeWalks/KlingenWalk.lean`. Coordinates are
`I ⊕ (W ⊕ I)`: the isotropic plane `L`, the middle `W`, the dual plane `L'`. The form
`iForm J₀ t = (0 tE; −tEᵀ J₁)`, `E = (0 1)`, `J₁ = (J₀ 0; 0 0)`, pairs `L` with `L'` by `t` and is
`J₀` on the middle. `I = Unit` is the Klingen case (`KlingenWalk`), `W = ∅` the Siegel case
(`SiegelWalk`). The walk is the walk of `block_ribet` for `n = I`, `m = W ⊕ I`.

* `paraLat_gram_iff`: after the unipotent correction `corr = (1 v; 0 1)`, `v = −J₀⁻¹xᵀ` of
  `KlingenWalk`, the walk lattice at `Y = (x z)` has Gram matrix `iForm J₀ ϖᵉ` (polarisation type
  `(1, …, 1, ϖᵉ, …, ϖᵉ)`) **iff** the coisotropy defect `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ` vanishes.
  For a line it vanishes identically; for `x = 0` it is the symmetry of `z` (Siegel).
* `coiso_step`: a step `Y ↦ Y + ϖᵉ(ξ ζ)·corr⁻¹` moves the defect by `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`.
* `para_rel`: on a lattice of that type the reduction has `d̄ = 0`, `ᾱᵀδ̄ = ν̄`, middle block in
  `GSp(J̄₀)`, and corner column `c = ϖᵉc₁` with `D̄₀ᵀJ̄₀c̄₁ = −āᵀδ̄` and
  `b̄ᵀδ̄ − δ̄ᵀb̄ + ϖ̄ᵉc̄₁ᵀJ̄₀c̄₁ = 0`.
* `corner_solves`, `corner_step`: if `(ξ ζ)` is a stable complement of the plane, so is
  `(ξ ζᵀ + ϖ̄ᵉξJ̄₀⁻¹ξᵀ)`: the defect `Δ` of the two satisfies `δ̄ᵀΔδ̄ = ν̄Δ`, hence `ᾱΔ = Δδ̄`.
  This is the analogue of `SiegelWalk.transpose_solves`.
* `iso_step`: averaging the two (`2 ≠ 0`) and lifting with `½ ∈ O` keeps `coiso = 0` exactly.
* `isotropic_ribet` (`IsotropicRibet`): **Ribet's lemma for the parabolic of an isotropic
  `r`-plane**. The lattice has type `(1, …, 1, ϖᵉ, …, ϖᵉ)`, the multiplier is unchanged, and the
  reduction has no stable complement to the plane. For `e ≥ 1`, `c̄ = 0`, the corner extension is of
  Siegel type (`b̄ᵀδ̄ = δ̄ᵀb̄`), and the non-split class decouples into middle and corner.
* `isotropic_ribet_keeps` (`docs/LATTICE-WALKS.md` §8): the same lattice also keeps the reductions of the middle and of
  the dual plane (`unip_conj_blocks`), so only the links that cross the plane move.
  `IsotropicRibetAt` is the conclusion at one lattice.
* `isotropic_ribet_of_span_eq_top`: the same from `K[ρ(G)] = M(K)`.
* `isoMonoid`, `isoMonoid_hyps`, `isotropic_ribet_witness`, `isotropic_ribet_witness_genusThree`:
  the congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}` satisfies every hypothesis; in genus three with
  `r = 2` this is the parabolic of `GSp₆` that is neither Siegel nor Klingen.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.IsotropicWalk

open TauTrack.LatticeWalks.RibetWalk (residue_eq_zero_of_dvd)
open TauTrack.LatticeWalks.SiegelWalk
open TauTrack.LatticeWalks.KlingenWalk (latMat_gram bdiag bdiag_mul_bdiag det_bdiag bdiag_conj
  resSplit_of_bdiag_conj resSplit_iff_decouple similitude_of_conj)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-! ## Column blocks -/

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem fromCols_add' {R : Type*} [CommRing R] {κ : Type*} (a a' : Matrix κ W R)
    (b b' : Matrix κ I R) : fromCols a b + fromCols a' b' = fromCols (a + a') (b + b') := by
  ext i (j | j) <;> simp

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem fromCols_sub' {R : Type*} [CommRing R] {κ : Type*} (a a' : Matrix κ W R)
    (b b' : Matrix κ I R) : fromCols a b - fromCols a' b' = fromCols (a - a') (b - b') := by
  ext i (j | j) <;> simp

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem smul_fromCols' {R : Type*} [CommRing R] {κ : Type*} (t : R) (a : Matrix κ W R)
    (b : Matrix κ I R) : t • fromCols a b = fromCols (t • a) (t • b) := by
  ext i (j | j) <;> simp

/-! ## The form of an isotropic plane -/

variable (I W) in
/-- `E = (0 1)`: the plane `L` pairs with `L'` only. -/
def iE (R : Type*) [CommRing R] : Matrix I (W ⊕ I) R := fromCols 0 1

/-- The middle form `(J₀ 0; 0 0)` on `W ⊕ I`. -/
def iJ₁ {R : Type*} [CommRing R] (J₀ : Matrix W W R) : Matrix (W ⊕ I) (W ⊕ I) R :=
  fromBlocks J₀ 0 0 0

/-- **The form of an isotropic `r`-plane with corner `t`** on `I ⊕ (W ⊕ I)` (plane, middle, dual
plane): `⟨eᵢ, e'ⱼ⟩ = t δᵢⱼ` and `J₀` on the middle. For `t = 1` and `J₀` unimodular it is a
standard symplectic form; for `t = ϖᵉ` it is the form of a lattice of **polarisation type
`(1, …, 1, ϖᵉ, …, ϖᵉ)`**, with `r` entries `ϖᵉ`. -/
def iForm {R : Type*} [CommRing R] (J₀ : Matrix W W R) (t : R) :
    Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) R :=
  fromBlocks 0 (t • iE I W R) (-(t • iE I W R)ᵀ) (iJ₁ J₀)

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem iE_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (iE I W R).map f = iE I W S := by
  ext i (j | j) <;> simp [iE, Matrix.one_apply]

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem iJ₁_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (J₀ : Matrix W W R) :
    (iJ₁ (I := I) J₀).map f = iJ₁ (J₀.map f) := by
  simp [iJ₁, fromBlocks_map]

omit [DecidableEq I] [DecidableEq W] in
/-- `E·D` is the bottom row block of `D`. -/
theorem iE_mul {R : Type*} [CommRing R] [DecidableEq I] (D : Matrix (W ⊕ I) (W ⊕ I) R) :
    iE I W R * D = fromCols D.toBlocks₂₁ D.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks D]
  rw [iE, fromCols_mul_fromBlocks]
  simp

omit [DecidableEq I] [DecidableEq W] in
/-- The Gram matrix of `D` for the degenerate middle form. -/
theorem gram_iJ₁ {R : Type*} [CommRing R] (J₀ : Matrix W W R) (D : Matrix (W ⊕ I) (W ⊕ I) R) :
    Dᵀ * iJ₁ J₀ * D = fromBlocks (D.toBlocks₁₁ᵀ * J₀ * D.toBlocks₁₁)
      (D.toBlocks₁₁ᵀ * J₀ * D.toBlocks₁₂) (D.toBlocks₁₂ᵀ * J₀ * D.toBlocks₁₁)
      (D.toBlocks₁₂ᵀ * J₀ * D.toBlocks₁₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks D]
  rw [iJ₁, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

omit [Fintype W] [DecidableEq W] in
/-- The middle form moved by `Y = (x z)`: `J₁ + YᵀE − EᵀY = (J₀ xᵀ; −x zᵀ − z)`. -/
theorem iJ₁_add {R : Type*} [CommRing R] (J₀ : Matrix W W R) (Y : Matrix I (W ⊕ I) R) :
    iJ₁ J₀ + Yᵀ * iE I W R - (iE I W R)ᵀ * Y =
      fromBlocks J₀ Y.toCols₁ᵀ (-Y.toCols₁) (Y.toCols₂ᵀ - Y.toCols₂) := by
  conv_lhs => rw [← fromCols_toCols Y]
  rw [iJ₁, iE, transpose_fromCols, transpose_fromCols, fromRows_mul_fromCols,
    fromRows_mul_fromCols, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

/-! ## Coisotropy and the correction -/

/-- **The coisotropy defect** `z − zᵀ − x J₀⁻¹ xᵀ` of `Y = (x z)`: the obstruction to the walk
lattice being of the right polarisation type (`paraLat_gram`). For `I = Unit` it vanishes when
`2` is a unit. -/
noncomputable def coiso (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) : Matrix I I O :=
  Y.toCols₂ - Y.toCols₂ᵀ - Y.toCols₁ * J₀⁻¹ * Y.toCols₁ᵀ

/-- `v = −J₀⁻¹xᵀ` for `Y = (x z)`. -/
noncomputable def corrV (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) : Matrix W I O :=
  -(J₀⁻¹ * Y.toCols₁ᵀ)

/-- The change of basis `(1 v; 0 1)` of the quotient. -/
noncomputable def corr (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) :
    Matrix (W ⊕ I) (W ⊕ I) O :=
  fromBlocks 1 (corrV J₀ Y) 0 1

/-- Its inverse `(1 −v; 0 1)`. -/
noncomputable def corrInv (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) :
    Matrix (W ⊕ I) (W ⊕ I) O :=
  fromBlocks 1 (-corrV J₀ Y) 0 1

/-- **The correction keeps the diagonal blocks.** Conjugating `D` on `W ⊕ I` by `(1 v; 0 1)` keeps
its lower-left block, and moves its diagonal blocks only by `v·D₂₁` and `D₂₁·v`. -/
theorem unip_conj_blocks {R : Type*} [CommRing R] (D : Matrix (W ⊕ I) (W ⊕ I) R)
    (v : Matrix W I R) :
    (fromBlocks 1 (-v) 0 1 * D * fromBlocks 1 v 0 1).toBlocks₂₁ = D.toBlocks₂₁ ∧
    (fromBlocks 1 (-v) 0 1 * D * fromBlocks 1 v 0 1).toBlocks₁₁ =
      D.toBlocks₁₁ - v * D.toBlocks₂₁ ∧
    (fromBlocks 1 (-v) 0 1 * D * fromBlocks 1 v 0 1).toBlocks₂₂ =
      D.toBlocks₂₁ * v + D.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks D, fromBlocks_multiply, fromBlocks_multiply]
  simp [sub_eq_add_neg]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem corr_mul_corrInv (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) :
    corr J₀ Y * corrInv J₀ Y = 1 := by
  simp [corr, corrInv, fromBlocks_multiply, ← fromBlocks_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem corrInv_mul_corr (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) :
    corrInv J₀ Y * corr J₀ Y = 1 := by
  simp [corr, corrInv, fromBlocks_multiply, ← fromBlocks_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_corr (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) : (corr J₀ Y).det = 1 := by
  rw [corr, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem iE_mul_corr (J₀ : Matrix W W O) (Y : Matrix I (W ⊕ I) O) :
    iE I W O * corr J₀ Y = iE I W O := by
  simp [iE, corr, fromCols_mul_fromBlocks]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- `J₀⁻¹` is alternating. -/
theorem inv_transpose_of_alt {R : Type*} [CommRing R] {J₀ : Matrix W W R} (hJ₀ : IsUnit J₀.det)
    (hJt : J₀ᵀ = -J₀) : (J₀⁻¹)ᵀ = -J₀⁻¹ := by
  have h1 : J₀ * (J₀⁻¹)ᵀ = -1 := by
    have := congrArg transpose (nonsing_inv_mul J₀ hJ₀)
    rw [transpose_mul, hJt, transpose_one, Matrix.neg_mul] at this
    rw [← neg_eq_iff_eq_neg, this]
  calc (J₀⁻¹)ᵀ = J₀⁻¹ * (J₀ * (J₀⁻¹)ᵀ) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hJ₀, Matrix.one_mul]
    _ = -J₀⁻¹ := by rw [h1, Matrix.mul_neg, Matrix.mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The correction restores the middle form up to the coisotropy defect.** For alternating
unimodular `J₀`, `Nᵀ (J₁ + YᵀE − EᵀY) N = (J₀ 0; 0 −coiso Y)` with `N = corr J₀ Y`. -/
theorem corr_gram {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (Y : Matrix I (W ⊕ I) O) :
    (corr J₀ Y)ᵀ * (iJ₁ J₀ + Yᵀ * iE I W O - (iE I W O)ᵀ * Y) * corr J₀ Y =
      fromBlocks J₀ 0 0 (-coiso J₀ Y) := by
  have hKt := inv_transpose_of_alt hJ₀ hJt
  rw [iJ₁_add]
  obtain ⟨x, z, rfl⟩ : ∃ x z, Y = fromCols x z := ⟨_, _, (fromCols_toCols Y).symm⟩
  have hv : J₀ * corrV J₀ (fromCols x z) = -xᵀ := by
    rw [corrV, toCols₁_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv _ hJ₀,
      Matrix.one_mul]
  have hvT : (corrV J₀ (fromCols x z))ᵀ = x * J₀⁻¹ := by
    rw [corrV, toCols₁_fromCols, transpose_neg, transpose_mul, transpose_transpose, hKt,
      Matrix.mul_neg, neg_neg]
  rw [corr, coiso]
  generalize corrV J₀ (fromCols x z) = v at hv hvT ⊢
  have hvt : vᵀ * J₀ = x := by rw [hvT, Matrix.mul_assoc, nonsing_inv_mul _ hJ₀, Matrix.mul_one]
  simp only [toCols₁_fromCols, toCols₂_fromCols, fromBlocks_transpose, fromBlocks_multiply]
  rw [fromBlocks_inj]
  refine ⟨by simp, by simp [hv], by simp [hvt], ?_⟩
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, hvt, Matrix.neg_mul]
  rw [hvT]
  simp only [Matrix.mul_assoc]
  abel

/-- **The walk lattice** `latMat ϖ e Y · (1 0; 0 corr)`: the same lattice as `latMat ϖ e Y`, in a
basis adapted to the form. -/
noncomputable def paraLat (J₀ : Matrix W W O) (ϖ : O) (e : ℕ) (Y : Matrix I (W ⊕ I) O) :
    Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O :=
  latMat ϖ e Y * bdiag (corr J₀ Y)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The Gram matrix of the walk lattice**: the form with corner `ϖᵉ`, except that the dual
plane carries `−coiso Y`. -/
theorem paraLat_gram' {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (e : ℕ)
    (Y : Matrix I (W ⊕ I) O) :
    (paraLat J₀ ϖ e Y)ᵀ * iForm J₀ 1 * paraLat J₀ ϖ e Y =
      fromBlocks 0 (ϖ ^ e • iE I W O) (-(ϖ ^ e • iE I W O)ᵀ)
        (fromBlocks J₀ 0 0 (-coiso J₀ Y)) := by
  have h1 : iForm J₀ (1 : O) = fromBlocks 0 (iE I W O) (-(iE I W O)ᵀ) (iJ₁ J₀) := by
    simp [iForm]
  have hEN : (corr J₀ Y)ᵀ * (iE I W O)ᵀ = (iE I W O)ᵀ := by rw [← transpose_mul, iE_mul_corr]
  calc (paraLat J₀ ϖ e Y)ᵀ * iForm J₀ 1 * paraLat J₀ ϖ e Y
      = (bdiag (corr J₀ Y))ᵀ * ((latMat ϖ e Y)ᵀ * fromBlocks 0 (iE I W O) (-(iE I W O)ᵀ) (iJ₁ J₀) *
          latMat ϖ e Y) * bdiag (corr J₀ Y) := by
        rw [paraLat, transpose_mul, h1]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [latMat_gram, bdiag, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
          fromBlocks_inj]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · simp [Matrix.smul_mul, iE_mul_corr]
        · simp [transpose_smul, Matrix.mul_smul, hEN]
        · simpa using corr_gram hJ₀ hJt Y

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The walk lattice has the right polarisation type iff `Y` is coisotropic**: `PᵀJP` is the
form with corner `ϖᵉ` exactly when `coiso J₀ Y = 0`. -/
theorem paraLat_gram_iff {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (e : ℕ)
    (Y : Matrix I (W ⊕ I) O) :
    (paraLat J₀ ϖ e Y)ᵀ * iForm J₀ 1 * paraLat J₀ ϖ e Y = iForm J₀ (ϖ ^ e) ↔ coiso J₀ Y = 0 := by
  rw [paraLat_gram' hJ₀ hJt, iForm, iJ₁, fromBlocks_inj, fromBlocks_inj]
  simp

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_paraLat (J₀ : Matrix W W O) (e : ℕ) (Y : Matrix I (W ⊕ I) O) :
    (paraLat J₀ ϖ e Y).det = (ϖ ^ e) ^ Fintype.card I := by
  rw [paraLat, det_mul, det_latMat, det_bdiag, det_corr, mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **How a step moves the defect.** For `X = (ξ ζ)`,
`coiso (Y + ϖᵉ·X·corr⁻¹) = coiso Y + ϖᵉ(ζ − ζᵀ − ϖᵉ ξJ₀⁻¹ξᵀ)`: the cross terms cancel. -/
theorem coiso_step {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (e : ℕ)
    (Y : Matrix I (W ⊕ I) O) (ξ : Matrix I W O) (ζ : Matrix I I O) :
    coiso J₀ (Y + ϖ ^ e • (fromCols ξ ζ * corrInv J₀ Y)) =
      coiso J₀ Y + ϖ ^ e • (ζ - ζᵀ - ϖ ^ e • (ξ * J₀⁻¹ * ξᵀ)) := by
  have hKt := inv_transpose_of_alt hJ₀ hJt
  obtain ⟨x, z, rfl⟩ : ∃ x z, Y = fromCols x z := ⟨_, _, (fromCols_toCols Y).symm⟩
  rw [corrInv, corrV, fromCols_mul_fromBlocks, smul_fromCols', fromCols_add', coiso, coiso]
  simp only [toCols₁_fromCols, toCols₂_fromCols, Matrix.mul_one, Matrix.mul_zero, add_zero,
    Matrix.mul_neg, neg_neg, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    hKt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
    Matrix.mul_assoc]
  module

/-! ## The corner over the residue field -/

section Field

variable {k : Type*} [Field k]

omit [DecidableEq W] in
/-- The row of `L` in a similitude, reduced: `aᵀ(E D) = c E` gives `D₂₁ = 0` and `aᵀD₂₂ = c`. -/
theorem iE_row {a : Matrix I I k} {D : Matrix (W ⊕ I) (W ⊕ I) k} {c : k} (hc : c ≠ 0)
    (h : aᵀ * (iE I W k * D) = c • iE I W k) :
    D.toBlocks₂₁ = 0 ∧ aᵀ * D.toBlocks₂₂ = c • 1 := by
  rw [iE_mul, iE, mul_fromCols, smul_fromCols', fromCols_inj.eq_iff, smul_zero] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  have hinv : (c⁻¹ • D.toBlocks₂₂) * aᵀ = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc D.toBlocks₂₁ = (c⁻¹ • D.toBlocks₂₂) * aᵀ * D.toBlocks₂₁ := by rw [hinv, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]

/-- **The corner column, solved.** From the middle relations and the `W`-columns of the
splitting equation, `c₁ = D₀J₀⁻¹ξᵀ − J₀⁻¹ξᵀδ`. -/
theorem c₁_eq {α δ : Matrix I I k} {a : Matrix I W k} {D₀ J₀ K : Matrix W W k}
    {c₁ : Matrix W I k} {ξ : Matrix I W k} {ν : k} (hν : ν ≠ 0) (hJK : J₀ * K = 1)
    (hαδ : αᵀ * δ = ν • 1) (hD₀ : D₀ᵀ * J₀ * D₀ = ν • J₀) (hc₁ : D₀ᵀ * J₀ * c₁ = -(aᵀ * δ))
    (hW : a = ξ * D₀ - α * ξ) :
    c₁ = D₀ * K * ξᵀ - K * ξᵀ * δ := by
  have hinv : (D₀ᵀ * J₀) * (ν⁻¹ • (D₀ * K)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hD₀, Matrix.smul_mul, hJK, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  have hinv' : (ν⁻¹ • (D₀ * K)) * (D₀ᵀ * J₀) = 1 := mul_eq_one_comm.mp hinv
  have hDK : D₀ * (K * D₀ᵀ) = ν • K := by
    have h := congrArg (· * K) hinv'
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hJK, Matrix.mul_one, Matrix.one_mul] at h
    calc D₀ * (K * D₀ᵀ) = ν • (ν⁻¹ • (D₀ * (K * D₀ᵀ))) := by
          rw [smul_smul, mul_inv_cancel₀ hν, one_smul]
      _ = ν • K := by rw [h]
  have hDK' : ∀ X : Matrix W I k, D₀ * (K * (D₀ᵀ * X)) = ν • (K * X) := fun X => by
    rw [← Matrix.mul_assoc K, ← Matrix.mul_assoc D₀, hDK, Matrix.smul_mul]
  calc c₁ = (ν⁻¹ • (D₀ * K)) * (D₀ᵀ * J₀) * c₁ := by rw [hinv', Matrix.one_mul]
    _ = ν⁻¹ • (D₀ * K * (D₀ᵀ * J₀ * c₁)) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = D₀ * K * ξᵀ - K * ξᵀ * δ := by
        rw [hc₁, hW, transpose_sub, transpose_mul, transpose_mul]
        simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_assoc, hαδ, hDK',
          Matrix.mul_smul, Matrix.mul_one, smul_neg, smul_sub, smul_smul, inv_mul_cancel₀ hν,
          one_smul]
        abel

omit [DecidableEq I] in
/-- **The corner identity.** With `q = ξJ₀⁻¹ξᵀ`,
`δᵀξc₁ − c₁ᵀξᵀδ − c₁ᵀJ₀c₁ = νq − δᵀqδ`. -/
theorem corner_identity {δ : Matrix I I k} {D₀ J₀ K : Matrix W W k}
    {ξ : Matrix I W k} {ν : k} (hJK : J₀ * K = 1) (hKJ : K * J₀ = 1) (hKt : Kᵀ = -K)
    (hD₀ : D₀ᵀ * J₀ * D₀ = ν • J₀) :
    δᵀ * ξ * (D₀ * K * ξᵀ - K * ξᵀ * δ) - (D₀ * K * ξᵀ - K * ξᵀ * δ)ᵀ * ξᵀ * δ -
        (D₀ * K * ξᵀ - K * ξᵀ * δ)ᵀ * J₀ * (D₀ * K * ξᵀ - K * ξᵀ * δ) =
      ν • (ξ * K * ξᵀ) - δᵀ * (ξ * K * ξᵀ) * δ := by
  have hD : ∀ X : Matrix W I k, D₀ᵀ * (J₀ * (D₀ * X)) = ν • (J₀ * X) := fun X => by
    simp only [← Matrix.mul_assoc, hD₀, Matrix.smul_mul]
  have hJK' : ∀ X : Matrix W I k, J₀ * (K * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJK, Matrix.one_mul]
  have hKJ' : ∀ X : Matrix W I k, K * (J₀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hKJ, Matrix.one_mul]
  simp only [transpose_sub, transpose_mul, transpose_transpose, hKt, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hD, hJK', hKJ',
    Matrix.mul_smul]
  abel

/-- **The corner lemma.** Over a field, let `(α β; 0 D)` be the reduced walk on a lattice of the
right polarisation type, with `β = (a b)`, `D = (D₀ tc₁; 0 δ)` and the relations of `para_rel`.
If `(ξ ζ)` is a stable complement, so is `(ξ ζᵀ + tξJ₀⁻¹ξᵀ)`. -/
theorem corner_solves {α b δ : Matrix I I k} {a : Matrix I W k} {D₀ J₀ K : Matrix W W k}
    {c₁ : Matrix W I k} {ν t : k} (hν : ν ≠ 0) (hJK : J₀ * K = 1) (hKJ : K * J₀ = 1)
    (hKt : Kᵀ = -K) (hαδ : αᵀ * δ = ν • 1) (hD₀ : D₀ᵀ * J₀ * D₀ = ν • J₀)
    (hc₁ : D₀ᵀ * J₀ * c₁ = -(aᵀ * δ)) (hII : bᵀ * δ - δᵀ * b + t • (c₁ᵀ * J₀ * c₁) = 0)
    {ξ : Matrix I W k} {ζ : Matrix I I k}
    (hX : fromCols a b + α * fromCols ξ ζ - fromCols ξ ζ * fromBlocks D₀ (t • c₁) 0 δ = 0) :
    fromCols a b + α * fromCols ξ (ζᵀ + t • (ξ * K * ξᵀ)) -
      fromCols ξ (ζᵀ + t • (ξ * K * ξᵀ)) * fromBlocks D₀ (t • c₁) 0 δ = 0 := by
  have expand : ∀ ζ' : Matrix I I k, fromCols a b + α * fromCols ξ ζ' -
      fromCols ξ ζ' * fromBlocks D₀ (t • c₁) 0 δ =
      fromCols (a + α * ξ - ξ * D₀) (b + α * ζ' - (t • (ξ * c₁) + ζ' * δ)) := fun ζ' => by
    rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_add', fromCols_sub']
    simp [Matrix.mul_smul]
  rw [expand] at hX ⊢
  rw [← fromCols_zero, fromCols_inj.eq_iff] at hX ⊢
  obtain ⟨hW, hI⟩ := hX
  refine ⟨hW, ?_⟩
  have hW' : a = ξ * D₀ - α * ξ := by
    rw [← sub_eq_zero, ← hW]
    abel
  have hb : b = t • (ξ * c₁) + ζ * δ - α * ζ := by
    rw [← sub_eq_zero, ← hI]
    abel
  have hid := corner_identity (δ := δ) (ξ := ξ) hJK hKJ hKt hD₀
  rw [← c₁_eq hν hJK hαδ hD₀ hc₁ hW'] at hid
  have hδα : δᵀ * α = ν • 1 := by
    have := congrArg transpose hαδ
    rwa [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at this
  have hδα' : ∀ X : Matrix I I k, δᵀ * (α * X) = ν • X := fun X => by
    rw [← Matrix.mul_assoc, hδα, Matrix.smul_mul, Matrix.one_mul]
  -- the defect `Δ = ζᵀ + tq − ζ` satisfies `δᵀΔδ = νΔ`
  have hR : δᵀ * (ζᵀ + t • (ξ * K * ξᵀ) - ζ) * δ - ν • (ζᵀ + t • (ξ * K * ξᵀ) - ζ) = 0 := by
    have h := hII
    rw [hb] at h
    simp only [transpose_add, transpose_sub, transpose_smul, transpose_mul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, hαδ, hδα', Matrix.mul_one] at h hid ⊢
    linear_combination (norm := module) h + t • hid
  have hαδT : α * δᵀ = ν • 1 := by
    have h : (ν⁻¹ • δᵀ) * α = 1 := by
      rw [Matrix.smul_mul, hδα, smul_smul, inv_mul_cancel₀ hν, one_smul]
    rw [mul_eq_one_comm, Matrix.mul_smul] at h
    calc α * δᵀ = ν • (ν⁻¹ • (α * δᵀ)) := by rw [smul_smul, mul_inv_cancel₀ hν, one_smul]
      _ = ν • 1 := by rw [h]
  set Δ := ζᵀ + t • (ξ * K * ξᵀ) - ζ with hΔdef
  have hΔ : α * Δ = Δ * δ := by
    have e1 : δᵀ * Δ * δ = ν • Δ := sub_eq_zero.mp hR
    calc α * Δ = ν⁻¹ • (α * (ν • Δ)) := by
          rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν, one_smul]
      _ = ν⁻¹ • (α * (δᵀ * Δ * δ)) := by rw [e1]
      _ = ν⁻¹ • ((α * δᵀ) * Δ * δ) := by simp only [Matrix.mul_assoc]
      _ = Δ * δ := by
          rw [hαδT, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
            inv_mul_cancel₀ hν, one_smul]
  rw [hb]
  rw [hΔdef] at hΔ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul] at hΔ ⊢
  linear_combination (norm := module) hΔ

omit [DecidableEq I] [DecidableEq W] in
/-- Two stable complements with the same `W`-columns average to a stable complement. -/
theorem average_cols {α : Matrix I I k} {β : Matrix I (W ⊕ I) k} {D : Matrix (W ⊕ I) (W ⊕ I) k}
    {u : k} (hu : u + u = 1) {ξ : Matrix I W k} {ζ ζ' : Matrix I I k}
    (h : β + α * fromCols ξ ζ - fromCols ξ ζ * D = 0)
    (h' : β + α * fromCols ξ ζ' - fromCols ξ ζ' * D = 0) :
    β + α * fromCols ξ (u • ζ + u • ζ') - fromCols ξ (u • ζ + u • ζ') * D = 0 := by
  have hc : fromCols ξ (u • ζ + u • ζ') = u • fromCols ξ ζ + u • fromCols ξ ζ' := by
    rw [smul_fromCols', smul_fromCols', fromCols_add', ← add_smul, hu, one_smul]
  rw [hc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) u • h + u • h' - hu • β

end Field

/-! ## The relations on a lattice of the right type -/

omit [Fintype I] in
theorem map_res_smul_one (c : O) :
    ((c • (1 : Matrix I I O)).map (residue O)) = residue O c • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- **The reduced relations at a lattice of the right polarisation type.** Let `M` be a similitude
(factor `c`) of the form with corner `ϖᵉ`, with lower-left block `ϖᵉC'`, `C̄' = 0`. Write its
blocks as `(α (a b); · (D₀ c₀; d δ))`. Then, reduced: `d̄ = 0`; `ᾱᵀδ̄ = c̄`;
`D̄₀ᵀJ̄₀D̄₀ = c̄J̄₀`; and `c₀ = ϖᵉc₁` with `D̄₀ᵀJ̄₀c̄₁ = −āᵀδ̄` and
`b̄ᵀδ̄ − δ̄ᵀb̄ + ϖ̄ᵉ c̄₁ᵀJ̄₀c̄₁ = 0`. -/
theorem para_rel (hϖ : Irreducible ϖ) {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) {e : ℕ}
    {M : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O} {c : Oˣ}
    {C' : Matrix (W ⊕ I) I O} (hC : M.toBlocks₂₁ = ϖ ^ e • C')
    (hC' : C'.map (residue O) = 0)
    (h : Mᵀ * iForm J₀ (ϖ ^ e) * M = (c : O) • iForm J₀ (ϖ ^ e)) :
    M.toBlocks₂₂.toBlocks₂₁.map (residue O) = 0 ∧
    (M.toBlocks₁₁.map (residue O))ᵀ * M.toBlocks₂₂.toBlocks₂₂.map (residue O) =
      residue O c • 1 ∧
    (M.toBlocks₂₂.toBlocks₁₁.map (residue O))ᵀ * J₀.map (residue O) *
      M.toBlocks₂₂.toBlocks₁₁.map (residue O) = residue O c • J₀.map (residue O) ∧
    ∃ c₁ : Matrix W I O, M.toBlocks₂₂.toBlocks₁₂ = ϖ ^ e • c₁ ∧
      (M.toBlocks₂₂.toBlocks₁₁.map (residue O))ᵀ * J₀.map (residue O) * c₁.map (residue O) =
        -((M.toBlocks₁₂.toCols₁.map (residue O))ᵀ * M.toBlocks₂₂.toBlocks₂₂.map (residue O)) ∧
      (M.toBlocks₁₂.toCols₂.map (residue O))ᵀ * M.toBlocks₂₂.toBlocks₂₂.map (residue O) -
        (M.toBlocks₂₂.toBlocks₂₂.map (residue O))ᵀ * M.toBlocks₁₂.toCols₂.map (residue O) +
        residue O (ϖ ^ e) • ((c₁.map (residue O))ᵀ * J₀.map (residue O) * c₁.map (residue O)) =
          0 := by
  have hc : residue O (c : O) ≠ 0 := (c.isUnit.map (residue O)).ne_zero
  have ht : ϖ ^ e ≠ 0 := pow_ne_zero e hϖ.ne_zero
  rw [← fromBlocks_toBlocks M, iForm, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨-, h12, -, h22⟩ := h
  rw [hC] at h12
  -- the row of `L`
  set Z := iJ₁ J₀ * M.toBlocks₂₂ - (ϖ ^ e • iE I W O)ᵀ * M.toBlocks₁₂ with hZ
  have key : ϖ ^ e • (M.toBlocks₁₁ᵀ * (iE I W O * M.toBlocks₂₂) + C'ᵀ * Z) =
      ϖ ^ e • ((c : O) • iE I W O) := by
    rw [hZ]
    simp only [transpose_smul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] at h12 ⊢
    linear_combination (norm := module) h12
  have key' := smul_right_injective _ ht key
  obtain ⟨C'', hC''⟩ := exists_smul_of_map_eq_zero hϖ hC'
  have r12 : (M.toBlocks₁₁ᵀ * (iE I W O * M.toBlocks₂₂) - (c : O) • iE I W O).map (residue O) =
      0 := by
    have : M.toBlocks₁₁ᵀ * (iE I W O * M.toBlocks₂₂) - (c : O) • iE I W O = ϖ • (-(C''ᵀ * Z)) := by
      rw [← key', hC'', transpose_smul, Matrix.smul_mul, smul_neg]
      abel
    rw [this]
    exact map_smul_eq_zero hϖ _
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, transpose_map,
    Matrix.map_smul' _ _ _ (map_mul _), iE_map, sub_eq_zero] at r12
  obtain ⟨hd, hαδ⟩ := iE_row hc r12
  change M.toBlocks₂₂.toBlocks₂₁.map (residue O) = 0 at hd
  change (M.toBlocks₁₁.map (residue O))ᵀ * M.toBlocks₂₂.toBlocks₂₂.map (residue O) =
    residue O c • 1 at hαδ
  -- the middle and the corner
  have h22' : ϖ ^ e • (M.toBlocks₁₂ᵀ * (iE I W O * M.toBlocks₂₂) -
      (iE I W O * M.toBlocks₂₂)ᵀ * M.toBlocks₁₂) + M.toBlocks₂₂ᵀ * iJ₁ J₀ * M.toBlocks₂₂ =
      (c : O) • iJ₁ J₀ := by
    simp only [transpose_smul, transpose_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] at h22 ⊢
    linear_combination (norm := module) h22
  rw [iE_mul, gram_iJ₁, ← fromCols_toCols M.toBlocks₁₂, transpose_fromCols, transpose_fromCols,
    fromRows_mul_fromCols, fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    fromBlocks_smul, fromBlocks_add, iJ₁, fromBlocks_smul, fromBlocks_inj] at h22'
  obtain ⟨hWW, hWI, -, hII⟩ := h22'
  simp only [smul_zero] at hWW hWI hII
  set a := M.toBlocks₁₂.toCols₁
  set b := M.toBlocks₁₂.toCols₂
  set D₀ := M.toBlocks₂₂.toBlocks₁₁
  set c₀ := M.toBlocks₂₂.toBlocks₁₂
  set d := M.toBlocks₂₂.toBlocks₂₁
  set δ := M.toBlocks₂₂.toBlocks₂₂
  -- the middle block
  have hWW' := congrArg (·.map (residue O)) hWW
  simp only [Matrix.map_add _ (map_add (residue O)), Matrix.map_neg _ (map_neg (residue O)),
    Matrix.map_mul, transpose_map, Matrix.map_smul' _ _ _ (map_mul (residue O)), hd,
    transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, neg_zero, add_zero,
    zero_add] at hWW'
  -- `D₀ᵀJ₀` is invertible over `O`
  have hJK : J₀.map (residue O) * J₀⁻¹.map (residue O) = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hJ₀, Matrix.map_one _ (map_zero _) (map_one _)]
  have hPu : IsUnit (D₀ᵀ * J₀).det := by
    have hr : (D₀ᵀ * J₀).map (residue O) *
        ((residue O c)⁻¹ • (D₀.map (residue O) * J₀⁻¹.map (residue O))) = 1 := by
      rw [Matrix.map_mul, transpose_map, Matrix.mul_smul, ← Matrix.mul_assoc, hWW',
        Matrix.smul_mul, hJK, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have := isUnit_det_of_right_inverse hr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      residue_ne_zero_iff_isUnit] at this
    exact this
  set P := D₀ᵀ * J₀ with hP
  set c₁ := -(P⁻¹ * (aᵀ * δ - dᵀ * b)) with hc₁def
  have hPc : P * c₀ = -(ϖ ^ e • (aᵀ * δ - dᵀ * b)) := by
    linear_combination (norm := module) hWI
  have hc₀ : c₀ = ϖ ^ e • c₁ := by
    calc c₀ = P⁻¹ * (P * c₀) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hPu, Matrix.one_mul]
      _ = ϖ ^ e • c₁ := by rw [hPc, hc₁def, Matrix.mul_neg, Matrix.mul_smul, smul_neg]
  have hPc₁ : P * c₁ = -(aᵀ * δ - dᵀ * b) := by
    rw [hc₁def, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv _ hPu, Matrix.one_mul]
  clear_value c₁
  refine ⟨hd, hαδ, hWW', c₁, hc₀, ?_, ?_⟩
  · have := congrArg (·.map (residue O)) hPc₁
    simp only [hP, Matrix.map_mul, transpose_map, Matrix.map_neg _ (map_neg (residue O)),
      Matrix.map_sub _ (map_sub (residue O)), hd, transpose_zero, Matrix.zero_mul,
      sub_zero] at this
    exact this
  · have h2 : ϖ ^ e • (bᵀ * δ - δᵀ * b + ϖ ^ e • (c₁ᵀ * J₀ * c₁)) = 0 := by
      rw [hc₀] at hII
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul] at hII
      linear_combination (norm := module) hII
    have h3 := (smul_eq_zero.mp h2).resolve_left ht
    have := congrArg (·.map (residue O)) h3
    simp only [Matrix.map_add _ (map_add (residue O)), Matrix.map_sub _ (map_sub (residue O)),
      Matrix.map_mul, transpose_map, Matrix.map_smul' _ _ _ (map_mul (residue O)),
      Matrix.map_zero _ (map_zero _)] at this
    exact this

/-- **The corner step.** If `(ξ ζ)` is a stable complement of the reduction of a similitude `M` of
the form with corner `ϖᵉ` (lower-left block `ϖᵉC'`, `C̄' = 0`), so is
`(ξ ζᵀ + ϖ̄ᵉ ξJ̄₀⁻¹ξᵀ)`. -/
theorem corner_step (hϖ : Irreducible ϖ) {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det)
    (hJt : J₀ᵀ = -J₀) {e : ℕ} {M : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O} {c : Oˣ}
    {C' : Matrix (W ⊕ I) I O} (hC : M.toBlocks₂₁ = ϖ ^ e • C')
    (hC' : C'.map (residue O) = 0)
    (h : Mᵀ * iForm J₀ (ϖ ^ e) * M = (c : O) • iForm J₀ (ϖ ^ e))
    {ξ : Matrix I W (ResidueField O)} {ζ : Matrix I I (ResidueField O)}
    (hX : M.toBlocks₁₂.map (residue O) + M.toBlocks₁₁.map (residue O) * fromCols ξ ζ -
      fromCols ξ ζ * M.toBlocks₂₂.map (residue O) = 0) :
    M.toBlocks₁₂.map (residue O) + M.toBlocks₁₁.map (residue O) *
        fromCols ξ (ζᵀ + residue O (ϖ ^ e) • (ξ * J₀⁻¹.map (residue O) * ξᵀ)) -
      fromCols ξ (ζᵀ + residue O (ϖ ^ e) • (ξ * J₀⁻¹.map (residue O) * ξᵀ)) *
        M.toBlocks₂₂.map (residue O) = 0 := by
  obtain ⟨hd, hαδ, hD₀, c₁, hc₀, hc₁, hII⟩ := para_rel hϖ hJ₀ hC hC' h
  have hc : residue O (c : O) ≠ 0 := (c.isUnit.map (residue O)).ne_zero
  have hJK : J₀.map (residue O) * J₀⁻¹.map (residue O) = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hJ₀, Matrix.map_one _ (map_zero _) (map_one _)]
  have hKJ : J₀⁻¹.map (residue O) * J₀.map (residue O) = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul _ hJ₀, Matrix.map_one _ (map_zero _) (map_one _)]
  have hKt : (J₀⁻¹.map (residue O))ᵀ = -J₀⁻¹.map (residue O) := by
    rw [← transpose_map, inv_transpose_of_alt hJ₀ hJt, Matrix.map_neg _ (map_neg _)]
  have e12 : M.toBlocks₁₂.map (residue O) =
      fromCols (M.toBlocks₁₂.toCols₁.map (residue O)) (M.toBlocks₁₂.toCols₂.map (residue O)) := by
    conv_lhs => rw [← fromCols_toCols M.toBlocks₁₂]
    rw [fromCols_map]
  have e22 : M.toBlocks₂₂.map (residue O) =
      fromBlocks (M.toBlocks₂₂.toBlocks₁₁.map (residue O))
        (residue O (ϖ ^ e) • c₁.map (residue O)) 0 (M.toBlocks₂₂.toBlocks₂₂.map (residue O)) := by
    conv_lhs => rw [← fromBlocks_toBlocks M.toBlocks₂₂]
    rw [fromBlocks_map, hd, hc₀, Matrix.map_smul' _ _ _ (map_mul _)]
  rw [e12, e22] at hX ⊢
  exact corner_solves hc hJK hKJ hKt hαδ hD₀ hc₁ hII hX

/-! ## The walk on lattices of the right type -/

/-- `ρ` on the walk lattice, in the adapted basis. -/
noncomputable def paraFun (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) {e : ℕ}
    {Y : Matrix I (W ⊕ I) O} (hY : Good ρ ϖ e Y) (g : G) :
    Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O :=
  bdiag (corrInv J₀ Y) * walkFun ρ hY g * bdiag (corr J₀ Y)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conj_paraFun (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) {e : ℕ}
    {Y : Matrix I (W ⊕ I) O} (hY : Good ρ ϖ e Y) (g : G) :
    ρ g * paraLat J₀ ϖ e Y = paraLat J₀ ϖ e Y * paraFun J₀ ρ hY g := by
  have h1 : bdiag (corr J₀ Y) * bdiag (corrInv J₀ Y) =
      (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) := by
    rw [bdiag_mul_bdiag, corr_mul_corrInv, bdiag, fromBlocks_one]
  rw [paraLat, paraFun, ← Matrix.mul_assoc, conj_walkFun]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bdiag (corr J₀ Y)), h1, Matrix.one_mul]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem paraFun_blocks (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) {e : ℕ}
    {Y : Matrix I (W ⊕ I) O} (hY : Good ρ ϖ e Y) (g : G) :
    (paraFun J₀ ρ hY g).toBlocks₂₁ = ϖ ^ e • (corrInv J₀ Y * (ρ g).toBlocks₂₁) ∧
      (paraFun J₀ ρ hY g).toBlocks₁₁ = (walkFun ρ hY g).toBlocks₁₁ := by
  simp [paraFun, bdiag_conj, walkFun, Matrix.mul_smul]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Back to the walk's own basis: the splitting expression of the walk at `X·corr⁻¹` is that of
`paraFun` at `X`, times `corr⁻¹`. -/
theorem sylvester_paraFun (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) {e : ℕ}
    {Y : Matrix I (W ⊕ I) O} (hY : Good ρ ϖ e Y) (g : G) (X : Matrix I (W ⊕ I) O) :
    (walkFun ρ hY g).toBlocks₁₂ + (walkFun ρ hY g).toBlocks₁₁ * (X * corrInv J₀ Y) -
        X * corrInv J₀ Y * (walkFun ρ hY g).toBlocks₂₂ =
      ((paraFun J₀ ρ hY g).toBlocks₁₂ + (paraFun J₀ ρ hY g).toBlocks₁₁ * X -
        X * (paraFun J₀ ρ hY g).toBlocks₂₂) * corrInv J₀ Y := by
  simp only [paraFun, bdiag_conj, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, corr_mul_corrInv, Matrix.mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem walkFun_eq (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) {e : ℕ}
    {Y : Matrix I (W ⊕ I) O} (hY : Good ρ ϖ e Y) :
    (fun g => bdiag (corr J₀ Y) * paraFun J₀ ρ hY g * bdiag (corrInv J₀ Y)) = walkFun ρ hY := by
  funext g
  have h1 : bdiag (corr J₀ Y) * bdiag (corrInv J₀ Y) =
      (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) := by
    rw [bdiag_mul_bdiag, corr_mul_corrInv, bdiag, fromBlocks_one]
  rw [paraFun]
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, h1, Matrix.mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] [Fintype I] [DecidableEq I] in
theorem coiso_zero (J₀ : Matrix W W O) : coiso J₀ (0 : Matrix I (W ⊕ I) O) = 0 := by
  ext i j
  simp [coiso, Matrix.mul_apply]

/-- **One step of the walk, keeping the lattice of the right type.** If the walk at a coisotropic
`Y` splits, it continues at a coisotropic `Y'` one level deeper. The stable complement `(ξ ζ)` of
the adapted walk is replaced by `(ξ ½(ζ + ζᵀ + ϖ̄ᵉξJ̄₀⁻¹ξᵀ))` (`corner_step`, `average_cols`),
lifted so that `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` holds exactly in `O` (`coiso_step`). -/
theorem iso_step (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0) {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix I (W ⊕ I) O}
    (hQ : coiso J₀ Y = 0) (hY : Good ρ ϖ e Y) (hs : ResSplit (walkFun ρ hY)) :
    ∃ Y', coiso J₀ Y' = 0 ∧ Good ρ ϖ (e + 1) Y' := by
  have hgram := (paraLat_gram_iff (ϖ := ϖ) hJ₀ hJt e Y).mpr hQ
  have hsσ : ∀ g, (paraFun J₀ ρ hY g)ᵀ * iForm J₀ (ϖ ^ e) * paraFun J₀ ρ hY g =
      (ν g : O) • iForm J₀ (ϖ ^ e) := fun g => by
    rw [← hgram]
    exact similitude_of_conj (hsym g) (conj_paraFun J₀ ρ hY g)
  have hσs : ResSplit (paraFun J₀ ρ hY) :=
    resSplit_of_bdiag_conj (corrInv_mul_corr J₀ Y) _ (by rw [walkFun_eq]; exact hs)
  obtain ⟨Xk, hXk⟩ := hσs
  -- `2` is a unit
  have h2u : IsUnit (2 : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_ofNat]
    exact h2
  obtain ⟨u, hu⟩ : ∃ u : O, u * 2 = 1 := ⟨_, h2u.val_inv_mul⟩
  have hū : residue O u + residue O u = 1 := by
    rw [← map_add, show u + u = u * 2 by ring, hu, map_one]
  have hKt := inv_transpose_of_alt hJ₀ hJt
  -- the averaged residual complement
  set ξk := Xk.toCols₁
  set ζk := Xk.toCols₂
  set tk := residue O (ϖ ^ e)
  set Kk := J₀⁻¹.map (residue O)
  have havg : ∀ g, (paraFun J₀ ρ hY g).toBlocks₁₂.map (residue O) +
      (paraFun J₀ ρ hY g).toBlocks₁₁.map (residue O) *
        fromCols ξk (residue O u • ζk + residue O u • (ζkᵀ + tk • (ξk * Kk * ξkᵀ))) -
      fromCols ξk (residue O u • ζk + residue O u • (ζkᵀ + tk • (ξk * Kk * ξkᵀ))) *
        (paraFun J₀ ρ hY g).toBlocks₂₂.map (residue O) = 0 := fun g => by
    have h1 : (paraFun J₀ ρ hY g).toBlocks₁₂.map (residue O) +
        (paraFun J₀ ρ hY g).toBlocks₁₁.map (residue O) * fromCols ξk ζk -
        fromCols ξk ζk * (paraFun J₀ ρ hY g).toBlocks₂₂.map (residue O) = 0 := by
      rw [fromCols_toCols]
      exact hXk g
    have hC' : (corrInv J₀ Y * (ρ g).toBlocks₂₁).map (residue O) = 0 := by
      rw [Matrix.map_mul, hc g, Matrix.mul_zero]
    exact average_cols hū h1
      (corner_step hϖ hJ₀ hJt (paraFun_blocks J₀ ρ hY g).1 hC' (hsσ g) h1)
  -- the lift to `O`
  set ξ := lift ξk
  set Z := lift ζk
  set ζ := u • (Z + Zᵀ + ϖ ^ e • (ξ * J₀⁻¹ * ξᵀ)) with hζ
  have hXmap : (fromCols ξ ζ).map (residue O) =
      fromCols ξk (residue O u • ζk + residue O u • (ζkᵀ + tk • (ξk * Kk * ξkᵀ))) := by
    rw [fromCols_map, map_lift, hζ, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, transpose_map,
      transpose_map, map_lift, map_lift, add_assoc, smul_add]
  refine ⟨Y + ϖ ^ e • (fromCols ξ ζ * corrInv J₀ Y), ?_, good_succ_of hϖ ρ hc hY fun g => ?_⟩
  · have hq : (ξ * J₀⁻¹ * ξᵀ)ᵀ = -(ξ * J₀⁻¹ * ξᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hKt, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]
    set q := ξ * J₀⁻¹ * ξᵀ with hqdef
    have hz : ζ - ζᵀ - ϖ ^ e • q = 0 := by
      rw [hζ, transpose_smul, transpose_add, transpose_add, transpose_transpose, transpose_smul,
        hq]
      linear_combination (norm := module) hu • (ϖ ^ e • q)
    rw [coiso_step hJ₀ hJt e Y ξ ζ, hQ, hz, smul_zero, add_zero]
  · rw [sylvester_paraFun, Matrix.map_mul, map_sylvester, hXmap, havg g, Matrix.zero_mul]

/-! ## Ribet's lemma for an isotropic plane -/

/-- **The conclusion of Ribet's lemma for the parabolic of an isotropic plane, at a given lattice**
(`isotropic_ribet`): the lattice `P O^{2l}`, at depth `e`, with `ρ` acting on it by `σ`, has

* `det P = ϖ^{re}` and `PᵀJP = iForm J₀ ϖᵉ`: the lattice has **polarisation type
  `(1, …, 1, ϖᵉ, …, ϖᵉ)`**, and `ρ` acts on it (`σ`) through the similitudes of that form, with the
  **same multiplier** `ν`;
* the reduction of `σ` still stabilises the plane, with the same action on it, has `d̄ = 0` (the
  dual plane is stable modulo the plane), `ᾱᵀδ̄ = ν̄`, a middle block in `GSp(J̄₀)` with multiplier
  `ν̄`, and **no stable complement** to the plane;
* for `e ≥ 1` the middle block does not reach the dual plane (`c̄ = 0`), the corner extension is of
  **Siegel type** (`b̄ᵀδ̄ = δ̄ᵀb̄`), and the non-split class **decouples**: the extension of the
  middle by the plane is non-split, or the extension of the dual plane by the plane is non-split. -/
def IsotropicRibetAt (ϖ : O) (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ) (e : ℕ)
    (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) : Prop :=
    P.det = (ϖ ^ e) ^ Fintype.card I ∧ Pᵀ * iForm J₀ 1 * P = iForm J₀ (ϖ ^ e) ∧
    (∀ g, ρ g * P = P * σ g) ∧
    (∀ g, (σ g)ᵀ * iForm J₀ (ϖ ^ e) * σ g = (ν g : O) • iForm J₀ (ϖ ^ e)) ∧
    (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
      (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
      ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      ((σ g).toBlocks₁₁.map (residue O))ᵀ * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
        residue O (ν g) • 1 ∧
      (((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁)ᵀ * J₀.map (residue O) *
        ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = residue O (ν g) • J₀.map (residue O) ∧
      (1 ≤ e → ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
        (((σ g).toBlocks₁₂.map (residue O)).toCols₂)ᵀ *
            ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
          (((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂)ᵀ *
            ((σ g).toBlocks₁₂.map (residue O)).toCols₂)) ∧
    ¬ ResSplit σ ∧
    (1 ≤ e →
      (¬ ∃ x : Matrix I W (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₁ + (σ g).toBlocks₁₁.map (residue O) * x -
          x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = 0) ∨
      (¬ ∃ z : Matrix I I (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₂ + (σ g).toBlocks₁₁.map (residue O) * z -
          z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ = 0))

/-- **The conclusion of Ribet's lemma for the parabolic of an isotropic plane**: some lattice
satisfies `IsotropicRibetAt`. -/
def IsotropicRibet (ϖ : O) (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ) : Prop :=
  ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O), IsotropicRibetAt ϖ J₀ ρ ν e P σ

/-- **What the walk keeps.** Under the hypotheses of `isotropic_ribet`, the lattice it produces
also keeps the reduction of the **middle block** and of the **dual plane**: only the links that
cross the plane move. With `IsotropicRibetAt` (which keeps the action on the plane itself), every
diagonal block of the reduction, and every link inside the plane or inside the middle, is the
same as on the starting lattice. -/
theorem isotropic_ribet_keeps (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
      (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O), IsotropicRibetAt ϖ J₀ ρ ν e P σ ∧
      ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ =
          ((ρ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ ∧
        ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
          ((ρ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ := by
  obtain ⟨e, Y, hQ, hY, hns⟩ := exists_good_not_split hϖ ρ (Q := fun Y => coiso J₀ Y = 0)
    (coiso_zero J₀) (fun e Y hQ hY hs => iso_step hϖ h2 hJ₀ hJt ρ ν hsym hc hQ hY hs) hb i₀ j₀
    hspan
  have hdet := det_paraLat (ϖ := ϖ) J₀ e Y
  have hP : (paraLat J₀ ϖ e Y).det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (pow_ne_zero e hϖ.ne_zero)
  have hgram := (paraLat_gram_iff (ϖ := ϖ) hJ₀ hJt e Y).mpr hQ
  set σ := conjHom ρ hP (paraFun J₀ ρ hY) (conj_paraFun J₀ ρ hY) with hσ
  have hsσ : ∀ g, (σ g)ᵀ * iForm J₀ (ϖ ^ e) * σ g = (ν g : O) • iForm J₀ (ϖ ^ e) := fun g => by
    rw [← hgram]
    exact similitude_of_conj (hsym g) (conj_paraFun J₀ ρ hY g)
  have hC' : ∀ g, (corrInv J₀ Y * (ρ g).toBlocks₂₁).map (residue O) = 0 := fun g => by
    rw [Matrix.map_mul, hc g, Matrix.mul_zero]
  have hrel := fun g => para_rel hϖ hJ₀ (paraFun_blocks J₀ ρ hY g).1 (hC' g) (hsσ g)
  have ht : 1 ≤ e → residue O (ϖ ^ e) = 0 := fun he =>
    residue_eq_zero_of_dvd hϖ (dvd_pow_self ϖ (by omega))
  have hshape : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      (1 ≤ e → ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
        (((σ g).toBlocks₁₂.map (residue O)).toCols₂)ᵀ *
            ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
          (((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂)ᵀ *
            ((σ g).toBlocks₁₂.map (residue O)).toCols₂) := fun g => by
    obtain ⟨hd, -, -, c₁, hc₀, -, hII⟩ := hrel g
    refine ⟨hd, fun he => ⟨?_, ?_⟩⟩
    · change ((paraFun J₀ ρ hY g).toBlocks₂₂.toBlocks₁₂).map (residue O) = 0
      rw [hc₀, Matrix.map_smul' _ _ _ (map_mul _), ht he, zero_smul]
    · rw [ht he, zero_smul, add_zero, sub_eq_zero] at hII
      exact hII
  have hns' : ¬ ResSplit σ := fun hs =>
    hns (resSplit_of_bdiag_conj (corr_mul_corrInv J₀ Y) (walkFun ρ hY) hs)
  refine ⟨e, paraLat J₀ ϖ e Y, σ, ⟨hdet, hgram, conj_paraFun J₀ ρ hY, hsσ, fun g => ?_, hns',
    fun he => ?_⟩, fun g => ?_⟩
  · obtain ⟨h21, h11⟩ := paraFun_blocks J₀ ρ hY g
    obtain ⟨-, hαδ, hD₀, -⟩ := hrel g
    have hw := walkFun_blocks hϖ ρ hc hY g
    have h11' : (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) := by
      change (paraFun J₀ ρ hY g).toBlocks₁₁.map (residue O) = _
      rw [h11, hw.2.1]
    refine ⟨?_, h11', (hshape g).1, hαδ, hD₀, (hshape g).2⟩
    change (paraFun J₀ ρ hY g).toBlocks₂₁.map (residue O) = 0
    obtain ⟨C₀, hC₀⟩ := exists_smul_of_map_eq_zero hϖ (hc g)
    rw [h21, hC₀, Matrix.mul_smul, smul_comm]
    exact map_smul_eq_zero hϖ _
  · have hD : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
        ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 := fun g =>
      ⟨((hshape g).2 he).1, (hshape g).1⟩
    rw [← not_and_or, ← resSplit_iff_decouple σ hD]
    exact hns'
  · -- the middle and the dual plane: `σ̄₂₂ = corr̄⁻¹ ρ̄₂₂ corr̄`, and `ρ̄₂₂` has `d̄ = 0`
    have hw := walkFun_blocks hϖ ρ hc hY g
    have hci : (corrInv J₀ Y).map (residue O) =
        fromBlocks 1 (-(corrV J₀ Y).map (residue O)) 0 1 := by
      rw [corrInv, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
        Matrix.map_neg _ (map_neg _)]
    have hcm : (corr J₀ Y).map (residue O) = fromBlocks 1 ((corrV J₀ Y).map (residue O)) 0 1 := by
      rw [corr, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
    have hσ22 : (σ g).toBlocks₂₂.map (residue O) =
        fromBlocks 1 (-(corrV J₀ Y).map (residue O)) 0 1 * (ρ g).toBlocks₂₂.map (residue O) *
          fromBlocks 1 ((corrV J₀ Y).map (residue O)) 0 1 := by
      change (paraFun J₀ ρ hY g).toBlocks₂₂.map (residue O) = _
      rw [paraFun, bdiag_conj, toBlocks_fromBlocks₂₂, Matrix.map_mul, Matrix.map_mul, hw.2.2,
        hci, hcm]
    obtain ⟨h21, h11, h22⟩ :=
      unip_conj_blocks ((ρ g).toBlocks₂₂.map (residue O)) ((corrV J₀ Y).map (residue O))
    rw [← hσ22] at h21 h11 h22
    have hd : ((ρ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 := by
      rw [← h21]
      exact (hshape g).1
    rw [h11, h22, hd, Matrix.mul_zero, sub_zero, Matrix.zero_mul, zero_add]
    exact ⟨rfl, rfl⟩

/-- **Ribet's lemma for the parabolic of an isotropic `r`-plane.** Let `ρ : G → GSp(J)(O)` for
`J = iForm J₀ 1` (`J₀` alternating and unimodular, `ρᵀJρ = ν·J`), with reduction stabilising the
isotropic plane `L` (`C̄ = 0`), let `b • (0 E_{i₀j₀}; 0 0)` lie in the `O`-span of `ρ(G)` for some
`b ≠ 0`, and let `2 ≠ 0` in `k`. Then `IsotropicRibet ϖ J₀ ρ ν`: the walk of `block_ribet` for
`L`, kept coisotropic, ends at a lattice of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)` with the same
multiplier and a non-split reduction. -/
theorem isotropic_ribet (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    IsotropicRibet ϖ J₀ ρ ν := by
  obtain ⟨e, P, σ, h, -⟩ :=
    isotropic_ribet_keeps hϖ h2 hJ₀ hJt ρ ν hsym hc hb i₀ j₀ hspan
  exact ⟨e, P, σ, h⟩

/-- **Ribet's lemma for an isotropic plane, `K[ρ(G)] = M₂ₗ(K)`** (`ρ ⊗ K` absolutely
irreducible): the conclusion of `isotropic_ribet` holds with no span hypothesis. -/
theorem isotropic_ribet_of_span_eq_top (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [Nonempty I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    IsotropicRibet ϖ J₀ ρ ν := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact isotropic_ribet hϖ h2 hJ₀ hJt ρ ν hsym hc hb i (Sum.inr i) (hspan _)

/-! ## Witness: the congruence monoid of an isotropic plane -/

variable (O) in
/-- **The congruence monoid of an isotropic plane** `{M ∈ Sp(J)(O) : C̄ = 0}`: integral symplectic
matrices whose reduction stabilises the plane `L`. -/
def isoMonoid (J₀ : Matrix W W O) :
    Submonoid (Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) where
  carrier := {M | Mᵀ * iForm J₀ 1 * M = iForm J₀ 1 ∧ M.toBlocks₂₁.map (residue O) = 0}
  one_mem' := ⟨by simp, by ext i j; simp [toBlocks₂₁]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_⟩
    · calc (M * N)ᵀ * iForm J₀ 1 * (M * N) = Nᵀ * (Mᵀ * iForm J₀ 1 * M) * N := by
            rw [transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = iForm J₀ 1 := by rw [hM.1, hN.1]
    · have e : (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
        conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N]
        rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
      rw [e, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hM.2, hN.2,
        Matrix.zero_mul, Matrix.mul_zero, add_zero]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The transvection `(1 E_{i₀,i₀'}; 0 1)`, `e'ᵢ₀ ↦ e'ᵢ₀ + eᵢ₀`, is symplectic for every `J₀`. -/
theorem transvection_symplectic (J₀ : Matrix W W O) (i₀ : I) :
    (fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)ᵀ *
      iForm J₀ 1 * fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 = iForm J₀ 1 := by
  set T : Matrix I (W ⊕ I) O := single i₀ (Sum.inr i₀) 1 with hT
  have h := latMat_gram (ϖ := (1 : O)) (iE I W O) (iJ₁ J₀) 0 T
  have hY : iJ₁ J₀ + Tᵀ * iE I W O - (iE I W O)ᵀ * T = iJ₁ J₀ := by
    rw [iJ₁_add, iJ₁]
    have h1 : T.toCols₁ = 0 := by
      ext i j
      simp [hT]
    have h2 : T.toCols₂ᵀ = T.toCols₂ := by
      ext i j
      simp only [hT, transpose_apply, toCols₂_apply, single_apply, Sum.inr.injEq]
      by_cases hi : i₀ = i <;> by_cases hj : i₀ = j <;> simp [hi, hj]
    rw [h1, h2, sub_self, transpose_zero, neg_zero]
  rw [hY] at h
  simpa [latMat, iForm] using h

/-- **The congruence monoid satisfies every hypothesis** of `isotropic_ribet`, with `ν = 1` and
`b = 1`: the transvection `(1 E_{i₀,i₀'}; 0 1)` lies in it. -/
theorem isoMonoid_hyps (J₀ : Matrix W W O) (i₀ : I) :
    (∀ g : isoMonoid O (I := I) J₀, ((isoMonoid O J₀).subtype g)ᵀ * iForm J₀ 1 *
      (isoMonoid O J₀).subtype g = ((1 : Oˣ) : O) • iForm J₀ 1) ∧
    (∀ g : isoMonoid O (I := I) J₀,
      ((isoMonoid O J₀).subtype g).toBlocks₂₁.map (residue O) = 0) ∧
    (1 : O) • fromBlocks 0 (single i₀ (Sum.inr i₀) 1) 0 0 ∈
      Submodule.span O (Set.range (isoMonoid O (I := I) J₀).subtype) := by
  refine ⟨fun g => by simpa using g.2.1, fun g => g.2.2, ?_⟩
  have hmem : (fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 :
      Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) ∈ isoMonoid O J₀ :=
    ⟨transvection_symplectic J₀ i₀, by simp⟩
  have h1 : fromBlocks 0 (single i₀ (Sum.inr i₀) (1 : O)) 0 0 =
      fromBlocks 1 (single i₀ (Sum.inr i₀) 1) 0 1 -
        (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) := by
    rw [show (1 : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) = fromBlocks 1 0 0 1 from
      fromBlocks_one.symm, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [one_smul, h1]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩)
    (Submodule.subset_span ⟨1, by simp⟩)

/-- **The witness.** For alternating unimodular `J₀` and `2 ≠ 0` in `k`, the congruence monoid of
an isotropic plane has a lattice of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)` on which it acts
symplectically with **non-split** reduction. -/
theorem isotropic_ribet_witness (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (i₀ : I) :
    IsotropicRibet ϖ J₀ (isoMonoid O (I := I) J₀).subtype fun _ => 1 := by
  obtain ⟨hsym, hc, hspan⟩ := isoMonoid_hyps J₀ i₀
  exact isotropic_ribet hϖ h2 hJ₀ hJt _ _ hsym hc one_ne_zero i₀ _ hspan

/-- **An isotropic plane in genus three** (`r = 2`, `W` of rank two, `J₀ = (0 1; −1 0)`): the
parabolic of `GSp₆` stabilising an isotropic plane, which is neither the Siegel nor the Klingen
parabolic, has a lattice of type `(1, 1, ϖᵉ, ϖᵉ)` with non-split reduction. -/
theorem isotropic_ribet_witness_genusThree (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0) :
    IsotropicRibet (I := Fin 2) ϖ !![0, 1; -1, 0]
      (isoMonoid O (I := Fin 2) !![0, 1; -1, 0]).subtype fun _ => 1 :=
  isotropic_ribet_witness hϖ h2 KlingenWalk.genusTwo_J₀.1 KlingenWalk.genusTwo_J₀.2.1 0

end TauTrack.LatticeWalks.IsotropicWalk
