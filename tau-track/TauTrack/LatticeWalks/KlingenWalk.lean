module

public import TauTrack.LatticeWalks.SiegelWalk
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Ribet's lemma for the Klingen parabolic: the walk ends at a paramodular lattice

Lattice walks (`docs/LATTICE-WALKS.md` §6, `docs/PROOF-OUTLINES.md`), after `LatticeWalks/SiegelWalk.lean`. Coordinates are
`Unit ⊕ (W ⊕ Unit)`: the line `e₀`, the middle `W`, the dual line `e_∞`. The **Klingen form**
`kForm J₀ t = (0 tE; −tEᵀ J₁)`, with `E = (0 ⋯ 0 1)` and `J₁ = (J₀ 0; 0 0)`, has `⟨e₀, e_∞⟩ = t` and
`J₀` on the middle. The Klingen parabolic stabilises the isotropic line `k·e₀`, so a residually
Klingen `ρ` is the two-block case `n = Unit`, `m = W ⊕ Unit` of `SiegelWalk`, and the walk is the
walk of `block_ribet`, unchanged.

* `latMat_gram`: for any form `(0 E; −Eᵀ J₁)` the lattice `latMat ϖ e Y` has Gram matrix
  `(0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`.
* For a line the change `YᵀE − EᵀY = (0 xᵀ; −x 0)` (`Y = (x, z)`) is removed by the unipotent
  `corr = (1 v; 0 1)`, `v = −J₀⁻¹xᵀ`, which fixes `E` (`corr_gram`; it uses `vᵀJ₀v = 0`,
  `alt_quad`). Hence `paraLat_gram`: **for every `Y`** the walk lattice has Gram matrix
  `kForm J₀ ϖᵉ`, the paramodular form of level `ϖᵉ`. In `SiegelWalk` only symmetric `Y` give
  self-dual lattices, and `2 ≠ 0` was needed to keep `Y` symmetric; for a line neither is needed.
* `para_shape`: on that lattice the reduction has `d̄ = 0` and `ᾱδ̄ = ν̄`, and for `e ≥ 1` also
  `c̄ = 0`. The reduced form `(0 0 0; 0 J̄₀ 0; 0 0 0)` has the stable radical `⟨e₀, e_∞⟩`.
* `resSplit_iff_decouple`: when the quotient block is block diagonal, the splitting equation
  decouples into the middle columns and the corner.
* `klingen_ribet`: **Ribet's lemma for the Klingen parabolic** (`KlingenRibet`). The lattice is
  paramodular of level `ϖᵉ`, the multiplier is unchanged, and the reduction has no stable
  complement to the line. For `e ≥ 1` the reduction is the sum, over the line, of the extensions
  `(χ₁ a; 0 ρ₂)` and `(χ₁ b; 0 χ₃)`, and one of them is non-split.
* `klingen_ribet_of_span_eq_top`: the same from `K[ρ(G)] = M(K)`.
* `klingenMonoid`, `klingenMonoid_hyps`, `klingen_ribet_witness`, `klingen_ribet_witness_genusTwo`:
  the Klingen congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}` satisfies every hypothesis, with
  `J₀ = (0 1; −1 0)` in genus two.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.KlingenWalk

open TauTrack.LatticeWalks.SiegelWalk

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-! ## The Gram matrix of a walk lattice -/

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The Gram matrix of `latMat`** for a form `(0 E; −Eᵀ J₁)`: the corner `E` is scaled by `ϖᵉ`
and the middle form moves by `YᵀE − EᵀY`. -/
theorem latMat_gram (E : Matrix n m O) (J₁ : Matrix m m O) (e : ℕ) (Y : Matrix n m O) :
    (latMat ϖ e Y)ᵀ * fromBlocks 0 E (-Eᵀ) J₁ * latMat ϖ e Y =
      fromBlocks 0 (ϖ ^ e • E) (-(ϖ ^ e • E)ᵀ) (J₁ + Yᵀ * E - Eᵀ * Y) := by
  rw [latMat, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [transpose_smul]
  abel

/-! ## Conjugating by a block-diagonal matrix -/

/-- `(1 0; 0 N)`. -/
def bdiag (N : Matrix m m O) : Matrix (n ⊕ m) (n ⊕ m) O := fromBlocks 1 0 0 N

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq m] in
theorem bdiag_mul_bdiag (N N' : Matrix m m O) :
    (bdiag N : Matrix (n ⊕ m) (n ⊕ m) O) * bdiag N' = bdiag (N * N') := by
  simp [bdiag, fromBlocks_multiply]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_bdiag (N : Matrix m m O) : (bdiag N : Matrix (n ⊕ m) (n ⊕ m) O).det = N.det := by
  rw [bdiag, det_fromBlocks_zero₂₁, det_one, one_mul]

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq m] in
/-- The blocks of `(1 0; 0 N₁) M (1 0; 0 N₂)`. -/
theorem bdiag_conj (N₁ N₂ : Matrix m m O) (M : Matrix (n ⊕ m) (n ⊕ m) O) :
    bdiag N₁ * M * bdiag N₂ = fromBlocks M.toBlocks₁₁ (M.toBlocks₁₂ * N₂) (N₁ * M.toBlocks₂₁)
      (N₁ * M.toBlocks₂₂ * N₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [bdiag, bdiag, fromBlocks_multiply, fromBlocks_multiply]
  simp

omit [Monoid G] in
/-- **Splitting is unchanged by a change of basis of the quotient.** If `N₂ N₁ = 1` and the
conjugate `(1 0; 0 N₁) τ (1 0; 0 N₂)` splits, then `τ` splits. -/
theorem resSplit_of_bdiag_conj {N₁ N₂ : Matrix m m O} (h : N₂ * N₁ = 1)
    (τ : G → Matrix (n ⊕ m) (n ⊕ m) O) (hs : ResSplit fun g => bdiag N₁ * τ g * bdiag N₂) :
    ResSplit τ := by
  obtain ⟨X, hX⟩ := hs
  have h' : N₂.map (residue O) * N₁.map (residue O) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨X * N₁.map (residue O), fun g => ?_⟩
  have hg := hX g
  simp only [bdiag_conj, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at hg
  have := congrArg (· * N₁.map (residue O)) hg
  simp only [Matrix.map_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, h', Matrix.mul_one,
    Matrix.zero_mul] at this
  rw [← this, Matrix.mul_assoc]

/-! ## Decoupling: a block-diagonal quotient -/

variable {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]

omit [Monoid G] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂] in
/-- **The splitting equation decouples** when the reduced quotient block is block diagonal,
`D̄ = (D̄₁ 0; 0 D̄₂)`: a stable complement exists iff each column block of `β̄` is split
separately. -/
theorem resSplit_iff_decouple (σ : G → Matrix (n ⊕ (m₁ ⊕ m₂)) (n ⊕ (m₁ ⊕ m₂)) O)
    (hD : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
      ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0) :
    ResSplit σ ↔
      (∃ x : Matrix n m₁ (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₁ + (σ g).toBlocks₁₁.map (residue O) * x -
          x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = 0) ∧
      (∃ z : Matrix n m₂ (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₂ + (σ g).toBlocks₁₁.map (residue O) * z -
          z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ = 0) := by
  have key : ∀ g (x : Matrix n m₁ (ResidueField O)) (z : Matrix n m₂ (ResidueField O)),
      (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) * fromCols x z -
        fromCols x z * (σ g).toBlocks₂₂.map (residue O) =
      fromCols (((σ g).toBlocks₁₂.map (residue O)).toCols₁ +
          (σ g).toBlocks₁₁.map (residue O) * x - x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁)
        (((σ g).toBlocks₁₂.map (residue O)).toCols₂ +
          (σ g).toBlocks₁₁.map (residue O) * z -
            z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂) := by
    intro g x z
    conv_lhs => rw [← fromCols_toCols ((σ g).toBlocks₁₂.map (residue O)),
      ← fromBlocks_toBlocks ((σ g).toBlocks₂₂.map (residue O)), (hD g).1, (hD g).2]
    rw [mul_fromCols, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨⟨X.toCols₁, fun g => ?_⟩, ⟨X.toCols₂, fun g => ?_⟩⟩
    · have := hX g
      rw [← fromCols_toCols X, key, ← fromCols_zero, fromCols_inj.eq_iff] at this
      exact this.1
    · have := hX g
      rw [← fromCols_toCols X, key, ← fromCols_zero, fromCols_inj.eq_iff] at this
      exact this.2
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    exact ⟨fromCols x z, fun g => by rw [key, hx g, hz g, fromCols_zero]⟩

/-! ## Similitudes and their conjugates -/

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- If `M P = P N` and `MᵀJM = c J`, then `N` is a similitude of the Gram matrix `PᵀJP`. -/
theorem similitude_of_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {J P M N : Matrix ι ι O}
    {c : O} (hM : Mᵀ * J * M = c • J) (h : M * P = P * N) :
    Nᵀ * (Pᵀ * J * P) * N = c • (Pᵀ * J * P) := by
  calc Nᵀ * (Pᵀ * J * P) * N = (P * N)ᵀ * J * (P * N) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (M * P)ᵀ * J * (M * P) := by rw [h]
    _ = Pᵀ * (Mᵀ * J * M) * P := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = c • (Pᵀ * J * P) := by rw [hM, Matrix.mul_smul, Matrix.smul_mul]

/-! ## The Klingen form -/

section Klingen

variable {W : Type*} [Fintype W] [DecidableEq W]

variable (W) in
/-- `E = (0 ⋯ 0 1)`: the line pairs with the last coordinate only. -/
def kE (R : Type*) [CommRing R] : Matrix Unit (W ⊕ Unit) R := fromCols 0 1

/-- The middle form `(J₀ 0; 0 0)` on `W ⊕ Unit`. -/
def kJ₁ {R : Type*} [CommRing R] (J₀ : Matrix W W R) : Matrix (W ⊕ Unit) (W ⊕ Unit) R :=
  fromBlocks J₀ 0 0 0

/-- **The Klingen form with corner `t`** on `Unit ⊕ (W ⊕ Unit)` (line, middle, dual line):
`⟨e₀, e_∞⟩ = t` and `J₀` on the middle. For `t = 1` and `J₀` unimodular it is a standard
symplectic form; for `t = ϖᵉ` it is the paramodular form of level `ϖᵉ`. -/
def kForm {R : Type*} [CommRing R] (J₀ : Matrix W W R) (t : R) :
    Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) R :=
  fromBlocks 0 (t • kE W R) (-(t • kE W R)ᵀ) (kJ₁ J₀)

omit [Fintype W] in
theorem kE_eq_single {R : Type*} [CommRing R] : kE W R = single () (Sum.inr ()) 1 := by
  ext ⟨⟩ (j | ⟨⟩) <;> simp [kE]

omit [Fintype W] [DecidableEq W] in
theorem kE_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (kE W R).map f = kE W S := by
  ext ⟨⟩ (j | ⟨⟩) <;> simp [kE]

omit [Fintype W] [DecidableEq W] in
theorem kJ₁_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (J₀ : Matrix W W R) :
    (kJ₁ J₀).map f = kJ₁ (J₀.map f) := by
  simp [kJ₁, fromBlocks_map]

theorem transpose_unit {R : Type*} (a : Matrix Unit Unit R) : aᵀ = a := by
  ext ⟨⟩ ⟨⟩
  rfl

omit [DecidableEq W] in
/-- The quadratic form of an alternating matrix vanishes: `vᵀJ₀v = 0`. -/
theorem alt_quad {R : Type*} [CommRing R] {J₀ : Matrix W W R} (hJt : J₀ᵀ = -J₀)
    (hJd : ∀ i, J₀ i i = 0) (v : Matrix W Unit R) : vᵀ * J₀ * v = 0 := by
  ext ⟨⟩ ⟨⟩
  have hsum : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (W × W)),
      v p.2 () * J₀ p.2 p.1 * v p.1 () = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    · rintro ⟨a, b⟩ _
      have hab := congrFun (congrFun hJt a) b
      simp only [transpose_apply, Matrix.neg_apply] at hab
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hab]
      ring
    · rintro ⟨a, b⟩ _ hne heq
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact hne (by simp [hJd])
  rw [Finset.sum_product] at hsum
  simpa [Matrix.mul_apply, Finset.sum_mul] using hsum

/-! ## The residual shape at a paramodular lattice -/

omit [DecidableEq W] in
/-- The row `(1, ·)` of a similitude, reduced: `aᵀ(E D) = c E` gives `D₂₁ = 0` and `a D₂₂ = c`. -/
theorem kE_row {k : Type*} [Field k] {a : Matrix Unit Unit k} {D : Matrix (W ⊕ Unit) (W ⊕ Unit) k}
    {c : k} (hc : c ≠ 0) (h : aᵀ * (kE W k * D) = c • kE W k) :
    D.toBlocks₂₁ = 0 ∧ a * D.toBlocks₂₂ = c • 1 := by
  rw [transpose_unit, ← fromBlocks_toBlocks D, kE, fromCols_mul_fromBlocks, mul_fromCols] at h
  have hs : c • (fromCols (0 : Matrix Unit W k) (1 : Matrix Unit Unit k)) = fromCols 0 (c • 1) := by
    ext ⟨⟩ (j | ⟨⟩) <;> simp
  rw [hs, fromCols_inj.eq_iff] at h
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  have hinv : (c⁻¹ • D.toBlocks₂₂) * a = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc D.toBlocks₂₁ = (c⁻¹ • D.toBlocks₂₂) * a * D.toBlocks₂₁ := by rw [hinv, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]

/-- The middle block of a similitude of the degenerate form `(J₀ 0; 0 0)`, reduced: if
`DᵀJ₁D = cJ₁` and `D₂₁ = 0`, then `D₁₂ = 0`. -/
theorem kJ₁_rel {k : Type*} [Field k] {J₀ : Matrix W W k} (hJ : IsUnit J₀.det)
    {D : Matrix (W ⊕ Unit) (W ⊕ Unit) k} {c : k} (hc : c ≠ 0) (hd : D.toBlocks₂₁ = 0)
    (h : Dᵀ * kJ₁ J₀ * D = c • kJ₁ J₀) : D.toBlocks₁₂ = 0 := by
  rw [← fromBlocks_toBlocks D, hd, kJ₁, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨h11, h12, -, -⟩ := h
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_zero, smul_zero] at h11 h12
  have hR : (D.toBlocks₁₁ᵀ * J₀) * (c⁻¹ • (D.toBlocks₁₁ * J₀⁻¹)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, h11, Matrix.smul_mul,
      mul_nonsing_inv _ hJ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [mul_eq_one_comm] at hR
  calc D.toBlocks₁₂ = (c⁻¹ • (D.toBlocks₁₁ * J₀⁻¹)) * (D.toBlocks₁₁ᵀ * J₀) * D.toBlocks₁₂ := by
        rw [hR, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h12, Matrix.mul_zero]

/-- **The paramodular residual shape.** Let `M` be a similitude of the Klingen form with corner
`ϖᵉ` and factor `c`, with lower-left block `ϖᵉC'`, `C̄' = 0`. Then its reduction has
`d̄ = 0` (the dual line is stable modulo the line), `ᾱδ̄ = c̄`, and, for `e ≥ 1`, `c̄ = 0`: the
middle block does not reach the dual line. -/
theorem para_shape (hϖ : Irreducible ϖ) {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) {e : ℕ}
    {M : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O} {c : Oˣ}
    {C' : Matrix (W ⊕ Unit) Unit O} (hC : M.toBlocks₂₁ = ϖ ^ e • C')
    (hC' : C'.map (residue O) = 0)
    (h : Mᵀ * kForm J₀ (ϖ ^ e) * M = (c : O) • kForm J₀ (ϖ ^ e)) :
    (M.toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      M.toBlocks₁₁.map (residue O) * (M.toBlocks₂₂.map (residue O)).toBlocks₂₂ =
        residue O c • 1 ∧
      (1 ≤ e → (M.toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0) := by
  have hc : residue O (c : O) ≠ 0 := (c.isUnit.map (residue O)).ne_zero
  have ht : ϖ ^ e ≠ 0 := pow_ne_zero e hϖ.ne_zero
  rw [← fromBlocks_toBlocks M, kForm, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨-, h12, -, h22⟩ := h
  rw [hC] at h12
  set Z := kJ₁ J₀ * M.toBlocks₂₂ - (ϖ ^ e • kE W O)ᵀ * M.toBlocks₁₂ with hZ
  have key : ϖ ^ e • (M.toBlocks₁₁ᵀ * (kE W O * M.toBlocks₂₂) + C'ᵀ * Z) =
      ϖ ^ e • ((c : O) • kE W O) := by
    rw [hZ]
    simp only [transpose_smul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] at h12 ⊢
    linear_combination (norm := module) h12
  have key' : M.toBlocks₁₁ᵀ * (kE W O * M.toBlocks₂₂) + C'ᵀ * Z = (c : O) • kE W O := by
    ext i j
    have := congrFun (congrFun key i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ ht this
  obtain ⟨C'', hC''⟩ := exists_smul_of_map_eq_zero hϖ hC'
  have r12 : (M.toBlocks₁₁ᵀ * (kE W O * M.toBlocks₂₂) - (c : O) • kE W O).map (residue O) = 0 := by
    have : M.toBlocks₁₁ᵀ * (kE W O * M.toBlocks₂₂) - (c : O) • kE W O = ϖ • (-(C''ᵀ * Z)) := by
      rw [← key', hC'', transpose_smul, Matrix.smul_mul, smul_neg]
      abel
    rw [this]
    exact map_smul_eq_zero hϖ _
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, transpose_map,
    Matrix.map_smul' _ _ _ (map_mul _), kE_map, sub_eq_zero] at r12
  obtain ⟨hd, hαδ⟩ := kE_row hc r12
  refine ⟨hd, hαδ, fun he => ?_⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have k22 : M.toBlocks₂₂ᵀ * kJ₁ J₀ * M.toBlocks₂₂ - (c : O) • kJ₁ J₀ =
      ϖ • (ϖ ^ e' • (M.toBlocks₂₂ᵀ * ((kE W O)ᵀ * M.toBlocks₁₂) -
        M.toBlocks₁₂ᵀ * (kE W O * M.toBlocks₂₂))) := by
    simp only [transpose_smul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] at h22 ⊢
    linear_combination (norm := module) h22
  have r22 := congrArg (·.map (residue O)) k22
  simp only [map_smul_eq_zero hϖ] at r22
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, transpose_map,
    Matrix.map_smul' _ _ _ (map_mul _), kJ₁_map, sub_eq_zero] at r22
  have hJ : IsUnit (J₀.map (residue O)).det := by
    have := hJ₀.map (residue O)
    rwa [RingHom.map_det, RingHom.mapMatrix_apply] at this
  exact kJ₁_rel hJ hc hd r22

/-! ## The correction: the walk lattice is paramodular -/

/-- `v = −J₀⁻¹xᵀ` for `Y = (x, z)`. -/
noncomputable def corrV (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) : Matrix W Unit O :=
  -(J₀⁻¹ * Y.toCols₁ᵀ)

/-- The change of basis `(1 v; 0 1)` of the quotient. -/
noncomputable def corr (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) :
    Matrix (W ⊕ Unit) (W ⊕ Unit) O :=
  fromBlocks 1 (corrV J₀ Y) 0 1

/-- Its inverse `(1 −v; 0 1)`. -/
noncomputable def corrInv (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) :
    Matrix (W ⊕ Unit) (W ⊕ Unit) O :=
  fromBlocks 1 (-corrV J₀ Y) 0 1

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem corr_mul_corrInv (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) :
    corr J₀ Y * corrInv J₀ Y = 1 := by
  simp [corr, corrInv, fromBlocks_multiply, ← fromBlocks_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem corrInv_mul_corr (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) :
    corrInv J₀ Y * corr J₀ Y = 1 := by
  simp [corr, corrInv, fromBlocks_multiply, ← fromBlocks_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_corr (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) : (corr J₀ Y).det = 1 := by
  rw [corr, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem kE_mul_corr (J₀ : Matrix W W O) (Y : Matrix Unit (W ⊕ Unit) O) :
    kE W O * corr J₀ Y = kE W O := by
  simp [kE, corr, fromCols_mul_fromBlocks]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The correction restores the middle form.** For alternating unimodular `J₀`,
`Nᵀ (J₁ + YᵀE − EᵀY) N = J₁` with `N = corr J₀ Y`. -/
theorem corr_gram {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (hJd : ∀ i, J₀ i i = 0) (Y : Matrix Unit (W ⊕ Unit) O) :
    (corr J₀ Y)ᵀ * (kJ₁ J₀ + Yᵀ * kE W O - (kE W O)ᵀ * Y) * corr J₀ Y = kJ₁ J₀ := by
  obtain ⟨x, z, rfl⟩ : ∃ x z, Y = fromCols x z := ⟨_, _, (fromCols_toCols Y).symm⟩
  have hv : J₀ * corrV J₀ (fromCols x z) = -xᵀ := by
    rw [corrV, toCols₁_fromCols, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv _ hJ₀,
      Matrix.one_mul]
  rw [corr]
  generalize corrV J₀ (fromCols x z) = v at hv ⊢
  have hvt : vᵀ * J₀ = x := by
    have := congrArg transpose hv
    rw [transpose_mul, hJt, transpose_neg, transpose_transpose, Matrix.mul_neg, neg_inj] at this
    exact this
  have hq : x * v = 0 := by rw [← hvt]; exact alt_quad hJt hJd v
  have hq' : vᵀ * xᵀ = 0 := by rw [← transpose_mul, hq, transpose_zero]
  have hz : zᵀ = z := transpose_unit z
  simp only [kJ₁, kE, transpose_fromCols, fromRows_mul_fromCols, fromBlocks_transpose,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hz, hv, hvt, hq']

/-- **The paramodular lattice** `latMat ϖ e Y · (1 0; 0 corr)`: the same lattice as
`latMat ϖ e Y`, in a basis adapted to the form. -/
noncomputable def paraLat (J₀ : Matrix W W O) (ϖ : O) (e : ℕ) (Y : Matrix Unit (W ⊕ Unit) O) :
    Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O :=
  latMat ϖ e Y * bdiag (corr J₀ Y)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The walk lattice is paramodular.** For alternating unimodular `J₀` and **every** `Y`,
`PᵀJP` is the Klingen form with corner `ϖᵉ`, `P = paraLat J₀ ϖ e Y`. -/
theorem paraLat_gram {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (hJd : ∀ i, J₀ i i = 0) (e : ℕ) (Y : Matrix Unit (W ⊕ Unit) O) :
    (paraLat J₀ ϖ e Y)ᵀ * kForm J₀ 1 * paraLat J₀ ϖ e Y = kForm J₀ (ϖ ^ e) := by
  have h1 : kForm J₀ (1 : O) = fromBlocks 0 (kE W O) (-(kE W O)ᵀ) (kJ₁ J₀) := by
    simp [kForm]
  have hEN : (corr J₀ Y)ᵀ * (kE W O)ᵀ = (kE W O)ᵀ := by rw [← transpose_mul, kE_mul_corr]
  calc (paraLat J₀ ϖ e Y)ᵀ * kForm J₀ 1 * paraLat J₀ ϖ e Y
      = (bdiag (corr J₀ Y))ᵀ * ((latMat ϖ e Y)ᵀ * fromBlocks 0 (kE W O) (-(kE W O)ᵀ) (kJ₁ J₀) *
          latMat ϖ e Y) * bdiag (corr J₀ Y) := by
        rw [paraLat, transpose_mul, h1]
        simp only [Matrix.mul_assoc]
    _ = kForm J₀ (ϖ ^ e) := by
        rw [latMat_gram, bdiag, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
          kForm, fromBlocks_inj]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · simp [Matrix.smul_mul, kE_mul_corr]
        · simp [transpose_smul, Matrix.mul_smul, hEN]
        · simpa using corr_gram hJ₀ hJt hJd Y

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_paraLat (J₀ : Matrix W W O) (e : ℕ) (Y : Matrix Unit (W ⊕ Unit) O) :
    (paraLat J₀ ϖ e Y).det = ϖ ^ e := by
  rw [paraLat, det_mul, det_latMat, det_bdiag, det_corr, mul_one, Fintype.card_unit, pow_one]

/-! ## The Klingen walk -/

/-- `ρ` on the paramodular lattice: the walk read in the adapted basis. -/
noncomputable def paraFun (J₀ : Matrix W W O)
    (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) {e : ℕ}
    {Y : Matrix Unit (W ⊕ Unit) O} (hY : Good ρ ϖ e Y) (g : G) :
    Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O :=
  bdiag (corrInv J₀ Y) * walkFun ρ hY g * bdiag (corr J₀ Y)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conj_paraFun (J₀ : Matrix W W O)
    (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) {e : ℕ}
    {Y : Matrix Unit (W ⊕ Unit) O} (hY : Good ρ ϖ e Y) (g : G) :
    ρ g * paraLat J₀ ϖ e Y = paraLat J₀ ϖ e Y * paraFun J₀ ρ hY g := by
  have h1 : bdiag (corr J₀ Y) * bdiag (corrInv J₀ Y) =
      (1 : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) := by
    rw [bdiag_mul_bdiag, corr_mul_corrInv, bdiag, fromBlocks_one]
  rw [paraLat, paraFun, ← Matrix.mul_assoc, conj_walkFun]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bdiag (corr J₀ Y)), h1, Matrix.one_mul]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem paraFun_blocks (J₀ : Matrix W W O)
    (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) {e : ℕ}
    {Y : Matrix Unit (W ⊕ Unit) O} (hY : Good ρ ϖ e Y) (g : G) :
    (paraFun J₀ ρ hY g).toBlocks₂₁ = ϖ ^ e • (corrInv J₀ Y * (ρ g).toBlocks₂₁) ∧
      (paraFun J₀ ρ hY g).toBlocks₁₁ = (walkFun ρ hY g).toBlocks₁₁ := by
  simp [paraFun, bdiag_conj, walkFun, Matrix.mul_smul]

/-- **The conclusion of Ribet's lemma for the Klingen parabolic** (`klingen_ribet`): there are
`e` and a lattice `P O^{2l}` with

* `det P = ϖᵉ` and `PᵀJP = kForm J₀ ϖᵉ`: the lattice is **paramodular of level `ϖᵉ`**, and `ρ` acts
  on it (`σ`) through the similitudes of that form, with the **same multiplier** `ν`;
* the reduction of `σ` still stabilises the line, with the same character on it, has `d̄ = 0`
  (the dual line is stable modulo the line) and `ᾱδ̄ = ν̄`, and has **no stable complement** to the
  line;
* for `e ≥ 1` the middle block does not reach the dual line (`c̄ = 0`), and the non-split class
  **decouples**: the extension of the middle block by the line is non-split, or the extension of
  the dual line by the line is non-split. -/
def KlingenRibet (ϖ : O) (J₀ : Matrix W W O)
    (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) (ν : G → Oˣ) : Prop :=
  ∃ (e : ℕ) (P : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O)
    (σ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O),
    P.det = ϖ ^ e ∧ Pᵀ * kForm J₀ 1 * P = kForm J₀ (ϖ ^ e) ∧
    (∀ g, ρ g * P = P * σ g) ∧
    (∀ g, (σ g)ᵀ * kForm J₀ (ϖ ^ e) * σ g = (ν g : O) • kForm J₀ (ϖ ^ e)) ∧
    (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
      (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
      ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      (σ g).toBlocks₁₁.map (residue O) * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
        residue O (ν g) • 1 ∧
      (1 ≤ e → ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0)) ∧
    ¬ ResSplit σ ∧
    (1 ≤ e →
      (¬ ∃ x : Matrix Unit W (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₁ + (σ g).toBlocks₁₁.map (residue O) * x -
          x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = 0) ∨
      (¬ ∃ z : Matrix Unit Unit (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₂ + (σ g).toBlocks₁₁.map (residue O) * z -
          z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ = 0))

/-- **Ribet's lemma for the Klingen parabolic.** Let `ρ : G → GSp(J)(O)` for the Klingen form
`J = kForm J₀ 1` (`J₀` alternating and unimodular, `ρᵀJρ = ν·J`), with reduction stabilising the
isotropic line `k·e₀` (`C̄ = 0`), and let `b • (0 E_{0j₀}; 0 0)` lie in the `O`-span of `ρ(G)` for
some `b ≠ 0`. Then `KlingenRibet ϖ J₀ ρ ν`: the walk of `block_ribet` for the line ends at a
**paramodular** lattice, with the same multiplier and a non-split reduction. No condition on `Y`
and no `2 ≠ 0` is needed, unlike the Siegel case. -/
theorem klingen_ribet (hϖ : Irreducible ϖ) {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det)
    (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * kForm J₀ 1 * ρ g = (ν g : O) • kForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (j₀ : W ⊕ Unit)
    (hspan : b • fromBlocks 0 (single () j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    KlingenRibet ϖ J₀ ρ ν := by
  obtain ⟨e, Y, -, hY, hns⟩ := exists_good_not_split hϖ ρ (Q := fun _ => True) trivial
    (fun e Y _ hY ⟨X, hX⟩ => ⟨_, trivial, good_succ hϖ ρ hc hY hX⟩) hb () j₀ hspan
  have hdet := det_paraLat (ϖ := ϖ) J₀ e Y
  have hP : (paraLat J₀ ϖ e Y).det ≠ 0 := by rw [hdet]; exact pow_ne_zero e hϖ.ne_zero
  have hgram := paraLat_gram (ϖ := ϖ) hJ₀ hJt hJd e Y
  set σ := conjHom ρ hP (paraFun J₀ ρ hY) (conj_paraFun J₀ ρ hY) with hσ
  have hsσ : ∀ g, (σ g)ᵀ * kForm J₀ (ϖ ^ e) * σ g = (ν g : O) • kForm J₀ (ϖ ^ e) := fun g => by
    rw [← hgram]
    exact similitude_of_conj (hsym g) (conj_paraFun J₀ ρ hY g)
  have hshape : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 ∧
      (σ g).toBlocks₁₁.map (residue O) * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ =
        residue O (ν g) • 1 ∧
      (1 ≤ e → ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0) := fun g =>
    para_shape hϖ hJ₀ (paraFun_blocks J₀ ρ hY g).1
      (by rw [Matrix.map_mul, hc g, Matrix.mul_zero]) (hsσ g)
  have hns' : ¬ ResSplit σ := fun hs =>
    hns (resSplit_of_bdiag_conj (corr_mul_corrInv J₀ Y) (walkFun ρ hY) hs)
  refine ⟨e, paraLat J₀ ϖ e Y, σ, hdet, hgram, conj_paraFun J₀ ρ hY, hsσ, fun g => ?_, hns',
    fun he => ?_⟩
  · obtain ⟨h21, h11⟩ := paraFun_blocks J₀ ρ hY g
    have hw := walkFun_blocks hϖ ρ hc hY g
    refine ⟨?_, ?_, hshape g⟩
    · change (paraFun J₀ ρ hY g).toBlocks₂₁.map (residue O) = 0
      obtain ⟨C₀, hC₀⟩ := exists_smul_of_map_eq_zero hϖ (hc g)
      rw [h21, hC₀, Matrix.mul_smul, smul_comm]
      exact map_smul_eq_zero hϖ _
    · change (paraFun J₀ ρ hY g).toBlocks₁₁.map (residue O) = _
      rw [h11, hw.2.1]
  · have hD : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
        ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 := fun g =>
      ⟨(hshape g).2.2 he, (hshape g).1⟩
    rw [← not_and_or, ← resSplit_iff_decouple σ hD]
    exact hns'

/-- **Ribet's lemma for the Klingen parabolic, `K[ρ(G)] = M₂ₗ(K)`** (`ρ ⊗ K` absolutely
irreducible): the conclusion of `klingen_ribet` holds with no span hypothesis. -/
theorem klingen_ribet_of_span_eq_top (hϖ : Irreducible ϖ) (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (hJd : ∀ i, J₀ i i = 0) (ρ : G →* Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O)
    (ν : G → Oˣ) (hsym : ∀ g, (ρ g)ᵀ * kForm J₀ 1 * ρ g = (ν g : O) • kForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    KlingenRibet ϖ J₀ ρ ν := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  exact klingen_ribet hϖ hJ₀ hJt hJd ρ ν hsym hc hb (Sum.inr ()) (hspan _)

/-! ## Witness: the Klingen congruence monoid -/

variable (O) in
/-- **The Klingen congruence monoid** `{M ∈ Sp(J)(O) : C̄ = 0}`: integral symplectic matrices whose
reduction stabilises the isotropic line. -/
def klingenMonoid (J₀ : Matrix W W O) :
    Submonoid (Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) where
  carrier := {M | Mᵀ * kForm J₀ 1 * M = kForm J₀ 1 ∧ M.toBlocks₂₁.map (residue O) = 0}
  one_mem' := ⟨by simp, by ext i j; simp [toBlocks₂₁]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_⟩
    · calc (M * N)ᵀ * kForm J₀ 1 * (M * N) = Nᵀ * (Mᵀ * kForm J₀ 1 * M) * N := by
            rw [transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = kForm J₀ 1 := by rw [hM.1, hN.1]
    · have e : (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
        conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N]
        rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
      rw [e, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hM.2, hN.2,
        Matrix.zero_mul, Matrix.mul_zero, add_zero]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The transvection `(1 E; 0 1)`, `e_∞ ↦ e_∞ + e₀`, is symplectic for every `J₀`. -/
theorem transvection_symplectic (J₀ : Matrix W W O) :
    (fromBlocks 1 (kE W O) 0 1 : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O)ᵀ *
      kForm J₀ 1 * fromBlocks 1 (kE W O) 0 1 = kForm J₀ 1 := by
  have := latMat_gram (ϖ := (1 : O)) (kE W O) (kJ₁ J₀) 0 (kE W O)
  simpa [latMat, kForm] using this

/-- **The Klingen congruence monoid satisfies every hypothesis** of `klingen_ribet`, with `ν = 1`
and `b = 1`: the transvection `(1 E; 0 1)` lies in it. -/
theorem klingenMonoid_hyps (J₀ : Matrix W W O) :
    (∀ g : klingenMonoid O J₀, ((klingenMonoid O J₀).subtype g)ᵀ * kForm J₀ 1 *
      (klingenMonoid O J₀).subtype g = ((1 : Oˣ) : O) • kForm J₀ 1) ∧
    (∀ g : klingenMonoid O J₀, ((klingenMonoid O J₀).subtype g).toBlocks₂₁.map (residue O) = 0) ∧
    (1 : O) • fromBlocks 0 (single () (Sum.inr ()) 1) 0 0 ∈
      Submodule.span O (Set.range (klingenMonoid O J₀).subtype) := by
  refine ⟨fun g => by simpa using g.2.1, fun g => g.2.2, ?_⟩
  have hmem : fromBlocks 1 (kE W O) 0 1 ∈ klingenMonoid O J₀ :=
    ⟨transvection_symplectic J₀, by simp⟩
  have h1 : fromBlocks 0 (single () (Sum.inr ()) (1 : O)) 0 0 =
      fromBlocks 1 (kE W O) 0 1 - (1 : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) := by
    rw [show (1 : Matrix (Unit ⊕ (W ⊕ Unit)) (Unit ⊕ (W ⊕ Unit)) O) = fromBlocks 1 0 0 1 from
      fromBlocks_one.symm, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, kE_eq_single]
    simp
  rw [one_smul, h1]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩)
    (Submodule.subset_span ⟨1, by simp⟩)

/-- **The Klingen witness.** For alternating unimodular `J₀`, the Klingen congruence monoid has a
paramodular lattice on which it acts symplectically with **non-split** reduction. -/
theorem klingen_ribet_witness (hϖ : Irreducible ϖ) {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det)
    (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0) :
    KlingenRibet ϖ J₀ (klingenMonoid O J₀).subtype fun _ => 1 := by
  obtain ⟨hsym, hc, hspan⟩ := klingenMonoid_hyps J₀
  exact klingen_ribet hϖ hJ₀ hJt hJd _ _ hsym hc one_ne_zero _ hspan

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **Genus two.** The middle form `J₀ = (0 1; −1 0)` of `GSp₄` is alternating and unimodular. -/
theorem genusTwo_J₀ :
    IsUnit (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) O).det ∧
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) O)ᵀ = -!![0, 1; -1, 0] ∧
      ∀ i, (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) O) i i = 0 := by
  refine ⟨by simp [det_fin_two], ?_, fun i => by fin_cases i <;> simp⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The Klingen witness in genus two**: the Klingen congruence monoid of `GSp₄` (basis
`e₀, e₁, e₂, e_∞`, `⟨e₀, e_∞⟩ = ⟨e₁, e₂⟩ = 1`) acts on a paramodular lattice of some level `ϖᵉ`
with non-split reduction. -/
theorem klingen_ribet_witness_genusTwo (hϖ : Irreducible ϖ) :
    KlingenRibet ϖ !![0, 1; -1, 0] (klingenMonoid O !![0, 1; -1, 0]).subtype fun _ => 1 :=
  klingen_ribet_witness hϖ genusTwo_J₀.1 genusTwo_J₀.2.1 genusTwo_J₀.2.2

end Klingen

end TauTrack.LatticeWalks.KlingenWalk
