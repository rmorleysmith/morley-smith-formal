module

public import TauTrack.LatticeWalks.IsotropicWalk

/-!
# Ribet's lemma for an isotropic plane in every residue characteristic

Lattice walks (`docs/LATTICE-WALKS.md` §9), after `LatticeWalks/IsotropicWalk.lean`. There the walk step averages two stable
complements and so needs `2 ≠ 0` in `k`. Here nothing is divided by `2`.

* `upperPart`, `upperPart_sub_transpose`: an alternating matrix is `U − Uᵀ` for its strictly upper
  part `U`, for any linear order on the index.
* `quad_alt`, `diag_quad_alt`, `inv_diag_of_alt`: `vᵀKv = 0` for alternating `K`, so `ξKξᵀ` is
  alternating, and the inverse of an alternating unimodular matrix is alternating.
* `ResSplitCo`: the reduction has a **coisotropic** stable complement `(ξ̄ ζ̄)` to the plane,
  `ζ̄ − ζ̄ᵀ = ϖ̄ᵉ ξ̄J̄₀⁻¹ξ̄ᵀ`. It implies `ResSplit` (`resSplit_of_resSplitCo`).
* `co_step`: a coisotropic residual complement lifts to a lattice of the same type one level
  deeper. The alternating defect of the lift is removed by its strictly upper part, not by `½`.
* `exists_good_not`: the stopping argument of `exists_good_not_split`, for any continuation
  predicate.
* `isotropic_ribet_co` (`IsotropicRibetCo`): **Ribet's lemma for the parabolic of an isotropic
  plane, in every residue characteristic.** The walk ends at a lattice of type
  `(1, …, 1, ϖᵉ, …, ϖᵉ)`, with the same multiplier, whose reduction has no coisotropic stable
  complement to the plane. For `e ≥ 1`, either the middle link is non-split or the corner link has
  no **symmetric** splitting.
* `isotropic_ribet_co_witness`, `isotropic_ribet_co_witness_genusThree`: the congruence monoid
  satisfies every hypothesis, with no condition on `2`.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.CoisoWalk

open TauTrack.LatticeWalks.RibetWalk (residue_eq_zero_of_dvd exists_not_pow_dvd)
open TauTrack.LatticeWalks.SiegelWalk
open TauTrack.LatticeWalks.KlingenWalk (similitude_of_conj)
open TauTrack.LatticeWalks.IsotropicWalk

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-! ## Alternating matrices without `½` -/

section Alt

variable {R : Type*} [CommRing R]

/-- The strictly upper part of a square matrix. -/
def upperPart [LinearOrder I] (A : Matrix I I R) : Matrix I I R :=
  of fun i j => if i < j then A i j else 0

omit [Fintype I] [DecidableEq I] in
/-- An alternating matrix is `U − Uᵀ` for its strictly upper part `U`. -/
theorem upperPart_sub_transpose [LinearOrder I] {A : Matrix I I R} (hA : Aᵀ = -A)
    (hd : ∀ i, A i i = 0) : upperPart A - (upperPart A)ᵀ = A := by
  ext i j
  have hji := congrFun (congrFun hA i) j
  simp only [transpose_apply, Matrix.neg_apply] at hji
  simp only [upperPart, Matrix.sub_apply, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp [hd]
  · simp [h, not_lt.mpr h.le, hji]

omit [Fintype I] [DecidableEq I] in
theorem upperPart_map [LinearOrder I] {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix I I R) : (upperPart A).map f = upperPart (A.map f) := by
  ext i j
  simp only [upperPart, map_apply, of_apply]
  split_ifs <;> simp

omit [Fintype I] [DecidableEq I] in
theorem upperPart_zero [LinearOrder I] : upperPart (0 : Matrix I I R) = 0 := by
  ext i j
  simp [upperPart]

omit [DecidableEq W] in
/-- **`vᵀKv = 0` for alternating `K`**, in every characteristic: the terms `(a, b)` and `(b, a)`
cancel and the diagonal terms vanish. -/
theorem quad_alt {K : Matrix W W R} (hKt : Kᵀ = -K) (hKd : ∀ i, K i i = 0) (v : W → R) :
    ∑ a, ∑ b, v a * K a b * v b = 0 := by
  have hprod : ∑ a, ∑ b, v a * K a b * v b = ∑ x : W × W, v x.1 * K x.1 x.2 * v x.2 := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl)
  · rintro ⟨a, b⟩ -
    have h := congrFun (congrFun hKt a) b
    simp only [transpose_apply, Matrix.neg_apply] at h
    simp only
    rw [h]
    ring
  · rintro ⟨a, b⟩ - hx hxx
    simp only [Prod.mk.injEq] at hxx
    rw [hxx.2] at hx
    exact hx (by rw [hKd, mul_zero, zero_mul])

omit [Fintype I] [DecidableEq I] [DecidableEq W] in
/-- `ξKξᵀ` has zero diagonal for alternating `K`. -/
theorem diag_quad_alt {K : Matrix W W R} (hKt : Kᵀ = -K) (hKd : ∀ i, K i i = 0)
    (ξ : Matrix I W R) (i : I) : (ξ * K * ξᵀ) i i = 0 := by
  have h := quad_alt hKt hKd (ξ i)
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h

/-- **The inverse of an alternating unimodular matrix is alternating**:
`(J⁻¹)ᵢᵢ = (J⁻¹JJ⁻¹)ᵢᵢ = −(J⁻¹J(J⁻¹)ᵀ)ᵢᵢ = 0`. -/
theorem inv_diag_of_alt {J₀ : Matrix W W R} (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀)
    (hJd : ∀ i, J₀ i i = 0) (i : W) : J₀⁻¹ i i = 0 := by
  have hK := inv_transpose_of_alt hJ₀ hJt
  calc J₀⁻¹ i i = (J₀⁻¹ * J₀ * J₀⁻¹) i i := by rw [nonsing_inv_mul _ hJ₀, Matrix.one_mul]
    _ = -((J₀⁻¹ * J₀ * (J₀⁻¹)ᵀ) i i) := by rw [hK, Matrix.mul_neg, Matrix.neg_apply, neg_neg]
    _ = 0 := by rw [diag_quad_alt hJt hJd, neg_zero]

end Alt

/-! ## Coisotropic splitting -/

/-- **Coisotropically split.** The reduction of `σ`, on a lattice of type `ϖᵉ`, has a stable
complement `graph (ξ̄ ζ̄)` to the plane with `ζ̄ − ζ̄ᵀ = ϖ̄ᵉ ξ̄J̄₀⁻¹ξ̄ᵀ`. These are the complements
along which the walk continues inside lattices of the same type (`co_step`). -/
def ResSplitCo (ϖ : O) (e : ℕ) (J₀ : Matrix W W O)
    (σ : G → Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) : Prop :=
  ∃ X : Matrix I (W ⊕ I) (ResidueField O),
    (∀ g, (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) * X -
      X * (σ g).toBlocks₂₂.map (residue O) = 0) ∧
    X.toCols₂ - X.toCols₂ᵀ -
      residue O (ϖ ^ e) • (X.toCols₁ * J₀⁻¹.map (residue O) * X.toCols₁ᵀ) = 0

omit [Monoid G] [DecidableEq I] in
theorem resSplit_of_resSplitCo {e : ℕ} {J₀ : Matrix W W O}
    {σ : G → Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O} (h : ResSplitCo ϖ e J₀ σ) : ResSplit σ :=
  let ⟨X, hX, _⟩ := h
  ⟨X, hX⟩

/-- **One step of the walk with no `½`.** A coisotropic stable complement `(ξ̄ ζ̄)` of the adapted
walk lifts to `(ξ ζ)` with `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` exactly: lift `ζ̄` to `N` and subtract the transpose
of the strictly upper part of the alternating defect `ϖᵉξJ₀⁻¹ξᵀ − (N − Nᵀ)`, which is `0` modulo
`ϖ`. -/
theorem co_step (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O} (hJ₀ : IsUnit J₀.det)
    (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix I (W ⊕ I) O}
    (hQ : coiso J₀ Y = 0) (hY : Good ρ ϖ e Y) (hs : ResSplitCo ϖ e J₀ (paraFun J₀ ρ hY)) :
    ∃ Y', coiso J₀ Y' = 0 ∧ Good ρ ϖ (e + 1) Y' := by
  obtain ⟨Xk, hXk, hco⟩ := hs
  have hKt := inv_transpose_of_alt hJ₀ hJt
  have hKd := inv_diag_of_alt hJ₀ hJt hJd
  set ξ := lift Xk.toCols₁ with hξ
  set N := lift Xk.toCols₂ with hN
  set q := ξ * J₀⁻¹ * ξᵀ with hq
  set A := ϖ ^ e • q - (N - Nᵀ) with hA
  have hqt : qᵀ = -q := by
    rw [hq, transpose_mul, transpose_mul, transpose_transpose, hKt, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have hAt : Aᵀ = -A := by
    rw [hA, transpose_sub, transpose_smul, hqt, transpose_sub, transpose_transpose, smul_neg]
    abel
  have hAd : ∀ i, A i i = 0 := fun i => by
    have hqd : q i i = 0 := by
      rw [hq]
      exact diag_quad_alt hKt hKd ξ i
    simp only [hA, Matrix.sub_apply, Matrix.smul_apply, transpose_apply, hqd, smul_zero,
      sub_self]
  have hNm : N.map (residue O) = Xk.toCols₂ := map_lift _
  have hqm : q.map (residue O) = Xk.toCols₁ * J₀⁻¹.map (residue O) * Xk.toCols₁ᵀ := by
    rw [hq, Matrix.map_mul, Matrix.map_mul, transpose_map, hξ, map_lift]
  have hAm : A.map (residue O) = 0 := by
    rw [hA, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
      Matrix.map_smul' _ _ _ (map_mul _), transpose_map, hqm, hNm, sub_eq_zero]
    exact (sub_eq_zero.mp hco).symm
  set ζ := N - (upperPart A)ᵀ with hζ
  have hU := upperPart_sub_transpose hAt hAd
  have hz : ζ - ζᵀ - ϖ ^ e • q = 0 := by
    rw [hζ, transpose_sub, transpose_transpose]
    rw [hA] at hU
    linear_combination (norm := module) hU
  have hζm : ζ.map (residue O) = Xk.toCols₂ := by
    rw [hζ, Matrix.map_sub _ (map_sub _), transpose_map, upperPart_map, hAm, upperPart_zero,
      transpose_zero, sub_zero, hNm]
  have hXmap : (fromCols ξ ζ).map (residue O) = Xk := by
    rw [fromCols_map, hξ, map_lift, hζm, fromCols_toCols]
  refine ⟨Y + ϖ ^ e • (fromCols ξ ζ * corrInv J₀ Y), ?_, good_succ_of hϖ ρ hc hY fun g => ?_⟩
  · rw [coiso_step hJ₀ hJt e Y ξ ζ, hQ, ← hq, hz, smul_zero, add_zero]
  · rw [sylvester_paraFun, Matrix.map_mul, map_sylvester, hXmap, hXk g, Matrix.zero_mul]

/-! ## The walk stops -/

section Stop

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **The walk stops**, for any continuation predicate `S`: if the walk continues (keeping `Q`)
whenever `S` holds, then some good `Y` with `Q Y` fails `S`. -/
theorem exists_good_not (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    {Q : Matrix n m O → Prop} (hQ : Q 0) {S : ∀ e Y, Good ρ ϖ e Y → Prop}
    (hstep : ∀ e Y, Q Y → ∀ hY : Good ρ ϖ e Y, S e Y hY → ∃ Y', Q Y' ∧ Good ρ ϖ (e + 1) Y')
    {b : O} (hb : b ≠ 0) (i₀ : n) (j₀ : m)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ e Y, Q Y ∧ ∃ hY : Good ρ ϖ e Y, ¬ S e Y hY := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ e, ∃ Y, Q Y ∧ Good ρ ϖ e Y := by
    intro e
    induction e with
    | zero => exact ⟨0, hQ, good_zero ρ 0⟩
    | succ e ih =>
      obtain ⟨Y, hQY, hY⟩ := ih
      exact hstep e Y hQY hY (hcon e Y hQY hY)
  obtain ⟨k, hk⟩ := exists_not_pow_dvd hϖ hb
  obtain ⟨Y, -, hY⟩ := hall k
  exact hk (pow_dvd_of_good ρ hY i₀ j₀ hspan)

end Stop

omit [Monoid G] [DecidableEq I] in
/-- **Decoupling, coisotropic form.** At depth `e ≥ 1` (`ϖ̄ᵉ = 0`), with `c̄ = 0` and `d̄ = 0`, a
solution `x` of the middle equation and a **symmetric** solution `z` of the corner equation give a
coisotropic stable complement. -/
theorem resSplitCo_of_decouple {e : ℕ} (ht : residue O (ϖ ^ e) = 0) {J₀ : Matrix W W O}
    (σ : G → Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (hD : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
      ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0)
    {x : Matrix I W (ResidueField O)}
    (hx : ∀ g, ((σ g).toBlocks₁₂.map (residue O)).toCols₁ + (σ g).toBlocks₁₁.map (residue O) * x -
      x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = 0)
    {z : Matrix I I (ResidueField O)} (hzs : zᵀ = z)
    (hz : ∀ g, ((σ g).toBlocks₁₂.map (residue O)).toCols₂ + (σ g).toBlocks₁₁.map (residue O) * z -
      z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ = 0) :
    ResSplitCo ϖ e J₀ σ := by
  refine ⟨fromCols x z, fun g => ?_, ?_⟩
  · have key : (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) * fromCols x z -
          fromCols x z * (σ g).toBlocks₂₂.map (residue O) =
        fromCols (((σ g).toBlocks₁₂.map (residue O)).toCols₁ +
            (σ g).toBlocks₁₁.map (residue O) * x -
              x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁)
          (((σ g).toBlocks₁₂.map (residue O)).toCols₂ +
            (σ g).toBlocks₁₁.map (residue O) * z -
              z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂) := by
      conv_lhs => rw [← fromCols_toCols ((σ g).toBlocks₁₂.map (residue O)),
        ← fromBlocks_toBlocks ((σ g).toBlocks₂₂.map (residue O)), (hD g).1, (hD g).2]
      rw [mul_fromCols, fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    rw [key, hx g, hz g, fromCols_zero]
  · simp [hzs, ht]

/-! ## Ribet's lemma for an isotropic plane, every residue characteristic -/

/-- **The conclusion of Ribet's lemma for an isotropic plane, in every residue characteristic**
(`isotropic_ribet_co`), at depth `e`: the lattice `P O^{2l}` has polarisation type
`(1, …, 1, ϖᵉ, …, ϖᵉ)`, `ρ` acts on it (`σ`) by similitudes with the same multiplier, the lower-left
block of `σ` is `ϖᵉ⁺¹`-divisible (so the reduction stabilises the plane, with the same action on
it), and there is **no coisotropic stable complement** to the plane. For `e ≥ 1`, the middle link
is non-split or the corner link has no symmetric splitting. -/
def IsotropicRibetCoAt (ϖ : O) (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ) (e : ℕ)
    (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) : Prop :=
    P.det = (ϖ ^ e) ^ Fintype.card I ∧ Pᵀ * iForm J₀ 1 * P = iForm J₀ (ϖ ^ e) ∧
    (∀ g, ρ g * P = P * σ g) ∧
    (∀ g, (σ g)ᵀ * iForm J₀ (ϖ ^ e) * σ g = (ν g : O) • iForm J₀ (ϖ ^ e)) ∧
    (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
      (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
      ∃ C' : Matrix (W ⊕ I) I O, (σ g).toBlocks₂₁ = ϖ ^ e • C' ∧ C'.map (residue O) = 0) ∧
    ¬ ResSplitCo ϖ e J₀ σ ∧
    (1 ≤ e →
      (¬ ∃ x : Matrix I W (ResidueField O), ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₁ + (σ g).toBlocks₁₁.map (residue O) * x -
          x * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₁ = 0) ∨
      (¬ ∃ z : Matrix I I (ResidueField O), zᵀ = z ∧ ∀ g,
        ((σ g).toBlocks₁₂.map (residue O)).toCols₂ + (σ g).toBlocks₁₁.map (residue O) * z -
          z * ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₂ = 0))

/-- `IsotropicRibetCoAt` for some depth `e`, lattice `P` and action `σ`. -/
def IsotropicRibetCo (ϖ : O) (J₀ : Matrix W W O)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ) : Prop :=
  ∃ (e : ℕ) (P : Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O)
    (σ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O), IsotropicRibetCoAt ϖ J₀ ρ ν e P σ

/-- **Ribet's lemma for the parabolic of an isotropic `r`-plane, every residue characteristic.**
The hypotheses of `isotropic_ribet` without `2 ≠ 0`, with `J₀` alternating (zero diagonal) and the
plane's index linearly ordered. The walk of `block_ribet` for the plane, kept coisotropic by
`co_step`, ends at a lattice of type `(1, …, 1, ϖᵉ, …, ϖᵉ)` with no coisotropic stable
complement. -/
theorem isotropic_ribet_co (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0)
    (ρ : G →* Matrix (I ⊕ (W ⊕ I)) (I ⊕ (W ⊕ I)) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * iForm J₀ 1 * ρ g = (ν g : O) • iForm J₀ 1)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : I)
    (j₀ : W ⊕ I)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    IsotropicRibetCo ϖ J₀ ρ ν := by
  obtain ⟨e, Y, hQ, hY, hns⟩ := exists_good_not hϖ ρ (Q := fun Y => coiso J₀ Y = 0)
    (S := fun e Y hY => ResSplitCo ϖ e J₀ (paraFun J₀ ρ hY)) (coiso_zero J₀)
    (fun e Y hQ hY hs => co_step hϖ hJ₀ hJt hJd ρ hc hQ hY hs) hb i₀ j₀ hspan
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
  refine ⟨e, paraLat J₀ ϖ e Y, σ, hdet, hgram, conj_paraFun J₀ ρ hY, hsσ, fun g => ?_, hns,
    fun he => ?_⟩
  · obtain ⟨h21, h11⟩ := paraFun_blocks J₀ ρ hY g
    have hw := walkFun_blocks hϖ ρ hc hY g
    refine ⟨?_, ?_, corrInv J₀ Y * (ρ g).toBlocks₂₁, h21, hC' g⟩
    · change (paraFun J₀ ρ hY g).toBlocks₂₁.map (residue O) = 0
      obtain ⟨C₀, hC₀⟩ := exists_smul_of_map_eq_zero hϖ (hc g)
      rw [h21, hC₀, Matrix.mul_smul, smul_comm]
      exact map_smul_eq_zero hϖ _
    · change (paraFun J₀ ρ hY g).toBlocks₁₁.map (residue O) = _
      rw [h11, hw.2.1]
  · have hD : ∀ g, ((σ g).toBlocks₂₂.map (residue O)).toBlocks₁₂ = 0 ∧
        ((σ g).toBlocks₂₂.map (residue O)).toBlocks₂₁ = 0 := fun g => by
      obtain ⟨hd, -, -, c₁, hc₀, -, -⟩ := hrel g
      refine ⟨?_, hd⟩
      change ((paraFun J₀ ρ hY g).toBlocks₂₂.toBlocks₁₂).map (residue O) = 0
      rw [hc₀, Matrix.map_smul' _ _ _ (map_mul _), ht he, zero_smul]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx⟩, ⟨z, hzs, hz⟩⟩ := hcon
    exact hns (resSplitCo_of_decouple (ht he) σ hD hx hzs hz)

/-- **The witness, every residue characteristic.** For alternating unimodular `J₀`, the congruence
monoid of an isotropic plane has a lattice of type `(1, …, 1, ϖᵉ, …, ϖᵉ)` on which it acts
symplectically with no coisotropic stable complement; `2` may be `0` in `k`. -/
theorem isotropic_ribet_co_witness (hϖ : Irreducible ϖ) [LinearOrder I] {J₀ : Matrix W W O}
    (hJ₀ : IsUnit J₀.det) (hJt : J₀ᵀ = -J₀) (hJd : ∀ i, J₀ i i = 0) (i₀ : I) :
    IsotropicRibetCo ϖ J₀ (isoMonoid O (I := I) J₀).subtype fun _ => 1 := by
  obtain ⟨hsym, hc, hspan⟩ := isoMonoid_hyps J₀ i₀
  exact isotropic_ribet_co hϖ hJ₀ hJt hJd _ _ hsym hc one_ne_zero i₀ _ hspan

/-- **Genus three, every residue characteristic** (`r = 2`, `J₀ = (0 1; −1 0)`): includes the
`2`-adic case, which `isotropic_ribet_witness_genusThree` excludes. -/
theorem isotropic_ribet_co_witness_genusThree (hϖ : Irreducible ϖ) :
    IsotropicRibetCo (I := Fin 2) ϖ !![0, 1; -1, 0]
      (isoMonoid O (I := Fin 2) !![0, 1; -1, 0]).subtype fun _ => 1 :=
  isotropic_ribet_co_witness hϖ KlingenWalk.genusTwo_J₀.1 KlingenWalk.genusTwo_J₀.2.1
    (fun i => by fin_cases i <;> rfl) 0

end TauTrack.LatticeWalks.CoisoWalk
