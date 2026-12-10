module

public import TauCeti.Analysis.Normed.Ring.InfiniteSum
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Even
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Eisenstein
public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.InformationTheory.Coding.Binary.TypeII

/-!
# Theta series of Construction A lattices as weight enumerators

Step G2 of the unpublished review of 2026-12-04 (§2.3): the factorisation behind `K12Theta` holds for every
code, and it gives the theta series of every binary Construction A lattice.

* `tsum_code_factor`: for any finite set of coordinates `ι`, any coordinate type `P` with a
  reduction `red : P → R`, and any set of words `C ⊆ R^ι`, a lattice sum over the `x` with
  `red ∘ x ∈ C` whose terms factor over the coordinates equals `Σ_{c ∈ C} Π_i (coset sum at cᵢ)`.
  `K12Theta.tsum_hexacode_factor` is the case `C = H₆` over `ℤ[ω]`.
* `thetaSeries_constructionA_eq_enum`: for a self-orthogonal binary code `C` of length `n`, the
  lattice `A(C) = {z/√2 : z ∈ ℤⁿ, z mod 2 ∈ C}` (Tau Ceti's `ConstructionA.integralLattice 2 C`,
  through its real model) has theta series `Σ_{c ∈ C} A^{n − wt c} B^{wt c}`: the weight enumerator
  of `C` at `A = θ₃(2τ) = Σ_{p even} q^{p²/2}` and `B = θ₂(2τ) = Σ_{p odd} q^{p²/2}`, `q = e^{πiτ}`.
* `tsum_signed_constructionA`: the same with the character `Π_{i ∈ T} (−1)^{zᵢ}` of the lattice
  gives the signed enumerator `Σ_c (Π_{i ∈ T} (−1)^{cᵢ}) A^{n − wt c} B^{wt c}`. Read through the
  Serre point (`Hub/SerrePoint.lean`), these are theta constants `θ[0, m″](τ ⊗ G)` for the
  characters that come from the coordinates; that reading is not formalised here.
* `hamming8`: the extended Hamming code `[8, 4, 4]` (as `RM(1, 3)`), Type II
  (`isTypeII_hamming8`, by `decide`); its lattice `e8Hamming` is even and unimodular, so it is `E₈`
  up to isometry.
* `thetaSeries_e8Hamming`, `E₄_eq_hamming8_enum`: `Θ = A⁸ + 14A⁴B⁴ + B⁸`, and so
  `E₄(τ) = θ₃(2τ)⁸ + 14 θ₃(2τ)⁴ θ₂(2τ)⁴ + θ₂(2τ)⁸`, through Tau Ceti's theorem that every even
  unimodular lattice of rank 8 has theta series `E₄`.

Classical: the theta series of a binary Construction A lattice is the weight enumerator at
`θ₃(2τ)`, `θ₂(2τ)` (Broué–Enguehard 1972; Conway–Sloane, *Sphere Packings, Lattices and Groups*,
Ch. 7, Thm 3), and `E₈` is Construction A of the extended Hamming code (Conway–Sloane, Ch. 7). Our
link reaching a classical result: `E₄` as the Hamming weight enumerator in Jacobi theta functions,
here a corollary of the general factorisation used for the Coxeter–Todd frame.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.CodeTheta

open Complex Module Matrix TauCeti TauCeti.IntegralLattice
open scoped Real UpperHalfPlane RealInnerProductSpace

/-! ## Factorising a lattice sum over a code -/

/-- **A lattice sum over the words whose reduction lies in a code, with terms that factor over the
coordinates, is a sum over the code of products of coset sums.** Any finite set of coordinates,
any coordinate type `P` with a reduction `red : P → R`, and any set of words `C ⊆ R^ι`. -/
theorem tsum_code_factor {ι P R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (red : P → R) (C : Finset (ι → R)) (f : ι → P → ℂ) (hf : ∀ i, Summable fun p => ‖f i p‖) :
    ∑' x : ι → P, (if (fun i => red (x i)) ∈ C then ∏ i, f i (x i) else 0) =
      ∑ c ∈ C, ∏ i, ∑' p, (if red p = c i then f i p else 0) := by
  have hg : ∀ (c : ι → R) i, Summable fun p => ‖if red p = c i then f i p else 0‖ :=
    fun c i => (hf i).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => TauCeti.prod_tsum_of_summable_norm (hg c),
    ← Summable.tsum_finsetSum fun c _ =>
      (TauCeti.summable_norm_prod_of_summable_norm (hg c)).of_norm]
  refine tsum_congr fun x => ?_
  simp_rw [Fintype.prod_ite_zero]
  have hx : ∀ c : ι → R, (∀ i, red (x i) = c i) ↔ (fun i => red (x i)) = c :=
    fun c => by rw [funext_iff]
  simp_rw [hx]
  rw [Finset.sum_ite_eq]

/-! ## The extended Hamming code `[8, 4, 4]` -/

/-- Generator (and parity-check) matrix of the extended Hamming code: the first-order Reed–Muller
code `RM(1, 3)`. -/
def hamH : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 1, 0, 0, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1]

/-- **The extended binary Hamming code** `H₈`, as the kernel of `hamH`. -/
def hamming8 : LinearCode (ZMod 2) (Fin 8) := LinearMap.ker (Matrix.mulVecLin hamH)

theorem mem_hamming8 {x : Fin 8 → ZMod 2} : x ∈ hamming8 ↔ hamH *ᵥ x = 0 := LinearMap.mem_ker

instance : DecidablePred (· ∈ hamming8) := fun _ => decidable_of_iff _ mem_hamming8.symm

theorem hamH_mulVec_row : ∀ i, hamH *ᵥ hamH i = 0 := by decide

theorem exists_combination_of_mulVec_eq_zero :
    ∀ x : Fin 8 → ZMod 2, hamH *ᵥ x = 0 → ∃ a : Fin 4 → ZMod 2, ∑ i, a i • hamH i = x := by
  decide +kernel

/-- `H₈` is spanned by the rows of `hamH`. -/
theorem hamming8_eq_span : hamming8 = Submodule.span (ZMod 2) (Set.range hamH) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨a, ha⟩ := exists_combination_of_mulVec_eq_zero x (mem_hamming8.1 hx)
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, ha⟩
  · rintro _ ⟨i, rfl⟩
    exact mem_hamming8.2 (hamH_mulVec_row i)

/-- `H₈` is self-dual. -/
theorem isSelfDual_hamming8 : hamming8.IsSelfDual := by
  rw [Submodule.isSelfDual_iff]
  ext y
  conv_rhs => rw [hamming8_eq_span]
  rw [Submodule.mem_euclideanDual_span, mem_hamming8]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact congrFun h i
  · intro h
    funext i
    exact h ⟨i, rfl⟩

theorem hammingNorm_hamming8 :
    ∀ x : Fin 8 → ZMod 2, hamH *ᵥ x = 0 → 4 ∣ hammingNorm x := by decide +kernel

/-- **`H₈` is a Type II code**: doubly even and self-dual. -/
theorem isTypeII_hamming8 : BinaryCode.IsTypeII hamming8 :=
  BinaryCode.IsDoublyEven.isTypeII
    (BinaryCode.isDoublyEven_iff.mpr fun x hx => hammingNorm_hamming8 x (mem_hamming8.1 hx))
    isSelfDual_hamming8

/-! ## Theta series of binary Construction A -/

section ConstructionA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coset theta sums `Σ_{p ≡ a (2)} q^{p²/2}`, `q = e^{πiτ}`. At `a = 0` this is `θ₃(2τ)`, at
`a = 1` it is `θ₂(2τ)`. -/
noncomputable def cosetTheta (a : ZMod 2) (τ : ℂ) : ℂ :=
  ∑' p : ℤ, if (p : ZMod 2) = a then cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ) else 0

theorem summable_norm_halfTerm (τ : ℍ) :
    Summable fun p : ℤ => ‖cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ)‖ := by
  have h := (summable_jacobiTheta₂_term_iff 0 ((τ : ℂ) / 2)).2 (by
    rw [Complex.div_ofNat_im]; exact div_pos τ.2 (by norm_num))
  refine (summable_norm_iff.2 h).congr fun p => ?_
  rw [jacobiTheta₂_term]
  congr 2
  ring

/-- The rational Construction A lattice of a self-orthogonal binary code. -/
local notation "LA" C:max hC:max => ConstructionA.integralLattice 2 C hC

theorem mem_LA {C : AddSubgroup (ι → ZMod 2)}
    {hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual}
    {x : ι → ℚ} :
    x ∈ (LA C hC).carrier ↔ ∃ z : ι → ℤ, (fun i => (z i : ZMod 2)) ∈ C ∧ (fun i => (z i : ℚ)) = x := by
  rw [ConstructionA.integralLattice_carrier, ConstructionA.mem_lattice]

/-- The vectors of binary Construction A are the integer vectors reducing into the code. -/
noncomputable def intEquiv (C : AddSubgroup (ι → ZMod 2))
    (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual) :
    {z : ι → ℤ // (fun i => (z i : ZMod 2)) ∈ C} ≃ LA C hC where
  toFun z := ⟨fun i => (z.1 i : ℚ), mem_LA.2 ⟨z.1, z.2, rfl⟩⟩
  invFun x := ⟨(mem_LA.1 x.2).choose, (mem_LA.1 x.2).choose_spec.1⟩
  left_inv z := Subtype.ext <| funext fun i => Int.cast_injective
    (congrFun (mem_LA.1 (mem_LA.2 ⟨z.1, z.2, rfl⟩ : (fun i => (z.1 i : ℚ)) ∈ (LA C hC).carrier)).choose_spec.2 i)
  right_inv x := Subtype.ext (mem_LA.1 x.2).choose_spec.2

/-- **The theta series of binary Construction A is a sum over the code of products of coset
theta sums.** `S` is any finset listing the code. -/
theorem thetaSeries_constructionA (C : AddSubgroup (ι → ZMod 2))
    (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)
    (S : Finset (ι → ZMod 2)) (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    ZLattice.thetaSeries ((LA C hC).realModel (ConstructionA.isPosDef_integralLattice 2 C hC)) τ =
      ∑ c ∈ S, ∏ i, cosetTheta (c i) τ := by
  set L := LA C hC
  set hM := ConstructionA.isPosDef_integralLattice 2 C hC
  rw [ZLattice.thetaSeries_apply, ← (L.realModelCarrierEquiv hM).toEquiv.tsum_eq,
    ← (intEquiv C hC).tsum_eq]
  have hterm : ∀ z : {z : ι → ℤ // (fun i => (z i : ZMod 2)) ∈ C},
      cexp (π * I * ((‖(((L.realModelCarrierEquiv hM).toEquiv (intEquiv C hC z)) :
        L.RealModelSpace hM)‖ ^ 2 : ℝ) : ℂ) * τ) =
      ∏ i, cexp (π * I * (((z.1 i : ℤ) : ℂ) ^ 2 / 2) * τ) := fun z => by
    rw [← Complex.exp_sum]
    congr 1
    rw [LinearEquiv.coe_toEquiv, coe_realModelCarrierEquiv, ← real_inner_self_eq_norm_sq,
      inner_realModelMap]
    have h1 : L.form (intEquiv C hC z : ι → ℚ) (intEquiv C hC z : ι → ℚ) =
        ((∑ i, z.1 i ^ 2 : ℤ) : ℚ) / 2 := by
      rw [← IntegralLattice.norm_apply]
      exact ConstructionA.integralLattice_norm_intCast 2 C hC z.1
    rw [h1]
    push_cast
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  refine (tsum_subtype {z : ι → ℤ | (fun i => (z i : ZMod 2)) ∈ C}
    (fun z : ι → ℤ => ∏ i, cexp (π * I * (((z i : ℤ) : ℂ) ^ 2 / 2) * τ))).trans ?_
  have hind : ∀ z : ι → ℤ, Set.indicator {z : ι → ℤ | (fun i => (z i : ZMod 2)) ∈ C}
      (fun z : ι → ℤ => ∏ i, cexp (π * I * (((z i : ℤ) : ℂ) ^ 2 / 2) * τ)) z =
      if (fun i => ((z i : ℤ) : ZMod 2)) ∈ S then
        ∏ i, cexp (π * I * (((z i : ℤ) : ℂ) ^ 2 / 2) * τ) else 0 := fun z => by
    classical
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, hS]
  simp_rw [hind]
  exact tsum_code_factor (fun p : ℤ => (p : ZMod 2)) S
    (fun _ p => cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ)) fun _ => summable_norm_halfTerm τ

/-- A product of coset sums over a word is `A^{n − wt c} B^{wt c}`. -/
theorem prod_cosetTheta (c : ι → ZMod 2) (τ : ℂ) :
    ∏ i, cosetTheta (c i) τ =
      cosetTheta 0 τ ^ (Fintype.card ι - hammingNorm c) * cosetTheta 1 τ ^ hammingNorm c := by
  have hc : ∀ i, cosetTheta (c i) τ = if c i = 0 then cosetTheta 0 τ else cosetTheta 1 τ := by
    intro i
    split_ifs with h
    · rw [h]
    · have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      rw [key _ h]
  simp_rw [hc]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : ι => c i = 0)
  have h2 : hammingNorm c = (Finset.univ.filter fun i => ¬ c i = 0).card := rfl
  rw [Finset.card_univ] at h1
  rw [h2]
  congr 2
  omega

/-- **The theta series of binary Construction A is the weight enumerator of the code**, evaluated
at the coset theta sums: `Θ = Σ_{c ∈ C} A^{n − wt c} B^{wt c}`. -/
theorem thetaSeries_constructionA_eq_enum (C : AddSubgroup (ι → ZMod 2))
    (hC : AddSubgroup.toZModSubmodule 2 C ≤ (AddSubgroup.toZModSubmodule 2 C).euclideanDual)
    (S : Finset (ι → ZMod 2)) (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    ZLattice.thetaSeries ((LA C hC).realModel (ConstructionA.isPosDef_integralLattice 2 C hC)) τ =
      ∑ c ∈ S, cosetTheta 0 τ ^ (Fintype.card ι - hammingNorm c) *
        cosetTheta 1 τ ^ hammingNorm c := by
  rw [thetaSeries_constructionA C hC S hS]
  exact Finset.sum_congr rfl fun c _ => prod_cosetTheta c τ

/-- The sign `(−1)^p` read from the parity of `p`. -/
theorem neg_one_zpow_eq_ite (p : ℤ) :
    (-1 : ℂ) ^ p = if (p : ZMod 2) = 0 then 1 else -1 := by
  rcases Int.even_or_odd p with h | h
  · have h0 : (p : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).2 (even_iff_two_dvd.1 h)
    simp [h.neg_one_zpow, h0]
  · have h0 : (p : ZMod 2) ≠ 0 := fun h2 => (Int.not_even_iff_odd.2 h)
      (even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd p 2).1 h2))
    simp [h.neg_one_zpow, h0]

/-- The sign of a bit. -/
def bitSgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

/-- **Signed theta sums of binary Construction A are signed weight enumerators.** For a set `T`
of coordinates, the character `z ↦ Π_{i ∈ T} (−1)^{zᵢ}` of the lattice gives
`Σ_{c ∈ C} (Π_{i ∈ T} (−1)^{cᵢ}) A^{n − wt c} B^{wt c}`. At `T = ∅` this is the theta series. -/
theorem tsum_signed_constructionA (S : Finset (ι → ZMod 2)) (T : Finset ι) (τ : ℍ) :
    ∑' z : ι → ℤ, (if (fun i => ((z i : ℤ) : ZMod 2)) ∈ S then
        (∏ i ∈ T, (-1 : ℂ) ^ z i) * cexp (π * I * (∑ i, ((z i : ℤ) : ℂ) ^ 2 / 2) * τ) else 0) =
      ∑ c ∈ S, (∏ i ∈ T, bitSgn (c i)) *
        (cosetTheta 0 τ ^ (Fintype.card ι - hammingNorm c) * cosetTheta 1 τ ^ hammingNorm c) := by
  let f : ι → ℤ → ℂ := fun i p =>
    (if i ∈ T then (-1 : ℂ) ^ p else 1) * cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ)
  have hf : ∀ i, Summable fun p => ‖f i p‖ := fun i => (summable_norm_halfTerm τ).congr fun p => by
    simp only [f, norm_mul]
    split_ifs
    · rw [norm_zpow, _root_.norm_neg, norm_one, _root_.one_zpow, one_mul]
    · rw [norm_one, one_mul]
  have hterm : ∀ z : ι → ℤ, (∏ i ∈ T, (-1 : ℂ) ^ z i) *
      cexp (π * I * (∑ i, ((z i : ℤ) : ℂ) ^ 2 / 2) * τ) = ∏ i, f i (z i) := fun z => by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    congr 1
    rw [← Complex.exp_sum]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  rw [tsum_code_factor (fun p : ℤ => (p : ZMod 2)) S f hf]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcoset : ∀ i, ∑' p : ℤ, (if (p : ZMod 2) = c i then f i p else 0) =
      (if i ∈ T then bitSgn (c i) else 1) * cosetTheta (c i) τ := fun i => by
    rw [cosetTheta, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    simp only [f]
    split_ifs with h1 h2 <;> simp_all [neg_one_zpow_eq_ite, bitSgn]
  simp_rw [hcoset]
  rw [Finset.prod_mul_distrib, prod_cosetTheta, Finset.prod_ite_mem, Finset.univ_inter]

end ConstructionA

/-! ## `E₈` from the Hamming code -/

/-- The codewords of `H₈`. -/
def hamming8Words : Finset (Fin 8 → ZMod 2) := Finset.univ.filter (· ∈ hamming8)

theorem mem_hamming8Words (c : Fin 8 → ZMod 2) : c ∈ hamming8Words ↔ c ∈ hamming8.toAddSubgroup := by
  simp [hamming8Words]

theorem isSelfOrthogonal_hamming8 :
    AddSubgroup.toZModSubmodule 2 hamming8.toAddSubgroup ≤
      (AddSubgroup.toZModSubmodule 2 hamming8.toAddSubgroup).euclideanDual :=
  (ConstructionA.toZModSubmodule_toAddSubgroup_le_euclideanDual_iff 2 hamming8).mpr
    isSelfDual_hamming8.isSelfOrthogonal

/-- The weight distribution of `H₈`: one word of weight 0, fourteen of weight 4, one of weight 8. -/
theorem hamming8_enum (A B : ℂ) :
    ∑ c ∈ hamming8Words, A ^ (Fintype.card (Fin 8) - hammingNorm c) * B ^ hammingNorm c =
      A ^ 8 + 14 * A ^ 4 * B ^ 4 + B ^ 8 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := hamming8Words) (t := Finset.range 9)
    (g := hammingNorm) fun c _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
      simpa using hammingNorm_le_card_fintype (x := c)))]
  have hfib : ∀ k ∈ Finset.range 9,
      ∑ c ∈ hamming8Words with hammingNorm c = k,
        A ^ (Fintype.card (Fin 8) - hammingNorm c) * B ^ hammingNorm c =
      ((hamming8Words.filter fun c => hammingNorm c = k).card : ℂ) * (A ^ (8 - k) * B ^ k) := by
    intro k _
    rw [Finset.sum_congr rfl fun c hc => by
      rw [(Finset.mem_filter.1 hc).2, Fintype.card_fin], Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    show (hamming8Words.filter fun c => hammingNorm c = 0).card = 1 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 1).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 2).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 3).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 4).card = 14 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 5).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 6).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 7).card = 0 from by decide,
    show (hamming8Words.filter fun c => hammingNorm c = 8).card = 1 from by decide]
  push_cast
  ring

/-- The Construction A lattice of `H₈`. -/
noncomputable abbrev e8Hamming : IntegralLattice (Fin 8 → ℚ) :=
  ConstructionA.integralLattice 2 hamming8.toAddSubgroup isSelfOrthogonal_hamming8

theorem isPosDef_e8Hamming : e8Hamming.IsPosDef :=
  ConstructionA.isPosDef_integralLattice 2 _ _

/-- **Construction A of the Hamming code has theta series `A⁸ + 14A⁴B⁴ + B⁸`**, with
`A = Σ_{p even} q^{p²/2}` and `B = Σ_{p odd} q^{p²/2}`. -/
theorem thetaSeries_e8Hamming (τ : ℍ) :
    ZLattice.thetaSeries (e8Hamming.realModel isPosDef_e8Hamming) τ =
      cosetTheta 0 τ ^ 8 + 14 * cosetTheta 0 τ ^ 4 * cosetTheta 1 τ ^ 4 + cosetTheta 1 τ ^ 8 := by
  rw [thetaSeries_constructionA_eq_enum _ _ hamming8Words mem_hamming8Words, hamming8_enum]

/-- `H₈` gives an even unimodular lattice: it is `E₈`. -/
theorem isEven_isUnimodular_e8Hamming : e8Hamming.IsEven ∧ e8Hamming.IsUnimodular :=
  (ConstructionA.isEven_and_isUnimodular_integralLattice_two_iff_isTypeII hamming8
    isSelfDual_hamming8.isSelfOrthogonal).2 isTypeII_hamming8

/-- **`E₄` is the weight enumerator of the Hamming code in theta functions**:
`E₄(τ) = A⁸ + 14A⁴B⁴ + B⁸` with `A = θ₃(2τ) = Σ_{p even} q^{p²/2}`, `B = θ₂(2τ) = Σ_{p odd} q^{p²/2}`,
`q = e^{πiτ}`. -/
theorem E₄_eq_hamming8_enum (τ : ℍ) :
    ModularForm.E₄ τ =
      cosetTheta 0 τ ^ 8 + 14 * cosetTheta 0 τ ^ 4 * cosetTheta 1 τ ^ 4 + cosetTheta 1 τ ^ 8 := by
  rw [← thetaSeries_e8Hamming]
  have h := ZLattice.IsEven.thetaSeries_eq_E₄
    ((e8Hamming.isEven_realModel_iff isPosDef_e8Hamming).2 isEven_isUnimodular_e8Hamming.1)
    ((e8Hamming.isUnimodular_realModel_iff isPosDef_e8Hamming).2 isEven_isUnimodular_e8Hamming.2)
    (by simp [RealModelSpace.finrank_eq, finrank_carrier])
  exact (congrFun h τ).symm

end TauTrack.Hub.CodeTheta
