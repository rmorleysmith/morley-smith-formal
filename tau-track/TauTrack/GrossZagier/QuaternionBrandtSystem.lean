module

public import TauTrack.CauchyDirichlet.Brandt
public import TauTrack.CauchyDirichlet.OperatorBell
public import TauTrack.GrossZagier.Brandt11
public import TauTrack.GrossZagier.Orders11
public import TauTrack.GrossZagier.GrossPoints11
public import TauTrack.GrossZagier.TunnellQuaternions
public import TauTrack.GrossZagier.Brandt37
public import TauTrack.GrossZagier.Orders37
public import TauTrack.GrossZagier.GrossPoints37
public import TauTrack.GrossZagier.GrossProjections
public import Mathlib.Tactic

/-!
# Genuine Quaternion-Order Brandt Systems, Conjugate Ternary Theta Equality, and Operator Bell Series

This module discharges the two open structural caveats noted in `TauTrack/CauchyDirichlet/Brandt.lean`
(lines 26–36) and upgrades the theta-series Brandt matrices at levels `11`, `32`, and `37` to full
`ℕ`-indexed integer `CauchyDirichlet.BrandtSystem` instances satisfying the operator Bell identity of
`TauTrack/CauchyDirichlet/OperatorBell.lean`:

1. **Genuine quaternion-order and bimodule Gram realizations (`N = 11, 32, 37`)**:
   - At level `11` (`B₁₁ = (-1, -11)`): explicit norm-isometric `ℤ`-linear equivalences between
     `gram1.lattice, gram2.lattice, gram12.lattice` and the maximal orders `O₁, O₂` and connecting
     `(O₁, O₂)`-ideal `I₁₂ ⊂ B₁₁` of reduced norm `2`, with exact left/right order characterizations
     and unit counts `#O₁ˣ = 4`, `#O₂ˣ = 6`.
   - At level `32` (`B₂ = (-1, -1)`): explicit norm-isometric `ℤ`-linear equivalences between
     `gramR1.lattice, gramR2.lattice, gramI12.lattice` and the Pizer orders `R₁, R₂` and connecting
     `(R₂, R₁)`-ideal `I₁₂ ⊂ B₂` (`#R₁ˣ = 6`, `#R₂ˣ = 2`).
   - At level `37` (`B₃₇ = (-2, -37)`): the `ℚ`-algebra involution `j37Conj` (`q ↦ j q j⁻¹`) of
     `B₃₇`, the conjugate third maximal order `R₃ = j R₂ j⁻¹`, the connecting bimodules
     `I₁₂, I₁₃, I₂₃ ⊂ B₃₇`, exact right-order/transporter characterizations, unit counts
     `#R₁ˣ = #R₂ˣ = #R₃ˣ = 2`, and norm-isometric `ℤ`-linear equivalences with
     `gramA.lattice, gramB.lattice, gramC.lattice, gramD.lattice`.

2. **Integer `CauchyDirichlet.BrandtSystem` for all `m : ℕ` at levels `11`, `32`, and `37`**:
   - Free left/right unit-group actions on nonzero quaternion norm shells prove exact divisibility of
     every nonzero representation number by `#O_Rˣ = 2 wⱼ` (`4, 6, 12` at level `11`; `6, 6, 2` at
     level `32`; `2` at level `37`).
   - `brandtTheta11 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ` (`w = ![2, 3]`, `mass = 5/6`),
     `brandtTheta32 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ` (`w = ![3, 1]`, `mass = 4/3`), and
     `brandtTheta37 : CauchyDirichlet.BrandtSystem (Fin 3) ℕ` (`w = ![1, 1, 1]`, `mass = 3`), with
     agreement at `m = 2, 3` with `CauchyDirichlet.BrandtSystem.brandt11` and `brandt37`, full
     bimodule shell interpretations, and common Eisenstein/cusp eigenbases matching `eta11Form`,
     `eta32FormGamma0`, `cusp37a`, and `cusp37b`.

3. **Unconditional conjugate ternary theta equality at level `37`**:
   - Intrinsic Gross trace-zero lattices `grossTraceZero37 (i : Fin 3)` (`{z ∈ ℤ + 2 Oᵢ | z.re = 0}`),
     matching Gross's ternary forms `SA` (`i = 0`) and `SC` (`i = 1, 2`).
   - The inner automorphism `j37Conj` restricts to a norm-preserving `ℤ`-linear equivalence
     `grossTraceZero37 1 ≃ₗ[ℤ] grossTraceZero37 2` and induces `embSet basisR2 D ≃ embSet basisR3 D`
     for every discriminant `D : ℤ`.
   - Consequently `grossTernaryTheta37 1 = grossTernaryTheta37 2` (and likewise for the upper
     half-plane theta functions), and `CauchyDirichlet.BrandtSystem.brandt37a1_ternary_vanishes`
     applies unconditionally with zero hypotheses to prove vanishing of `37a1`'s weight-`3/2` Gross
     ternary theta combination.

4. **Operator Bell series & multiplicativity (`OperatorBell.brandtBell_mul`)**:
   - Spectral projector decompositions of `5 • brandtTheta11.B m`, `4 • brandtTheta32.B m`, and
     `6 • brandtTheta37.B m` yield coprime multiplicativity `B (m * n) = B m * B n`, prime-power
     Hecke recursion `B p * B (p ^ (e + 1)) = B (p ^ (e + 2)) + (p : ℤ) • B (p ^ e)` for every good
     prime `p ∤ N`, `B (p ^ e) = CauchyDirichlet.BrandtSystem.powB (B p) p e`, and the operator Bell
     series identity `(1 - C (B p) * X + C ((p : ℤ) • 1) * X ^ 2) * bellOf (fun e ↦ B (p ^ e)) = 1`.
-/

@[expose] public section

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries Finset
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier.QuaternionBrandtSystem

open TauTrack.CauchyDirichlet TauTrack.GrossZagier TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols TauCeti.IntegralLattice
open TauCeti.EisensteinSeries

/-! ## Section 0: Uniform lattice–quaternion norm-isometries and free unit-group actions -/

section LatticeQuaternionBridge

/-- Upgrade any additive equivalence between `ℤ`-modules to a `ℤ`-linear equivalence. -/
def addEquivToIntLinearEquiv {A B : Type*} [AddCommGroup A] [instA : Module ℤ A]
    [AddCommGroup B] [instB : Module ℤ B] (e : A ≃+ B) : A ≃ₗ[ℤ] B where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := map_add e
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have hzA := sub_smul (1 : ℤ) (1 : ℤ) x
    rw [sub_self, sub_self] at hzA
    have hzB := sub_smul (1 : ℤ) (1 : ℤ) (e x)
    rw [sub_self, sub_self] at hzB
    have hoA := @one_smul ℤ A _ instA.toMulAction x
    have hoB := @one_smul ℤ B _ instB.toMulAction (e x)
    induction n using Int.induction_on with
    | zero => rw [hzA, map_zero, hzB]
    | succ k ih => rw [add_smul, hoA, map_add, ih, add_smul, hoB]
    | pred k ih => rw [sub_smul, hoA, map_sub, ih, sub_smul, hoB]

/-- Coordinate `ℤ`-linear equivalence `(Fin 4 → ℤ) ≃ₗ[ℤ] M` for a quaternion lattice `M` generated by
an injective `ℤ`-basis `b`. -/
noncomputable def coordQuatLinearEquiv {c₁ c₃ : ℚ}
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b)) :
    (Fin 4 → ℤ) ≃ₗ[ℤ] M :=
  addEquivToIntLinearEquiv <|
    AddEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨ofCoord b x, by rw [← SetLike.mem_coe, hM]; exact ⟨x, rfl⟩⟩
         map_zero' := Subtype.ext (ofCoord_zero b)
         map_add' := fun x y ↦ Subtype.ext (ofCoord_add b x y) } : (Fin 4 → ℤ) →+ M)
      ⟨fun _ _ h ↦ hb (congrArg Subtype.val h),
       fun ⟨q, hq⟩ ↦ by
         have hq' : q ∈ Set.range (ofCoord b) := by rwa [← hM]
         obtain ⟨x, rfl⟩ := hq'
         exact ⟨x, rfl⟩⟩

theorem coe_coordQuatLinearEquiv_apply {c₁ c₃ : ℚ}
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b)) (x : Fin 4 → ℤ) :
    ((coordQuatLinearEquiv b hb M hM x : M) : ℍ[ℚ, c₁, 0, c₃]) = ofCoord b x :=
  rfl

/-- Explicit `ℤ`-linear equivalence between a Gram-matrix `IntegralLattice (Fin 4 → ℚ)` and a
quaternion lattice `M ⊂ ℍ[ℚ, c₁, 0, c₃]`. -/
noncomputable def gramLatticeQuatEquiv {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b)) :
    ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm ≃ₗ[ℤ] M :=
  (ofGramMatrixBasisFunEquiv G hsymm).symm.trans (coordQuatLinearEquiv b hb M hM)

theorem norm_gramLatticeQuatEquiv {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (scale : ℚ)
    (hscale : ∀ x : Fin 4 → ℤ, scale * nrd (ofCoord b x) = (qf G (x 0) (x 1) (x 2) (x 3) : ℚ))
    (v : ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm) :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm).norm (v : Fin 4 → ℚ) =
      scale * nrd ((gramLatticeQuatEquiv G hsymm b hb M hM v : M) : ℍ[ℚ, c₁, 0, c₃]) := by
  set x : Fin 4 → ℤ := (ofGramMatrixBasisFunEquiv G hsymm).symm v with hx
  have hv : v = ofGramMatrixBasisFunEquiv G hsymm x := by
    rw [hx, LinearEquiv.apply_symm_apply]
  have hcoe : (v : Fin 4 → ℚ) = fun j ↦ (x j : ℚ) := by
    rw [hv]
    exact coe_ofGramMatrixBasisFunEquiv_apply G hsymm x
  have heq : ((gramLatticeQuatEquiv G hsymm b hb M hM v : M) : ℍ[ℚ, c₁, 0, c₃]) = ofCoord b x :=
    rfl
  rw [heq, hscale x, norm_apply, hcoe, form_ofGramMatrix_basisFun_apply]
  simp [Fin.sum_univ_four, qf]
  ring

theorem representationNumber_eq_ncard_quatShell {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (scale : ℚ)
    (hscale : ∀ x : Fin 4 → ℤ, scale * nrd (ofCoord b x) = (qf G (x 0) (x 1) (x 2) (x 3) : ℚ))
    (n : ℚ) :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm).representationNumber n =
      {q : M | scale * nrd (q : ℍ[ℚ, c₁, 0, c₃]) = n}.ncard := by
  let L := ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm
  let e := gramLatticeQuatEquiv G hsymm b hb M hM
  rw [representationNumber_def]
  have himg : (e : L → M) '' L.vectorsOfNorm n =
      {q : M | scale * nrd (q : ℍ[ℚ, c₁, 0, c₃]) = n} := by
    ext q
    simp only [Set.mem_image, mem_vectorsOfNorm, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [← norm_gramLatticeQuatEquiv G hsymm b hb M hM scale hscale v]
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rw [norm_gramLatticeQuatEquiv G hsymm b hb M hM scale hscale (e.symm q),
        e.apply_symm_apply q, hq]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

theorem norm_gramLatticeQuatEquiv_one {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hscale : ∀ x : Fin 4 → ℤ, nrd (ofCoord b x) = (qf G (x 0) (x 1) (x 2) (x 3) : ℚ))
    (v : ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm) :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm).norm (v : Fin 4 → ℚ) =
      nrd ((gramLatticeQuatEquiv G hsymm b hb M hM v : M) : ℍ[ℚ, c₁, 0, c₃]) := by
  have h := norm_gramLatticeQuatEquiv G hsymm b hb M hM 1
    (fun x ↦ by rw [one_mul]; exact hscale x) v
  rwa [one_mul] at h

theorem representationNumber_eq_ncard_nrd_one {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hscale : ∀ x : Fin 4 → ℤ, nrd (ofCoord b x) = (qf G (x 0) (x 1) (x 2) (x 3) : ℚ))
    (n : ℚ) :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm).representationNumber n =
      {q : M | nrd (q : ℍ[ℚ, c₁, 0, c₃]) = n}.ncard := by
  rw [representationNumber_eq_ncard_quatShell G hsymm b hb M hM 1
    (fun x ↦ by rw [one_mul]; exact hscale x) n]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, one_mul]

theorem representationNumber_two_mul_eq_ncard_nrd {c₁ c₃ : ℚ}
    (G : Matrix (Fin 4) (Fin 4) ℤ) (hsymm : G.IsSymm)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : Function.Injective (ofCoord b))
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hM : (M : Set ℍ[ℚ, c₁, 0, c₃]) = Set.range (ofCoord b))
    (hscale : ∀ x : Fin 4 → ℤ, 2 * nrd (ofCoord b x) = (qf G (x 0) (x 1) (x 2) (x 3) : ℚ))
    (m : ℚ) :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hsymm).representationNumber (2 * m) =
      {q : M | nrd (q : ℍ[ℚ, c₁, 0, c₃]) = m}.ncard := by
  rw [representationNumber_eq_ncard_quatShell G hsymm b hb M hM 2 hscale (2 * m)]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false]

/-- If a finite group `G` acts freely on a type `X`, then `Nat.card G ∣ Nat.card X`. -/
theorem natCard_dvd_of_free_mulAction {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card G ∣ Nat.card X := by
  classical
  by_cases hfin : Finite X
  · cases nonempty_fintype G
    cases nonempty_fintype X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let r : Setoid X := MulAction.orbitRel G X
    let π : X → Quotient r := Quotient.mk''
    have hcard : Fintype.card X = ∑ q : Quotient r, Fintype.card {x : X // π x = q} := by
      rw [Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm, Fintype.card_sigma]
    have hfib : ∀ q : Quotient r, Fintype.card {x : X // π x = q} = Fintype.card G := by
      intro q
      let x₀ : X := q.out
      have hx₀ : π x₀ = q := Quotient.out_eq q
      refine Fintype.card_congr (Equiv.ofBijective
        (fun g : G ↦ ⟨g • x₀, by
          rw [← hx₀]
          exact Quotient.sound ⟨g, rfl⟩⟩) ⟨?_, ?_⟩).symm
      · intro g₁ g₂ hg
        have heq : g₁ • x₀ = g₂ • x₀ := congrArg Subtype.val hg
        have h1 : (g₂⁻¹ * g₁) • x₀ = x₀ := by
          rw [mul_smul, heq, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree (g₂⁻¹ * g₁) x₀ h1)).symm
      · rintro ⟨x, hx⟩
        rw [← hx₀] at hx
        obtain ⟨g, rfl⟩ := Quotient.exact hx
        exact ⟨g, rfl⟩
    rw [hcard]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  · have hzero : Nat.card X = 0 := @Nat.card_eq_zero_of_infinite X (not_finite_iff_infinite.mp hfin)
    rw [hzero]
    exact dvd_zero _

/-- Definite reduced norm properties for `ℍ[ℚ, c₁, 0, c₃]` with `c₁ < 0` and `c₃ < 0`. -/
theorem nrd_mul_quat {c₁ c₃ : ℚ} (a b : ℍ[ℚ, c₁, 0, c₃]) :
    nrd (a * b) = nrd a * nrd b := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

theorem nrd_star_quat {c₁ c₃ : ℚ} (a : ℍ[ℚ, c₁, 0, c₃]) :
    nrd (star a) = nrd a := by
  simp [nrd]

theorem nrd_nonneg_of_neg {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (q : ℍ[ℚ, c₁, 0, c₃]) : 0 ≤ nrd q := by
  unfold nrd
  have h1 : 0 ≤ -c₁ * q.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ -c₃ * q.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ c₁ * c₃ * q.imK ^ 2 :=
    mul_nonneg (mul_pos_of_neg_of_neg hc₁ hc₃).le (sq_nonneg _)
  linarith [sq_nonneg q.re]

theorem nrd_eq_zero_iff_of_neg {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (q : ℍ[ℚ, c₁, 0, c₃]) : nrd q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [nrd]⟩
  unfold nrd at h
  have h1 : 0 ≤ -c₁ * q.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ -c₃ * q.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ c₁ * c₃ * q.imK ^ 2 :=
    mul_nonneg (mul_pos_of_neg_of_neg hc₁ hc₃).le (sq_nonneg _)
  have hre : q.re ^ 2 = 0 := by linarith [sq_nonneg q.re]
  have himI : -c₁ * q.imI ^ 2 = 0 := by linarith [sq_nonneg q.re]
  have himJ : -c₃ * q.imJ ^ 2 = 0 := by linarith [sq_nonneg q.re]
  have himK : c₁ * c₃ * q.imK ^ 2 = 0 := by linarith [sq_nonneg q.re]
  have e0 : q.re = 0 := sq_eq_zero_iff.mp hre
  have e1 : q.imI = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp himI).resolve_left (by linarith))
  have e2 : q.imJ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp himJ).resolve_left (by linarith))
  have e3 : q.imK = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp himK).resolve_left (mul_pos_of_neg_of_neg hc₁ hc₃).ne')
  ext <;> simp [e0, e1, e2, e3]

/-- In a definite quaternion order `O` closed under `star` with integral reduced norms, an element
is a unit iff its reduced norm is `1`, giving `Oˣ ≃ {q : O | nrd q = 1}`. -/
def unitsEquivNrdOne {c₁ c₃ : ℚ}
    (O : Subring ℍ[ℚ, c₁, 0, c₃])
    (hstar : ∀ q ∈ O, star q ∈ O)
    (hint : ∀ q ∈ O, ∃ k : ℕ, nrd q = k) :
    Oˣ ≃ {q : O | nrd (q : ℍ[ℚ, c₁, 0, c₃]) = 1} where
  toFun u := ⟨(u : O), by
    have hmul : ((u : O) : ℍ[ℚ, c₁, 0, c₃]) * ((u.inv : O) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
      exact_mod_cast u.val_inv
    have hn := congrArg nrd hmul
    rw [nrd_mul_quat, show nrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 by simp [nrd]] at hn
    obtain ⟨k₁, hk₁⟩ := hint _ (u : O).2
    obtain ⟨k₂, hk₂⟩ := hint _ (u.inv : O).2
    rw [hk₁, hk₂] at hn
    have hk : k₁ * k₂ = 1 := by exact_mod_cast hn
    show nrd ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = 1
    rw [hk₁, (mul_eq_one.mp hk).1, Nat.cast_one]⟩
  invFun q :=
    { val := q.1
      inv := ⟨star (q.1 : ℍ[ℚ, c₁, 0, c₃]), hstar _ q.1.2⟩
      val_inv := Subtype.ext (by
        change (q.1 : ℍ[ℚ, c₁, 0, c₃]) * star (q.1 : ℍ[ℚ, c₁, 0, c₃]) = 1
        rw [mul_star_eq_nrd, q.2]
        simp)
      inv_val := Subtype.ext (by
        change star (q.1 : ℍ[ℚ, c₁, 0, c₃]) * (q.1 : ℍ[ℚ, c₁, 0, c₃]) = 1
        have hcomm : star (q.1 : ℍ[ℚ, c₁, 0, c₃]) * (q.1 : ℍ[ℚ, c₁, 0, c₃]) =
            (q.1 : ℍ[ℚ, c₁, 0, c₃]) * star (q.1 : ℍ[ℚ, c₁, 0, c₃]) := by
          ext <;> simp <;> ring
        rw [hcomm, mul_star_eq_nrd, q.2]
        simp) }
  left_inv u := Units.ext rfl
  right_inv q := Subtype.ext rfl

/-- Free right action of `Oˣ` on any nonzero norm shell of a right `O`-module `M ⊆ ℍ[ℚ, c₁, 0, c₃]`
forces `#Oˣ` to divide the shell cardinality. -/
theorem natCard_units_dvd_rightShell {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) [Finite Oˣ]
    (hun : ∀ u : Oˣ, nrd ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = 1)
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hmul : ∀ x ∈ M, ∀ r ∈ O, x * r ∈ M)
    {c : ℚ} (hc : 0 < c) :
    Nat.card Oˣ ∣ {x : M | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c}.ncard := by
  let S : Set M := {x : M | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c}
  let instAct : MulAction Oˣ S :=
    { smul := fun u x ↦
        ⟨⟨(x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]),
            hmul _ x.1.2 _ ((u⁻¹ : Oˣ) : O).2⟩, by
          show nrd ((x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃])) = c
          rw [nrd_mul_quat, x.2, hun u⁻¹, mul_one]⟩
      one_smul := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        show (x.1 : ℍ[ℚ, c₁, 0, c₃]) * 1 = (x.1 : ℍ[ℚ, c₁, 0, c₃])
        exact mul_one _
      mul_smul := fun u₁ u₂ x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hinv : ((((u₁ * u₂)⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) =
            (((u₂⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) * (((u₁⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) := by
          rw [mul_inv_rev]
          rfl
        show (x.1 : ℍ[ℚ, c₁, 0, c₃]) * ((((u₁ * u₂)⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) =
          ((x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((u₂⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃])) *
            (((u₁⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃])
        rw [hinv, mul_assoc] }
  rw [← Nat.card_coe_set_eq S]
  refine @natCard_dvd_of_free_mulAction Oˣ S _ _ instAct fun u x hux ↦ ?_
  have heq : (x.1 : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) =
      (x.1 : ℍ[ℚ, c₁, 0, c₃]) :=
    congrArg (fun z : S ↦ (z.1 : ℍ[ℚ, c₁, 0, c₃])) hux
  have hsub : (x.1 : ℍ[ℚ, c₁, 0, c₃]) * ((((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) - 1) = 0 := by
    rw [mul_sub, mul_one, heq, sub_self]
  have hn := congrArg nrd hsub
  rw [nrd_mul_quat, x.2, (nrd_eq_zero_iff_of_neg hc₁ hc₃ 0).mpr rfl] at hn
  have hu0 : nrd ((((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) - 1) = 0 :=
    (mul_eq_zero.mp hn).resolve_left hc.ne'
  have hu1 : (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) = 1 :=
    sub_eq_zero.mp ((nrd_eq_zero_iff_of_neg hc₁ hc₃ _).mp hu0)
  have huinv : u⁻¹ = 1 := Units.ext (Subtype.ext hu1)
  exact inv_eq_one.mp huinv

/-- Free left action of `Oˣ` on any nonzero norm shell of a left `O`-module `M ⊆ ℍ[ℚ, c₁, 0, c₃]`
forces `#Oˣ` to divide the shell cardinality. -/
theorem natCard_units_dvd_leftShell {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0)
    (O : Subring ℍ[ℚ, c₁, 0, c₃]) [Finite Oˣ]
    (hun : ∀ u : Oˣ, nrd ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = 1)
    (M : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (hmul : ∀ r ∈ O, ∀ x ∈ M, r * x ∈ M)
    {c : ℚ} (hc : 0 < c) :
    Nat.card Oˣ ∣ {x : M | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c}.ncard := by
  let S : Set M := {x : M | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = c}
  let instAct : MulAction Oˣ S :=
    { smul := fun u x ↦
        ⟨⟨((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (x.1 : ℍ[ℚ, c₁, 0, c₃]),
            hmul _ (u : O).2 _ x.1.2⟩, by
          show nrd (((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (x.1 : ℍ[ℚ, c₁, 0, c₃])) = c
          rw [nrd_mul_quat, hun u, x.2, one_mul]⟩
      one_smul := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        show (1 : ℍ[ℚ, c₁, 0, c₃]) * (x.1 : ℍ[ℚ, c₁, 0, c₃]) = (x.1 : ℍ[ℚ, c₁, 0, c₃])
        exact one_mul _
      mul_smul := fun u₁ u₂ x ↦ by
        apply Subtype.ext; apply Subtype.ext
        show (((u₁ : O) : ℍ[ℚ, c₁, 0, c₃]) * ((u₂ : O) : ℍ[ℚ, c₁, 0, c₃])) *
            (x.1 : ℍ[ℚ, c₁, 0, c₃]) =
          ((u₁ : O) : ℍ[ℚ, c₁, 0, c₃]) *
            (((u₂ : O) : ℍ[ℚ, c₁, 0, c₃]) * (x.1 : ℍ[ℚ, c₁, 0, c₃]))
        exact mul_assoc _ _ _ }
  rw [← Nat.card_coe_set_eq S]
  refine @natCard_dvd_of_free_mulAction Oˣ S _ _ instAct fun u x hux ↦ ?_
  have heq : ((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (x.1 : ℍ[ℚ, c₁, 0, c₃]) =
      (x.1 : ℍ[ℚ, c₁, 0, c₃]) :=
    congrArg (fun z : S ↦ (z.1 : ℍ[ℚ, c₁, 0, c₃])) hux
  have hsub : (((u : O) : ℍ[ℚ, c₁, 0, c₃]) - 1) * (x.1 : ℍ[ℚ, c₁, 0, c₃]) = 0 := by
    rw [sub_mul, one_mul, heq, sub_self]
  have hn := congrArg nrd hsub
  rw [nrd_mul_quat, x.2, (nrd_eq_zero_iff_of_neg hc₁ hc₃ 0).mpr rfl] at hn
  have hu0 : nrd (((u : O) : ℍ[ℚ, c₁, 0, c₃]) - 1) = 0 :=
    (mul_eq_zero.mp hn).resolve_right hc.ne'
  have hu1 : ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = 1 :=
    sub_eq_zero.mp ((nrd_eq_zero_iff_of_neg hc₁ hc₃ _).mp hu0)
  exact Units.ext (Subtype.ext hu1)

end LatticeQuaternionBridge

/-! ## Section 1: Genuine Quaternion-Order and Bimodule Gram Realizations (`N = 11, 32, 37`) -/

/-! ### Level 11 (`B₁₁ = (-1, -11)`): `O₁, O₂, I₁₂` and `gram1, gram2, gram12` -/

section Level11Realization

theorem ofCoord_O1_injective : Function.Injective (ofCoord basisO1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_O1] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_O2_injective : Function.Injective (ofCoord basisO2) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_O2] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

/-- `ℤ`-basis of the connecting left-`O₁`, right-`O₂` ideal `I₁₂ ⊆ O₁` of reduced norm `2` in `B₁₁`. -/
def basisI12_11 : Fin 4 → B11 :=
  ![⟨2, 0, 0, 0⟩, ⟨1 / 2, 1, -1 / 2, 0⟩, ⟨1, 1 / 2, 0, -1 / 2⟩, ⟨0, 2, 0, 0⟩]

theorem ofCoord_I12_11 (x : Fin 4 → ℤ) :
    ofCoord basisI12_11 x =
      ⟨2 * x 0 + x 1 / 2 + x 2, x 1 + x 2 / 2 + 2 * x 3, -(x 1 / 2), -(x 2 / 2)⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12_11] <;> ring

theorem ofCoord_I12_11_injective : Function.Injective (ofCoord basisI12_11) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I12_11] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

/-- **The connecting `(O₁, O₂)`-ideal `I₁₂ ⊆ O₁` of reduced norm `2` in `B₁₁`.** -/
def I12_11 : AddSubgroup B11 where
  carrier := Set.range (ofCoord basisI12_11)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem I12_11_le_O1 : I12_11 ≤ O1.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2], ?_⟩
  rw [ofCoord_O1, ofCoord_I12_11]
  ext <;> simp <;> ring

theorem O1_mul_mem_I12_11 {r x : B11} (hr : r ∈ O1) (hx : x ∈ I12_11) : r * x ∈ I12_11 := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hx
  refine ⟨![
    a 0 * b 0 - a 1 * b 1 - a 1 * b 3 + a 2 * b 0 + a 2 * b 1 - a 2 * b 3 + a 3 * b 0 +
      2 * a 3 * b 2,
    a 0 * b 1 - a 1 * b 2 - 2 * a 2 * b 0 - a 2 * b 2 - a 3 * b 1 - a 3 * b 2 - 2 * a 3 * b 3,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 1 + a 2 * b 2 + 2 * a 2 * b 3 - 2 * a 3 * b 0 - a 3 * b 2,
    a 0 * b 3 + a 1 * b 0 + a 1 * b 2 + a 2 * b 0 - a 2 * b 2 + a 3 * b 0 + 2 * a 3 * b 1 +
      a 3 * b 2 + a 3 * b 3], ?_⟩
  rw [ofCoord_O1, ofCoord_I12_11, ofCoord_I12_11]
  ext <;> simp <;> ring

theorem I12_11_mul_mem_O2 {x r : B11} (hx : x ∈ I12_11) (hr : r ∈ O2) : x * r ∈ I12_11 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hr
  refine ⟨![
    a 0 * b 0 + a 0 * b 3 + 2 * a 1 * b 2 + 2 * a 1 * b 3 + a 2 * b 1 + a 2 * b 2 + a 2 * b 3 +
      2 * a 3 * b 2,
    -2 * a 0 * b 2 - 2 * a 0 * b 3 + a 1 * b 0 - a 1 * b 2 - 2 * a 2 * b 2 + a 3 * b 1 +
      a 3 * b 3,
    -a 0 * b 1 - a 0 * b 3 - 2 * a 1 * b 3 + a 2 * b 0 - a 2 * b 1 - a 2 * b 2 - a 2 * b 3 -
      2 * a 3 * b 2 - 2 * a 3 * b 3,
    2 * a 0 * b 3 - a 1 * b 1 + 2 * a 2 * b 2 + 2 * a 2 * b 3 + a 3 * b 0 - a 3 * b 1], ?_⟩
  rw [ofCoord_I12_11, ofCoord_O2, ofCoord_I12_11]
  ext <;> simp <;> ring

private theorem bI12_11_identity_right (y : B11) :
    y = (1 / 2 : ℚ) • (star (ofCoord basisI12_11 ![1, -1, 0, 0]) *
          (ofCoord basisI12_11 ![1, -1, 0, 0] * y)) -
        (1 / 2 : ℚ) • (star (basisI12_11 0) * (basisI12_11 0 * y)) := by
  rw [ofCoord_I12_11]
  ext <;> simp [basisI12_11] <;> ring

private theorem bI12_11_identity_left (y : B11) :
    y = (1 / 2 : ℚ) • ((y * ofCoord basisI12_11 ![1, -1, 0, 0]) *
          star (ofCoord basisI12_11 ![1, -1, 0, 0])) -
        (1 / 2 : ℚ) • ((y * basisI12_11 0) * star (basisI12_11 0)) := by
  rw [ofCoord_I12_11]
  ext <;> simp [basisI12_11] <;> ring

/-- **`O₂` is the exact right order of `I₁₂ ⊂ B₁₁`.** -/
theorem mul_mem_I12_11_iff_mem_O2 (y : B11) :
    (∀ a ∈ I12_11, a * y ∈ I12_11) ↔ y ∈ O2 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_11_mul_mem_O2 ha hy⟩
  have h0 : basisI12_11 0 * y ∈ I12_11 :=
    h _ ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have h1 : ofCoord basisI12_11 ![1, -1, 0, 0] * y ∈ I12_11 := h _ ⟨![1, -1, 0, 0], rfl⟩
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have hu' : (1 / 2 : ℚ) • (star (basisI12_11 0) * (basisI12_11 0 * y)) ∈ O2 := by
    rw [← hu, ofCoord_I12_11]
    refine ⟨![2 * u 0 - u 3, -2 * u 2 - u 3, -u 1 - u 3, u 3], ?_⟩
    rw [ofCoord_O2]
    ext <;> simp [basisI12_11] <;> ring
  have hv' : (1 / 2 : ℚ) •
      (star (ofCoord basisI12_11 ![1, -1, 0, 0]) * (ofCoord basisI12_11 ![1, -1, 0, 0] * y)) ∈
      O2 := by
    rw [← hv, ofCoord_I12_11, ofCoord_I12_11]
    refine ⟨![v 0 - 2 * v 1 - v 2 - v 3, -2 * v 2 + v 3, -v 0 - v 1 - v 2 - v 3, v 2 + v 3], ?_⟩
    rw [ofCoord_O2]
    ext <;> simp <;> ring
  rw [bI12_11_identity_right y]
  exact O2.sub_mem hv' hu'

/-- **`O₁` is the exact left order of `I₁₂ ⊂ B₁₁`.** -/
theorem left_mul_mem_I12_11_iff_mem_O1 (y : B11) :
    (∀ a ∈ I12_11, y * a ∈ I12_11) ↔ y ∈ O1 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ O1_mul_mem_I12_11 hy ha⟩
  have h0 : y * basisI12_11 0 ∈ I12_11 :=
    h _ ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have h1 : y * ofCoord basisI12_11 ![1, -1, 0, 0] ∈ I12_11 := h _ ⟨![1, -1, 0, 0], rfl⟩
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have hu' : (1 / 2 : ℚ) • ((y * basisI12_11 0) * star (basisI12_11 0)) ∈ O1 := by
    rw [← hu, ofCoord_I12_11]
    refine ⟨![2 * u 0 + u 1 + u 2, u 1 + u 2 + 2 * u 3, -u 1, -u 2], ?_⟩
    rw [ofCoord_O1]
    ext <;> simp [basisI12_11] <;> ring
  have hv' : (1 / 2 : ℚ) •
      ((y * ofCoord basisI12_11 ![1, -1, 0, 0]) * star (ofCoord basisI12_11 ![1, -1, 0, 0])) ∈
      O1 := by
    rw [← hv, ofCoord_I12_11, ofCoord_I12_11]
    refine ⟨![2 * v 0 - v 1 + v 2 - v 3, v 0 + v 1 + 2 * v 3, -v 0 - v 1 - v 2, -v 2 - v 3], ?_⟩
    rw [ofCoord_O1]
    ext <;> simp <;> ring
  rw [bI12_11_identity_left y]
  exact O1.sub_mem hv' hu'

/-- **`nrd` on `I₁₂ ⊂ B₁₁` is the quadratic form of `gram12`.** -/
theorem nrd_I12_11 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_11 x) = qf gram12.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12_11]
  simp [nrd, qf, gram12]
  ring

/-- Norm-isometric `ℤ`-linear equivalence `gram1.lattice ≃ₗ[ℤ] O₁`. -/
noncomputable def gram1QuatEquiv : gram1.lattice ≃ₗ[ℤ] O1.toAddSubgroup :=
  gramLatticeQuatEquiv gram1.G gram1.symm basisO1 ofCoord_O1_injective O1.toAddSubgroup rfl

/-- Norm-isometric `ℤ`-linear equivalence `gram2.lattice ≃ₗ[ℤ] O₂`. -/
noncomputable def gram2QuatEquiv : gram2.lattice ≃ₗ[ℤ] O2.toAddSubgroup :=
  gramLatticeQuatEquiv gram2.G gram2.symm basisO2 ofCoord_O2_injective O2.toAddSubgroup rfl

/-- Norm-isometric `ℤ`-linear equivalence `gram12.lattice ≃ₗ[ℤ] I₁₂`. -/
noncomputable def gram12QuatEquiv : gram12.lattice ≃ₗ[ℤ] I12_11 :=
  gramLatticeQuatEquiv gram12.G gram12.symm basisI12_11 ofCoord_I12_11_injective I12_11 rfl

theorem norm_gram1QuatEquiv (v : gram1.lattice) :
    gram1.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gram1QuatEquiv v : B11) :=
  norm_gramLatticeQuatEquiv gram1.G gram1.symm basisO1 ofCoord_O1_injective
    O1.toAddSubgroup rfl 2 two_mul_nrd_O1 v

theorem norm_gram2QuatEquiv (v : gram2.lattice) :
    gram2.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gram2QuatEquiv v : B11) :=
  norm_gramLatticeQuatEquiv gram2.G gram2.symm basisO2 ofCoord_O2_injective
    O2.toAddSubgroup rfl 2 two_mul_nrd_O2 v

theorem norm_gram12QuatEquiv (v : gram12.lattice) :
    gram12.lattice.norm (v : Fin 4 → ℚ) = nrd (gram12QuatEquiv v : B11) :=
  norm_gramLatticeQuatEquiv_one gram12.G gram12.symm basisI12_11 ofCoord_I12_11_injective
    I12_11 rfl nrd_I12_11 v

theorem rep_gram1_eq_quat (m : ℕ) :
    gram1.lattice.representationNumber (2 * m) =
      {q : O1.toAddSubgroup | nrd (q : B11) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gram1.G gram1.symm basisO1 ofCoord_O1_injective
    O1.toAddSubgroup rfl two_mul_nrd_O1 m

theorem rep_gram2_eq_quat (m : ℕ) :
    gram2.lattice.representationNumber (2 * m) =
      {q : O2.toAddSubgroup | nrd (q : B11) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gram2.G gram2.symm basisO2 ofCoord_O2_injective
    O2.toAddSubgroup rfl two_mul_nrd_O2 m

theorem rep_gram12_eq_quat (m : ℕ) :
    gram12.lattice.representationNumber (2 * m) =
      {q : I12_11 | nrd (q : B11) = 2 * m}.ncard :=
  representationNumber_eq_ncard_nrd_one gram12.G gram12.symm basisI12_11
    ofCoord_I12_11_injective I12_11 rfl nrd_I12_11 (2 * m)

private theorem star_mem_O1 {q : B11} (hq : q ∈ O1) : star q ∈ O1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O1, ofCoord_O1]
  ext <;> simp <;> ring

private theorem star_mem_O2 {q : B11} (hq : q ∈ O2) : star q ∈ O2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1 - x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O2, ofCoord_O2]
  ext <;> simp <;> ring

private theorem nrd_mem_nat_O1 {q : B11} (hq : q ∈ O1) : ∃ k : ℕ, nrd q = k := by
  obtain ⟨x, rfl⟩ := hq
  set m : ℤ := x 0 ^ 2 + x 0 * x 2 + x 1 ^ 2 + x 1 * x 3 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2
  have hm : nrd (ofCoord basisO1 x) = (m : ℚ) := by
    have h2 := two_mul_nrd_O1 x
    have hq : (qf gram1.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 * (m : ℚ) := by
      simp [qf, gram1, m]; ring
    linarith
  have h0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by
      rw [← hm]
      exact nrd_nonneg_of_neg (by norm_num) (by norm_num) _
    exact_mod_cast this
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩

private theorem nrd_mem_nat_O2 {q : B11} (hq : q ∈ O2) : ∃ k : ℕ, nrd q = k := by
  obtain ⟨x, rfl⟩ := hq
  set m : ℤ := x 0 ^ 2 - x 0 * x 1 - x 0 * x 2 + x 1 ^ 2 + x 1 * x 2 + x 1 * x 3 +
    4 * x 2 ^ 2 + 4 * x 2 * x 3 + 4 * x 3 ^ 2
  have hm : nrd (ofCoord basisO2 x) = (m : ℚ) := by
    have h2 := two_mul_nrd_O2 x
    have hq : (qf gram2.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 * (m : ℚ) := by
      simp [qf, gram2, m]; ring
    linarith
  have h0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by
      rw [← hm]
      exact nrd_nonneg_of_neg (by norm_num) (by norm_num) _
    exact_mod_cast this
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩

/-- **`#O₁ˣ = 4`** (`w₁ = 2` at level `11`). -/
theorem card_units_O1 : Nat.card O1ˣ = 4 := by
  have he := unitsEquivNrdOne O1 (fun q hq ↦ star_mem_O1 hq) (fun q hq ↦ nrd_mem_nat_O1 hq)
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hs : gram1.lattice.representationNumber 2 = 4 := by
    simpa [shells1] using shells_gram1 1 (by norm_num)
  have hrep : gram1.lattice.representationNumber 2 =
      {q : O1.toAddSubgroup | nrd (q : B11) = 1}.ncard := by
    simpa using rep_gram1_eq_quat 1
  exact hrep.symm.trans hs

/-- **`#O₂ˣ = 6`** (`w₂ = 3` at level `11`). -/
theorem card_units_O2 : Nat.card O2ˣ = 6 := by
  have he := unitsEquivNrdOne O2 (fun q hq ↦ star_mem_O2 hq) (fun q hq ↦ nrd_mem_nat_O2 hq)
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hs : gram2.lattice.representationNumber 2 = 6 := by
    simpa [shells2] using shells_gram2 1 (by norm_num)
  have hrep : gram2.lattice.representationNumber 2 =
      {q : O2.toAddSubgroup | nrd (q : B11) = 1}.ncard := by
    simpa using rep_gram2_eq_quat 1
  exact hrep.symm.trans hs

end Level11Realization

/-! ### Level 32 (`B₂ = (-1, -1)`): Pizer orders `R₁, R₂`, ideal `I₁₂`, and `gramR1, gramR2, gramI12` -/

section Level32Realization

open _root_.TauTrack.GrossZagier.TunnellQuaternions (basisR1Red basisR2Red gramR1 gramR2 gramI12
  ofCoord_R1Red ofCoord_R2Red range_ofCoord_basisR1Red range_ofCoord_basisR2Red
  two_mul_nrd_R1Red two_mul_nrd_R2Red two_mul_nrd_I12)

theorem ofCoord_R1Red_injective : Function.Injective (ofCoord basisR1Red) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R1Red] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2,
        (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_R2Red_injective : Function.Injective (ofCoord basisR2Red) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R2Red] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by linarith [(Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_I12_32_injective : Function.Injective (ofCoord TunnellQuaternions.basisI12) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [TunnellQuaternions.ofCoord_I12] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by linarith [(Int.cast_inj (α := ℚ)).mpr e1]
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e0, (Int.cast_inj (α := ℚ)).mpr e1]
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e0, (Int.cast_inj (α := ℚ)).mpr e1]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

/-- Norm-isometric `ℤ`-linear equivalence `gramR1.lattice ≃ₗ[ℤ] R₁` at level `32`. -/
noncomputable def gramR1QuatEquiv :
    gramR1.lattice ≃ₗ[ℤ] TunnellQuaternions.R1.toSubring.toAddSubgroup :=
  gramLatticeQuatEquiv gramR1.G gramR1.symm basisR1Red ofCoord_R1Red_injective
    TunnellQuaternions.R1.toSubring.toAddSubgroup range_ofCoord_basisR1Red.symm

/-- Norm-isometric `ℤ`-linear equivalence `gramR2.lattice ≃ₗ[ℤ] R₂` at level `32`. -/
noncomputable def gramR2QuatEquiv :
    gramR2.lattice ≃ₗ[ℤ] TunnellQuaternions.R2.toSubring.toAddSubgroup :=
  gramLatticeQuatEquiv gramR2.G gramR2.symm basisR2Red ofCoord_R2Red_injective
    TunnellQuaternions.R2.toSubring.toAddSubgroup range_ofCoord_basisR2Red.symm

/-- Norm-isometric `ℤ`-linear equivalence `gramI12.lattice ≃ₗ[ℤ] I₁₂` at level `32`. -/
noncomputable def gramI12QuatEquiv :
    gramI12.lattice ≃ₗ[ℤ] TunnellQuaternions.I12 :=
  gramLatticeQuatEquiv gramI12.G gramI12.symm TunnellQuaternions.basisI12
    ofCoord_I12_32_injective TunnellQuaternions.I12 rfl

theorem norm_gramR1QuatEquiv (v : gramR1.lattice) :
    gramR1.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramR1QuatEquiv v : TunnellQuaternions.B2) :=
  norm_gramLatticeQuatEquiv gramR1.G gramR1.symm basisR1Red ofCoord_R1Red_injective
    TunnellQuaternions.R1.toSubring.toAddSubgroup range_ofCoord_basisR1Red.symm
    2 two_mul_nrd_R1Red v

theorem norm_gramR2QuatEquiv (v : gramR2.lattice) :
    gramR2.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramR2QuatEquiv v : TunnellQuaternions.B2) :=
  norm_gramLatticeQuatEquiv gramR2.G gramR2.symm basisR2Red ofCoord_R2Red_injective
    TunnellQuaternions.R2.toSubring.toAddSubgroup range_ofCoord_basisR2Red.symm
    2 two_mul_nrd_R2Red v

theorem norm_gramI12QuatEquiv (v : gramI12.lattice) :
    gramI12.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramI12QuatEquiv v : TunnellQuaternions.B2) :=
  norm_gramLatticeQuatEquiv gramI12.G gramI12.symm TunnellQuaternions.basisI12
    ofCoord_I12_32_injective TunnellQuaternions.I12 rfl 2 two_mul_nrd_I12 v

theorem rep_gramR1_eq_quat (m : ℕ) :
    gramR1.lattice.representationNumber (2 * m) =
      {q : TunnellQuaternions.R1.toSubring.toAddSubgroup |
        nrd (q : TunnellQuaternions.B2) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramR1.G gramR1.symm basisR1Red
    ofCoord_R1Red_injective TunnellQuaternions.R1.toSubring.toAddSubgroup
    range_ofCoord_basisR1Red.symm two_mul_nrd_R1Red m

theorem rep_gramR2_eq_quat (m : ℕ) :
    gramR2.lattice.representationNumber (2 * m) =
      {q : TunnellQuaternions.R2.toSubring.toAddSubgroup |
        nrd (q : TunnellQuaternions.B2) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramR2.G gramR2.symm basisR2Red
    ofCoord_R2Red_injective TunnellQuaternions.R2.toSubring.toAddSubgroup
    range_ofCoord_basisR2Red.symm two_mul_nrd_R2Red m

theorem rep_gramI12_eq_quat (m : ℕ) :
    gramI12.lattice.representationNumber (2 * m) =
      {q : TunnellQuaternions.I12 | nrd (q : TunnellQuaternions.B2) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramI12.G gramI12.symm
    TunnellQuaternions.basisI12 ofCoord_I12_32_injective TunnellQuaternions.I12 rfl
    two_mul_nrd_I12 m

end Level32Realization

/-! ### Level 37 (`B₃₇ = (-2, -37)`): `R₁, R₂, R₃`, `I₁₂, I₁₃, I₂₃`, and `gramA, gramB, gramC, gramD` -/

section Level37Realization

/-- The ramified uniformizer `j₃₇ ∈ R₁` with `j₃₇² = -37` and `nrd j₃₇ = 37`. -/
def j37 : B37 := ⟨0, 0, 1, 0⟩

theorem j37_mem_R1 : j37 ∈ R1 :=
  ⟨![-1, 1, 0, 2], by rw [ofCoord_R1]; ext <;> simp [j37]⟩

/-- The inner `ℚ`-algebra involution `q ↦ j₃₇ q j₃₇⁻¹ = ⟨re, -imI, imJ, -imK⟩` of `B₃₇`
stabilizing `R₁` and swapping `R₂ ↔ R₃` and `I₁₂ ↔ I₁₃`. -/
def j37Conj : B37 ≃ₐ[ℚ] B37 where
  toFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  invFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_add' a b := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

@[simp] theorem j37Conj_re (q : B37) : (j37Conj q).re = q.re := rfl
@[simp] theorem j37Conj_imI (q : B37) : (j37Conj q).imI = -q.imI := rfl
@[simp] theorem j37Conj_imJ (q : B37) : (j37Conj q).imJ = q.imJ := rfl
@[simp] theorem j37Conj_imK (q : B37) : (j37Conj q).imK = -q.imK := rfl

@[simp]
theorem j37Conj_invol (q : B37) : j37Conj (j37Conj q) = q :=
  j37Conj.left_inv q

theorem j37Conj_symm : j37Conj.symm = j37Conj := rfl

theorem j37Conj_eq_conj (q : B37) :
    j37Conj q = j37 * q * ((1 / 37 : ℚ) • star j37) := by
  ext <;> simp [j37Conj, j37] <;> ring

@[simp]
theorem nrd_j37Conj (q : B37) : nrd (j37Conj q) = nrd q := by
  simp [nrd, j37Conj]

theorem j37Conj_star (q : B37) : j37Conj (star q) = star (j37Conj q) := by
  ext <;> simp [j37Conj]

theorem j37Conj_mem_R1 {q : B37} (hq : q ∈ R1) : j37Conj q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2, -x 1 + x 3, -x 2, x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp [j37Conj] <;> ring

/-- `ℤ`-basis of the conjugate third maximal order `R₃ = j₃₇ R₂ j₃₇⁻¹ ⊂ B₃₇`. -/
def basisR3 : Fin 4 → B37 := fun k ↦ j37Conj (basisR2 k)

theorem ofCoord_R3 (x : Fin 4 → ℤ) :
    ofCoord basisR3 x = j37Conj (ofCoord basisR2 x) := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR3, basisR2, j37Conj] <;> ring

theorem ofCoord_mul_R3 (x y : Fin 4 → ℤ) :
    ofCoord basisR3 x * ofCoord basisR3 y = ofCoord basisR3 (mulR2 x y) := by
  rw [ofCoord_R3, ofCoord_R3, ofCoord_R3, ← map_mul, ofCoord_mul_R2]

/-- **The third maximal order `R₃ = j₃₇ R₂ j₃₇⁻¹` of `B₃₇ = (-2, -37)`.** -/
def R3 : Subring B37 where
  carrier := Set.range (ofCoord basisR3)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨mulR2 x y, (ofCoord_mul_R3 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by rw [ofCoord_R3, ofCoord_one_R2, map_one]⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem two_mul_nrd_R3 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR3 x) = qf gramC.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R3, nrd_j37Conj, two_mul_nrd_R2]

theorem two_mul_re_R3 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR3 x).re = ((2 * x 0 + x 1 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R3, j37Conj_re, two_mul_re_R2]

theorem j37Conj_mem_R3_iff {q : B37} : j37Conj q ∈ R3 ↔ q ∈ R2 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [ofCoord_R3] at hx
    exact j37Conj.injective hx
  · rintro ⟨x, rfl⟩
    exact ⟨x, ofCoord_R3 x⟩

theorem j37Conj_mem_R2_iff {q : B37} : j37Conj q ∈ R2 ↔ q ∈ R3 := by
  rw [← j37Conj_mem_R3_iff, j37Conj_invol]

/-- `ℤ`-basis of the connecting left-`R₁`, right-`R₂` ideal `I₁₂ ⊆ R₁` of reduced norm `2`. -/
def basisI12_37 : Fin 4 → B37 :=
  ![⟨-2, 0, 0, 0⟩, ⟨-1 / 2, 3 / 4, 0, 1 / 4⟩, ⟨1 / 2, 5 / 4, 0, -1 / 4⟩, ⟨1 / 2, 3 / 2, -1 / 2, 0⟩]

theorem ofCoord_I12_37 (x : Fin 4 → ℤ) :
    ofCoord basisI12_37 x =
      ⟨-2 * x 0 - x 1 / 2 + x 2 / 2 + x 3 / 2,
       3 * x 1 / 4 + 5 * x 2 / 4 + 3 * x 3 / 2,
       -(x 3 / 2),
       x 1 / 4 - x 2 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12_37] <;> ring

/-- **The connecting `(R₁, R₂)`-ideal `I₁₂ ⊆ R₁` of reduced norm `2` in `B₃₇`.** -/
def I12_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI12_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem nrd_I12_37 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_37 x) = qf gramB.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12_37]
  simp [nrd, qf, gramB]
  ring

/-- `ℤ`-basis of the conjugate connecting left-`R₁`, right-`R₃` ideal `I₁₃ = j₃₇ I₁₂ j₃₇⁻¹ ⊆ R₁`
of reduced norm `2`. -/
def basisI13_37 : Fin 4 → B37 := fun k ↦ j37Conj (basisI12_37 k)

theorem ofCoord_I13_37 (x : Fin 4 → ℤ) :
    ofCoord basisI13_37 x = j37Conj (ofCoord basisI12_37 x) := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI13_37, basisI12_37, j37Conj] <;> ring

/-- **The connecting `(R₁, R₃)`-ideal `I₁₃ = j₃₇ I₁₂ j₃₇⁻¹ ⊆ R₁` of reduced norm `2` in `B₃₇`.** -/
def I13_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI13_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem nrd_I13_37 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI13_37 x) = qf gramB.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I13_37, nrd_j37Conj, nrd_I12_37]

theorem j37Conj_mem_I13_37_iff {q : B37} : j37Conj q ∈ I13_37 ↔ q ∈ I12_37 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [ofCoord_I13_37] at hx
    exact j37Conj.injective hx
  · rintro ⟨x, rfl⟩
    exact ⟨x, ofCoord_I13_37 x⟩

theorem j37Conj_mem_I12_37_iff {q : B37} : j37Conj q ∈ I12_37 ↔ q ∈ I13_37 := by
  rw [← j37Conj_mem_I13_37_iff, j37Conj_invol]

/-- `ℤ`-basis of the connecting `(R₂, R₃)`-bimodule `I₂₃ = I₁₂⁻¹ I₁₃` of reduced norm `1`. -/
def basisI23_37 : Fin 4 → B37 :=
  ![⟨-3 / 4, 3 / 8, 0, 1 / 8⟩, ⟨-1 / 4, 5 / 8, 0, -1 / 8⟩,
    ⟨-5 / 4, -3 / 8, 0, -1 / 8⟩, ⟨1 / 2, 1 / 2, 1 / 2, 0⟩]

theorem ofCoord_I23_37 (x : Fin 4 → ℤ) :
    ofCoord basisI23_37 x =
      ⟨-3 * x 0 / 4 - x 1 / 4 - 5 * x 2 / 4 + x 3 / 2,
       3 * x 0 / 8 + 5 * x 1 / 8 - 3 * x 2 / 8 + x 3 / 2,
       x 3 / 2,
       x 0 / 8 - x 1 / 8 - x 2 / 8⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI23_37] <;> ring

/-- **The connecting `(R₂, R₃)`-bimodule `I₂₃ = I₁₂⁻¹ I₁₃ = {y ∈ B₃₇ | I₁₂ · y ⊆ I₁₃}`.** -/
def I23_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI23_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem two_mul_nrd_I23_37 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisI23_37 x) = qf gramD.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I23_37]
  simp [nrd, qf, gramD]
  ring

theorem ofCoord_R1_37_injective : Function.Injective (ofCoord basisR1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R1] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_R2_37_injective : Function.Injective (ofCoord basisR2) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R2] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_R3_37_injective : Function.Injective (ofCoord basisR3) := by
  intro x y h
  rw [ofCoord_R3, ofCoord_R3] at h
  exact ofCoord_R2_37_injective (j37Conj.injective h)

theorem ofCoord_I12_37_injective : Function.Injective (ofCoord basisI12_37) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I12_37] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by linarith [(Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2,
        (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_I13_37_injective : Function.Injective (ofCoord basisI13_37) := by
  intro x y h
  rw [ofCoord_I13_37, ofCoord_I13_37] at h
  exact ofCoord_I12_37_injective (j37Conj.injective h)

theorem ofCoord_I23_37_injective : Function.Injective (ofCoord basisI23_37) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I23_37] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem I12_37_le_R1 : I12_37 ≤ R1.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![-2 * x 0 - x 1 + x 2 + x 3, x 1 + x 2 + x 3, x 1 - x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem I13_37_le_R1 : I13_37 ≤ R1.toAddSubgroup := by
  intro q hq
  have h1 : j37Conj q ∈ I12_37 := j37Conj_mem_I12_37_iff.mpr hq
  have h2 : j37Conj (j37Conj q) ∈ R1 := j37Conj_mem_R1 (I12_37_le_R1 h1)
  simpa [j37Conj_invol] using h2

theorem R1_mul_mem_I12_37 {r x : B37} (hr : r ∈ R1) (hx : x ∈ I12_37) : r * x ∈ I12_37 := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![
    u 0 * v 0 + u 1 * v 1 + u 1 * v 2 + 2 * u 1 * v 3 + u 2 * v 0 + 2 * u 2 * v 1 -
      3 * u 2 * v 2 - u 2 * v 3 + u 3 * v 0 - 5 * u 3 * v 3,
    u 0 * v 1 - u 1 * v 0 - u 1 * v 1 + u 1 * v 2 - u 1 * v 3 - u 2 * v 0 + u 2 * v 1 +
      u 2 * v 2 + 4 * u 2 * v 3 - u 3 * v 0 + 2 * u 3 * v 1 - 4 * u 3 * v 2 - u 3 * v 3,
    u 0 * v 2 - u 1 * v 0 - u 1 * v 1 + u 1 * v 2 + u 1 * v 3 + u 2 * v 0 + u 2 * v 1 +
      u 2 * v 2 + 3 * u 2 * v 3 - u 3 * v 0 + 3 * u 3 * v 1 - u 3 * v 2 + u 3 * v 3,
    u 0 * v 3 + u 1 * v 1 - u 1 * v 2 - u 2 * v 1 - u 2 * v 2 - u 2 * v 3 + 2 * u 3 * v 0], ?_⟩
  rw [ofCoord_R1, ofCoord_I12_37, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem R1_mul_mem_I13_37 {r x : B37} (hr : r ∈ R1) (hx : x ∈ I13_37) : r * x ∈ I13_37 := by
  have h1 : j37Conj r * j37Conj x ∈ I12_37 :=
    R1_mul_mem_I12_37 (j37Conj_mem_R1 hr) (j37Conj_mem_I12_37_iff.mpr hx)
  rw [← map_mul] at h1
  exact j37Conj_mem_I12_37_iff.mp h1

theorem I12_37_mul_R2 {x r : B37} (hx : x ∈ I12_37) (hr : r ∈ R2) : x * r ∈ I12_37 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hr
  refine ⟨![
    u 0 * v 0 - u 1 * v 1 + u 1 * v 2 - 3 * u 1 * v 3 + 2 * u 2 * v 1 - 2 * u 2 * v 2 +
      u 2 * v 3 + 3 * u 3 * v 1 + 2 * u 3 * v 2 - u 3 * v 3,
    u 0 * v 1 + u 0 * v 2 + 2 * u 0 * v 3 + u 1 * v 0 + 2 * u 1 * v 1 + u 1 * v 3 -
      2 * u 2 * v 1 - 2 * u 2 * v 2 + u 2 * v 3 + u 3 * v 1 - 4 * u 3 * v 2 + 2 * u 3 * v 3,
    2 * u 0 * v 2 + 2 * u 1 * v 1 + u 1 * v 2 + u 2 * v 0 - u 2 * v 2 + 2 * u 2 * v 3 +
      2 * u 3 * v 1 - u 3 * v 2 + 4 * u 3 * v 3,
    -u 0 * v 1 - u 0 * v 2 - u 1 * v 1 + u 1 * v 2 - 2 * u 2 * v 3 + u 3 * v 0 + u 3 * v 2 -
      u 3 * v 3], ?_⟩
  rw [ofCoord_I12_37, ofCoord_R2, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem I13_37_mul_R3 {x r : B37} (hx : x ∈ I13_37) (hr : r ∈ R3) : x * r ∈ I13_37 := by
  have h1 : j37Conj x * j37Conj r ∈ I12_37 :=
    I12_37_mul_R2 (j37Conj_mem_I12_37_iff.mpr hx) (j37Conj_mem_R2_iff.mpr hr)
  rw [← map_mul] at h1
  exact j37Conj_mem_I12_37_iff.mp h1

theorem I12_37_mul_I23_37 {x y : B37} (hx : x ∈ I12_37) (hy : y ∈ I23_37) : x * y ∈ I13_37 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨![
    -u 0 * v 0 - u 0 * v 2 + u 0 * v 3 + u 1 * v 0 - u 1 * v 1 - 2 * u 1 * v 2 + u 1 * v 3 +
      2 * u 2 * v 1 + u 2 * v 2 + u 2 * v 3 + u 3 * v 0 + u 3 * v 1 - u 3 * v 2 - 3 * u 3 * v 3,
    u 0 * v 0 - u 0 * v 2 - u 0 * v 3 + u 1 * v 0 + u 1 * v 1 + u 1 * v 2 + u 1 * v 3 -
      u 2 * v 0 + u 2 * v 2 - 4 * u 2 * v 3 + u 3 * v 0 - u 3 * v 1 + 2 * u 3 * v 2 -
      3 * u 3 * v 3,
    u 0 * v 1 - u 0 * v 3 + u 1 * v 1 + 3 * u 1 * v 3 + 2 * u 2 * v 2 - 2 * u 2 * v 3 +
      2 * u 3 * v 0 + u 3 * v 2 + u 3 * v 3,
    2 * u 0 * v 3 - u 1 * v 1 + u 2 * v 0 - u 2 * v 2 - u 3 * v 1 - 2 * u 3 * v 2], ?_⟩
  rw [ofCoord_I12_37, ofCoord_I23_37, ofCoord_I13_37, ofCoord_I12_37]
  ext <;> simp [j37Conj] <;> ring

private theorem bI12_37_identity (y : B37) :
    y = (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) -
        (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) := by
  ext <;> simp [basisI12_37] <;> ring

/-- **`R₂` is the exact right order of `I₁₂ ⊂ B₃₇`.** -/
theorem mul_mem_I12_37_iff_mem_R2 (y : B37) :
    (∀ a ∈ I12_37, a * y ∈ I12_37) ↔ y ∈ R2 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_37_mul_R2 ha hy⟩
  obtain ⟨u, hu⟩ := h (basisI12_37 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  obtain ⟨v, hv⟩ := h (basisI12_37 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have hu' : (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) ∈ R2 := by
    rw [← hu, ofCoord_I12_37]
    refine ⟨![2 * u 0, -u 2 - 2 * u 3, u 2, u 1 + u 3], ?_⟩
    rw [ofCoord_R2]
    ext <;> simp [basisI12_37] <;> ring
  have hv' : (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) ∈ R2 := by
    rw [← hv, ofCoord_I12_37]
    refine ⟨![v 0 + 3 * v 1 - 2 * v 2 + v 3, v 2 - v 3, v 2 + 2 * v 3, -v 0 + v 3], ?_⟩
    rw [ofCoord_R2]
    ext <;> simp [basisI12_37] <;> ring
  rw [bI12_37_identity y]
  exact R2.sub_mem hv' hu'

/-- **`R₃` is the exact right order of `I₁₃ ⊂ B₃₇`.** -/
theorem mul_mem_I13_37_iff_mem_R3 (y : B37) :
    (∀ a ∈ I13_37, a * y ∈ I13_37) ↔ y ∈ R3 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I13_37_mul_R3 ha hy⟩
  rw [← j37Conj_mem_R2_iff, ← mul_mem_I12_37_iff_mem_R2]
  intro a ha
  have hprod : j37Conj a * y ∈ I13_37 := h _ (j37Conj_mem_I13_37_iff.mpr ha)
  have hconj : j37Conj (j37Conj a * y) ∈ I12_37 := j37Conj_mem_I12_37_iff.mpr hprod
  simpa [map_mul, j37Conj_invol] using hconj

/-- **`I₂₃` is the exact transporter `I₁₂⁻¹ I₁₃ = {y ∈ B₃₇ | I₁₂ · y ⊆ I₁₃}`.** -/
theorem I12_37_mul_mem_I13_37_iff_mem_I23_37 (y : B37) :
    (∀ a ∈ I12_37, a * y ∈ I13_37) ↔ y ∈ I23_37 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_37_mul_I23_37 ha hy⟩
  obtain ⟨u, hu⟩ := h (basisI12_37 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  obtain ⟨v, hv⟩ := h (basisI12_37 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have hu' : (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) ∈ I23_37 := by
    rw [← hu, ofCoord_I13_37, ofCoord_I12_37]
    refine ⟨![-u 0 + u 1 + u 3, 2 * u 2 + u 3, -u 0 - u 1, u 3], ?_⟩
    rw [ofCoord_I23_37]
    ext <;> simp [basisI12_37, j37Conj] <;> ring
  have hv' : (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) ∈ I23_37 := by
    rw [← hv, ofCoord_I13_37, ofCoord_I12_37]
    refine ⟨![v 0 + 2 * v 1 - v 2, -3 * v 3, -v 0 + v 1 + 2 * v 3, v 2 + v 3], ?_⟩
    rw [ofCoord_I23_37]
    ext <;> simp [basisI12_37, j37Conj] <;> ring
  rw [bI12_37_identity y]
  exact I23_37.sub_mem hv' hu'

/-- `I₂₃` is a left `R₂`-module (`R₂ · I₂₃ ⊆ I₂₃`). -/
theorem R2_mul_mem_I23_37 {r y : B37} (hr : r ∈ R2) (hy : y ∈ I23_37) : r * y ∈ I23_37 := by
  rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
  intro a ha
  rw [← mul_assoc]
  exact I12_37_mul_I23_37 (I12_37_mul_R2 ha hr) hy

/-- `I₂₃` is a right `R₃`-module (`I₂₃ · R₃ ⊆ I₂₃`). -/
theorem I23_37_mul_R3 {y r : B37} (hy : y ∈ I23_37) (hr : r ∈ R3) : y * r ∈ I23_37 := by
  rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
  intro a ha
  rw [← mul_assoc]
  exact I13_37_mul_R3 (I12_37_mul_I23_37 ha hy) hr

/-- Norm-isometric `ℤ`-linear equivalence `gramA.lattice ≃ₗ[ℤ] R₁`. -/
noncomputable def gramAQuatEquiv : gramA.lattice ≃ₗ[ℤ] R1.toAddSubgroup :=
  gramLatticeQuatEquiv gramA.G gramA.symm basisR1 ofCoord_R1_37_injective R1.toAddSubgroup rfl

/-- Norm-isometric `ℤ`-linear equivalence `gramC.lattice ≃ₗ[ℤ] R₂`. -/
noncomputable def gramCQuatEquivR2 : gramC.lattice ≃ₗ[ℤ] R2.toAddSubgroup :=
  gramLatticeQuatEquiv gramC.G gramC.symm basisR2 ofCoord_R2_37_injective R2.toAddSubgroup rfl

/-- Norm-isometric `ℤ`-linear equivalence `gramC.lattice ≃ₗ[ℤ] R₃`. -/
noncomputable def gramCQuatEquivR3 : gramC.lattice ≃ₗ[ℤ] R3.toAddSubgroup :=
  gramLatticeQuatEquiv gramC.G gramC.symm basisR3 ofCoord_R3_37_injective R3.toAddSubgroup rfl

/-- Norm-isometric `ℤ`-linear equivalence `gramB.lattice ≃ₗ[ℤ] I₁₂`. -/
noncomputable def gramBQuatEquivI12 : gramB.lattice ≃ₗ[ℤ] I12_37 :=
  gramLatticeQuatEquiv gramB.G gramB.symm basisI12_37 ofCoord_I12_37_injective I12_37 rfl

/-- Norm-isometric `ℤ`-linear equivalence `gramB.lattice ≃ₗ[ℤ] I₁₃`. -/
noncomputable def gramBQuatEquivI13 : gramB.lattice ≃ₗ[ℤ] I13_37 :=
  gramLatticeQuatEquiv gramB.G gramB.symm basisI13_37 ofCoord_I13_37_injective I13_37 rfl

/-- Norm-isometric `ℤ`-linear equivalence `gramD.lattice ≃ₗ[ℤ] I₂₃`. -/
noncomputable def gramDQuatEquivI23 : gramD.lattice ≃ₗ[ℤ] I23_37 :=
  gramLatticeQuatEquiv gramD.G gramD.symm basisI23_37 ofCoord_I23_37_injective I23_37 rfl

theorem norm_gramAQuatEquiv (v : gramA.lattice) :
    gramA.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramAQuatEquiv v : B37) :=
  norm_gramLatticeQuatEquiv gramA.G gramA.symm basisR1 ofCoord_R1_37_injective
    R1.toAddSubgroup rfl 2 two_mul_nrd_R1 v

theorem norm_gramCQuatEquivR2 (v : gramC.lattice) :
    gramC.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramCQuatEquivR2 v : B37) :=
  norm_gramLatticeQuatEquiv gramC.G gramC.symm basisR2 ofCoord_R2_37_injective
    R2.toAddSubgroup rfl 2 two_mul_nrd_R2 v

theorem norm_gramCQuatEquivR3 (v : gramC.lattice) :
    gramC.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramCQuatEquivR3 v : B37) :=
  norm_gramLatticeQuatEquiv gramC.G gramC.symm basisR3 ofCoord_R3_37_injective
    R3.toAddSubgroup rfl 2 two_mul_nrd_R3 v

theorem norm_gramBQuatEquivI12 (v : gramB.lattice) :
    gramB.lattice.norm (v : Fin 4 → ℚ) = nrd (gramBQuatEquivI12 v : B37) :=
  norm_gramLatticeQuatEquiv_one gramB.G gramB.symm basisI12_37 ofCoord_I12_37_injective
    I12_37 rfl nrd_I12_37 v

theorem norm_gramBQuatEquivI13 (v : gramB.lattice) :
    gramB.lattice.norm (v : Fin 4 → ℚ) = nrd (gramBQuatEquivI13 v : B37) :=
  norm_gramLatticeQuatEquiv_one gramB.G gramB.symm basisI13_37 ofCoord_I13_37_injective
    I13_37 rfl nrd_I13_37 v

theorem norm_gramDQuatEquivI23 (v : gramD.lattice) :
    gramD.lattice.norm (v : Fin 4 → ℚ) = 2 * nrd (gramDQuatEquivI23 v : B37) :=
  norm_gramLatticeQuatEquiv gramD.G gramD.symm basisI23_37 ofCoord_I23_37_injective
    I23_37 rfl 2 two_mul_nrd_I23_37 v

theorem rep_gramA_eq_quat_R1 (m : ℕ) :
    gramA.lattice.representationNumber (2 * m) =
      {q : R1.toAddSubgroup | nrd (q : B37) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramA.G gramA.symm basisR1 ofCoord_R1_37_injective
    R1.toAddSubgroup rfl two_mul_nrd_R1 m

theorem rep_gramC_eq_quat_R2 (m : ℕ) :
    gramC.lattice.representationNumber (2 * m) =
      {q : R2.toAddSubgroup | nrd (q : B37) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramC.G gramC.symm basisR2 ofCoord_R2_37_injective
    R2.toAddSubgroup rfl two_mul_nrd_R2 m

theorem rep_gramC_eq_quat_R3 (m : ℕ) :
    gramC.lattice.representationNumber (2 * m) =
      {q : R3.toAddSubgroup | nrd (q : B37) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramC.G gramC.symm basisR3 ofCoord_R3_37_injective
    R3.toAddSubgroup rfl two_mul_nrd_R3 m

theorem rep_gramB_eq_quat_I12 (m : ℕ) :
    gramB.lattice.representationNumber (2 * m) =
      {q : I12_37 | nrd (q : B37) = 2 * m}.ncard :=
  representationNumber_eq_ncard_nrd_one gramB.G gramB.symm basisI12_37
    ofCoord_I12_37_injective I12_37 rfl nrd_I12_37 (2 * m)

theorem rep_gramB_eq_quat_I13 (m : ℕ) :
    gramB.lattice.representationNumber (2 * m) =
      {q : I13_37 | nrd (q : B37) = 2 * m}.ncard :=
  representationNumber_eq_ncard_nrd_one gramB.G gramB.symm basisI13_37
    ofCoord_I13_37_injective I13_37 rfl nrd_I13_37 (2 * m)

theorem rep_gramD_eq_quat_I23 (m : ℕ) :
    gramD.lattice.representationNumber (2 * m) =
      {q : I23_37 | nrd (q : B37) = m}.ncard :=
  representationNumber_two_mul_eq_ncard_nrd gramD.G gramD.symm basisI23_37
    ofCoord_I23_37_injective I23_37 rfl two_mul_nrd_I23_37 m

private theorem star_mem_R1_37 {q : B37} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

private theorem star_mem_R2_37 {q : B37} (hq : q ∈ R2) : star q ∈ R2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 1 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R2, ofCoord_R2]
  ext <;> simp <;> ring

private theorem star_mem_R3_37 {q : B37} (hq : q ∈ R3) : star q ∈ R3 := by
  rw [← j37Conj_mem_R2_iff, j37Conj_star]
  exact star_mem_R2_37 (j37Conj_mem_R2_iff.mpr hq)

private theorem nrd_mem_nat_R1_37 {q : B37} (hq : q ∈ R1) : ∃ k : ℕ, nrd q = k := by
  obtain ⟨x, rfl⟩ := hq
  set m : ℤ := x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + 10 * x 3 ^ 2 + x 0 * x 2 + x 0 * x 3 -
    x 1 * x 2 - 2 * x 1 * x 3 + x 2 * x 3
  have hm : nrd (ofCoord basisR1 x) = (m : ℚ) := by
    have h2 := two_mul_nrd_R1 x
    have hq : (qf gramA.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 * (m : ℚ) := by
      simp [qf, gramA, m]; ring
    linarith
  have h0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by
      rw [← hm]; exact nrd_nonneg_of_neg (by norm_num) (by norm_num) _
    exact_mod_cast this
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩

private theorem nrd_mem_nat_R2_37 {q : B37} (hq : q ∈ R2) : ∃ k : ℕ, nrd q = k := by
  obtain ⟨x, rfl⟩ := hq
  set m : ℤ := x 0 ^ 2 + 4 * x 1 ^ 2 + 5 * x 2 ^ 2 + 6 * x 3 ^ 2 + x 0 * x 1 + x 0 * x 3 +
    x 1 * x 2 + 4 * x 1 * x 3 - 2 * x 2 * x 3
  have hm : nrd (ofCoord basisR2 x) = (m : ℚ) := by
    have h2 := two_mul_nrd_R2 x
    have hq : (qf gramC.G (x 0) (x 1) (x 2) (x 3) : ℚ) = 2 * (m : ℚ) := by
      simp [qf, gramC, m]; ring
    linarith
  have h0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by
      rw [← hm]; exact nrd_nonneg_of_neg (by norm_num) (by norm_num) _
    exact_mod_cast this
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩

private theorem nrd_mem_nat_R3_37 {q : B37} (hq : q ∈ R3) : ∃ k : ℕ, nrd q = k := by
  obtain ⟨k, hk⟩ := nrd_mem_nat_R2_37 (j37Conj_mem_R2_iff.mpr hq)
  exact ⟨k, by rwa [nrd_j37Conj] at hk⟩

/-- **`#R₁ˣ = 2`** (`w₁ = 1` at level `37`). -/
theorem card_units_R1_37 : Nat.card R1ˣ = 2 := by
  have he := unitsEquivNrdOne R1 (fun q hq ↦ star_mem_R1_37 hq) (fun q hq ↦ nrd_mem_nat_R1_37 hq)
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hs : gramA.lattice.representationNumber 2 = 2 := by
    simpa [shellsA] using shells_gramA 1 (by norm_num)
  have hrep : gramA.lattice.representationNumber 2 =
      {q : R1.toAddSubgroup | nrd (q : B37) = 1}.ncard := by
    simpa using rep_gramA_eq_quat_R1 1
  exact hrep.symm.trans hs

/-- **`#R₂ˣ = 2`** (`w₂ = 1` at level `37`). -/
theorem card_units_R2_37 : Nat.card R2ˣ = 2 := by
  have he := unitsEquivNrdOne R2 (fun q hq ↦ star_mem_R2_37 hq) (fun q hq ↦ nrd_mem_nat_R2_37 hq)
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hs : gramC.lattice.representationNumber 2 = 2 := by
    simpa [shellsC] using shells_gramC 1 (by norm_num)
  have hrep : gramC.lattice.representationNumber 2 =
      {q : R2.toAddSubgroup | nrd (q : B37) = 1}.ncard := by
    simpa using rep_gramC_eq_quat_R2 1
  exact hrep.symm.trans hs

/-- **`#R₃ˣ = 2`** (`w₃ = 1` at level `37`). -/
theorem card_units_R3_37 : Nat.card R3ˣ = 2 := by
  have he := unitsEquivNrdOne R3 (fun q hq ↦ star_mem_R3_37 hq) (fun q hq ↦ nrd_mem_nat_R3_37 hq)
  rw [Nat.card_congr he, Nat.card_coe_set_eq]
  have hs : gramC.lattice.representationNumber 2 = 2 := by
    simpa [shellsC] using shells_gramC 1 (by norm_num)
  have hrep : gramC.lattice.representationNumber 2 =
      {q : R3.toAddSubgroup | nrd (q : B37) = 1}.ncard := by
    simpa using rep_gramC_eq_quat_R3 1
  exact hrep.symm.trans hs

end Level37Realization

/-! ## Section 2: Integer `CauchyDirichlet.BrandtSystem` for ALL `m : ℕ` at Levels `11, 32, 37` -/

/-! ### Level 11: `brandtTheta11 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ` -/

section BrandtSystem11

private instance : Finite O1ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_O1]; norm_num)
private instance : Finite O2ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_O2]; norm_num)

private theorem nrd_unit_O1 (u : O1ˣ) : nrd ((u : O1) : B11) = 1 :=
  (unitsEquivNrdOne O1 (fun _ h ↦ star_mem_O1 h) (fun _ h ↦ nrd_mem_nat_O1 h) u).2

private theorem nrd_unit_O2 (u : O2ˣ) : nrd ((u : O2) : B11) = 1 :=
  (unitsEquivNrdOne O2 (fun _ h ↦ star_mem_O2 h) (fun _ h ↦ nrd_mem_nat_O2 h) u).2

/-- **`4 ∣ r₁(2m)`** for every `m ≥ 1`, from the free right action of `O₁ˣ` (`#O₁ˣ = 4`) on
`{q ∈ O₁ | nrd q = m}`. -/
theorem four_dvd_rep_gram1 {m : ℕ} (hm : m ≠ 0) :
    4 ∣ gram1.lattice.representationNumber (2 * m) := by
  rw [rep_gram1_eq_quat, ← card_units_O1]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num) O1 nrd_unit_O1
    O1.toAddSubgroup (fun _ hx _ hr ↦ O1.mul_mem hx hr) (by positivity)

/-- **`6 ∣ r₂(2m)`** for every `m ≥ 1`, from the free right action of `O₂ˣ` (`#O₂ˣ = 6`) on
`{q ∈ O₂ | nrd q = m}`. -/
theorem six_dvd_rep_gram2 {m : ℕ} (hm : m ≠ 0) :
    6 ∣ gram2.lattice.representationNumber (2 * m) := by
  rw [rep_gram2_eq_quat, ← card_units_O2]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num) O2 nrd_unit_O2
    O2.toAddSubgroup (fun _ hx _ hr ↦ O2.mul_mem hx hr) (by positivity)

/-- **`4 ∣ r₁₂(2m)`** for every `m ≥ 1`, from the free left action of `O₁ˣ` (`#O₁ˣ = 4`) on `I₁₂`. -/
theorem four_dvd_rep_gram12 {m : ℕ} (hm : m ≠ 0) :
    4 ∣ gram12.lattice.representationNumber (2 * m) := by
  rw [rep_gram12_eq_quat, ← card_units_O1]
  exact natCard_units_dvd_leftShell (by norm_num) (by norm_num) O1 nrd_unit_O1
    I12_11 (fun _ hr _ hx ↦ O1_mul_mem_I12_11 hr hx) (by positivity)

/-- **`6 ∣ r₁₂(2m)`** for every `m ≥ 1`, from the free right action of `O₂ˣ` (`#O₂ˣ = 6`) on `I₁₂`. -/
theorem six_dvd_rep_gram12 {m : ℕ} (hm : m ≠ 0) :
    6 ∣ gram12.lattice.representationNumber (2 * m) := by
  rw [rep_gram12_eq_quat, ← card_units_O2]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num) O2 nrd_unit_O2
    I12_11 (fun _ hx _ hr ↦ I12_11_mul_mem_O2 hx hr) (by positivity)

/-- **`12 ∣ r₁₂(2m)`** for every `m ≥ 1` (`lcm(4, 6) = 12`). -/
theorem twelve_dvd_rep_gram12 {m : ℕ} (hm : m ≠ 0) :
    12 ∣ gram12.lattice.representationNumber (2 * m) := by
  have h := Nat.lcm_dvd (four_dvd_rep_gram12 hm) (six_dvd_rep_gram12 hm)
  have hlcm : Nat.lcm 4 6 = 12 := by decide
  rwa [hlcm] at h

/-- Integer Brandt matrix `B₁₁(m) = !![r₁(2m)/4, r₁₂(2m)/6; r₁₂(2m)/4, r₂(2m)/6]` for all `m : ℕ`
(with `B₁₁(0) = 0`, matching `Brandt37.brandtTheta37`). -/
noncomputable def brandt11IntM (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![((gram1.lattice.representationNumber (2 * m) / 4 : ℕ) : ℤ),
     ((gram12.lattice.representationNumber (2 * m) / 6 : ℕ) : ℤ);
     ((gram12.lattice.representationNumber (2 * m) / 4 : ℕ) : ℤ),
     ((gram2.lattice.representationNumber (2 * m) / 6 : ℕ) : ℤ)]

theorem brandt11IntM_zero : brandt11IntM 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brandt11IntM, gram1.representationNumber_lattice_zero,
      gram2.representationNumber_lattice_zero, gram12.representationNumber_lattice_zero]

/-- For every `m ≥ 1`, `(brandt11IntM m).map (Int.cast : ℤ → ℚ) = brandt11M m`. -/
theorem brandt11IntM_map_rat {m : ℕ} (hm : m ≠ 0) :
    (brandt11IntM m).map (Int.cast : ℤ → ℚ) = brandt11M m := by
  obtain ⟨q1, hq1⟩ := four_dvd_rep_gram1 hm
  obtain ⟨q2, hq2⟩ := six_dvd_rep_gram2 hm
  obtain ⟨q12a, hq12a⟩ := four_dvd_rep_gram12 hm
  obtain ⟨q12b, hq12b⟩ := six_dvd_rep_gram12 hm
  ext i j
  fin_cases i <;> fin_cases j
  · simp [brandt11IntM, brandt11M, hq1]
  · simp [brandt11IntM, brandt11M, hq12b]
  · simp [brandt11IntM, brandt11M, hq12a]
  · simp [brandt11IntM, brandt11M, hq2]

/-- Eisenstein projector `P_eis = !![3, 2; 3, 2]` and cusp projector `P_cusp = !![2, -2; -3, 3]`
at level `11` (`P_eis + P_cusp = 5 • 1`). -/
def projEis11 : Matrix (Fin 2) (Fin 2) ℤ := !![3, 2; 3, 2]
def projCusp11 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -3, 3]

/-- **Exact spectral projector decomposition of `5 • brandt11IntM m` for every `m : ℕ`.** -/
theorem five_smul_brandt11IntM (m : ℕ) :
    (5 : ℤ) • brandt11IntM m =
      sigma11 m • projEis11 + TauTrack.newform11 m • projCusp11 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [brandt11IntM_zero, sigma11, TauTrack.newform11_zero]
  · obtain ⟨a, ha⟩ := four_dvd_rep_gram1 hm
    obtain ⟨d, hd⟩ := six_dvd_rep_gram2 hm
    obtain ⟨c, hc⟩ := twelve_dvd_rep_gram12 hm
    have hrel := representationNumber_relation m
    have heis := representationNumber_eis hm
    have hcusp := representationNumber_one_sub_twelve m
    rw [ha, hd, hc] at hrel
    rw [ha, hc] at heis hcusp
    have ha_div : gram1.lattice.representationNumber (2 * m) / 4 = a := by omega
    have hd_div : gram2.lattice.representationNumber (2 * m) / 6 = d := by omega
    have hc6_div : gram12.lattice.representationNumber (2 * m) / 6 = 2 * c := by omega
    have hc4_div : gram12.lattice.representationNumber (2 * m) / 4 = 3 * c := by omega
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [brandt11IntM, projEis11, projCusp11, ha_div, hd_div, hc6_div, hc4_div] <;>
      omega

theorem brandt11IntM_comm (m n : ℕ) :
    brandt11IntM m * brandt11IntM n = brandt11IntM n * brandt11IntM m := by
  have hm := five_smul_brandt11IntM m
  have hn := five_smul_brandt11IntM n
  have h25 : (25 : ℤ) • (brandt11IntM m * brandt11IntM n) =
      (25 : ℤ) • (brandt11IntM n * brandt11IntM m) := by
    calc (25 : ℤ) • (brandt11IntM m * brandt11IntM n)
        = ((5 : ℤ) • brandt11IntM m) * ((5 : ℤ) • brandt11IntM n) := by
            rw [smul_mul_smul_comm]; norm_num
      _ = ((5 : ℤ) • brandt11IntM n) * ((5 : ℤ) • brandt11IntM m) := by
            rw [hm, hn]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis11, projCusp11, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (25 : ℤ) • (brandt11IntM n * brandt11IntM m) := by
            rw [smul_mul_smul_comm]; norm_num
  ext i j
  have hij := congrFun (congrFun h25 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **The genuine quaternion-order `BrandtSystem` at level `11` for ALL `m : ℕ`**, with half-unit
weights `w = ![2, 3]` and degree `sigma11 m`. -/
noncomputable def brandtTheta11 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ where
  w := ![2, 3]
  w_pos i := by fin_cases i <;> decide
  deg := sigma11
  B := brandt11IntM
  row_sum m i := by
    have h := five_smul_brandt11IntM m
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [projEis11, projCusp11] at h00 h01 h10 h11
    fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
  detailed_balance m i j := by
    have h := five_smul_brandt11IntM m
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [projEis11, projCusp11] at h01 h10
    fin_cases i <;> fin_cases j <;> simp <;> omega
  comm := brandt11IntM_comm

/-- For every `m ≥ 1`, `(brandtTheta11.B m).map (Int.cast : ℤ → ℚ) = brandt11M m`. -/
theorem brandtTheta11_map_rat {m : ℕ} (hm : m ≠ 0) :
    (brandtTheta11.B m).map (Int.cast : ℤ → ℚ) = brandt11M m :=
  brandt11IntM_map_rat hm

theorem brandtTheta11_mass : brandtTheta11.mass = 5 / 6 := by
  simp [CauchyDirichlet.BrandtSystem.mass, brandtTheta11, Fin.sum_univ_two]
  norm_num

theorem brandtTheta11_zero : brandtTheta11.B 0 = 0 :=
  brandt11IntM_zero

theorem brandtTheta11_one : brandtTheta11.B 1 = 1 := by
  have h := five_smul_brandt11IntM 1
  have hs1 : sigma11 1 = 1 := by decide
  rw [hs1, TauTrack.newform11_one] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [projEis11, projCusp11] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brandtTheta11] <;> omega

/-- Agreement of `brandtTheta11.B 2` with `CauchyDirichlet.BrandtSystem.brandt11.B false`. -/
theorem brandtTheta11_two :
    brandtTheta11.B 2 = CauchyDirichlet.BrandtSystem.brandt11.B false := by
  have h := (brandtTheta11_map_rat (m := 2) (by norm_num)).trans brandt11M_two
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at hij
  exact_mod_cast hij

/-- Agreement of `brandtTheta11.B 3` with `CauchyDirichlet.BrandtSystem.brandt11.B true`. -/
theorem brandtTheta11_three :
    brandtTheta11.B 3 = CauchyDirichlet.BrandtSystem.brandt11.B true := by
  have h := (brandtTheta11_map_rat (m := 3) (by norm_num)).trans brandt11M_three
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at hij
  exact_mod_cast hij

/-- Eisenstein right eigenvector `![1, 1]` of `brandtTheta11.B m` with eigenvalue `sigma11 m`. -/
theorem brandtTheta11_mulVec_eisenstein (m : ℕ) :
    (brandtTheta11.B m).mulVec ![1, 1] = sigma11 m • ![1, 1] := by
  ext i
  have hr := brandtTheta11.row_sum m i
  fin_cases i <;> simp [brandtTheta11, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr ⊢ <;>
    exact hr

/-- Cusp eigenvector `![2, -3]` of `brandtTheta11.B m` with integer eigenvalue `newform11 m`. -/
theorem brandtTheta11_mulVec_cusp (m : ℕ) :
    (brandtTheta11.B m).mulVec ![2, -3] = TauTrack.newform11 m • ![2, -3] := by
  have h := five_smul_brandt11IntM m
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [projEis11, projCusp11] at h00 h01 h10 h11
  ext i
  fin_cases i <;> simp [brandtTheta11, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega

/-- Cusp eigenvector `![2, -3]` of `brandtTheta11.B m` over `ℂ` with eigenvalue
`(qExpansion 1 TauTrack.eta11Form).coeff m`. -/
theorem brandtTheta11_mulVec_cusp_qExpansion (m : ℕ) :
    ((brandtTheta11.B m).map (Int.cast : ℤ → ℂ)).mulVec ![(2 : ℂ), -3] =
      (qExpansion 1 TauTrack.eta11Form).coeff m • ![(2 : ℂ), -3] := by
  rw [TauTrack.newform11_spec m]
  have h := brandtTheta11_mulVec_cusp m
  ext i
  have hi := congrArg (Int.cast : ℤ → ℂ) (congrFun h i)
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;>
    linear_combination hi

end BrandtSystem11

/-! ### Level 32: `brandtTheta32 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ` -/

section BrandtSystem32

open _root_.TauTrack.GrossZagier.TunnellQuaternions (gramR1 gramR2 gramI12 eis32 eis32Explicit
  eis32_eq coeff32 coeff32_apply coeff32_thetaForm representationNumber_R1_sub_I12
  representationNumber_relation32 brandt32M eta32FormGamma0 qExpansion_eta32FormGamma0_coeff
  card_units_R1 card_units_R2 isUnit_R1_iff isUnit_R2_iff I12_mul_R1_mem)

private instance : Finite TunnellQuaternions.R1ˣ :=
  Nat.finite_of_card_ne_zero (by rw [card_units_R1]; norm_num)

private instance : Finite TunnellQuaternions.R2ˣ :=
  Nat.finite_of_card_ne_zero (by rw [card_units_R2]; norm_num)

private theorem nrd_unit_R1_32 (u : TunnellQuaternions.R1.toSubringˣ) :
    nrd ((u : TunnellQuaternions.R1.toSubring) : TunnellQuaternions.B2) = 1 := by
  let u' : TunnellQuaternions.R1ˣ :=
    { val := u.val
      inv := u.inv
      val_inv := u.val_inv
      inv_val := u.inv_val }
  exact (isUnit_R1_iff (u' : TunnellQuaternions.R1)).mp u'.isUnit

private theorem nrd_unit_R2_32 (u : TunnellQuaternions.R2.toSubringˣ) :
    nrd ((u : TunnellQuaternions.R2.toSubring) : TunnellQuaternions.B2) = 1 := by
  let u' : TunnellQuaternions.R2ˣ :=
    { val := u.val
      inv := u.inv
      val_inv := u.val_inv
      inv_val := u.inv_val }
  exact (isUnit_R2_iff (u' : TunnellQuaternions.R2)).mp u'.isUnit

private def unitsToSubringEquiv32_R1 :
    TunnellQuaternions.R1ˣ ≃ TunnellQuaternions.R1.toSubringˣ where
  toFun u := ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
  invFun u := ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def unitsToSubringEquiv32_R2 :
    TunnellQuaternions.R2ˣ ≃ TunnellQuaternions.R2.toSubringˣ where
  toFun u := ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
  invFun u := ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite TunnellQuaternions.R1.toSubringˣ :=
  Finite.of_equiv _ unitsToSubringEquiv32_R1

private instance : Finite TunnellQuaternions.R2.toSubringˣ :=
  Finite.of_equiv _ unitsToSubringEquiv32_R2

/-- **`6 ∣ r_{R₁}(2m)`** for every `m ≥ 1` at level `32`, from `#R₁ˣ = 6` acting freely on
nonzero shells of `R₁`. -/
theorem six_dvd_rep_gramR1 {m : ℕ} (hm : m ≠ 0) :
    6 ∣ gramR1.lattice.representationNumber (2 * m) := by
  have hcard : Nat.card TunnellQuaternions.R1.toSubringˣ = 6 := by
    rw [← Nat.card_congr unitsToSubringEquiv32_R1, card_units_R1]
  rw [rep_gramR1_eq_quat, ← hcard]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num)
    TunnellQuaternions.R1.toSubring nrd_unit_R1_32
    TunnellQuaternions.R1.toSubring.toAddSubgroup
    (fun _ hx _ hr ↦ TunnellQuaternions.R1.mul_mem hx hr) (by positivity)

/-- **`6 ∣ r_{I₁₂}(2m)`** for every `m ≥ 1` at level `32`, from `#R₁ˣ = 6` acting freely on the
right of `I₁₂`. -/
theorem six_dvd_rep_gramI12 {m : ℕ} (hm : m ≠ 0) :
    6 ∣ gramI12.lattice.representationNumber (2 * m) := by
  have hcard : Nat.card TunnellQuaternions.R1.toSubringˣ = 6 := by
    rw [← Nat.card_congr unitsToSubringEquiv32_R1, card_units_R1]
  rw [rep_gramI12_eq_quat, ← hcard]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num)
    TunnellQuaternions.R1.toSubring nrd_unit_R1_32
    TunnellQuaternions.I12 (fun _ hx _ hr ↦ I12_mul_R1_mem hx hr) (by positivity)

/-- **`2 ∣ r_{I₁₂}(2m)`** for every `m ≥ 1` at level `32`. -/
theorem two_dvd_rep_gramI12 {m : ℕ} (hm : m ≠ 0) :
    2 ∣ gramI12.lattice.representationNumber (2 * m) :=
  dvd_trans (by norm_num : 2 ∣ 6) (six_dvd_rep_gramI12 hm)

/-- **`2 ∣ r_{R₂}(2m)`** for every `m ≥ 1` at level `32`, from `#R₂ˣ = 2` acting freely on
nonzero shells of `R₂`. -/
theorem two_dvd_rep_gramR2 {m : ℕ} (hm : m ≠ 0) :
    2 ∣ gramR2.lattice.representationNumber (2 * m) := by
  have hcard : Nat.card TunnellQuaternions.R2.toSubringˣ = 2 := by
    rw [← Nat.card_congr unitsToSubringEquiv32_R2, card_units_R2]
  rw [rep_gramR2_eq_quat, ← hcard]
  exact natCard_units_dvd_rightShell (by norm_num) (by norm_num)
    TunnellQuaternions.R2.toSubring nrd_unit_R2_32
    TunnellQuaternions.R2.toSubring.toAddSubgroup
    (fun _ hx _ hr ↦ TunnellQuaternions.R2.mul_mem hx hr) (by positivity)

/-- The level-`32` Pizer Eisenstein degree sequence `sigma32 m`:
`σ₁(m) - 3 σ₁(m/2) + 6 σ₁(m/4) - 12 σ₁(m/8) + 24 σ₁(m/16) - 32 σ₁(m/32)`. -/
def sigma32 (m : ℕ) : ℤ :=
  (σ 1 m : ℤ) -
    (if 2 ∣ m then 3 * (σ 1 (m / 2) : ℤ) else 0) +
    (if 4 ∣ m then 6 * (σ 1 (m / 4) : ℤ) else 0) -
    (if 8 ∣ m then 12 * (σ 1 (m / 8) : ℤ) else 0) +
    (if 16 ∣ m then 24 * (σ 1 (m / 16) : ℤ) else 0) -
    (if 32 ∣ m then 32 * (σ 1 (m / 32) : ℤ) else 0)

theorem sigma32_zero : sigma32 0 = 0 := by decide

theorem sigma32_one : sigma32 1 = 1 := by decide

/-- **`r_{R₁}(2m) + 3 · r_{I₁₂}(2m) = 6 · sigma32 m`** for every `m ≥ 1`. -/
theorem representationNumber_eis32 {m : ℕ} (hm : m ≠ 0) :
    (gramR1.lattice.representationNumber (2 * m) : ℤ) +
      3 * (gramI12.lattice.representationNumber (2 * m) : ℤ) = 6 * sigma32 m := by
  have h := congrArg (coeff32 m) eis32_eq
  rw [eis32, eis32Explicit, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    coeff32_thetaForm, coeff32_thetaForm] at h
  simp only [coeff32_apply, qExpansion_coeff_correctedE2AtLevel, hm, ↓reduceIte,
    smul_eq_mul] at h
  have h' : (((gramR1.lattice.representationNumber (2 * m) : ℤ) +
      3 * (gramI12.lattice.representationNumber (2 * m) : ℤ) : ℤ) : ℂ) =
      ((6 * sigma32 m : ℤ) : ℂ) := by
    rw [sigma32]
    push_cast
    by_cases h2 : 2 ∣ m <;> by_cases h4 : 4 ∣ m <;> by_cases h8 : 8 ∣ m <;>
      by_cases h16 : 16 ∣ m <;> by_cases h32 : 32 ∣ m <;>
      simp only [h2, h4, h8, h16, h32, ↓reduceIte] at h ⊢ <;>
      linear_combination 6 * h
  exact_mod_cast h'

/-- Integer Brandt matrix `B₃₂(m) = !![r₁(2m)/6, r₁₂(2m)/2; r₁₂(2m)/6, r₂(2m)/2]` for all `m : ℕ`
(with `B₃₂(0) = 0`). -/
noncomputable def brandt32IntM (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![((gramR1.lattice.representationNumber (2 * m) / 6 : ℕ) : ℤ),
     ((gramI12.lattice.representationNumber (2 * m) / 2 : ℕ) : ℤ);
     ((gramI12.lattice.representationNumber (2 * m) / 6 : ℕ) : ℤ),
     ((gramR2.lattice.representationNumber (2 * m) / 2 : ℕ) : ℤ)]

theorem brandt32IntM_zero : brandt32IntM 0 = 0 := by
  have e1 : gramR1.lattice.representationNumber 0 = 1 :=
    (gramR1.representationNumber_eq_shellCount 0 0 0 0 0
      (by simp) (by simp) (by simp) (by simp)).trans (by decide)
  have e2 : gramR2.lattice.representationNumber 0 = 1 :=
    (gramR2.representationNumber_eq_shellCount 0 0 0 0 0
      (by simp) (by simp) (by simp) (by simp)).trans (by decide)
  have e12 : gramI12.lattice.representationNumber 0 = 1 :=
    (gramI12.representationNumber_eq_shellCount 0 0 0 0 0
      (by simp) (by simp) (by simp) (by simp)).trans (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brandt32IntM, e1, e2, e12]

/-- For every `m ≥ 1`, `(brandt32IntM m).map (Int.cast : ℤ → ℚ) = brandt32M m`. -/
theorem brandt32IntM_map_rat {m : ℕ} (hm : m ≠ 0) :
    (brandt32IntM m).map (Int.cast : ℤ → ℚ) = brandt32M m := by
  obtain ⟨q1, hq1⟩ := six_dvd_rep_gramR1 hm
  obtain ⟨q2, hq2⟩ := two_dvd_rep_gramR2 hm
  obtain ⟨q12, hq12⟩ := six_dvd_rep_gramI12 hm
  have hq12_2 : gramI12.lattice.representationNumber (2 * m) = 2 * (3 * q12) := by omega
  ext i j
  fin_cases i <;> fin_cases j
  · simp [brandt32IntM, brandt32M, hq1]
  · simp [brandt32IntM, brandt32M, hq12_2]
  · simp [brandt32IntM, brandt32M, hq12]
  · simp [brandt32IntM, brandt32M, hq2]

/-- Eisenstein projector `P_eis = !![1, 3; 1, 3]` and cusp projector `P_cusp = !![3, -3; -1, 1]`
at level `32` (`P_eis + P_cusp = 4 • 1`). -/
def projEis32 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 3; 1, 3]
def projCusp32 : Matrix (Fin 2) (Fin 2) ℤ := !![3, -3; -1, 1]

/-- **Exact spectral projector decomposition of `4 • brandt32IntM m` for every `m : ℕ`.** -/
theorem four_smul_brandt32IntM (m : ℕ) :
    (4 : ℤ) • brandt32IntM m =
      sigma32 m • projEis32 + TauTrack.CMCurves.eta32Series.coeff m • projCusp32 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [brandt32IntM_zero, sigma32_zero, TauTrack.BirchSwinnertonDyerCM.coeff_eta32Series_zero]
  · obtain ⟨a, ha⟩ := six_dvd_rep_gramR1 hm
    obtain ⟨d, hd⟩ := two_dvd_rep_gramR2 hm
    obtain ⟨c, hc⟩ := six_dvd_rep_gramI12 hm
    have hrel := representationNumber_relation32 m
    have heis := representationNumber_eis32 hm
    have hcusp := representationNumber_R1_sub_I12 m
    rw [ha, hd, hc] at hrel
    rw [ha, hc] at heis hcusp
    have ha_div : gramR1.lattice.representationNumber (2 * m) / 6 = a := by omega
    have hd_div : gramR2.lattice.representationNumber (2 * m) / 2 = d := by omega
    have hc2_div : gramI12.lattice.representationNumber (2 * m) / 2 = 3 * c := by omega
    have hc6_div : gramI12.lattice.representationNumber (2 * m) / 6 = c := by omega
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [brandt32IntM, projEis32, projCusp32, ha_div, hd_div, hc2_div, hc6_div] <;>
      omega

theorem brandt32IntM_comm (m n : ℕ) :
    brandt32IntM m * brandt32IntM n = brandt32IntM n * brandt32IntM m := by
  have hm := four_smul_brandt32IntM m
  have hn := four_smul_brandt32IntM n
  have h16 : (16 : ℤ) • (brandt32IntM m * brandt32IntM n) =
      (16 : ℤ) • (brandt32IntM n * brandt32IntM m) := by
    calc (16 : ℤ) • (brandt32IntM m * brandt32IntM n)
        = ((4 : ℤ) • brandt32IntM m) * ((4 : ℤ) • brandt32IntM n) := by
            rw [smul_mul_smul_comm]; norm_num
      _ = ((4 : ℤ) • brandt32IntM n) * ((4 : ℤ) • brandt32IntM m) := by
            rw [hm, hn]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis32, projCusp32, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (16 : ℤ) • (brandt32IntM n * brandt32IntM m) := by
            rw [smul_mul_smul_comm]; norm_num
  ext i j
  have hij := congrFun (congrFun h16 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **The genuine Pizer quaternion-order `BrandtSystem` at level `32` for ALL `m : ℕ`**, with
half-unit weights `w = ![3, 1]` and degree `sigma32 m`. -/
noncomputable def brandtTheta32 : CauchyDirichlet.BrandtSystem (Fin 2) ℕ where
  w := ![3, 1]
  w_pos i := by fin_cases i <;> decide
  deg := sigma32
  B := brandt32IntM
  row_sum m i := by
    have h := four_smul_brandt32IntM m
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [projEis32, projCusp32] at h00 h01 h10 h11
    fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
  detailed_balance m i j := by
    have h := four_smul_brandt32IntM m
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [projEis32, projCusp32] at h01 h10
    fin_cases i <;> fin_cases j <;> simp <;> omega
  comm := brandt32IntM_comm

/-- For every `m ≥ 1`, `(brandtTheta32.B m).map (Int.cast : ℤ → ℚ) = brandt32M m`. -/
theorem brandtTheta32_map_rat {m : ℕ} (hm : m ≠ 0) :
    (brandtTheta32.B m).map (Int.cast : ℤ → ℚ) = brandt32M m :=
  brandt32IntM_map_rat hm

theorem brandtTheta32_mass : brandtTheta32.mass = 4 / 3 := by
  simp [CauchyDirichlet.BrandtSystem.mass, brandtTheta32, Fin.sum_univ_two]
  norm_num

theorem brandtTheta32_zero : brandtTheta32.B 0 = 0 :=
  brandt32IntM_zero

theorem brandtTheta32_one : brandtTheta32.B 1 = 1 := by
  have h := four_smul_brandt32IntM 1
  rw [sigma32_one, TauTrack.BirchSwinnertonDyerCM.coeff_eta32Series_one] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [projEis32, projCusp32] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brandtTheta32] <;> omega

/-- Eisenstein right eigenvector `![1, 1]` of `brandtTheta32.B m` with eigenvalue `sigma32 m`. -/
theorem brandtTheta32_mulVec_eisenstein (m : ℕ) :
    (brandtTheta32.B m).mulVec ![1, 1] = sigma32 m • ![1, 1] := by
  ext i
  have hr := brandtTheta32.row_sum m i
  fin_cases i <;> simp [brandtTheta32, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr ⊢ <;>
    exact hr

/-- Cusp eigenvector `![3, -1]` of `brandtTheta32.B m` with integer eigenvalue
`eta32Series.coeff m`. -/
theorem brandtTheta32_mulVec_cusp (m : ℕ) :
    (brandtTheta32.B m).mulVec ![3, -1] = TauTrack.CMCurves.eta32Series.coeff m • ![3, -1] := by
  have h := four_smul_brandt32IntM m
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [projEis32, projCusp32] at h00 h01 h10 h11
  ext i
  fin_cases i <;> simp [brandtTheta32, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega

/-- Cusp eigenvector `![3, -1]` of `brandtTheta32.B m` over `ℂ` with eigenvalue
`(qExpansion 1 eta32FormGamma0).coeff m`. -/
theorem brandtTheta32_mulVec_cusp_qExpansion (m : ℕ) :
    ((brandtTheta32.B m).map (Int.cast : ℤ → ℂ)).mulVec ![(3 : ℂ), -1] =
      (qExpansion 1 eta32FormGamma0).coeff m • ![(3 : ℂ), -1] := by
  rw [qExpansion_eta32FormGamma0_coeff m]
  have h := brandtTheta32_mulVec_cusp m
  ext i
  have hi := congrArg (Int.cast : ℤ → ℂ) (congrFun h i)
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;>
    linear_combination hi

end BrandtSystem32

/-! ### Level 37: Linking `brandtTheta37` to genuine `(R₁, R₂, R₃)` bimodule counts -/

section BrandtSystem37Link

/-- The indexed family of maximal orders `(R₁, R₂, R₃)` of `B₃₇`. -/
def O37 : Fin 3 → Subring B37 := ![R1, R2, R3]

/-- The indexed bases `(basisR1, basisR2, basisR3)` of `(R₁, R₂, R₃)`. -/
def basisO37 : Fin 3 → Fin 4 → B37 := ![basisR1, basisR2, basisR3]

/-- Conjugate `(R₂, R₁)`-ideal `I₂₁ = star(I₁₂)` of reduced norm `2`. -/
def I21_37 : AddSubgroup B37 where
  carrier := star '' (I12_37 : Set B37)
  zero_mem' := ⟨0, I12_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I12_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I12_37.neg_mem hx, star_neg x⟩

/-- Conjugate `(R₃, R₁)`-ideal `I₃₁ = star(I₁₃)` of reduced norm `2`. -/
def I31_37 : AddSubgroup B37 where
  carrier := star '' (I13_37 : Set B37)
  zero_mem' := ⟨0, I13_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I13_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I13_37.neg_mem hx, star_neg x⟩

/-- Conjugate `(R₃, R₂)`-bimodule `I₃₂ = star(I₂₃)` of reduced norm `1`. -/
def I32_37 : AddSubgroup B37 where
  carrier := star '' (I23_37 : Set B37)
  zero_mem' := ⟨0, I23_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I23_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I23_37.neg_mem hx, star_neg x⟩

/-- The full `3 × 3` matrix of genuine `(O₃₇ i, O₃₇ j)`-bimodules `Iᵢ⁻¹ Iⱼ` in `B₃₇`. -/
def bimod37 : Fin 3 → Fin 3 → AddSubgroup B37
  | 0, 0 => R1.toAddSubgroup
  | 0, 1 => I12_37
  | 0, 2 => I13_37
  | 1, 0 => I21_37
  | 1, 1 => R2.toAddSubgroup
  | 1, 2 => I23_37
  | 2, 0 => I31_37
  | 2, 1 => I32_37
  | 2, 2 => R3.toAddSubgroup

/-- The reduced norm `N(bimod37 i j) ∈ {1, 2}` of each representative bimodule. -/
def bimodNorm37 : Fin 3 → Fin 3 → ℕ
  | 0, 1 | 0, 2 | 1, 0 | 2, 0 => 2
  | _, _ => 1

/-- Every `bimod37 i j` is a genuine left `(O37 i)`-module and right `(O37 j)`-module. -/
theorem bimod37_mul_mem (i j : Fin 3) {r₁ x r₂ : B37}
    (hr₁ : r₁ ∈ O37 i) (hx : x ∈ bimod37 i j) (hr₂ : r₂ ∈ O37 j) :
    r₁ * x * r₂ ∈ bimod37 i j := by
  fin_cases i <;> fin_cases j <;> dsimp [O37, bimod37] at hr₁ hx hr₂ ⊢
  · exact R1.mul_mem (R1.mul_mem hr₁ hx) hr₂
  · exact I12_37_mul_R2 (R1_mul_mem_I12_37 hr₁ hx) hr₂
  · exact I13_37_mul_R3 (R1_mul_mem_I13_37 hr₁ hx) hr₂
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I12_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I12_37_mul_R2 (R1_mul_mem_I12_37 (star_mem_R1_37 hr₂) hy) (star_mem_R2_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · exact R2.mul_mem (R2.mul_mem hr₁ hx) hr₂
  · exact I23_37_mul_R3 (R2_mul_mem_I23_37 hr₁ hx) hr₂
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I13_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I13_37_mul_R3 (R1_mul_mem_I13_37 (star_mem_R1_37 hr₂) hy) (star_mem_R3_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I23_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I23_37_mul_R3 (R2_mul_mem_I23_37 (star_mem_R2_37 hr₂) hy) (star_mem_R3_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · exact R3.mul_mem (R3.mul_mem hr₁ hx) hr₂

private theorem ncard_star_shell37 (M Mstar : AddSubgroup B37)
    (hMstar : (Mstar : Set B37) = star '' (M : Set B37)) (c : ℚ) :
    {q : Mstar | nrd (q : B37) = c}.ncard = {q : M | nrd (q : B37) = c}.ncard := by
  let e : M ≃ Mstar :=
    { toFun := fun q ↦ ⟨star (q : B37), by rw [← SetLike.mem_coe, hMstar]; exact ⟨q, q.2, rfl⟩⟩
      invFun := fun q ↦ ⟨star (q : B37), by
        have hq : (q : B37) ∈ star '' (M : Set B37) := by
          rw [← hMstar]; exact q.2
        obtain ⟨y, hy, hyq⟩ := hq
        simpa [← hyq] using hy⟩
      left_inv := fun q ↦ Subtype.ext (star_star (q : B37))
      right_inv := fun q ↦ Subtype.ext (star_star (q : B37)) }
  have himg : (e : M → Mstar) '' {q : M | nrd (q : B37) = c} =
      {q : Mstar | nrd (q : B37) = c} := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show nrd (star (y : B37)) = c
      rw [nrd_star_quat, hy]
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      show nrd (star (q : B37)) = c
      rw [nrd_star_quat, hq]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

theorem brandtTheta37_mass : brandtTheta37.mass = 3 := by
  simp [CauchyDirichlet.BrandtSystem.mass, brandtTheta37, Fin.sum_univ_three]
  norm_num

theorem brandtTheta37_zero : brandtTheta37.B 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brandtTheta37, brandt37M, brandtMat, halfRep_zero]

/-- Agreement of `brandtTheta37.B` with `CauchyDirichlet.BrandtSystem.brandt37` at `m = 2, 3`. -/
theorem brandtTheta37_eq_table :
    brandtTheta37.B 2 = CauchyDirichlet.BrandtSystem.brandt37.B false ∧
      brandtTheta37.B 3 = CauchyDirichlet.BrandtSystem.brandt37.B true :=
  ⟨brandtTheta37_two, brandtTheta37_three⟩

/-- **Genuine quaternion bimodule count theorem for `brandtTheta37`**: for every `i, j : Fin 3`
and every `m ≥ 1`, `#(O₃₇ j)ˣ · B₃₇(m)ᵢⱼ` equals the number of elements `q ∈ bimod37 i j` of
reduced norm `N(bimod37 i j) · m`. -/
theorem brandtTheta37_entry_eq_quatCount (i j : Fin 3) {m : ℕ} (hm : m ≠ 0) :
    (Nat.card (O37 j)ˣ : ℤ) * brandtTheta37.B m i j =
      ({q : bimod37 i j | nrd (q : B37) = ((bimodNorm37 i j * m : ℕ) : ℚ)}.ncard : ℤ) := by
  have hu : Nat.card (O37 j)ˣ = 2 := by
    fin_cases j
    · exact card_units_R1_37
    · exact card_units_R2_37
    · exact card_units_R3_37
  rw [hu]
  fin_cases i <;> fin_cases j <;>
    (dsimp [brandtTheta37, brandt37M, brandtMat, bimod37, bimodNorm37]; push_cast; try simp only [one_mul])
  · exact_mod_cast (two_mul_halfRep gramA hm).trans (rep_gramA_eq_quat_R1 m)
  · exact_mod_cast (two_mul_halfRep gramB hm).trans (rep_gramB_eq_quat_I12 m)
  · exact_mod_cast (two_mul_halfRep gramB hm).trans (rep_gramB_eq_quat_I13 m)
  · rw [ncard_star_shell37 I12_37 I21_37 rfl]
    exact_mod_cast (two_mul_halfRep gramB hm).trans (rep_gramB_eq_quat_I12 m)
  · exact_mod_cast (two_mul_halfRep gramC hm).trans (rep_gramC_eq_quat_R2 m)
  · exact_mod_cast (two_mul_halfRep gramD hm).trans (rep_gramD_eq_quat_I23 m)
  · rw [ncard_star_shell37 I13_37 I31_37 rfl]
    exact_mod_cast (two_mul_halfRep gramB hm).trans (rep_gramB_eq_quat_I13 m)
  · rw [ncard_star_shell37 I23_37 I32_37 rfl]
    exact_mod_cast (two_mul_halfRep gramD hm).trans (rep_gramD_eq_quat_I23 m)
  · exact_mod_cast (two_mul_halfRep gramC hm).trans (rep_gramC_eq_quat_R3 m)

end BrandtSystem37Link

/-! ## Section 3: Unconditional Conjugate Ternary Theta Equality at Level `37` -/

section ConjugateTernaryTheta37

/-- **Gross's intrinsic trace-zero ternary lattice** `L₀(O₃₇ i) = {z ∈ ℤ + 2 O₃₇ i | z.re = 0}`
associated to the maximal order `O₃₇ i` (`i : Fin 3`, i.e., `R₁, R₂, R₃ ⊂ B₃₇`). -/
def grossTraceZero37 (i : Fin 3) : AddSubgroup B37 where
  carrier := {z : B37 | (∃ a : ℤ, ∃ q ∈ O37 i, z = (a : B37) + (2 : ℤ) • q) ∧ z.re = 0}
  zero_mem' := ⟨⟨0, 0, (O37 i).zero_mem, by simp⟩, rfl⟩
  add_mem' := by
    rintro z₁ z₂ ⟨⟨a₁, q₁, hq₁, hz₁_eq⟩, hz₁⟩ ⟨⟨a₂, q₂, hq₂, hz₂_eq⟩, hz₂⟩
    refine ⟨⟨a₁ + a₂, q₁ + q₂, (O37 i).add_mem hq₁ hq₂, ?_⟩, ?_⟩
    · rw [hz₁_eq, hz₂_eq]; push_cast; rw [smul_add]; abel
    · rw [QuaternionAlgebra.re_add, hz₁, hz₂, add_zero]
  neg_mem' := by
    rintro z ⟨⟨a, q, hq, hz_eq⟩, hz⟩
    refine ⟨⟨-a, -q, (O37 i).neg_mem hq, ?_⟩, ?_⟩
    · rw [hz_eq]; push_cast; rw [smul_neg]; abel
    · rw [QuaternionAlgebra.re_neg, hz, neg_zero]

/-- Explicit norm-preserving `ℤ`-linear equivalence `grossTraceZero37 1 ≃ₗ[ℤ] grossTraceZero37 2`
induced directly by the inner automorphism `j37Conj` (`R₂ ↔ R₃`) of `B₃₇`. -/
def grossTraceZero37ConjEquiv : grossTraceZero37 1 ≃ₗ[ℤ] grossTraceZero37 2 :=
  addEquivToIntLinearEquiv
    { toFun := fun z ↦ ⟨j37Conj (z : B37), by
        obtain ⟨⟨a, q, hq, hzq⟩, hre⟩ := z.2
        refine ⟨⟨a, j37Conj q, j37Conj_mem_R3_iff.mpr hq, ?_⟩, ?_⟩
        · rw [hzq, map_add, map_intCast, map_zsmul]
        · rw [j37Conj_re, hre]⟩
      invFun := fun z ↦ ⟨j37Conj (z : B37), by
        obtain ⟨⟨a, q, hq, hzq⟩, hre⟩ := z.2
        refine ⟨⟨a, j37Conj q, j37Conj_mem_R2_iff.mpr hq, ?_⟩, ?_⟩
        · rw [hzq, map_add, map_intCast, map_zsmul]
        · rw [j37Conj_re, hre]⟩
      left_inv := fun z ↦ Subtype.ext (j37Conj_invol (z : B37))
      right_inv := fun z ↦ Subtype.ext (j37Conj_invol (z : B37))
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add j37Conj (z₁ : B37) (z₂ : B37)) }

@[simp]
theorem coe_grossTraceZero37ConjEquiv (z : grossTraceZero37 1) :
    (grossTraceZero37ConjEquiv z : B37) = j37Conj (z : B37) :=
  rfl

/-- `grossTraceZero37ConjEquiv` preserves reduced norm identically. -/
@[simp]
theorem nrd_grossTraceZero37ConjEquiv (z : grossTraceZero37 1) :
    nrd (grossTraceZero37ConjEquiv z : B37) = nrd (z : B37) :=
  nrd_j37Conj (z : B37)

/-- The trace shift `sᵢ(y)` on `O₃₇ i / ℤ` (`y₀, y₁, y₂` coordinates on basis elements `1, 2, 3`). -/
def traceShift37 : Fin 3 → (Fin 3 → ℤ) → ℤ
  | 0, y => y 1 + y 2
  | 1, y => y 0 + y 2
  | 2, y => y 0 + y 2

/-- Gross's ternary matrix `SA` (`i = 0`) and `SC` (`i = 1, 2`). -/
def grossTernaryMat37 : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => SA
  | 1 => SC
  | 2 => SC

theorem mem_O37_iff (i : Fin 3) (q : B37) :
    q ∈ O37 i ↔ ∃ x : Fin 4 → ℤ, ofCoord (basisO37 i) x = q := by
  fin_cases i <;> rfl

theorem two_mul_re_O37 (i : Fin 3) (x : Fin 4 → ℤ) :
    2 * (ofCoord (basisO37 i) x).re =
      ((2 * x 0 + traceShift37 i ![x 1, x 2, x 3] : ℤ) : ℚ) := by
  fin_cases i
  · dsimp [basisO37, traceShift37]; rw [two_mul_re_R1 x]; push_cast; ring
  · dsimp [basisO37, traceShift37]; rw [two_mul_re_R2 x]; push_cast; ring
  · dsimp [basisO37, traceShift37]; rw [two_mul_re_R3 x]; push_cast; ring

private theorem nrd_traceZero_pure (q : B37) :
    nrd ((-2 * q.re) • (1 : B37) + (2 : ℤ) • q) = 4 * nrd q - (2 * q.re) ^ 2 := by
  have h2 : (2 : ℤ) • q = (2 : ℚ) • q := (Int.cast_smul_eq_zsmul ℚ 2 q).symm
  rw [h2]
  simp [nrd]
  ring

/-- Explicit coordinate `ℤ`-linear equivalence `(Fin 3 → ℤ) ≃ₗ[ℤ] grossTraceZero37 i` sending
`y` to `-tr(q_y) + 2 q_y` (`q_y = y₀ b₁ + y₁ b₂ + y₂ b₃`). -/
noncomputable def grossTraceZero37CoordEquiv (i : Fin 3) :
    (Fin 3 → ℤ) ≃ₗ[ℤ] grossTraceZero37 i :=
  addEquivToIntLinearEquiv <|
    AddEquiv.ofBijective
      ({ toFun := fun y ↦
          ⟨((-traceShift37 i y : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, y 0, y 1, y 2], by
            refine ⟨⟨-traceShift37 i y, ofCoord (basisO37 i) ![0, y 0, y 1, y 2],
              (mem_O37_iff i _).mpr ⟨![0, y 0, y 1, y 2], rfl⟩, rfl⟩, ?_⟩
            have htr := two_mul_re_O37 i ![0, y 0, y 1, y 2]
            have h2 : (2 : ℤ) • ofCoord (basisO37 i) ![0, y 0, y 1, y 2] =
                (2 : ℚ) • ofCoord (basisO37 i) ![0, y 0, y 1, y 2] :=
              (Int.cast_smul_eq_zsmul ℚ 2 _).symm
            rw [h2]
            simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_intCast,
              QuaternionAlgebra.re_smul, smul_eq_mul]
            have htr' : 2 * (ofCoord (basisO37 i) ![0, y 0, y 1, y 2]).re =
                (traceShift37 i y : ℚ) := by
              have heq : (![y 0, y 1, y 2] : Fin 3 → ℤ) = y := by
                ext k; fin_cases k <;> rfl
              simpa [heq] using htr
            push_cast
            linarith⟩
         map_zero' := by
          apply Subtype.ext
          have hs0 : traceShift37 i 0 = 0 := by fin_cases i <;> simp [traceShift37]
          have hv0 : (![(0 : ℤ), 0, 0, 0] : Fin 4 → ℤ) = 0 := by
            ext k; fin_cases k <;> rfl
          change (((-traceShift37 i 0 : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, 0, 0, 0]) = 0
          rw [hs0, hv0, ofCoord_zero]
          simp
         map_add' := fun y₁ y₂ ↦ by
          apply Subtype.ext
          have hs : traceShift37 i (y₁ + y₂) = traceShift37 i y₁ + traceShift37 i y₂ := by
            fin_cases i <;> simp [traceShift37] <;> ring
          have hv : (![0, (y₁ + y₂) 0, (y₁ + y₂) 1, (y₁ + y₂) 2] : Fin 4 → ℤ) =
              ![0, y₁ 0, y₁ 1, y₁ 2] + ![0, y₂ 0, y₂ 1, y₂ 2] := by
            ext k; fin_cases k <;> simp
          change (((-traceShift37 i (y₁ + y₂) : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, (y₁ + y₂) 0, (y₁ + y₂) 1, (y₁ + y₂) 2]) =
            (((-traceShift37 i y₁ : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, y₁ 0, y₁ 1, y₁ 2]) +
            (((-traceShift37 i y₂ : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, y₂ 0, y₂ 1, y₂ 2])
          rw [hs, hv, ofCoord_add, smul_add]
          push_cast
          abel } : (Fin 3 → ℤ) →+ grossTraceZero37 i)
      ⟨fun y₁ y₂ h ↦ by
        have hval : ((-traceShift37 i y₁ : ℤ) : B37) +
            (2 : ℤ) • ofCoord (basisO37 i) ![0, y₁ 0, y₁ 1, y₁ 2] =
            ((-traceShift37 i y₂ : ℤ) : B37) +
            (2 : ℤ) • ofCoord (basisO37 i) ![0, y₂ 0, y₂ 1, y₂ 2] :=
          congrArg Subtype.val h
        have h1 : (basisO37 i) 0 = 1 := by fin_cases i <;> simp [basisO37, basisR1, basisR2, basisR3]
        have hcoord : ∀ y : Fin 3 → ℤ,
            ((-traceShift37 i y : ℤ) : B37) +
              (2 : ℤ) • ofCoord (basisO37 i) ![0, y 0, y 1, y 2] =
            ofCoord (basisO37 i) ![-traceShift37 i y, 2 * y 0, 2 * y 1, 2 * y 2] := by
          intro y
          rw [← Int.cast_smul_eq_zsmul ℚ 2]
          simp [ofCoord, Fin.sum_univ_four, h1]
          ext <;> simp <;> ring
        rw [hcoord y₁, hcoord y₂] at hval
        have hinj : Function.Injective (ofCoord (basisO37 i)) := by
          fin_cases i
          · exact ofCoord_R1_37_injective
          · exact ofCoord_R2_37_injective
          · exact ofCoord_R3_37_injective
        have hv := hinj hval
        have h0 : y₁ 0 = y₂ 0 := by have := congrFun hv 1; simp at this; omega
        have h1' : y₁ 1 = y₂ 1 := by have := congrFun hv 2; simp at this; omega
        have h2' : y₁ 2 = y₂ 2 := by have := congrFun hv 3; simp at this; omega
        ext k
        fin_cases k
        · exact h0
        · exact h1'
        · exact h2',
       fun ⟨z, ⟨a, q, hq, hzq⟩, hre⟩ ↦ by
        obtain ⟨x, rfl⟩ := (mem_O37_iff i q).mp hq
        let y : Fin 3 → ℤ := ![x 1, x 2, x 3]
        have h1 : (basisO37 i) 0 = 1 := by
          fin_cases i <;> simp [basisO37, basisR1, basisR2, basisR3]
        have hsplit : ofCoord (basisO37 i) x =
            ((x 0 : ℤ) : B37) + ofCoord (basisO37 i) ![0, y 0, y 1, y 2] := by
          simp [ofCoord, Fin.sum_univ_four, h1, y]
          (ext <;> simp); ring
        have hzq' : z = ((a + 2 * x 0 : ℤ) : B37) +
            (2 : ℤ) • ofCoord (basisO37 i) ![0, y 0, y 1, y 2] := by
          have h2x : ((a + 2 * x 0 : ℤ) : B37) =
              (a : B37) + ((x 0 : ℤ) : B37) + ((x 0 : ℤ) : B37) := by
            push_cast
            rw [two_mul, ← add_assoc]
          rw [hzq, hsplit, smul_add, two_zsmul ((x 0 : ℤ) : B37), h2x]
          abel
        have ha : a + 2 * x 0 = -traceShift37 i y := by
          have htr : 2 * (ofCoord (basisO37 i) ![0, y 0, y 1, y 2]).re =
              (traceShift37 i y : ℚ) := by
            simpa [y] using two_mul_re_O37 i ![0, x 1, x 2, x 3]
          have hre' := congrArg QuaternionAlgebra.re hzq'
          rw [hre, ← Int.cast_smul_eq_zsmul ℚ 2] at hre'
          simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_intCast,
            QuaternionAlgebra.re_smul, smul_eq_mul] at hre'
          have hq' : ((a + 2 * x 0 : ℤ) : ℚ) = ((-traceShift37 i y : ℤ) : ℚ) := by
            push_cast at hre' ⊢
            linarith
          exact_mod_cast hq'
        refine ⟨y, Subtype.ext ?_⟩
        dsimp only
        rw [hzq', ha]
        rfl⟩

/-- **Reduced norm on `grossTraceZero37 i` equals Gross's ternary quadratic form `SA` (`i = 0`)
and `SC` (`i = 1, 2`).** -/
theorem nrd_grossTraceZero37CoordEquiv (i : Fin 3) (y : Fin 3 → ℤ) :
    nrd (grossTraceZero37CoordEquiv i y : B37) =
      (tf (grossTernaryMat37 i) (y 0) (y 1) (y 2) : ℚ) := by
  set q := ofCoord (basisO37 i) ![0, y 0, y 1, y 2] with hq_def
  have htr : (traceShift37 i y : ℚ) = 2 * q.re := by
    have h := two_mul_re_O37 i ![0, y 0, y 1, y 2]
    rw [← hq_def] at h
    have hy : (![y 0, y 1, y 2] : Fin 3 → ℤ) = y := by ext k; fin_cases k <;> rfl
    simpa [hy] using h.symm
  have hz : (grossTraceZero37CoordEquiv i y : B37) = (-2 * q.re) • (1 : B37) + (2 : ℤ) • q := by
    change ((-traceShift37 i y : ℤ) : B37) + (2 : ℤ) • q = _
    congr 1
    ext <;> simp [htr]
  rw [hz, nrd_traceZero_pure, ← htr]
  fin_cases i
  · have hq : 2 * nrd q = (qf gramA.G 0 (y 0) (y 1) (y 2) : ℚ) := by
      simpa [q, basisO37] using two_mul_nrd_R1 ![0, y 0, y 1, y 2]
    have hs : ((2 * qf gramA.G 0 (y 0) (y 1) (y 2) - (y 1 + y 2) ^ 2 : ℤ) : ℚ) =
        (tf SA (y 0) (y 1) (y 2) : ℚ) := by
      exact_mod_cast (by simpa using two_mul_qf_A_sub_sq 0 (y 0) (y 1) (y 2))
    dsimp only [grossTernaryMat37, traceShift37]
    push_cast at hs ⊢
    linarith
  · have hq : 2 * nrd q = (qf gramC.G 0 (y 0) (y 1) (y 2) : ℚ) := by
      simpa [q, basisO37] using two_mul_nrd_R2 ![0, y 0, y 1, y 2]
    have hs : ((2 * qf gramC.G 0 (y 0) (y 1) (y 2) - (y 0 + y 2) ^ 2 : ℤ) : ℚ) =
        (tf SC (y 0) (y 1) (y 2) : ℚ) := by
      exact_mod_cast (by simpa using two_mul_qf_C_sub_sq 0 (y 0) (y 1) (y 2))
    dsimp only [grossTernaryMat37, traceShift37]
    push_cast at hs ⊢
    linarith
  · have hq : 2 * nrd q = (qf gramC.G 0 (y 0) (y 1) (y 2) : ℚ) := by
      simpa [q, basisO37] using two_mul_nrd_R3 ![0, y 0, y 1, y 2]
    have hs : ((2 * qf gramC.G 0 (y 0) (y 1) (y 2) - (y 0 + y 2) ^ 2 : ℤ) : ℚ) =
        (tf SC (y 0) (y 1) (y 2) : ℚ) := by
      exact_mod_cast (by simpa using two_mul_qf_C_sub_sq 0 (y 0) (y 1) (y 2))
    dsimp only [grossTernaryMat37, traceShift37]
    push_cast at hs ⊢
    linarith

theorem j37Conj_ratCast (r : ℚ) : j37Conj (r : B37) = (r : B37) := by
  ext <;> simp [j37Conj]

/-- **Quadratic-order `D`-embedding equality and equivalence between `R₂` and `R₃` for EVERY
discriminant `D : ℤ`**, induced by `j37Conj`. -/
theorem embSet_R2_eq_embSet_R3 (D : ℤ) :
    embSet basisR2 D = embSet basisR3 D := by
  ext x
  simp only [embSet, Set.mem_ofPred_eq, ofCoord_R3]
  have hmap : j37Conj (ofCoord basisR2 x * ofCoord basisR2 x - (D : ℚ) • ofCoord basisR2 x +
      (((D ^ 2 - D) / 4 : ℚ) : B37)) =
      j37Conj (ofCoord basisR2 x) * j37Conj (ofCoord basisR2 x) -
        (D : ℚ) • j37Conj (ofCoord basisR2 x) + (((D ^ 2 - D) / 4 : ℚ) : B37) := by
    rw [map_add, map_sub, map_mul, map_smul, j37Conj_ratCast]
  rw [← hmap]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ j37Conj.injective (by rwa [map_zero])⟩

/-- Explicit equivalence `embSet basisR2 D ≃ embSet basisR3 D` for every discriminant `D : ℤ`. -/
def embSetR2EquivR3 (D : ℤ) : embSet basisR2 D ≃ embSet basisR3 D where
  toFun x := ⟨x.1, by rw [← embSet_R2_eq_embSet_R3 D]; exact x.2⟩
  invFun x := ⟨x.1, by rw [embSet_R2_eq_embSet_R3 D]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Intrinsic quaternion-element embedding bijection between roots of `X² - D X + (D² - D)/4`
in `R₂` and in `R₃`, induced by `j37Conj`. -/
def embQuatR2EquivR3 (D : ℤ) :
    {q : R2 | (q : B37) * q - (D : ℚ) • (q : B37) + (((D ^ 2 - D) / 4 : ℚ) : B37) = 0} ≃
    {q : R3 | (q : B37) * q - (D : ℚ) • (q : B37) + (((D ^ 2 - D) / 4 : ℚ) : B37) = 0} where
  toFun q := ⟨⟨j37Conj (q.1 : B37), j37Conj_mem_R3_iff.mpr q.1.2⟩, by
    have h := congrArg j37Conj q.2
    simpa [map_add, map_sub, map_mul, map_smul, j37Conj_ratCast] using h⟩
  invFun q := ⟨⟨j37Conj (q.1 : B37), j37Conj_mem_R2_iff.mpr q.1.2⟩, by
    have h := congrArg j37Conj q.2
    simpa [map_add, map_sub, map_mul, map_smul, j37Conj_ratCast] using h⟩
  left_inv q := Subtype.ext (Subtype.ext (j37Conj_invol (q.1 : B37)))
  right_inv q := Subtype.ext (Subtype.ext (j37Conj_invol (q.1 : B37)))

/-- Ternary representation number of the `i`-th Gross trace-zero lattice `grossTraceZero37 i`. -/
noncomputable def grossTernaryRep37 (i : Fin 3) (n : ℕ) : ℕ :=
  {z : grossTraceZero37 i | nrd (z : B37) = (n : ℚ)}.ncard

/-- `grossTernaryRep37 i n` agrees with `(ternSet (grossTernaryMat37 i) n).ncard` (`SA` for `R₁`,
`SC` for `R₂` and `R₃`). -/
theorem grossTernaryRep37_eq_ncard_ternSet (i : Fin 3) (n : ℕ) :
    grossTernaryRep37 i n = (ternSet (grossTernaryMat37 i) (n : ℤ)).ncard := by
  let f : ℤ × ℤ × ℤ → grossTraceZero37 i := fun t ↦
    grossTraceZero37CoordEquiv i ![t.1, t.2.1, t.2.2]
  have hf_inj : Function.Injective f := by
    intro s t h
    have hv := (grossTraceZero37CoordEquiv i).injective h
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have himg : f '' ternSet (grossTernaryMat37 i) (n : ℤ) =
      {z : grossTraceZero37 i | nrd (z : B37) = (n : ℚ)} := by
    ext z
    simp only [Set.mem_image, ternSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b, c⟩, h, rfl⟩
      simp only [f, nrd_grossTraceZero37CoordEquiv]
      exact_mod_cast h
    · intro hz
      set y := (grossTraceZero37CoordEquiv i).symm z
      refine ⟨(y 0, y 1, y 2), ?_, ?_⟩
      · have h1 := nrd_grossTraceZero37CoordEquiv i y
        rw [LinearEquiv.apply_symm_apply, hz] at h1
        exact_mod_cast h1.symm
      · simp only [f]
        have hy : (![y 0, y 1, y 2] : Fin 3 → ℤ) = y := by ext k; fin_cases k <;> rfl
        rw [hy, LinearEquiv.apply_symm_apply]
  rw [grossTernaryRep37, ← himg, Set.ncard_image_of_injective _ hf_inj]

/-- **Intrinsic equality of conjugate ternary representation numbers**: `grossTernaryRep37 1 n =
grossTernaryRep37 2 n` for every `n : ℕ`, proved directly via `grossTraceZero37ConjEquiv`. -/
theorem grossTernaryRep37_one_eq_two (n : ℕ) :
    grossTernaryRep37 1 n = grossTernaryRep37 2 n := by
  let e := grossTraceZero37ConjEquiv
  have himg : (e : grossTraceZero37 1 → grossTraceZero37 2) ''
      {z : grossTraceZero37 1 | nrd (z : B37) = (n : ℚ)} =
      {z : grossTraceZero37 2 | nrd (z : B37) = (n : ℚ)} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [nrd_grossTraceZero37ConjEquiv]
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have h1 := nrd_grossTraceZero37ConjEquiv (e.symm z)
      rw [e.apply_symm_apply, hz] at h1
      exact h1.symm
  rw [grossTernaryRep37, grossTernaryRep37, ← himg,
    Set.ncard_image_of_injective _ e.injective]

/-- **Gross's weight-`3/2` ternary theta `q`-series** `∑_{n ≥ 0} r_{L₀(O₃₇ i)}(n) qⁿ ∈ ℚ⟦X⟧`
associated to the three ideal classes `(R₁, R₂, R₃)` at level `37`. -/
noncomputable def grossTernaryTheta37 (i : Fin 3) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (grossTernaryRep37 i n : ℚ)

/-- **Gross's weight-`3/2` upper half-plane ternary theta function**
`τ ↦ ∑_{z ∈ L₀(O₃₇ i)} e^{2π i nrd(z) τ}` for `i : Fin 3`. -/
noncomputable def grossTernaryThetaFun37 (i : Fin 3) : UpperHalfPlane → ℂ :=
  fun τ ↦ ∑' z : grossTraceZero37 i,
    Complex.exp (2 * Real.pi * Complex.I * (nrd (z : B37) : ℂ) * (τ : ℂ))

/-- **Unconditional equality of the conjugate weight-`3/2` ternary theta `q`-series at level `37`**
(discharging `CauchyDirichlet/Brandt.lean` lines 29–30). -/
theorem grossTernaryTheta37_one_eq_two :
    grossTernaryTheta37 1 = grossTernaryTheta37 2 := by
  ext n
  simp [grossTernaryTheta37, grossTernaryRep37_one_eq_two n]

/-- **Unconditional equality of the conjugate weight-`3/2` upper half-plane ternary theta
functions at level `37`.** -/
theorem grossTernaryThetaFun37_one_eq_two :
    grossTernaryThetaFun37 1 = grossTernaryThetaFun37 2 := by
  funext τ
  simp only [grossTernaryThetaFun37]
  rw [← Equiv.tsum_eq grossTraceZero37ConjEquiv.toEquiv]
  refine tsum_congr fun z ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, nrd_grossTraceZero37ConjEquiv]

/-- **Unconditional vanishing of `37a1`'s weight-`3/2` Gross ternary theta `q`-series**, invoking
`CauchyDirichlet.BrandtSystem.brandt37a1_ternary_vanishes` with zero external hypotheses! -/
theorem gross37a1_ternaryTheta_vanishes :
    ∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) / (CauchyDirichlet.BrandtSystem.brandt37.w i : ℚ)) •
        grossTernaryTheta37 i = 0 :=
  CauchyDirichlet.BrandtSystem.brandt37a1_ternary_vanishes
    grossTernaryTheta37 grossTernaryTheta37_one_eq_two

/-- **Unconditional vanishing of `37a1`'s weight-`3/2` Gross ternary theta `q`-series** weighted
by `brandtTheta37.w`. -/
theorem brandtTheta37_a1_ternaryTheta_vanishes :
    ∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) / (brandtTheta37.w i : ℚ)) •
        grossTernaryTheta37 i = 0 :=
  gross37a1_ternaryTheta_vanishes

/-- **Unconditional vanishing of `37a1`'s weight-`3/2` Gross ternary theta function on `ℍ`**,
invoking `CauchyDirichlet.BrandtSystem.brandt37a1_ternary_vanishes` with zero external hypotheses! -/
theorem gross37a1_ternaryThetaFun_vanishes :
    ∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) / (CauchyDirichlet.BrandtSystem.brandt37.w i : ℚ)) •
        grossTernaryThetaFun37 i = 0 :=
  CauchyDirichlet.BrandtSystem.brandt37a1_ternary_vanishes
    grossTernaryThetaFun37 grossTernaryThetaFun37_one_eq_two

end ConjugateTernaryTheta37

/-! ## Section 4: Operator Bell Series & Multiplicativity (`OperatorBell.brandtBell_mul`) -/

section OperatorBellAndHecke

/-! ### Eigenvalue multiplicativity and good-prime Hecke recursions -/

private theorem sigma_one_prime_pow_rec {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ 1 p : ℤ) * (σ 1 (p ^ (e + 1)) : ℤ) =
      (σ 1 (p ^ (e + 2)) : ℤ) + (p : ℤ) * (σ 1 (p ^ e) : ℤ) := by
  have hpow : ∀ n : ℕ, (σ 1 (p ^ n) : ℤ) = ∑ k ∈ range (n + 1), (p : ℤ) ^ k := by
    intro n
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    push_cast
    simp
  have hsum : ∀ n : ℕ, ∑ k ∈ range (n + 1), (p : ℤ) ^ k =
      1 + (p : ℤ) * ∑ k ∈ range n, (p : ℤ) ^ k := by
    intro n
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', add_comm]
  have h1 : (σ 1 p : ℤ) = 1 + (p : ℤ) := by
    simpa [Finset.sum_range_succ] using hpow 1
  rw [h1, hpow (e + 1), hpow (e + 2), hpow e, hsum (e + 2), hsum (e + 1)]
  ring

/-- For prime `N`, `σ₁(m) - [N ∣ m] N σ₁(m / N) = ∑_{d ∣ m, N ∤ d} d`. -/
private theorem sigmaPrime_eq_sum (N : ℕ) (hN : N.Prime) (m : ℕ) :
    (σ 1 m : ℤ) - (if N ∣ m then (N : ℤ) * (σ 1 (m / N) : ℤ) else 0) =
      ∑ d ∈ m.divisors, if N ∣ d then (0 : ℤ) else (d : ℤ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one, Nat.cast_sum]
    have hsplit : (∑ d ∈ m.divisors, (d : ℤ)) =
        (∑ d ∈ m.divisors, if N ∣ d then (0 : ℤ) else (d : ℤ)) +
        (∑ d ∈ m.divisors.filter (N ∣ ·), (d : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not m.divisors (N ∣ ·)]
      rw [add_comm]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases h : N ∣ d <;> simp [h]
    rw [hsplit]
    suffices hsub : (∑ d ∈ m.divisors.filter (N ∣ ·), (d : ℤ)) =
        if N ∣ m then (N : ℤ) * (σ 1 (m / N) : ℤ) else 0 by
      rw [hsub]; ring
    by_cases hNm : N ∣ m
    · rw [ite_eq_left hNm, ArithmeticFunction.sigma_apply]
      simp only [pow_one, Nat.cast_sum, Finset.mul_sum]
      obtain ⟨k, rfl⟩ := hNm
      have hk0 : k ≠ 0 := fun h0 ↦ hm (by simp [h0])
      rw [Nat.mul_div_cancel_left k hN.pos]
      refine Finset.sum_bij (fun c _ ↦ c / N) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter, Nat.mem_divisors] at hc
        obtain ⟨⟨hcm, -⟩, ⟨q, rfl⟩⟩ := hc
        rw [Nat.mul_div_cancel_left q hN.pos, Nat.mem_divisors]
        exact ⟨Nat.dvd_of_mul_dvd_mul_left hN.pos hcm, hk0⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        rw [Finset.mem_filter] at hc₁ hc₂
        rw [← Nat.mul_div_cancel' hc₁.2, ← Nat.mul_div_cancel' hc₂.2, heq]
      · intro b hb
        rw [Nat.mem_divisors] at hb
        refine ⟨N * b, ?_, Nat.mul_div_cancel_left b hN.pos⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨mul_dvd_mul_left N hb.1, hm⟩, dvd_mul_right N b⟩
      · intro c hc
        rw [Finset.mem_filter] at hc
        exact_mod_cast (Nat.mul_div_cancel' hc.2).symm
    · rw [ite_eq_right hNm]
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact absurd (hd.2.trans hd.1.1) hNm

private theorem sigmaPrime_mul_coprime (N : ℕ) (hN : N.Prime) {m n : ℕ} (hmn : m.Coprime n) :
    ((σ 1 (m * n) : ℤ) - if N ∣ m * n then (N : ℤ) * (σ 1 (m * n / N) : ℤ) else 0) =
      ((σ 1 m : ℤ) - if N ∣ m then (N : ℤ) * (σ 1 (m / N) : ℤ) else 0) *
      ((σ 1 n : ℤ) - if N ∣ n then (N : ℤ) * (σ 1 (n / N) : ℤ) else 0) := by
  rw [sigmaPrime_eq_sum N hN (m * n), sigmaPrime_eq_sum N hN m, sigmaPrime_eq_sum N hN n,
    Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image fun x hx y hy h ↦ hmn.mul_injOn_divisors hx hy h,
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  by_cases ha : N ∣ a
  · rw [ite_eq_left (dvd_mul_of_dvd_left ha b), ite_eq_left ha, zero_mul]
  · by_cases hb : N ∣ b
    · rw [ite_eq_left (dvd_mul_of_dvd_right hb a), ite_eq_left hb, mul_zero]
    · have hab : ¬ N ∣ a * b := fun h ↦ (hN.dvd_mul.mp h).elim ha hb
      rw [ite_eq_right hab, ite_eq_right ha, ite_eq_right hb, Nat.cast_mul]

private theorem sigma11_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sigma11 (m * n) = sigma11 m * sigma11 n :=
  sigmaPrime_mul_coprime 11 (by decide) hmn

private theorem sigma37_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sigma37 (m * n) = sigma37 m * sigma37 n :=
  sigmaPrime_mul_coprime 37 (by decide) hmn

private theorem sigma11_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp11 : ¬ p ∣ 11) (e : ℕ) :
    sigma11 p * sigma11 (p ^ (e + 1)) = sigma11 (p ^ (e + 2)) + (p : ℤ) * sigma11 (p ^ e) := by
  have hndvd : ∀ k : ℕ, ¬ 11 ∣ p ^ k := fun k hd ↦
    hp11 (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.Prime.dvd_of_dvd_pow (by decide) hd))
      ▸ dvd_rfl)
  have hp1 : ¬ 11 ∣ p := by simpa using hndvd 1
  dsimp only [sigma11]
  rw [ite_eq_right hp1, ite_eq_right (hndvd (e + 1)), ite_eq_right (hndvd (e + 2)),
    ite_eq_right (hndvd e)]
  simp only [sub_zero]
  exact sigma_one_prime_pow_rec hp e

private theorem sigma37_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) (e : ℕ) :
    sigma37 p * sigma37 (p ^ (e + 1)) = sigma37 (p ^ (e + 2)) + (p : ℤ) * sigma37 (p ^ e) := by
  have hndvd : ∀ k : ℕ, ¬ 37 ∣ p ^ k := fun k hd ↦
    hp37 (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.Prime.dvd_of_dvd_pow (by decide) hd))
      ▸ dvd_rfl)
  have hp1 : ¬ 37 ∣ p := by simpa using hndvd 1
  dsimp only [sigma37]
  rw [ite_eq_right hp1, ite_eq_right (hndvd (e + 1)), ite_eq_right (hndvd (e + 2)),
    ite_eq_right (hndvd e)]
  simp only [sub_zero]
  exact sigma_one_prime_pow_rec hp e

private theorem sigma_div_pow_two_mul_odd (c : ℤ) (k m n : ℕ) (hodd : ¬ 2 ∣ n)
    (hcop : m.Coprime n) :
    (if 2 ^ k ∣ m * n then c * (σ 1 (m * n / 2 ^ k) : ℤ) else 0) =
      (if 2 ^ k ∣ m then c * (σ 1 (m / 2 ^ k) : ℤ) else 0) * (σ 1 n : ℤ) := by
  have h2n : Nat.Coprime (2 ^ k) n := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left k
  have hdvd : 2 ^ k ∣ m * n ↔ 2 ^ k ∣ m := h2n.dvd_mul_right
  by_cases hm : 2 ^ k ∣ m
  · rw [ite_eq_left (hdvd.mpr hm), ite_eq_left hm, ← Nat.div_mul_right_comm hm, mul_assoc]
    congr 1
    have hcop' : (m / 2 ^ k).Coprime n :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hm) hcop
    exact_mod_cast ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop'
  · rw [ite_eq_right (fun h ↦ hm (hdvd.mp h)), ite_eq_right hm, zero_mul]

private theorem sigma32_of_odd {n : ℕ} (hodd : ¬ 2 ∣ n) : sigma32 n = (σ 1 n : ℤ) := by
  have h4 : ¬ 4 ∣ n := fun h ↦ hodd (dvd_trans (by norm_num) h)
  have h8 : ¬ 8 ∣ n := fun h ↦ hodd (dvd_trans (by norm_num) h)
  have h16 : ¬ 16 ∣ n := fun h ↦ hodd (dvd_trans (by norm_num) h)
  have h32 : ¬ 32 ∣ n := fun h ↦ hodd (dvd_trans (by norm_num) h)
  simp [sigma32, hodd, h4, h8, h16, h32]

private theorem sigma32_mul_coprime_odd {m n : ℕ} (hmn : m.Coprime n) (hodd : ¬ 2 ∣ n) :
    sigma32 (m * n) = sigma32 m * sigma32 n := by
  have h0 : (σ 1 (m * n) : ℤ) = (σ 1 m : ℤ) * (σ 1 n : ℤ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hmn
  have h1 : (if 2 ∣ m * n then 3 * (σ 1 (m * n / 2) : ℤ) else 0) =
      (if 2 ∣ m then 3 * (σ 1 (m / 2) : ℤ) else 0) * (σ 1 n : ℤ) :=
    sigma_div_pow_two_mul_odd 3 1 m n hodd hmn
  have h2 : (if 4 ∣ m * n then 6 * (σ 1 (m * n / 4) : ℤ) else 0) =
      (if 4 ∣ m then 6 * (σ 1 (m / 4) : ℤ) else 0) * (σ 1 n : ℤ) :=
    sigma_div_pow_two_mul_odd 6 2 m n hodd hmn
  have h3 : (if 8 ∣ m * n then 12 * (σ 1 (m * n / 8) : ℤ) else 0) =
      (if 8 ∣ m then 12 * (σ 1 (m / 8) : ℤ) else 0) * (σ 1 n : ℤ) :=
    sigma_div_pow_two_mul_odd 12 3 m n hodd hmn
  have h4 : (if 16 ∣ m * n then 24 * (σ 1 (m * n / 16) : ℤ) else 0) =
      (if 16 ∣ m then 24 * (σ 1 (m / 16) : ℤ) else 0) * (σ 1 n : ℤ) :=
    sigma_div_pow_two_mul_odd 24 4 m n hodd hmn
  have h5 : (if 32 ∣ m * n then 32 * (σ 1 (m * n / 32) : ℤ) else 0) =
      (if 32 ∣ m then 32 * (σ 1 (m / 32) : ℤ) else 0) * (σ 1 n : ℤ) :=
    sigma_div_pow_two_mul_odd 32 5 m n hodd hmn
  rw [sigma32_of_odd hodd]
  dsimp only [sigma32]
  rw [h0, h1, h2, h3, h4, h5]
  ring

private theorem sigma32_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sigma32 (m * n) = sigma32 m * sigma32 n := by
  by_cases hn : ¬ 2 ∣ n
  · exact sigma32_mul_coprime_odd hmn hn
  · push Not at hn
    have hm : ¬ 2 ∣ m := fun hm2 ↦
      Nat.prime_two.ne_one (Nat.dvd_one.mp (hmn.gcd_eq_one ▸ Nat.dvd_gcd hm2 hn))
    rw [mul_comm m n, mul_comm (sigma32 m) (sigma32 n)]
    exact sigma32_mul_coprime_odd hmn.symm hm

private theorem sigma32_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp32 : ¬ p ∣ 32) (e : ℕ) :
    sigma32 p * sigma32 (p ^ (e + 1)) = sigma32 (p ^ (e + 2)) + (p : ℤ) * sigma32 (p ^ e) := by
  have hp2 : p ≠ 2 := fun h ↦ hp32 (by subst h; norm_num)
  have hndvd : ∀ k : ℕ, ¬ 2 ∣ p ^ k := fun k hd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)).symm
  have hp_odd : ¬ 2 ∣ p := by simpa using hndvd 1
  rw [sigma32_of_odd hp_odd, sigma32_of_odd (hndvd (e + 1)),
    sigma32_of_odd (hndvd (e + 2)), sigma32_of_odd (hndvd e)]
  exact sigma_one_prime_pow_rec hp e

/-! ### `IsWeightTwoHeckeSeq` for `cusp37a` (`eigA`) and `cusp37b` (`eigB`) -/

private theorem isWeightTwoHeckeSeq_cusp37a :
    RankinSelbergOne.IsWeightTwoHeckeSeq 37 (fun n ↦ (qExpansion 1 cusp37a).coeff n) := by
  have heq : (⇑cusp37a : UpperHalfPlane → ℂ) =
      ⇑TauTrack.BSDLadder.Newform37.newform37.toEigenform.toCuspForm := by
    rw [HeckeRing.GL2.Newform.toEigenform_toCuspForm,
      TauTrack.BSDLadder.Newform37.coe_newform37]
  have h := RankinSelbergOne.isWeightTwoHeckeSeq_of_eigenform
    TauTrack.BSDLadder.Newform37.newform37.toEigenform
    (by
      rw [← heq, qExpansion_cusp37a_coeff_eq 1 (by norm_num)]
      simp [coeffs37a])
    (by
      rw [HeckeRing.GL2.Newform.toEigenform_χ]
      exact TauTrack.BSDLadder.Newform37.newform37_χ)
  have hcoeff : ∀ n : ℕ, (qExpansion 1 cusp37a).coeff n =
      (qExpansion 1 TauTrack.BSDLadder.Newform37.newform37.toEigenform.toCuspForm).coeff n :=
    fun n ↦ by rw [heq]
  simpa only [hcoeff] using h

private theorem eigA_zero : eigA 0 = 0 := by
  have h := isWeightTwoHeckeSeq_cusp37a.zero
  rw [qExpansion_cusp37a_coeff_eq_eigA] at h
  exact_mod_cast h

private theorem eigA_one : eigA 1 = 1 := by
  have h := isWeightTwoHeckeSeq_cusp37a.one
  rw [qExpansion_cusp37a_coeff_eq_eigA] at h
  exact_mod_cast h

private theorem eigA_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    eigA (m * n) = eigA m * eigA n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eigA_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eigA_zero]
  have h := isWeightTwoHeckeSeq_cusp37a.mul hm hn hmn
  simp only [qExpansion_cusp37a_coeff_eq_eigA] at h
  exact_mod_cast h

private theorem eigA_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) (e : ℕ) :
    eigA p * eigA (p ^ (e + 1)) = eigA (p ^ (e + 2)) + (p : ℤ) * eigA (p ^ e) := by
  have h := isWeightTwoHeckeSeq_cusp37a.prime_pow_add_two p hp e
  simp only [qExpansion_cusp37a_coeff_eq_eigA, hp37, ↓reduceIte] at h
  have h' : ((eigA p * eigA (p ^ (e + 1)) : ℤ) : ℂ) =
      ((eigA (p ^ (e + 2)) + (p : ℤ) * eigA (p ^ e) : ℤ) : ℂ) := by
    push_cast
    linear_combination -h
  exact_mod_cast h'

private theorem eigB_zero : eigB 0 = 0 := by
  have h := GrossProjections.isWeightTwoHeckeSeq_cusp37b.zero
  rw [qExpansion_cusp37b_coeff_eq_eigB] at h
  exact_mod_cast h

private theorem eigB_one : eigB 1 = 1 := by
  have h := GrossProjections.isWeightTwoHeckeSeq_cusp37b.one
  rw [qExpansion_cusp37b_coeff_eq_eigB] at h
  exact_mod_cast h

private theorem eigB_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    eigB (m * n) = eigB m * eigB n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eigB_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eigB_zero]
  have h := GrossProjections.isWeightTwoHeckeSeq_cusp37b.mul hm hn hmn
  simp only [qExpansion_cusp37b_coeff_eq_eigB] at h
  exact_mod_cast h

private theorem eigB_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) (e : ℕ) :
    eigB p * eigB (p ^ (e + 1)) = eigB (p ^ (e + 2)) + (p : ℤ) * eigB (p ^ e) := by
  have h := GrossProjections.isWeightTwoHeckeSeq_cusp37b.prime_pow_add_two p hp e
  simp only [qExpansion_cusp37b_coeff_eq_eigB, hp37, ↓reduceIte] at h
  have h' : ((eigB p * eigB (p ^ (e + 1)) : ℤ) : ℂ) =
      ((eigB (p ^ (e + 2)) + (p : ℤ) * eigB (p ^ e) : ℤ) : ℂ) := by
    push_cast
    linear_combination -h
  exact_mod_cast h'

/-! ### Level-37 spectral projectors -/

/-- Orthogonal spectral projectors at level `37` (`P_eis + P_a + P_b = 6 • 1`). -/
def projEis37 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 2, 2; 2, 2, 2; 2, 2, 2]
def projCusp37a : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 3, -3; 0, -3, 3]
def projCusp37b : Matrix (Fin 3) (Fin 3) ℤ := !![4, -2, -2; -2, 1, 1; -2, 1, 1]

/-- **Exact spectral projector decomposition of `6 • brandtTheta37.B m` for every `m : ℕ`.** -/
theorem six_smul_brandtTheta37 (m : ℕ) :
    (6 : ℤ) • brandtTheta37.B m =
      sigma37 m • projEis37 + eigA m • projCusp37a + eigB m • projCusp37b := by
  have hadd := halfRep_add_eq_int m
  have hdeg := halfRep_A_add_two_mul_B m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brandtTheta37, brandt37M, brandtMat, eigA, eigB, projEis37, projCusp37a, projCusp37b] <;>
    omega

theorem brandtTheta37_one : brandtTheta37.B 1 = 1 := by
  have h : (6 : ℤ) • brandtTheta37.B 1 = (6 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    rw [six_smul_brandtTheta37 1, show sigma37 1 = 1 by decide, eigA_one, eigB_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projEis37, projCusp37a, projCusp37b]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-! ### Level 11: Multiplicativity, Prime-Power Recursion, and Operator Bell Identity -/

/-- **Coprime multiplicativity of `brandtTheta11.B`** (`m, n : ℕ`, `m.Coprime n`). -/
theorem brandtTheta11_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    brandtTheta11.B (m * n) = brandtTheta11.B m * brandtTheta11.B n := by
  have h25 : (25 : ℤ) • brandtTheta11.B (m * n) =
      (25 : ℤ) • (brandtTheta11.B m * brandtTheta11.B n) := by
    calc (25 : ℤ) • brandtTheta11.B (m * n)
        = (5 : ℤ) • ((5 : ℤ) • brandt11IntM (m * n)) := by
            rw [brandtTheta11, smul_smul]; norm_num
      _ = (5 : ℤ) • ((sigma11 m * sigma11 n) • projEis11 +
            (TauTrack.newform11 m * TauTrack.newform11 n) • projCusp11) := by
            rw [five_smul_brandt11IntM, sigma11_mul_coprime hmn,
              TauTrack.newform11_mul_coprime hmn]
      _ = ((5 : ℤ) • brandt11IntM m) * ((5 : ℤ) • brandt11IntM n) := by
            rw [five_smul_brandt11IntM m, five_smul_brandt11IntM n]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis11, projCusp11, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (25 : ℤ) • (brandtTheta11.B m * brandtTheta11.B n) := by
            rw [brandtTheta11, smul_mul_smul_comm]; norm_num
  ext i j
  have hij := congrFun (congrFun h25 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **Prime-power Hecke recursion for `brandtTheta11.B`** at every good prime `p ∤ 11`. -/
theorem brandtTheta11_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp11 : ¬ p ∣ 11) (e : ℕ) :
    brandtTheta11.B p * brandtTheta11.B (p ^ (e + 1)) =
      brandtTheta11.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta11.B (p ^ e) := by
  have hp_ne : p ≠ 11 := fun h ↦ hp11 (h ▸ dvd_rfl)
  have hs := sigma11_prime_pow_rec hp hp11 e
  have hf : TauTrack.newform11 p * TauTrack.newform11 (p ^ (e + 1)) =
      TauTrack.newform11 (p ^ (e + 2)) + (p : ℤ) * TauTrack.newform11 (p ^ e) := by
    have := TauTrack.newform11_prime_pow hp hp_ne e
    linarith
  have h25 : (25 : ℤ) • (brandtTheta11.B p * brandtTheta11.B (p ^ (e + 1))) =
      (25 : ℤ) • (brandtTheta11.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta11.B (p ^ e)) := by
    calc (25 : ℤ) • (brandtTheta11.B p * brandtTheta11.B (p ^ (e + 1)))
        = ((5 : ℤ) • brandt11IntM p) * ((5 : ℤ) • brandt11IntM (p ^ (e + 1))) := by
            rw [brandtTheta11, smul_mul_smul_comm]; norm_num
      _ = (5 : ℤ) • ((sigma11 p * sigma11 (p ^ (e + 1))) • projEis11 +
            (TauTrack.newform11 p * TauTrack.newform11 (p ^ (e + 1))) • projCusp11) := by
            rw [five_smul_brandt11IntM p, five_smul_brandt11IntM (p ^ (e + 1))]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis11, projCusp11, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (5 : ℤ) • ((5 : ℤ) • brandt11IntM (p ^ (e + 2)) +
            (p : ℤ) • ((5 : ℤ) • brandt11IntM (p ^ e))) := by
            rw [hs, hf, five_smul_brandt11IntM (p ^ (e + 2)), five_smul_brandt11IntM (p ^ e)]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [projEis11, projCusp11] <;> ring
      _ = (25 : ℤ) • (brandtTheta11.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta11.B (p ^ e)) := by
            rw [brandtTheta11, smul_add, smul_smul, smul_comm (p : ℤ) (5 : ℤ), smul_smul]
            norm_num
  ext i j
  have hij := congrFun (congrFun h25 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **`brandtTheta11.B (p ^ e) = CauchyDirichlet.BrandtSystem.powB (brandtTheta11.B p) p e`**
for every good prime `p ∤ 11`. -/
theorem brandtTheta11_pow_eq_powB {p : ℕ} (hp : p.Prime) (hp11 : ¬ p ∣ 11) (e : ℕ) :
    brandtTheta11.B (p ^ e) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta11.B p) (p : ℤ) e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [CauchyDirichlet.BrandtSystem.powB, brandtTheta11_one]
  | one => simp [CauchyDirichlet.BrandtSystem.powB]
  | more k ih0 ih1 =>
    rw [CauchyDirichlet.BrandtSystem.powB, ← ih0, ← ih1,
      brandtTheta11_prime_pow_rec hp hp11 k, add_sub_cancel_right]

/-- **Operator Bell series identity for `brandtTheta11`** at every good prime `p ∤ 11`, via
`CauchyDirichlet.BrandtSystem.brandtBell_mul`. -/
theorem brandtTheta11_bellSeries_mul {p : ℕ} (hp : p.Prime) (hp11 : ¬ p ∣ 11) :
    (1 - PowerSeries.C (brandtTheta11.B p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * PowerSeries.X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta11.B (p ^ e)) = 1 := by
  have hfun : (fun e ↦ brandtTheta11.B (p ^ e)) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta11.B p) (p : ℤ) :=
    funext (brandtTheta11_pow_eq_powB hp hp11)
  rw [hfun]
  exact CauchyDirichlet.BrandtSystem.brandtBell_mul (brandtTheta11.B p) (p : ℤ)

/-! ### Level 32: Multiplicativity, Prime-Power Recursion, and Operator Bell Identity -/

/-- **Coprime multiplicativity of `brandtTheta32.B`** (`m, n : ℕ`, `m.Coprime n`). -/
theorem brandtTheta32_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    brandtTheta32.B (m * n) = brandtTheta32.B m * brandtTheta32.B n := by
  have h16 : (16 : ℤ) • brandtTheta32.B (m * n) =
      (16 : ℤ) • (brandtTheta32.B m * brandtTheta32.B n) := by
    calc (16 : ℤ) • brandtTheta32.B (m * n)
        = (4 : ℤ) • ((4 : ℤ) • brandt32IntM (m * n)) := by
            rw [brandtTheta32, smul_smul]; norm_num
      _ = (4 : ℤ) • ((sigma32 m * sigma32 n) • projEis32 +
            (TauTrack.CMCurves.eta32Series.coeff m * TauTrack.CMCurves.eta32Series.coeff n) •
              projCusp32) := by
            rw [four_smul_brandt32IntM, sigma32_mul_coprime hmn, TauTrack.BirchSwinnertonDyerCM.hecke32_mul hmn]
      _ = ((4 : ℤ) • brandt32IntM m) * ((4 : ℤ) • brandt32IntM n) := by
            rw [four_smul_brandt32IntM m, four_smul_brandt32IntM n]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis32, projCusp32, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (16 : ℤ) • (brandtTheta32.B m * brandtTheta32.B n) := by
            rw [brandtTheta32, smul_mul_smul_comm]; norm_num
  ext i j
  have hij := congrFun (congrFun h16 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **Prime-power Hecke recursion for `brandtTheta32.B`** at every good prime `p ∤ 32`. -/
theorem brandtTheta32_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp32 : ¬ p ∣ 32) (e : ℕ) :
    brandtTheta32.B p * brandtTheta32.B (p ^ (e + 1)) =
      brandtTheta32.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta32.B (p ^ e) := by
  have hp2 : p ≠ 2 := fun h ↦ hp32 (by subst h; norm_num)
  have hs := sigma32_prime_pow_rec hp hp32 e
  have hf : TauTrack.CMCurves.eta32Series.coeff p * TauTrack.CMCurves.eta32Series.coeff (p ^ (e + 1)) =
      TauTrack.CMCurves.eta32Series.coeff (p ^ (e + 2)) +
        (p : ℤ) * TauTrack.CMCurves.eta32Series.coeff (p ^ e) := by
    have := TauTrack.BirchSwinnertonDyerCM.hecke32_prime_pow hp hp2 e
    linarith
  have h16 : (16 : ℤ) • (brandtTheta32.B p * brandtTheta32.B (p ^ (e + 1))) =
      (16 : ℤ) • (brandtTheta32.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta32.B (p ^ e)) := by
    calc (16 : ℤ) • (brandtTheta32.B p * brandtTheta32.B (p ^ (e + 1)))
        = ((4 : ℤ) • brandt32IntM p) * ((4 : ℤ) • brandt32IntM (p ^ (e + 1))) := by
            rw [brandtTheta32, smul_mul_smul_comm]; norm_num
      _ = (4 : ℤ) • ((sigma32 p * sigma32 (p ^ (e + 1))) • projEis32 +
            (TauTrack.CMCurves.eta32Series.coeff p *
              TauTrack.CMCurves.eta32Series.coeff (p ^ (e + 1))) • projCusp32) := by
            rw [four_smul_brandt32IntM p, four_smul_brandt32IntM (p ^ (e + 1))]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis32, projCusp32, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = (4 : ℤ) • ((4 : ℤ) • brandt32IntM (p ^ (e + 2)) +
            (p : ℤ) • ((4 : ℤ) • brandt32IntM (p ^ e))) := by
            rw [hs, hf, four_smul_brandt32IntM (p ^ (e + 2)), four_smul_brandt32IntM (p ^ e)]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [projEis32, projCusp32] <;> ring
      _ = (16 : ℤ) • (brandtTheta32.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta32.B (p ^ e)) := by
            rw [brandtTheta32, smul_add, smul_smul, smul_comm (p : ℤ) (4 : ℤ), smul_smul]
            norm_num
  ext i j
  have hij := congrFun (congrFun h16 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **`brandtTheta32.B (p ^ e) = CauchyDirichlet.BrandtSystem.powB (brandtTheta32.B p) p e`**
for every good prime `p ∤ 32`. -/
theorem brandtTheta32_pow_eq_powB {p : ℕ} (hp : p.Prime) (hp32 : ¬ p ∣ 32) (e : ℕ) :
    brandtTheta32.B (p ^ e) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta32.B p) (p : ℤ) e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [CauchyDirichlet.BrandtSystem.powB, brandtTheta32_one]
  | one => simp [CauchyDirichlet.BrandtSystem.powB]
  | more k ih0 ih1 =>
    rw [CauchyDirichlet.BrandtSystem.powB, ← ih0, ← ih1,
      brandtTheta32_prime_pow_rec hp hp32 k, add_sub_cancel_right]

/-- **Operator Bell series identity for `brandtTheta32`** at every good prime `p ∤ 32`, via
`CauchyDirichlet.BrandtSystem.brandtBell_mul`. -/
theorem brandtTheta32_bellSeries_mul {p : ℕ} (hp : p.Prime) (hp32 : ¬ p ∣ 32) :
    (1 - PowerSeries.C (brandtTheta32.B p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * PowerSeries.X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta32.B (p ^ e)) = 1 := by
  have hfun : (fun e ↦ brandtTheta32.B (p ^ e)) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta32.B p) (p : ℤ) :=
    funext (brandtTheta32_pow_eq_powB hp hp32)
  rw [hfun]
  exact CauchyDirichlet.BrandtSystem.brandtBell_mul (brandtTheta32.B p) (p : ℤ)

/-! ### Level 37: Multiplicativity, Prime-Power Recursion, and Operator Bell Identity -/

/-- **Coprime multiplicativity of `brandtTheta37.B`** (`m, n : ℕ`, `m.Coprime n`). -/
theorem brandtTheta37_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    brandtTheta37.B (m * n) = brandtTheta37.B m * brandtTheta37.B n := by
  have h36 : (36 : ℤ) • brandtTheta37.B (m * n) =
      (36 : ℤ) • (brandtTheta37.B m * brandtTheta37.B n) := by
    calc (36 : ℤ) • brandtTheta37.B (m * n)
        = (6 : ℤ) • ((6 : ℤ) • brandtTheta37.B (m * n)) := by
            rw [smul_smul]; norm_num
      _ = (6 : ℤ) • ((sigma37 m * sigma37 n) • projEis37 +
            (eigA m * eigA n) • projCusp37a + (eigB m * eigB n) • projCusp37b) := by
            rw [six_smul_brandtTheta37, sigma37_mul_coprime hmn, eigA_mul_coprime hmn,
              eigB_mul_coprime hmn]
      _ = ((6 : ℤ) • brandtTheta37.B m) * ((6 : ℤ) • brandtTheta37.B n) := by
            rw [six_smul_brandtTheta37 m, six_smul_brandtTheta37 n]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis37, projCusp37a, projCusp37b, Matrix.mul_apply, Fin.sum_univ_three] <;>
              ring
      _ = (36 : ℤ) • (brandtTheta37.B m * brandtTheta37.B n) := by
            rw [smul_mul_smul_comm]; norm_num
  ext i j
  have hij := congrFun (congrFun h36 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **Prime-power Hecke recursion for `brandtTheta37.B`** at every good prime `p ∤ 37`. -/
theorem brandtTheta37_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) (e : ℕ) :
    brandtTheta37.B p * brandtTheta37.B (p ^ (e + 1)) =
      brandtTheta37.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta37.B (p ^ e) := by
  have hs := sigma37_prime_pow_rec hp hp37 e
  have ha := eigA_prime_pow_rec hp hp37 e
  have hb := eigB_prime_pow_rec hp hp37 e
  have h36 : (36 : ℤ) • (brandtTheta37.B p * brandtTheta37.B (p ^ (e + 1))) =
      (36 : ℤ) • (brandtTheta37.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta37.B (p ^ e)) := by
    calc (36 : ℤ) • (brandtTheta37.B p * brandtTheta37.B (p ^ (e + 1)))
        = ((6 : ℤ) • brandtTheta37.B p) * ((6 : ℤ) • brandtTheta37.B (p ^ (e + 1))) := by
            rw [smul_mul_smul_comm]; norm_num
      _ = (6 : ℤ) • ((sigma37 p * sigma37 (p ^ (e + 1))) • projEis37 +
            (eigA p * eigA (p ^ (e + 1))) • projCusp37a +
            (eigB p * eigB (p ^ (e + 1))) • projCusp37b) := by
            rw [six_smul_brandtTheta37 p, six_smul_brandtTheta37 (p ^ (e + 1))]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis37, projCusp37a, projCusp37b, Matrix.mul_apply, Fin.sum_univ_three] <;>
              ring
      _ = (6 : ℤ) • ((6 : ℤ) • brandtTheta37.B (p ^ (e + 2)) +
            (p : ℤ) • ((6 : ℤ) • brandtTheta37.B (p ^ e))) := by
            rw [hs, ha, hb, six_smul_brandtTheta37 (p ^ (e + 2)),
              six_smul_brandtTheta37 (p ^ e)]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [projEis37, projCusp37a, projCusp37b] <;> ring
      _ = (36 : ℤ) • (brandtTheta37.B (p ^ (e + 2)) + (p : ℤ) • brandtTheta37.B (p ^ e)) := by
            rw [smul_add, smul_smul, smul_comm (p : ℤ) (6 : ℤ), smul_smul]
            norm_num
  ext i j
  have hij := congrFun (congrFun h36 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

/-- **`brandtTheta37.B (p ^ e) = CauchyDirichlet.BrandtSystem.powB (brandtTheta37.B p) p e`**
for every good prime `p ∤ 37`. -/
theorem brandtTheta37_pow_eq_powB {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) (e : ℕ) :
    brandtTheta37.B (p ^ e) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta37.B p) (p : ℤ) e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [CauchyDirichlet.BrandtSystem.powB, brandtTheta37_one]
  | one => simp [CauchyDirichlet.BrandtSystem.powB]
  | more k ih0 ih1 =>
    rw [CauchyDirichlet.BrandtSystem.powB, ← ih0, ← ih1,
      brandtTheta37_prime_pow_rec hp hp37 k, add_sub_cancel_right]

/-- **Operator Bell series identity for `brandtTheta37`** at every good prime `p ∤ 37`, via
`CauchyDirichlet.BrandtSystem.brandtBell_mul`. -/
theorem brandtTheta37_bellSeries_mul {p : ℕ} (hp : p.Prime) (hp37 : ¬ p ∣ 37) :
    (1 - PowerSeries.C (brandtTheta37.B p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * PowerSeries.X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta37.B (p ^ e)) = 1 := by
  have hfun : (fun e ↦ brandtTheta37.B (p ^ e)) =
      CauchyDirichlet.BrandtSystem.powB (brandtTheta37.B p) (p : ℤ) :=
    funext (brandtTheta37_pow_eq_powB hp hp37)
  rw [hfun]
  exact CauchyDirichlet.BrandtSystem.brandtBell_mul (brandtTheta37.B p) (p : ℤ)

end OperatorBellAndHecke

end TauTrack.GrossZagier.QuaternionBrandtSystem
