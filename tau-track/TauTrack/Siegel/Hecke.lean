module

public import TauTrack.Siegel.HeckeTriangular
public import TauTrack.Siegel.SlashTriangular
public import TauTrack.Siegel.GradedRing
import Mathlib.Tactic

/-!
# Hecke operators on Siegel modular forms

For `m ≥ 1` let `O(m) = Sim n m` be the set of integral `2n × 2n` matrices `γ` with
`γ J γᵀ = m J` ("similitude `m`"). The group `Γ = Sp(2n, ℤ)` acts on `O(m)` from the left and
from the right, and `HeckeQuot n m = Γ \ O(m)`.

For a Siegel modular form `F` of degree `n` and weight `k`,

  `heckeSum m F = ∑_{Γγ ∈ Γ \ O(m)} F ∣[k] (γ / √m)`,

where `γ / √m` is real symplectic, so that the slash of `Form.lean` applies:
`(F ∣[k] (γ/√m))(Z) = m^{nk/2} det (C Z + D)^{−k} F((A Z + B)(C Z + D)⁻¹)` for `γ = (A B; C D)`.

* `Sim.exists_smul_eq_of_map_eq`: two elements of `O(m)` congruent modulo `m` lie in the same
  left coset; hence `Γ \ O(m)` is finite (`instFiniteHeckeQuot`).
* `Sim.exists_smul_toBlocks₂₁_eq_zero`: every coset contains a block triangular matrix
  (from `HeckeTriangular.lean`).
* `heckeSum`: **`heckeSum m F` is again a Siegel modular form of weight `k`.** The terms do not
  depend on the representative because `F` is invariant; the sum is invariant because right
  multiplication by `g ∈ Γ` permutes the cosets; each term is holomorphic and bounded at
  infinity because it can be computed with a triangular representative (`SlashTriangular.lean`).
* `heckeSum_one`: for `m = 1` the operator is the identity.
* `heckeSumₗ`: `heckeSum m` is linear.
* `hecke`: in degree two, `T(m) F = m^{k−3} · heckeSum m F`, the classical normalisation
  `m^{2k−3} ∑ det (C Z + D)^{−k} F(γ · Z)`.

Source for the framework: G. van der Geer, *Siegel modular forms*, arXiv:math/0605346, §16.
For `m = p` prime `O(p)` is the single double coset of `diag(1, p)` (loc. cit., Definition 16.4);
that is not proved here, and for composite `m` the sum over all of `O(m)` is the sum of the
operators of all double cosets of similitude `m`. (In degree two the statement for `m = p` is
proved in `HeckeDouble.lean`.)

Batch S18(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `O(m)`: the integral `2n × 2n` matrices `γ` with `γ J γᵀ = m J`. -/
def Sim (n : Type*) [Fintype n] [DecidableEq n] (m : ℕ) : Type _ :=
  {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ // γ * J n ℤ * γᵀ = (m : ℤ) • J n ℤ}

namespace Sim

variable {m : ℕ}

instance : SMul (symplecticGroup n ℤ) (Sim n m) where
  smul g γ := ⟨g.1 * γ.1, by
    have hg := SymplecticGroup.mem_iff.mp g.2
    calc g.1 * γ.1 * J n ℤ * (g.1 * γ.1)ᵀ = g.1 * (γ.1 * J n ℤ * γ.1ᵀ) * g.1ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (m : ℤ) • J n ℤ := by rw [γ.2, Matrix.mul_smul, Matrix.smul_mul, hg]⟩

theorem smul_val (g : symplecticGroup n ℤ) (γ : Sim n m) : (g • γ).1 = g.1 * γ.1 := rfl

instance : MulAction (symplecticGroup n ℤ) (Sim n m) where
  one_smul γ := Subtype.ext (by rw [smul_val, Submonoid.coe_one, Matrix.one_mul])
  mul_smul g h γ := Subtype.ext (by simp only [smul_val, Submonoid.coe_mul, Matrix.mul_assoc])

/-- Right multiplication by an element of `Sp(2n, ℤ)`. -/
def mulRight (γ : Sim n m) (g : symplecticGroup n ℤ) : Sim n m :=
  ⟨γ.1 * g.1, by
    have hg := SymplecticGroup.mem_iff.mp g.2
    calc γ.1 * g.1 * J n ℤ * (γ.1 * g.1)ᵀ = γ.1 * (g.1 * J n ℤ * g.1ᵀ) * γ.1ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (m : ℤ) • J n ℤ := by rw [hg, γ.2]⟩

theorem mulRight_val (γ : Sim n m) (g : symplecticGroup n ℤ) : (γ.mulRight g).1 = γ.1 * g.1 := rfl

theorem smul_mulRight (h : symplecticGroup n ℤ) (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (h • γ).mulRight g = h • γ.mulRight g :=
  Subtype.ext (by simp only [smul_val, mulRight_val, Matrix.mul_assoc])

theorem mulRight_mulRight_inv (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (γ.mulRight g).mulRight g⁻¹ = γ :=
  Subtype.ext (by
    rw [mulRight_val, mulRight_val, Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one, Matrix.mul_one])

theorem mulRight_inv_mulRight (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (γ.mulRight g⁻¹).mulRight g = γ :=
  Subtype.ext (by
    rw [mulRight_val, mulRight_val, Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.mul_one])

/-! ### The real symplectic matrix `γ / √m` -/

theorem map_smul_J (m : ℕ) :
    (Int.castRingHom ℝ).mapMatrix ((m : ℤ) • J n ℤ) = (m : ℝ) • J n ℝ := by
  rw [← Matrix.map_J (l := n) (R := ℤ) (Int.castRingHom ℝ)]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]

theorem cast_rel (γ : Sim n m) :
    (Int.castRingHom ℝ).mapMatrix γ.1 * J n ℝ * ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ =
      (m : ℝ) • J n ℝ := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix γ.2
  rw [map_smul_J] at h
  simpa only [map_mul, RingHom.mapMatrix_apply, transpose_map, map_J] using h

theorem sqrt_inv_mul_self (m : ℕ) [NeZero m] : (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ * (m : ℝ) = 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ hm.ne']

/-- `γ / √m`, a real symplectic matrix. -/
noncomputable def toReal [NeZero m] (γ : Sim n m) : symplecticGroup n ℝ :=
  ⟨(Real.sqrt m)⁻¹ • (Int.castRingHom ℝ).mapMatrix γ.1, by
    rw [SymplecticGroup.mem_iff, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, γ.cast_rel, smul_smul, smul_smul, sqrt_inv_mul_self, one_smul]⟩

theorem toReal_val [NeZero m] (γ : Sim n m) :
    γ.toReal.1 = (Real.sqrt m)⁻¹ • (Int.castRingHom ℝ).mapMatrix γ.1 := rfl

theorem toReal_smul [NeZero m] (g : symplecticGroup n ℤ) (γ : Sim n m) :
    (g • γ).toReal = ofInt g * γ.toReal :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, toReal_val, toReal_val, smul_val, map_mul, Matrix.mul_smul]; rfl)

theorem toReal_mulRight [NeZero m] (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (γ.mulRight g).toReal = γ.toReal * ofInt g :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, toReal_val, toReal_val, mulRight_val, map_mul, Matrix.smul_mul]; rfl)

theorem toReal_toBlocks₂₁ [NeZero m] {γ : Sim n m} (h : γ.1.toBlocks₂₁ = 0) :
    γ.toReal.1.toBlocks₂₁ = 0 := by
  ext i j
  have h0 : γ.1 (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun h i) j
  simp [toReal_val, toBlocks₂₁, h0]

/-- The transposed relation `γᵀ J γ = m J`. -/
theorem transpose_rel [NeZero m] (γ : Sim n m) : γ.1ᵀ * J n ℤ * γ.1 = (m : ℤ) • J n ℤ := by
  have h := SymplecticGroup.mem_iff'.mp γ.toReal.2
  rw [toReal_val, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul] at h
  have h2 : ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ * J n ℝ * (Int.castRingHom ℝ).mapMatrix γ.1 =
      (m : ℝ) • J n ℝ := by
    have := congrArg (fun X => (m : ℝ) • X) h
    simp only [smul_smul] at this
    rwa [mul_comm, sqrt_inv_mul_self, one_smul] at this
  apply Matrix.map_injective (Int.cast_injective (α := ℝ))
  have h3 := map_smul_J (n := n) m
  simp only [RingHom.mapMatrix_apply] at h2 h3
  change (γ.1ᵀ * J n ℤ * γ.1).map (Int.castRingHom ℝ) = ((m : ℤ) • J n ℤ).map (Int.castRingHom ℝ)
  rw [h3, ← h2]
  simp only [Matrix.map_mul, transpose_map, map_J]

/-- **Every left coset of `Sp(2n, ℤ)` in `O(m)` contains a block triangular matrix.** -/
theorem exists_smul_toBlocks₂₁_eq_zero [NeZero m] (γ : Sim n m) :
    ∃ g : symplecticGroup n ℤ, (g • γ).1.toBlocks₂₁ = 0 :=
  exists_mul_toBlocks₂₁_eq_zero γ.transpose_rel

/-! ### Finiteness of `Sp(2n, ℤ) \ O(m)` -/

/-- If `g γ = γ'` for an integral matrix `g` and `γ, γ' ∈ O(m)`, then `g` is symplectic. -/
theorem exists_smul_eq_of_mul [NeZero m] (γ γ' : Sim n m) (g : Matrix (n ⊕ n) (n ⊕ n) ℤ)
    (hmul : g * γ.1 = γ'.1) : ∃ g : symplecticGroup n ℤ, g • γ = γ' := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h1 : (m : ℤ) • (g * J n ℤ * gᵀ) = (m : ℤ) • J n ℤ :=
    calc (m : ℤ) • (g * J n ℤ * gᵀ) = g * ((m : ℤ) • J n ℤ) * gᵀ := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = g * (γ.1 * J n ℤ * γ.1ᵀ) * gᵀ := by rw [γ.2]
      _ = g * γ.1 * J n ℤ * (g * γ.1)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = γ'.1 * J n ℤ * γ'.1ᵀ := by rw [hmul]
      _ = (m : ℤ) • J n ℤ := γ'.2
  exact ⟨⟨g, SymplecticGroup.mem_iff.mpr (smul_right_injective _ hm h1)⟩, Subtype.ext hmul⟩

/-- Two elements of `O(m)` that differ by `m` times an integral matrix are in the same left
coset: `γ' γ⁻¹ = 1 − E J γᵀ J` is integral. -/
theorem exists_smul_eq_of_add [NeZero m] (γ γ' : Sim n m) (E : Matrix (n ⊕ n) (n ⊕ n) ℤ)
    (h : γ'.1 = γ.1 + (m : ℤ) • E) : ∃ g : symplecticGroup n ℤ, g • γ = γ' := by
  refine exists_smul_eq_of_mul γ γ' (1 - E * J n ℤ * γ.1ᵀ * J n ℤ) ?_
  have e : E * J n ℤ * γ.1ᵀ * J n ℤ * γ.1 = E * J n ℤ * (γ.1ᵀ * J n ℤ * γ.1) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, e, γ.transpose_rel, Matrix.mul_smul, Matrix.mul_assoc,
    J_squared, h, Matrix.mul_neg, Matrix.mul_one, smul_neg, sub_neg_eq_add]

/-- **Two elements of `O(m)` congruent modulo `m` are in the same left coset.** -/
theorem exists_smul_eq_of_map_eq [NeZero m] (γ γ' : Sim n m)
    (h : γ.1.map (Int.cast : ℤ → ZMod m) = γ'.1.map (Int.cast : ℤ → ZMod m)) :
    ∃ g : symplecticGroup n ℤ, g • γ = γ' := by
  have hd : ∀ i j, (m : ℤ) ∣ γ'.1 i j - γ.1 i j := fun i j => by
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at this
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
  refine exists_smul_eq_of_add γ γ' (Matrix.of fun i j => (γ'.1 i j - γ.1 i j) / (m : ℤ)) ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hd i j)]
  ring

end Sim

/-- `Sp(2n, ℤ) \ O(m)`. -/
abbrev HeckeQuot (n : Type*) [Fintype n] [DecidableEq n] (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (symplecticGroup n ℤ) (Sim n m)

variable {m : ℕ}

/-- The class of `γ` in `Sp(2n, ℤ) \ O(m)`. -/
def Sim.mk (γ : Sim n m) : HeckeQuot n m := Quotient.mk _ γ

theorem Sim.mk_smul (g : symplecticGroup n ℤ) (γ : Sim n m) : Sim.mk (g • γ) = Sim.mk γ :=
  Quotient.sound ⟨g, rfl⟩

/-- **`Sp(2n, ℤ) \ O(m)` is finite.** -/
instance instFiniteHeckeQuot [NeZero m] : Finite (HeckeQuot n m) := by
  let f : HeckeQuot n m → Set (Matrix (n ⊕ n) (n ⊕ n) (ZMod m)) := fun q =>
    (fun γ : Sim n m => γ.1.map (Int.cast : ℤ → ZMod m)) '' {γ | Sim.mk γ = q}
  refine Finite.of_injective f fun q q' hqq' => ?_
  induction q using Quotient.inductionOn with
  | _ γ =>
    have h1 : γ.1.map (Int.cast : ℤ → ZMod m) ∈ f q' := hqq' ▸ ⟨γ, rfl, rfl⟩
    obtain ⟨γ', hγ', hred⟩ := h1
    obtain ⟨g, hg⟩ := Sim.exists_smul_eq_of_map_eq γ' γ hred
    change Sim.mk γ = q'
    rw [← hγ', ← hg, Sim.mk_smul]

noncomputable instance instFintypeHeckeQuot [NeZero m] : Fintype (HeckeQuot n m) :=
  Fintype.ofFinite _

/-- Right multiplication by `g ∈ Sp(2n, ℤ)` on `Sp(2n, ℤ) \ O(m)`. -/
def HeckeQuot.mulRight (q : HeckeQuot n m) (g : symplecticGroup n ℤ) : HeckeQuot n m :=
  Quotient.map' (fun γ => γ.mulRight g) (by
    rintro γ γ' ⟨h, rfl⟩
    exact ⟨h, (Sim.smul_mulRight h γ' g).symm⟩) q

theorem HeckeQuot.mk_mulRight (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (Sim.mk γ).mulRight g = Sim.mk (γ.mulRight g) := rfl

/-- Right multiplication by `g` permutes the cosets. -/
def HeckeQuot.mulRightEquiv (g : symplecticGroup n ℤ) : HeckeQuot n m ≃ HeckeQuot n m where
  toFun q := q.mulRight g
  invFun q := q.mulRight g⁻¹
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ γ => exact congrArg Sim.mk (Sim.mulRight_mulRight_inv γ g)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ γ => exact congrArg Sim.mk (Sim.mulRight_inv_mulRight γ g)

/-! ## The Hecke sum -/

theorem slash_sum {ι : Type*} (k : ℤ) (M : symplecticGroup n ℝ) (s : Finset ι)
    (f : ι → SiegelUpperHalfSpace n → ℂ) :
    slash k M (∑ i ∈ s, f i) = ∑ i ∈ s, slash k M (f i) := by
  funext Z
  simp [slash_apply, Finset.sum_apply, Finset.mul_sum]

theorem IsHolomorphic.sum {ι : Type*} (s : Finset ι) {f : ι → SiegelUpperHalfSpace n → ℂ}
    (h : ∀ i ∈ s, IsHolomorphic (f i)) : IsHolomorphic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (0 : SiegelModularForm n 0).holo
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, IsHolomorphic, SiegelModularForm.extend_add]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsBoundedAtInfinity.sum {ι : Type*} (s : Finset ι)
    {f : ι → SiegelUpperHalfSpace n → ℂ} (h : ∀ i ∈ s, IsBoundedAtInfinity (f i)) :
    IsBoundedAtInfinity (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (0 : SiegelModularForm n 0).bdd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {k : ℤ}

/-- The term `F ∣[k] (γ/√m)` of the coset `Γγ`. It does not depend on `γ` because `F` is
invariant under `Γ = Sp(2n, ℤ)`. -/
noncomputable def heckeTerm [NeZero m] (F : SiegelModularForm n k) (q : HeckeQuot n m) :
    SiegelUpperHalfSpace n → ℂ :=
  Quotient.liftOn' q (fun γ => slash k γ.toReal F.toFun) (by
    rintro γ γ' ⟨g, rfl⟩
    change slash k (g • γ').toReal F.toFun = slash k γ'.toReal F.toFun
    rw [Sim.toReal_smul, slash_mul, F.slash_eq])

theorem heckeTerm_mk [NeZero m] (F : SiegelModularForm n k) (γ : Sim n m) :
    heckeTerm F (Sim.mk γ) = slash k γ.toReal F.toFun := rfl

/-- Slashing the term of `Γγ` by `g ∈ Γ` gives the term of `Γγg`. -/
theorem slash_heckeTerm [NeZero m] (F : SiegelModularForm n k) (g : symplecticGroup n ℤ)
    (q : HeckeQuot n m) : slash k (ofInt g) (heckeTerm F q) = heckeTerm F (q.mulRight g) := by
  induction q using Quotient.inductionOn with
  | _ γ =>
    change slash k (ofInt g) (slash k γ.toReal F.toFun) = slash k (γ.mulRight g).toReal F.toFun
    rw [Sim.toReal_mulRight, slash_mul]

theorem isHolomorphic_heckeTerm [NeZero m] (F : SiegelModularForm n k) (q : HeckeQuot n m) :
    IsHolomorphic (heckeTerm F q) := by
  induction q using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨g, hg⟩ := γ.exists_smul_toBlocks₂₁_eq_zero
    change IsHolomorphic (heckeTerm F (Sim.mk γ))
    rw [← Sim.mk_smul g γ, heckeTerm_mk]
    exact isHolomorphic_slash_of_toBlocks₂₁ k _ (Sim.toReal_toBlocks₂₁ hg) F.holo

theorem isBoundedAtInfinity_heckeTerm [NeZero m] (F : SiegelModularForm n k)
    (q : HeckeQuot n m) : IsBoundedAtInfinity (heckeTerm F q) := by
  induction q using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨g, hg⟩ := γ.exists_smul_toBlocks₂₁_eq_zero
    change IsBoundedAtInfinity (heckeTerm F (Sim.mk γ))
    rw [← Sim.mk_smul g γ, heckeTerm_mk]
    exact isBoundedAtInfinity_slash_of_toBlocks₂₁ k _ (Sim.toReal_toBlocks₂₁ hg) F.bdd

/-- **The Hecke sum `∑_{Γγ ∈ Γ\O(m)} F ∣[k] (γ/√m)` of a Siegel modular form of weight `k` is a
Siegel modular form of weight `k`.** -/
noncomputable def heckeSum (m : ℕ) [NeZero m] (F : SiegelModularForm n k) :
    SiegelModularForm n k where
  toFun := ∑ q : HeckeQuot n m, heckeTerm F q
  holo := IsHolomorphic.sum _ fun q _ => isHolomorphic_heckeTerm F q
  slash_eq g := by
    rw [slash_sum]
    simp_rw [slash_heckeTerm]
    exact Fintype.sum_equiv (HeckeQuot.mulRightEquiv g) _ _ fun q => rfl
  bdd := IsBoundedAtInfinity.sum _ fun q _ => isBoundedAtInfinity_heckeTerm F q

theorem heckeSum_apply (m : ℕ) [NeZero m] (F : SiegelModularForm n k)
    (Z : SiegelUpperHalfSpace n) :
    heckeSum m F Z = ∑ q : HeckeQuot n m, heckeTerm F q Z := by
  change (∑ q : HeckeQuot n m, heckeTerm F q) Z = _
  rw [Finset.sum_apply]

/-- The term of the coset `Γγ`, written out: `j(γ/√m, Z)^{−k} F((γ/√m) · Z)`. -/
theorem heckeTerm_mk_apply [NeZero m] (F : SiegelModularForm n k) (γ : Sim n m)
    (Z : SiegelUpperHalfSpace n) :
    heckeTerm F (Sim.mk γ) Z = j γ.toReal.1 Z.1 ^ (-k) * F (γ.toReal • Z) := rfl

/-! ## `m = 1` -/

/-- The identity matrix, in `O(1)`. -/
def Sim.one : Sim n 1 := ⟨1, by simp⟩

theorem Sim.exists_smul_one (γ : Sim n 1) : ∃ g : symplecticGroup n ℤ, g • Sim.one = γ :=
  ⟨⟨γ.1, SymplecticGroup.mem_iff.mpr (by simpa using γ.2)⟩, Subtype.ext (Matrix.mul_one _)⟩

theorem Sim.toReal_one : (Sim.one : Sim n 1).toReal = 1 := by
  apply Subtype.ext
  rw [Sim.toReal_val]
  change (Real.sqrt ((1 : ℕ) : ℝ))⁻¹ •
    (Int.castRingHom ℝ).mapMatrix (1 : Matrix (n ⊕ n) (n ⊕ n) ℤ) = 1
  rw [Nat.cast_one, Real.sqrt_one, inv_one, one_smul, map_one]

/-- **For `m = 1` the Hecke sum is the identity**: `O(1) = Sp(2n, ℤ)` is a single coset. -/
theorem heckeSum_one (F : SiegelModularForm n k) : heckeSum 1 F = F := by
  have huniq : ∀ q : HeckeQuot n 1, q = Sim.mk Sim.one := fun q => by
    induction q using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨g, rfl⟩ := Sim.exists_smul_one γ
      exact Sim.mk_smul g _
  ext Z
  rw [heckeSum_apply, Fintype.sum_eq_single (Sim.mk Sim.one) fun q hq => absurd (huniq q) hq,
    heckeTerm_mk, Sim.toReal_one, slash_one]
  rfl

/-! ## Linearity -/

theorem heckeTerm_add [NeZero m] (F G : SiegelModularForm n k) (q : HeckeQuot n m) :
    heckeTerm (F + G) q = heckeTerm F q + heckeTerm G q := by
  induction q using Quotient.inductionOn with
  | _ γ => exact slash_add k γ.toReal F.toFun G.toFun

theorem heckeTerm_smul [NeZero m] (c : ℂ) (F : SiegelModularForm n k) (q : HeckeQuot n m) :
    heckeTerm (c • F) q = c • heckeTerm F q := by
  induction q using Quotient.inductionOn with
  | _ γ => exact slash_smul k γ.toReal c F.toFun

theorem heckeSum_add (m : ℕ) [NeZero m] (F G : SiegelModularForm n k) :
    heckeSum m (F + G) = heckeSum m F + heckeSum m G := by
  ext Z
  rw [SiegelModularForm.coe_add, Pi.add_apply, heckeSum_apply, heckeSum_apply, heckeSum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => congrFun (heckeTerm_add F G q) Z

theorem heckeSum_smul (m : ℕ) [NeZero m] (c : ℂ) (F : SiegelModularForm n k) :
    heckeSum m (c • F) = c • heckeSum m F := by
  ext Z
  rw [SiegelModularForm.coe_smul, Pi.smul_apply, heckeSum_apply, heckeSum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => congrFun (heckeTerm_smul c F q) Z

/-- The Hecke sum as a linear map `M_k → M_k`. -/
noncomputable def heckeSumₗ (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) (m : ℕ) [NeZero m] :
    SiegelModularForm n k →ₗ[ℂ] SiegelModularForm n k where
  toFun := heckeSum m
  map_add' := heckeSum_add m
  map_smul' := heckeSum_smul m

@[simp] theorem heckeSumₗ_apply (m : ℕ) [NeZero m] (F : SiegelModularForm n k) :
    heckeSumₗ n k m F = heckeSum m F := rfl

/-! ## Degree two -/

/-- **The Hecke operator `T(m)` on Siegel modular forms of degree two**, in the classical
normalisation

  `T(m) F (Z) = m^{2k−3} ∑_{Γγ ∈ Γ\O(m)} det (C Z + D)^{−k} F((A Z + B)(C Z + D)⁻¹)`.

The factor here is `m^{k−3}` because the slash by `γ/√m` already contains `m^k` in degree two.
For `m = p` prime this is the operator `T(p)`. -/
noncomputable def hecke (k : ℤ) (m : ℕ) [NeZero m] :
    SiegelModularForm (Fin 2) k →ₗ[ℂ] SiegelModularForm (Fin 2) k :=
  ((m : ℂ) ^ (k - 3)) • heckeSumₗ (Fin 2) k m

theorem hecke_apply (m : ℕ) [NeZero m] (F : SiegelModularForm (Fin 2) k) :
    hecke k m F = ((m : ℂ) ^ (k - 3)) • heckeSum m F := rfl

theorem hecke_one (F : SiegelModularForm (Fin 2) k) : hecke k 1 F = F := by
  rw [hecke_apply, heckeSum_one, Nat.cast_one, _root_.one_zpow, one_smul]

end TauTrack.Siegel
