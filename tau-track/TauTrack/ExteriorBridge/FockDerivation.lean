module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.OfEnd
public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.Algebra.Lie.ExteriorPower
public import Mathlib.Tactic

/-!
# A derivation of the exterior algebra as a sum of creations after contractions

An endomorphism `f` of `M` induces a derivation of `⋀ M` (TauCeti's `ExteriorAlgebra.derivationOfEnd`;
on `⋀ᵏ M` it is `exteriorPower.lieMap k f`). TauCeti also has, for a basis `b`, the two basic
operators in coordinates: creation `x ↦ b i ∧ x` and contraction by the coordinate `b i*`
(`ι_mul_basis`, `contractLeft_coord_basis`). This file ties the two together.

* `createContract m d`: the operator `x ↦ m ∧ (d ⌟ x)`.
* `createContract_mem_derivationLieAlgebra`: it is a derivation.
* `derivationOfEnd_smulRight`: it is the derivation induced by the rank-one map `v ↦ d(v)·m`.
* `derivationOfEnd_eq_sum`: **for a finite basis `b`,
  `D_f x = Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ x)`.** In the language of a Fock space: `D_f = Σ f_{ji} a†_j a_i`.
* `derivationOfEnd_basis_of_monomial`: **the matrix of a monomial derivation.** If
  `f(b s) = c(s)·b(π s)`, then on the basis vector `e_S` of a finite set `S`
  `D_f e_S = Σ_{s ∈ S, π s ∉ S∖{s}} c(s)·(−1)^{#{u ∈ S : u < s} + #{u ∈ S∖{s} : u < π s}}·e_{S∖{s}∪{π s}}`.
* `coe_lieMap_basis_of_monomial`: the same for `exteriorPower.lieMap k f` on Mathlib's basis
  `b.exteriorPower k` of `⋀ᵏ M`.
* `neg_one_pow_card_lt_add_card_lt`: the sign is `(−1)` to the number of elements of `S∖{s}`
  strictly between `s` and `π s`: the sign of the coordinate model of S51 (`CodimTwo.derEntry`).

S52 queue row 8, first part (`docs/batches/S52-progress.md`). The second part compares this formula with
`derMat` on bitmasks.
-/

@[expose] public section

open CliffordAlgebra TauCeti TauCeti.ExteriorAlgebra

namespace TauTrack.ExteriorBridge

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Creation after contraction**: `x ↦ m ∧ (d ⌟ x)`. -/
noncomputable def createContract (m : M) (d : Module.Dual R M) :
    Module.End R (ExteriorAlgebra R M) :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ contractLeft (Q := (0 : QuadraticForm R M)) d

theorem createContract_apply (m : M) (d : Module.Dual R M) (x : ExteriorAlgebra R M) :
    createContract m d x =
      ExteriorAlgebra.ι R m * contractLeft (Q := (0 : QuadraticForm R M)) d x := rfl

/-- On a generator: `m ∧ (d ⌟ v) = d(v)·m`. -/
theorem createContract_ι (m : M) (d : Module.Dual R M) (v : M) :
    createContract m d (ExteriorAlgebra.ι R v) = d v • ExteriorAlgebra.ι R m := by
  rw [createContract_apply]
  change ExteriorAlgebra.ι R m *
    contractLeft (Q := (0 : QuadraticForm R M)) d (CliffordAlgebra.ι (0 : QuadraticForm R M) v) = _
  rw [contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def]

/-- **Creation after contraction is a derivation**: contraction is an odd derivation, and a vector
commutes with `x` up to the grade involution of `x`. -/
theorem createContract_mem_derivationLieAlgebra (m : M) (d : Module.Dual R M) :
    createContract m d ∈ derivationLieAlgebra R (ExteriorAlgebra R M) := by
  rw [mem_derivationLieAlgebra]
  intro x y
  simp only [createContract_apply]
  rw [CliffordAlgebra.contractLeft_mul, mul_add, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [ExteriorAlgebra.ι_mul_eq_involute_mul m (involute x), involute_involute, mul_assoc]

/-- **The derivation of a rank-one map** `v ↦ d(v)·m` is creation by `m` after contraction by
`d`. -/
theorem derivationOfEnd_smulRight (d : Module.Dual R M) (m : M) (x : ExteriorAlgebra R M) :
    (ExteriorAlgebra.derivationOfEnd R M (d.smulRight m) : Module.End R (ExteriorAlgebra R M)) x =
      ExteriorAlgebra.ι R m * contractLeft (Q := (0 : QuadraticForm R M)) d x := by
  have h := ExteriorAlgebra.eq_derivationOfEnd (f := d.smulRight m)
    (D := ⟨createContract m d, createContract_mem_derivationLieAlgebra m d⟩) (fun v ↦ by
      change createContract m d (ExteriorAlgebra.ι R v) = _
      rw [createContract_ι, LinearMap.smulRight_apply, map_smul])
  rw [← h]
  rfl

/-- **A derivation is a sum of creations after contractions**: for a finite basis `b`,
`D_f x = Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ x)`. -/
theorem derivationOfEnd_eq_sum {I : Type*} [Fintype I] (b : Module.Basis I R M)
    (f : Module.End R M) (x : ExteriorAlgebra R M) :
    (ExteriorAlgebra.derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M)) x =
      ∑ i, ExteriorAlgebra.ι R (f (b i)) *
        contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x := by
  have h := ExteriorAlgebra.eq_derivationOfEnd (f := f)
    (D := ⟨∑ i, createContract (f (b i)) (b.coord i),
      sum_mem fun i _ ↦ createContract_mem_derivationLieAlgebra _ _⟩) (fun v ↦ by
      change (∑ i, createContract (f (b i)) (b.coord i)) (ExteriorAlgebra.ι R v) = _
      rw [LinearMap.sum_apply]
      simp only [createContract_ι, Module.Basis.coord_apply]
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul])
  rw [← h]
  change (∑ i, createContract (f (b i)) (b.coord i)) x = _
  rw [LinearMap.sum_apply]
  rfl

/-- A sign in `ℤˣ` acting on a module is the same sign in `R`. -/
theorem neg_one_pow_units_smul {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ) (x : N) :
    ((-1 : ℤˣ) ^ n) • x = ((-1 : R) ^ n) • x := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, Units.neg_smul, one_smul, neg_smul, one_smul]

/-- **The matrix of a monomial derivation.** If `f(b s) = c(s)·b(π s)` for every `s`, then
`D_f e_S` is the sum over `s ∈ S` with `π s ∉ S∖{s}` of `c(s)` times a sign times
`e_{S∖{s}∪{π s}}`. -/
theorem derivationOfEnd_basis_of_monomial {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I R M) (f : Module.End R M) (π : I → I) (c : I → R)
    (hf : ∀ s, f (b s) = c s • b (π s)) (S : Finset I) :
    (ExteriorAlgebra.derivationOfEnd R M f : Module.End R (ExteriorAlgebra R M))
        (b.ExteriorAlgebra S) =
      ∑ s ∈ S, if π s ∈ S.erase s then 0 else
        (c s * (-1) ^ ((S.filter (· < s)).card + ((S.erase s).filter (· < π s)).card)) •
          b.ExteriorAlgebra (insert (π s) (S.erase s)) := by
  classical
  rw [derivationOfEnd_eq_sum b f]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
    rw [contractLeft_coord_basis, if_neg hi, mul_zero])]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hf, contractLeft_coord_basis, if_pos hs, map_smul, smul_mul_assoc, mul_smul_comm,
    ι_mul_basis]
  split_ifs with hπ
  · rw [smul_zero, smul_zero]
  · rw [basisEraseSign_eq_neg_one_pow_card_filter_lt, basisEraseSign_eq_neg_one_pow_card_filter_lt,
      neg_one_pow_units_smul (R := R), neg_one_pow_units_smul (R := R), smul_smul, smul_smul,
      pow_add]
    have hfil : (insert (π s) (S.erase s)).filter (· < π s) = (S.erase s).filter (· < π s) := by
      rw [Finset.filter_insert, if_neg (lt_irrefl _)]
    rw [hfil, mul_assoc]

/-- **The sign counts the elements strictly between.** For `s, p ∉ T`, the number of elements of
`T` below `s` plus the number below `p` has the parity of the number strictly between `s` and
`p`. -/
theorem neg_one_pow_card_lt_add_card_lt {I : Type*} [LinearOrder I] (T : Finset I) {s p : I}
    (hs : s ∉ T) (hp : p ∉ T) :
    (-1 : R) ^ ((T.filter (· < s)).card + (T.filter (· < p)).card) =
      (-1) ^ (T.filter fun u ↦ min s p < u ∧ u < max s p).card := by
  classical
  have key : ∀ {a c : I}, a ≤ c → a ∉ T →
      (T.filter (· < c)).card =
        (T.filter (· < a)).card + (T.filter fun u ↦ a < u ∧ u < c).card := by
    intro a c hac ha
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, huc⟩
        rcases lt_trichotomy u a with h | h | h
        · exact Or.inl ⟨hu, h⟩
        · exact absurd (h ▸ hu) ha
        · exact Or.inr ⟨hu, h, huc⟩
      · rintro (⟨hu, h⟩ | ⟨hu, -, h⟩)
        · exact ⟨hu, lt_of_lt_of_le h hac⟩
        · exact ⟨hu, h⟩
    · rw [Finset.disjoint_filter]
      intro u _ h1 h2
      exact lt_asymm h1 h2.1
  have aux : ∀ x y : ℕ, (-1 : R) ^ (x + x + y) = (-1) ^ y := fun x y ↦ by
    rw [← two_mul, pow_add, pow_mul]
    norm_num
  rcases le_total s p with h | h
  · rw [min_eq_left h, max_eq_right h, key h hs, ← add_assoc]
    exact aux _ _
  · rw [min_eq_right h, max_eq_left h, key h hp, add_comm, ← add_assoc]
    exact aux _ _

/-! ### On an exterior power -/

/-- Mathlib's basis vector of `⋀ᵏ M` indexed by a `k`-subset `s` is the basis vector `e_s` of the
exterior algebra. -/
theorem coe_basis_exteriorPower {I : Type*} [LinearOrder I] (b : Module.Basis I R M) {k : ℕ}
    (s : Set.powersetCard I k) :
    ((b.exteriorPower k s : ⋀[R]^k M) : ExteriorAlgebra R M) = b.ExteriorAlgebra s.val := by
  rw [ExteriorAlgebra.basis_apply_powersetCard, exteriorPower.basis_apply]
  rfl

/-- **The infinitesimal action `exteriorPower.lieMap k f` of a monomial endomorphism on Mathlib's
basis of `⋀ᵏ M`.** -/
theorem coe_lieMap_basis_of_monomial {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I R M) (f : Module.End R M) (π : I → I) (c : I → R)
    (hf : ∀ s, f (b s) = c s • b (π s)) {k : ℕ} (S : Set.powersetCard I k) :
    ((exteriorPower.lieMap k f (b.exteriorPower k S) : ⋀[R]^k M) : ExteriorAlgebra R M) =
      ∑ s ∈ S.val, if π s ∈ S.val.erase s then 0 else
        (c s * (-1) ^ ((S.val.filter (· < s)).card + ((S.val.erase s).filter (· < π s)).card)) •
          b.ExteriorAlgebra (insert (π s) (S.val.erase s)) := by
  rw [← ExteriorAlgebra.derivationOfEnd_apply_coe, coe_basis_exteriorPower,
    derivationOfEnd_basis_of_monomial b f π c hf]

end TauTrack.ExteriorBridge
