module

public import TauTrack.Hub.UnitaryCount

/-!
# `#U_g = w^g·g!` over `ℤ`, `ℤ[i]` and `ℤ[ρ]`

The automorphism weight `1/w` of the class number formula becomes, in genus `g`, the order of the unitary
group of the standard Hermitian form: the norm-one elements wreathed with `S_g`. This file proves it once,
for any commutative ring `R` with involution, characteristic zero, whose norms `zz̄` are natural numbers
vanishing only at `0`:

* `row_normOne`: a row of a unitary matrix has exactly one nonzero entry, of norm one;
* `unitary_eq_monomialN`: **every unitary matrix is monomial with norm-one entries**;
* `ncard_unitary_of_norm`: **`#{U ∈ M_g(R) : UUᴴ = 1} = w^g·g!`**, `w = #{z : zz̄ = 1}`.

Instances:

* `ncard_orthogonal_int`: **`#O_g(ℤ) = 2^g·g!`** (signed permutation matrices; `w = 2`);
* `ncard_unitary_gaussian_of_norm`: **`4^g·g!`** for `ℤ[i]`, as in `ncard_unitary` (`w = 4`);
* `eisensteinRing`: `ℤ[ρ] = {a + bω}` as a star subring of `ℂ`; `eisPair_mul_star`: `N(a + bω) =
  a² − ab + b²`; `natCard_normOne_eisenstein`: `w = 6`;
* `ncard_unitary_eisenstein`: **`#U_g(ℤ[ρ]) = 6^g·g!`**, the automorphisms of `E_ρ^g` with its product
  polarisation.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

section General

variable {R : Type*} [CommRing R] [StarRing R] [CharZero R]
variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The norm-one elements `{z : zz̄ = 1}` of a ring with involution. -/
abbrev NormOne (R : Type*) [CommRing R] [StarRing R] := {z : R // z * star z = 1}

theorem exists_eq_one_of_sum_nat {f : g → ℕ} (h : ∑ j, f j = 1) :
    ∃ j, f j = 1 ∧ ∀ j', j' ≠ j → f j' = 0 := by
  obtain ⟨j, h1, h2⟩ :=
    exists_eq_one_of_sum (f := fun j => (f j : ℤ)) (fun j => by positivity) (by exact_mod_cast h)
  exact ⟨j, by exact_mod_cast h1, fun j' hj' => by exact_mod_cast h2 j' hj'⟩

/-- The monomial matrix `U_{ij} = [σ(i) = j]·u_i` with norm-one entries. -/
def monomialN (σ : Equiv.Perm g) (u : g → NormOne R) : Matrix g g R :=
  of fun i j => if σ i = j then (u i : R) else 0

theorem normOne_ne_zero (u : NormOne R) : (u : R) ≠ 0 := fun h => by
  have := u.2
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem monomialN_unitary (σ : Equiv.Perm g) (u : g → NormOne R) :
    monomialN σ u * (monomialN σ u)ᴴ = 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp only [monomialN, conjTranspose_apply, of_apply, Matrix.one_apply]
    by_cases h : i = k
    · subst h
      simp [(u i).2]
    · rw [ite_eq_right (σ.injective.ne (Ne.symm h)), ite_eq_right h, star_zero, mul_zero]
  · intro j _ hj
    simp only [monomialN, of_apply, ite_eq_right (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monomialN_injective :
    Function.Injective (fun p : Equiv.Perm g × (g → NormOne R) => monomialN p.1 p.2) := by
  rintro ⟨σ, u⟩ ⟨σ', u'⟩ h
  simp only at h
  have e : ∀ i, monomialN σ u i (σ i) = monomialN σ' u' i (σ i) := fun i => by rw [h]
  have hσ : ∀ i, σ' i = σ i := by
    intro i
    have ei := e i
    simp only [monomialN, of_apply] at ei
    by_contra hne
    rw [ite_true, ite_eq_right hne] at ei
    exact normOne_ne_zero _ ei
  have hu : ∀ i, u i = u' i := by
    intro i
    have ei := e i
    simp only [monomialN, of_apply, hσ i] at ei
    exact Subtype.ext (by simpa using ei)
  exact Prod.ext (Equiv.ext fun i => (hσ i).symm) (funext hu)

variable (hN : ∀ z : R, ∃ n : ℕ, z * star z = n) (h0 : ∀ z : R, z * star z = 0 → z = 0)
include hN h0

/-- **A row of a unitary matrix has exactly one nonzero entry, of norm one**, over any commutative ring
with involution whose norms `zz̄` are natural numbers, vanishing only at `0`. -/
theorem row_normOne {U : Matrix g g R} (hU : U * Uᴴ = 1) (i : g) :
    ∃ j, U i j * star (U i j) = 1 ∧ ∀ j', j' ≠ j → U i j' = 0 := by
  have h00 : (U * Uᴴ) i i = (1 : Matrix g g R) i i := by rw [hU]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  simp only [conjTranspose_apply] at h00
  choose n hn using fun j => hN (U i j)
  have hs : ∑ j, n j = 1 := by
    have : ((∑ j, n j : ℕ) : R) = 1 := by
      rw [Nat.cast_sum]
      simp only [← hn]
      exact h00
    exact_mod_cast this
  obtain ⟨j, hj, hj'⟩ := exists_eq_one_of_sum_nat hs
  exact ⟨j, by rw [hn, hj, Nat.cast_one], fun j' hne => h0 _ (by rw [hn, hj' j' hne, Nat.cast_zero])⟩

/-- **Every unitary matrix is monomial with norm-one entries.** -/
theorem unitary_eq_monomialN {U : Matrix g g R} (hU : U * Uᴴ = 1) :
    ∃ σ : Equiv.Perm g, ∃ u : g → NormOne R, monomialN σ u = U := by
  have hUc : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hU
  choose σ hσ1 hσ0 using row_normOne hN h0 hU
  have hne : ∀ i, U i (σ i) ≠ 0 := fun i => normOne_ne_zero ⟨_, hσ1 i⟩
  have hinj : Function.Injective σ := by
    intro i i' h
    obtain ⟨i0, -, hi0⟩ := row_normOne hN h0 hUc (σ i)
    have a : ∀ k, Uᴴ (σ k) k ≠ 0 := fun k => by
      rw [conjTranspose_apply]
      exact fun h0' => hne k (star_eq_zero.1 h0')
    by_contra hii
    by_cases e : i = i0
    · subst e
      exact a i' (h ▸ hi0 i' (Ne.symm hii))
    · exact a i (hi0 i e)
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨τ, fun i => ⟨U i (σ i), hσ1 i⟩, Matrix.ext fun i j => ?_⟩
  simp only [monomialN, of_apply, τ, Equiv.ofBijective_apply]
  split_ifs with h
  · rw [h]
  · exact (hσ0 i j (Ne.symm h)).symm

/-- **`#U_g(R) = w^g·g!`** with `w = #{z : zz̄ = 1}`: the unitary group of the standard Hermitian form is
`μ ≀ S_g`, the norm-one elements wreathed with the symmetric group. -/
theorem ncard_unitary_of_norm [Finite (NormOne R)] :
    {U : Matrix g g R | U * Uᴴ = 1}.ncard =
      Nat.card (NormOne R) ^ Fintype.card g * (Fintype.card g).factorial := by
  have hset : {U : Matrix g g R | U * Uᴴ = 1} =
      Set.range (fun p : Equiv.Perm g × (g → NormOne R) => monomialN p.1 p.2) := by
    ext U
    constructor
    · intro hU
      obtain ⟨σ, u, h⟩ := unitary_eq_monomialN hN h0 hU
      exact ⟨(σ, u), h⟩
    · rintro ⟨⟨σ, u⟩, rfl⟩
      exact monomialN_unitary σ u
  rw [hset, Set.ncard_range_of_injective monomialN_injective, Nat.card_prod, Nat.card_perm,
    Nat.card_fun, Nat.card_eq_fintype_card, mul_comm]

end General

/-! ### The three rings: `ℤ`, `ℤ[i]`, `ℤ[ρ]` -/

section Instances

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- `ℤ`: two norm-one elements, `±1`. -/
theorem natCard_normOne_int : Nat.card (NormOne ℤ) = 2 := by
  have h : {z : ℤ | z * star z = 1} = {1, -1} := by
    ext z
    simp only [Set.mem_ofPred_eq, star_trivial, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact mul_self_eq_one_iff
  change Nat.card ↥{z : ℤ | z * star z = 1} = 2
  rw [Nat.card_coe_set_eq, h, Set.ncard_pair (by decide)]

instance : Finite (NormOne ℤ) := Nat.finite_of_card_ne_zero (by rw [natCard_normOne_int]; norm_num)

/-- **`#O_g(ℤ) = 2^g·g!`**: the signed permutation matrices, the automorphisms of `ℤ^g`. -/
theorem ncard_orthogonal_int :
    {U : Matrix g g ℤ | U * Uᵀ = 1}.ncard = 2 ^ Fintype.card g * (Fintype.card g).factorial := by
  have h := ncard_unitary_of_norm (R := ℤ) (g := g)
    (fun z => ⟨z.natAbs * z.natAbs, by rw [star_trivial, Nat.cast_mul, Int.natAbs_mul_self']⟩)
    (fun z hz => by rw [star_trivial] at hz; exact mul_self_eq_zero.1 hz)
  rw [natCard_normOne_int] at h
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

/-- `ℤ[i]`: four norm-one elements, `±1, ±i`. -/
theorem natCard_normOne_gaussian : Nat.card (NormOne GaussianInt) = 4 := by
  have e : Fin 4 ≃ NormOne GaussianInt :=
    Equiv.ofBijective (fun k => ⟨unitS4 k, unitS4_mul_star k⟩)
      ⟨fun k k' h => unitS4_injective (congrArg Subtype.val h),
        fun z => (exists_unitS4 z.2).imp fun k hk => Subtype.ext hk⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

instance : Finite (NormOne GaussianInt) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_normOne_gaussian]; norm_num)

/-- The general count gives back `ncard_unitary` for `ℤ[i]`. -/
theorem ncard_unitary_gaussian_of_norm :
    {U : Matrix g g GaussianInt | U * Uᴴ = 1}.ncard = 4 ^ Fintype.card g * (Fintype.card g).factorial := by
  rw [ncard_unitary_of_norm
    (fun z => ⟨(Zsqrtd.norm z).natAbs, by
      rw [← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)]⟩)
    (fun z hz => GaussianInt.norm_eq_zero.1 (by
      have : ((Zsqrtd.norm z : ℤ) : GaussianInt) = 0 := by rw [Zsqrtd.norm_eq_mul_conj, hz]
      exact_mod_cast this)), natCard_normOne_gaussian]

/-- `ω = e^{2πi/3}`. -/
noncomputable def omegaEis : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem omegaEis_sq : omegaEis ^ 2 = -1 - omegaEis := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omegaEis, pow_two] <;> nlinarith [h3]

theorem star_omegaEis : star omegaEis = -1 - omegaEis :=
  Complex.ext (by simp [omegaEis]; norm_num) (by simp [omegaEis])

/-- **`ℤ[ρ]` as a star subring of `ℂ`**: `{a + bω}`, closed under complex conjugation. -/
noncomputable def eisensteinRing : StarSubalgebra ℤ ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * omegaEis}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination (b * d : ℂ) * omegaEis_sq
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  algebraMap_mem' r := ⟨r, 0, by simp⟩
  star_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a - b, -b, ?_⟩
    simp only [star_add, star_mul', star_intCast, star_omegaEis]
    push_cast
    ring

/-- Coordinates `(a, b) ↦ a + bω`. -/
noncomputable def eisPair (p : ℤ × ℤ) : eisensteinRing := ⟨p.1 + p.2 * omegaEis, p.1, p.2, rfl⟩

theorem re_eis (a b : ℤ) : ((a : ℂ) + b * omegaEis).re = a - b / 2 := by
  simp [omegaEis]
  ring

theorem im_eis (a b : ℤ) : ((a : ℂ) + b * omegaEis).im = b * (Real.sqrt 3 / 2) := by
  simp [omegaEis]

theorem eisPair_bijective : Function.Bijective eisPair := by
  refine ⟨fun p q h => ?_, fun z => ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [eisPair] at h'
    have him := congrArg Complex.im h'
    have hre := congrArg Complex.re h'
    rw [im_eis, im_eis] at him
    rw [re_eis, re_eis] at hre
    have hs : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have h2 : p.2 = q.2 := by exact_mod_cast mul_right_cancel₀ hs him
    have h1 : p.1 = q.1 := by
      rw [h2] at hre
      exact_mod_cast (sub_left_inj.1 hre)
    exact Prod.ext h1 h2
  · obtain ⟨a, b, hab⟩ := z.2
    exact ⟨(a, b), Subtype.ext hab.symm⟩

/-- **`N(a + bω) = a² − ab + b²`.** -/
theorem eisPair_mul_star (p : ℤ × ℤ) :
    eisPair p * star (eisPair p) = ((p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 : ℤ) : eisensteinRing) := by
  apply Subtype.ext
  simp only [eisPair, MulMemClass.coe_mul, StarMemClass.coe_star, SubringClass.coe_intCast, star_add,
    star_mul', star_intCast, star_omegaEis]
  push_cast
  linear_combination (-(p.2 : ℂ) ^ 2) * omegaEis_sq

theorem eis_norm_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-- `ℤ[ρ]`: six norm-one elements, the sixth roots of unity. -/
theorem natCard_normOne_eisenstein : Nat.card (NormOne eisensteinRing) = 6 := by
  have e : {p : ℤ × ℤ // p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 1} ≃ NormOne eisensteinRing :=
    (Equiv.ofBijective eisPair eisPair_bijective).subtypeEquiv fun p => by
      simp only [Equiv.ofBijective_apply, eisPair_mul_star]
      exact_mod_cast Iff.rfl
  have hs : {p : ℤ × ℤ | p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 1} =
      ↑({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
      have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
      have hb' : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
      have ha' : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
      obtain ⟨ha1, ha2⟩ := ha'
      obtain ⟨hb1, hb2⟩ := hb'
      interval_cases a <;> interval_cases b <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [← Nat.card_congr e]
  change Nat.card ↥{p : ℤ × ℤ | p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 1} = 6
  rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset]
  rfl

instance : Finite (NormOne eisensteinRing) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_normOne_eisenstein]; norm_num)

/-- **`#U_g(ℤ[ρ]) = 6^g·g!`**: the automorphisms of `E_ρ^g` with its product polarisation. -/
theorem ncard_unitary_eisenstein :
    {U : Matrix g g eisensteinRing | U * Uᴴ = 1}.ncard =
      6 ^ Fintype.card g * (Fintype.card g).factorial := by
  rw [ncard_unitary_of_norm (fun z => ?_) (fun z hz => ?_), natCard_normOne_eisenstein]
  · obtain ⟨p, rfl⟩ := eisPair_bijective.2 z
    refine ⟨(p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).natAbs, ?_⟩
    rw [eisPair_mul_star, ← Int.cast_natCast, Int.natAbs_of_nonneg (eis_norm_nonneg _ _)]
  · obtain ⟨p, rfl⟩ := eisPair_bijective.2 z
    rw [eisPair_mul_star] at hz
    have h0 : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 0 := by exact_mod_cast hz
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 - p.2), sq_nonneg p.2]
    have h1 : p.1 = 0 := by rw [h2] at h0; nlinarith
    have : p = 0 := Prod.ext h1 h2
    rw [this]
    exact Subtype.ext (by simp [eisPair])

end Instances

end TauTrack.Hub.SiegelCayley
