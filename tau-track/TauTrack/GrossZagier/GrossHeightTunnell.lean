module

public import TauTrack.GrossZagier.GrossHeightTunnellFiber

/-!
# Gross Proposition 6.4 at level 32 and Tunnell's weight-3/2 coefficients

Part 4 (headline module) of the level-32 Gross Proposition 6.4 proof:
evaluates the genus characters of ideals and of the Atkin–Lehner class `C_W`, proves the 2-torsion
cardinality and local-to-global gluing over `Cl(K)`, evaluates the interior sum, and assembles
Gross (1987), Proposition 6.4 for `B₂ = (−1, −1)` and Pizer's level-32 orders `R₁, R₂` across all
squarefree `n : ℕ` with `n % 8 = 3`.
-/

@[expose] public section

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries NumberField
open scoped MatrixGroups BigOperators NumberField

namespace TauTrack.GrossZagier.GrossHeightTunnell

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.GrossZagier.GrossGenus TauTrack.GrossZagier.GrossTraceLocal
  TauTrack.HurwitzQuaternions.HurwitzGauss TauTrack.HurwitzQuaternions.HurwitzEichler TauTrack.HurwitzQuaternions.ThreeSquaresMod8
  TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.GrossZagier.QuadraticTwistChar

section GrossProp64

/-! ### Section 5c-2: Genus characters of ideals and of `C_W` -/

private lemma primeDiscrsOf_odd_props {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let p := primeOfPrimeDiscr P
    p.Prime ∧ Odd p ∧ P.natAbs = p ∧ p ∣ n := by
  have hP_pd : Multiquadratic.IsPrimeDiscriminant P := isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_dvd_D : P ∣ -(n : ℤ) := by
    rw [← primeDiscrsOf_prod hD_fund]
    exact Finset.dvd_prod_of_mem id hP
  have hP_natAbs_dvd : P.natAbs ∣ n := by
    have := Int.natAbs_dvd_natAbs.mpr hP_dvd_D
    simpa [Int.natAbs_neg] using this
  have hp_prime : (primeOfPrimeDiscr P).Prime := primeOfPrimeDiscr_prime hP_pd
  obtain ⟨k, hk1, hk_eq⟩ := exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hp_dvd_n : primeOfPrimeDiscr P ∣ n := by
    have hd : primeOfPrimeDiscr P ∣ P.natAbs := by
      rw [hk_eq]; exact dvd_pow_self _ (by omega)
    exact dvd_trans hd hP_natAbs_dvd
  have hp_odd : Odd (primeOfPrimeDiscr P) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2 : 2 ∣ primeOfPrimeDiscr P := even_iff_two_dvd.mp hev
    have h2n : 2 ∣ n := dvd_trans h2 hp_dvd_n
    omega
  have hk1_eq : k = 1 := by
    by_contra hne
    have h2k : 2 ≤ k := by omega
    have hp2 : primeOfPrimeDiscr P ^ 2 ∣ P.natAbs := by
      rw [hk_eq]; exact pow_dvd_pow _ h2k
    have hp2_n : primeOfPrimeDiscr P ^ 2 ∣ n := dvd_trans hp2 hP_natAbs_dvd
    have hu : IsUnit (primeOfPrimeDiscr P) := hn_sq (primeOfPrimeDiscr P) (by simpa [sq] using hp2_n)
    exact hp_prime.ne_one (Nat.isUnit_iff.mp hu)
  have hnatAbs : P.natAbs = primeOfPrimeDiscr P := by rw [hk_eq, hk1_eq, pow_one]
  exact ⟨hp_prime, hp_odd, hnatAbs, hp_dvd_n⟩

private lemma chiD_sq_eq_one_of_coprime {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℤ} (hcop : Nat.Coprime a.natAbs D.natAbs) :
    (chiD hD a) ^ 2 = 1 := by
  have h1 : chiD hD a = (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD a : ℂ) := by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [h1]
  have hu : IsUnit (a : ZMod D.natAbs) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod D.natAbs), ZMod.isUnit_iff_coprime]
    have hcop_z : IsCoprime a (D.natAbs : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hval : Nat.Coprime (a : ZMod D.natAbs).val D.natAbs := by
      have hmod : ((a : ZMod D.natAbs).val : ℤ) ≡ a [ZMOD (D.natAbs : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hcop' : IsCoprime ((a : ZMod D.natAbs).val : ℤ) (D.natAbs : ℤ) := by
        obtain ⟨k, hk⟩ := hmod.symm.dvd
        obtain ⟨u, v, huv⟩ := hcop_z
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_abs] using hcop'
    exact hval
  obtain ⟨u, hu_eq⟩ := hu
  have hunit : IsUnit (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD (u : ZMod D.natAbs)) :=
    u.isUnit.map (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).toMonoidHom
  rcases Int.isUnit_iff.mp hunit with hval | hval
  · rw [← hu_eq, hval]; norm_num
  · rw [← hu_eq, hval]; norm_num

set_option maxHeartbeats 800000 in
private lemma genusChar_mk0_eq_chiD {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))))
    (hcop : Nat.Coprime (Ideal.absNorm I.1) (primeOfPrimeDiscr P)) :
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    (genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
      (Finset.singleton_subset_iff.mpr hP) (ClassGroup.mk0 I) : ℂ) =
      chiD hP_fund (Ideal.absNorm I.1) := by
  intro hP_fund
  let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hD_neg : -(n : ℤ) < 0 := by omega
  obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
  let K := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  let : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := ⟨by
    have h : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [h]; exact ‹Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))›.elim⟩
  let χP : ClassGroup (𝓞 K) →* ℤˣ :=
    genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥),
      Nat.Coprime (Ideal.absNorm J) (primeOfPrimeDiscr P) →
      (χP (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) : ℂ) =
        chiD hP_fund (Ideal.absNorm J) by
    exact h I.1 (nonZeroDivisors.ne_zero I.2) hcop
  intro J hJ hJ_cop
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ hJ_cop
  · intro u hu _ _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have hmk : ClassGroup.mk0 (⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp⟩
    rw [hmk, map_one, Ideal.absNorm_top]; simp
  · intro a 𝔮 ha h𝔮 ih _ hqa_cop
    have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮.ne_zero
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    rw [map_mul] at hqa_cop ⊢
    have h𝔮_cop : Nat.Coprime (Ideal.absNorm 𝔮) (primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).1
    have ha_cop : Nat.Coprime (Ideal.absNorm a) (primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).2
    have hmk_mul : ClassGroup.mk0 (⟨𝔮 * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔮_ne ha)⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        ClassGroup.mk0 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ *
        ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ := by
      rw [← map_mul]; rfl
    rw [hmk_mul, map_mul, Units.val_mul, Int.cast_mul, Nat.cast_mul, map_mul, ih ha ha_cop]
    congr 1
    -- Base case: prime ideal `𝔮` with `Nat.Coprime (Ideal.absNorm 𝔮) p`!
    have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
    have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
      by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by
        have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne); omega))
    have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_prime : q.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔮 := by
        have : (q : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
        rw [← this]; exact hq_spec.2
      rcases h𝔮_prime.mem_or_mem hmul with h | h
      · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
      · have hm1 : 1 < m := by nlinarith
        have hm_lt : m < q := by nlinarith
        exact Nat.find_min hex hm_lt ⟨hm1, h⟩
    have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hpeq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by norm_cast
      rw [hpeq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
      rw [hfin]; simp
    obtain ⟨𝔮', h𝔮'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
    have hprod_norm : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔮' = q ^ 2 := by
      have := congrArg Ideal.absNorm h𝔮'; rw [map_mul, hnorm_q] at this; exact this.symm
    rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮', hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · -- `Ideal.absNorm 𝔮 = q` (split or ramified at `q ≠ p`)!
      rw [pow_one] at hk_eq
      have h𝔮'_norm : Ideal.absNorm 𝔮' = q := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      have h𝔮'_ne : 𝔮' ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮'_norm; exact hq_prime.ne_zero h𝔮'_norm.symm
      have hqp_ne : q ≠ primeOfPrimeDiscr P := by
        intro heq; rw [hk_eq, heq, Nat.coprime_self] at h𝔮_cop
        exact hp_prime.ne_one h𝔮_cop
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes hq_prime hp_prime).mpr hqp_ne
      -- Every ideal `L` of norm `q` equals `𝔮` or `𝔮'`!
      have hfiber_q : ∀ L : nonZeroDivisors (Ideal (𝓞 K)), Ideal.absNorm L.1 = q →
          L.1 = 𝔮 ∨ L.1 = 𝔮' := by
        intro L hLq
        have hL_ne : L.1 ≠ ⊥ := by
          intro hb; rw [hb, Ideal.absNorm_bot] at hLq; exact hq_prime.ne_zero hLq.symm
        have hq_mem : (q : 𝓞 K) ∈ L.1 := by rw [← hLq]; exact Ideal.absNorm_mem L.1
        have hdvd : L.1 ∣ 𝔮 * 𝔮' := by
          rw [← h𝔮']; exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hL_ne_top : L.1 ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at hLq; exact hq_prime.ne_one hLq.symm
        have hL_prime : L.1.IsPrime := by
          refine Ideal.IsMaximal.isPrime ⟨⟨hL_ne_top, fun M hLM ↦ ?_⟩⟩
          obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hLM.le
          have hm := congrArg Ideal.absNorm hN; rw [map_mul, hLq] at hm
          rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
          · exact Ideal.absNorm_eq_one_iff.mp h1
          · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
            rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hLM.ne hN
        rw [Ideal.dvd_iff_le] at hdvd
        rcases hL_prime.mul_le.mp hdvd with hle | hle
        · left; exact ((h𝔮_prime.isMaximal h𝔮_ne).eq_of_le hL_prime.ne_top hle).symm
        · have h𝔮'_ne_top : 𝔮' ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at h𝔮'_norm; exact hq_prime.ne_one h𝔮'_norm.symm
          have h𝔮'_prime : 𝔮'.IsPrime := by
            refine Ideal.IsMaximal.isPrime ⟨⟨h𝔮'_ne_top, fun M hM ↦ ?_⟩⟩
            obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hM.le
            have hm := congrArg Ideal.absNorm hN; rw [map_mul, h𝔮'_norm] at hm
            rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
            · exact Ideal.absNorm_eq_one_iff.mp h1
            · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
              rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hM.ne hN
          right; exact ((h𝔮'_prime.isMaximal h𝔮'_ne).eq_of_le hL_prime.ne_top hle).symm
      -- Moreover `ClassGroup.mk0 𝔮' = (ClassGroup.mk0 𝔮)⁻¹`, so `χP [𝔮'] = χP [𝔮]`!
      let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩
      let 𝔮'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮', mem_nonZeroDivisors_of_ne_zero h𝔮'_ne⟩
      have hχ_eq : χP (ClassGroup.mk0 𝔮'₀) = χP (ClassGroup.mk0 𝔮₀) := by
        have h1 : ClassGroup.mk0 𝔮₀ * ClassGroup.mk0 𝔮'₀ = 1 := by
          rw [← map_mul, ClassGroup.mk0_eq_one_iff]
          exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
        have h2 : ClassGroup.mk0 𝔮'₀ = (ClassGroup.mk0 𝔮₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, map_inv]
        rcases Int.units_eq_one_or (χP (ClassGroup.mk0 𝔮₀)) with hv | hv <;> simp [hv]
      -- Now evaluate `sum_genusChar_idealClassCount_eq_rGenus` for `S = {P}` at `q`!
      have hgen := sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) q
      dsimp only at hgen
      have hlhs : ∑ A : ClassGroup (𝓞 K),
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) *
            (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
        have hfib : ∀ A : ClassGroup (𝓞 K),
            (χP A : ℂ) * (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
              ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
                (χP (ClassGroup.mk0 L) : ℂ) := by
          intro A
          rw [idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL; simp [hL.2]
        change ∑ A : ClassGroup (𝓞 K), (χP A : ℂ) * (idealClassCount (D := -(n : ℤ)) A q : ℂ) = _
        simp_rw [hfib]
        have hfw : ∑ A : ClassGroup (𝓞 K),
            ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
              (χP (ClassGroup.mk0 L) : ℂ) =
            ∑ L ∈ Ideal.absNormFiber (𝓞 K) q, (χP (ClassGroup.mk0 L) : ℂ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hfw]
        have hconst : ∀ L ∈ Ideal.absNormFiber (𝓞 K) q,
            (χP (ClassGroup.mk0 L) : ℂ) = (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
          intro L hL
          rcases hfiber_q L (Ideal.mem_absNormFiber.mp hL) with h1 | h1
          · have : L = 𝔮₀ := Subtype.ext h1; rw [this]
          · have : L = 𝔮'₀ := Subtype.ext h1; rw [this, hχ_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      -- Compute `rGenus P (D/P) q = chiD P q + chiD (D/P) q`!
      set D₁ := ∏ Q ∈ ({P} : Finset ℤ), Q
      set D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ {P}, Q
      have h₁_fund := isFundamentalDiscr_prod_subset hD_fund (Finset.singleton_subset_iff.mpr hP)
      have h₂_fund := isFundamentalDiscr_prod_subset hD_fund
        (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := {P}))
      let : NeZero D₁.natAbs := neZero_natAbs_of_isFundamentalDiscr h₁_fund
      let : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr h₂_fund
      have hP_prod : D₁ = P := Finset.prod_singleton _ _
      have hrG_q : rGenus D₁ D₂ h₁_fund h₂_fund q = chiD hP_fund q + chiD h₂_fund q := by
        rw [rGenus, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp only [Nat.div_one, Nat.div_self hq_prime.pos, Nat.cast_one, map_one, one_mul, mul_one]
        have hcongr : chiD h₁_fund q = chiD hP_fund q := by
          have : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
              (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂),
              chiD h₁ q = chiD h₂ q := by
            rintro E₁ E₂ _ _ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hP_prod
        rw [hcongr, add_comm]
      have hgen' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          chiD hP_fund q + chiD h₂_fund q := by
        rw [← hlhs, ← hrG_q]; exact hgen
      -- Also compute `rK hD_fund q = 1 + chiD hD_fund q = (absNormFiber q).card`!
      have hcard_rK : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + chiD hD_fund q := by
        have h1 := sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund q
        simp_rw [idealClassCountNeg_eq] at h1
        change ∑ x, (idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD.toEquiv x) q : ℂ) = _ at h1
        rw [Equiv.sum_comp classGroupNegEquivD.toEquiv
          (fun A ↦ (idealClassCount (D := -(n : ℤ)) A q : ℂ))] at h1
        have hsum_card : ∑ A : ClassGroup (𝓞 K), (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
            ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) := by
          have hfib : ∀ A : ClassGroup (𝓞 K), (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) := by
            intro A
            change (((Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A)).card : ℂ) = _
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [Nat.cast_one]
          simp_rw [hfib]
          have hfw : ∑ A : ClassGroup (𝓞 K),
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) =
              ∑ _ ∈ Ideal.absNormFiber (𝓞 K) q, (1 : ℂ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_card] at h1
        rw [h1, RankinSelbergOne.rK, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp
      have hcop_P_D₂ : IsCoprime P D₂ := by
        have := isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
        rwa [Finset.prod_singleton] at this
      have hPD₂ : P * D₂ = -(n : ℤ) := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D₂ = ∏ Q ∈ primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, primeDiscrsOf_prod hD_fund] at h1
      have hchi_mul : chiD hD_fund (q : ℤ) = chiD hP_fund (q : ℤ) * chiD h₂_fund (q : ℤ) := by
        have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund h₂_fund hcop_P_D₂ (q : ℤ)
        have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund (q : ℤ) =
            TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * D₂) (hP_fund.mul h₂_fund hcop_P_D₂) (q : ℤ) := by
          have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
              (_ : E₁ = E₂),
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (q : ℤ) =
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (q : ℤ) := by
            rintro E₁ E₂ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hPD₂.symm
        simp only [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        rw [← Int.cast_mul]
        congr 1
        exact hcongr.trans hmul
      have hchiP_sq : (chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      have hcard_pos : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) ≠ 0 := by
        have hmem : 𝔮₀ ∈ Ideal.absNormFiber (𝓞 K) q := Ideal.mem_absNormFiber.mpr hk_eq
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨𝔮₀, hmem⟩).ne'
      have hmagic : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * chiD hP_fund (q : ℤ) =
          chiD hP_fund (q : ℤ) + chiD h₂_fund (q : ℤ) := by
        have hcr : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + chiD hD_fund (q : ℤ) := by
          simpa using hcard_rK
        rw [hcr, hchi_mul]
        linear_combination (chiD h₂_fund (q : ℤ)) * hchiP_sq
      have hmul_eq : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * chiD hP_fund (q : ℤ) := by
        have hgen'' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
            chiD hP_fund (q : ℤ) + chiD h₂_fund (q : ℤ) := by simpa using hgen'
        exact hgen''.trans hmagic.symm
      rw [hk_eq]
      have hres := mul_left_cancel₀ hcard_pos hmul_eq
      simpa using hres
    · -- `Ideal.absNorm 𝔮 = q^2`: `𝔮 = Ideal.span {q}` is principal!
      have h𝔮'1 : Ideal.absNorm 𝔮' = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮'1, Ideal.mul_top] at h𝔮'
      have hmk1 : ClassGroup.mk0 (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
      rw [hmk1, map_one, Units.val_one, Int.cast_one, hk_eq, Nat.cast_pow, map_pow]
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hk_eq] at h𝔮_cop
        have h1 := Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) h𝔮_cop
        rwa [hP_natAbs]
      have hsq : (chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      simpa using hsq.symm

private lemma ramifiedPrimeOfDvd {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    ∃ (𝔭 J₀ : nonZeroDivisors (Ideal (𝓞 K))),
      𝔭.1.IsPrime ∧ Ideal.absNorm 𝔭.1 = p ∧ 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 K)} ∧
      Ideal.absNorm J₀.1 = n / p ∧ Odd (Ideal.absNorm J₀.1) ∧ Nat.Coprime (Ideal.absNorm J₀.1) p ∧
      ClassGroup.mk0 J₀ = ClassGroup.mk0 𝔭 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨-1, 2, ?_⟩
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
      ] <;> norm_num
  let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
  have hω_sq : ωK * ωK = -((n : ℕ) : 𝓞 K) := by
    apply Subtype.ext
    change (QuadraticAlgebra.omega : K) * (QuadraticAlgebra.omega : K) = -((n : ℕ) : K)
    dsimp only [K]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  have hω_norm : Ideal.absNorm (Ideal.span {ωK}) = n := by
    rw [Ideal.absNorm_span_singleton]
    have h1 := Algebra.coe_norm_int ωK
    have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (ωK : K)
    have h3 := QuadraticAlgebra.norm_def (ωK : K)
    have h4 : (Algebra.norm ℤ ωK : ℚ) = (n : ℚ) := by
      have h1' : (Algebra.norm ℤ ωK : ℚ) = Algebra.norm ℚ (ωK : K) := h1
      rw [h1', h2, h3]
      change (QuadraticAlgebra.omega : K).re * (QuadraticAlgebra.omega : K).re +
        0 * (QuadraticAlgebra.omega : K).re * (QuadraticAlgebra.omega : K).im -
        (-(n : ℤ) : ℚ) * (QuadraticAlgebra.omega : K).im * (QuadraticAlgebra.omega : K).im = (n : ℚ)
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    have h5 : Algebra.norm ℤ ωK = (n : ℤ) := by exact_mod_cast h4
    rw [h5, Int.natAbs_natCast]
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
    rw [hfin]; simp
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hnorm_p; exact pow_ne_zero 2 hp.ne_zero hnorm_p.symm
  have hp_span_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hnorm_p; nlinarith [hp.two_le]
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) hp_span_ne_top
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
  have h𝔭_ne : 𝔭 ≠ ⊥ := by
    intro h
    have hle' : Ideal.span {(p : 𝓞 K)} ≤ ⊥ := h ▸ h𝔭_le
    exact hp_span_ne_bot (le_bot_iff.mp hle')
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr h𝔭_le
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮; rw [map_mul, hnorm_p] at this; exact this.symm
  have hω_mem_𝔭 : ωK ∈ 𝔭 := by
    have hsq_mem : ωK * ωK ∈ 𝔭 := by
      rw [hω_sq]
      obtain ⟨k, hk⟩ := hpn
      have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
      have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by rw [hnk]; ring
      rw [this]
      exact 𝔭.mul_mem_right _ (h𝔭_le (Ideal.subset_span rfl))
    rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
  have hω_not_span_p : ωK ∉ Ideal.span {(p : 𝓞 K)} := by
    intro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have h1 := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
    obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (r : K)).mp
      (NumberField.RingOfIntegers.isIntegral r).algebraMap
    have him := congrArg QuadraticAlgebra.im h1
    change (QuadraticAlgebra.omega : K).im = ((p : K) * (r : K)).im at him
    rw [hab] at him
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w, mul_add] at him
    dsimp only [K] at him
    simp [QuadraticAlgebra.im_omega, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast] at him
    have hpb : (p : ℤ) * b = 2 := by
      exact_mod_cast (by push_cast; linarith : (((p : ℤ) * b : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
    have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp ⟨b, hpb.symm⟩
    have h2n : 2 ∣ n := dvd_trans (by
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exact absurd h1 hp.ne_one
      · rw [h2]) hpn
    omega
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    rcases (Nat.dvd_prime_pow hp).mp ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk_eq
      exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp hk_eq)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simpa using hk_eq
    · exfalso
      have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮1, Ideal.mul_top] at h𝔮
      exact hω_not_span_p (h𝔮 ▸ hω_mem_𝔭)
  have hstar_𝔭 : starIdeal hn_sq hn8 𝔭 = 𝔭 := by
    have hle : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≤ 𝔭 :=
      sup_le h𝔭_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))
    have hne_top : starIdeal hn_sq hn8 𝔭 ≠ ⊤ := by
      intro ht; have := absNorm_starIdeal hn_sq hn8 𝔭
      rw [ht, Ideal.absNorm_top, h𝔭_norm] at this; exact hp.ne_one this.symm
    have hstar_le : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≤ starIdeal hn_sq hn8 𝔭 := by
      refine sup_le ?_ ?_
      · rw [← starIdeal_span_int hn_sq hn8 p]
        exact Ideal.map_mono (f := (starOK hn_sq hn8).toRingHom) h𝔭_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change ωK ∈ starIdeal hn_sq hn8 𝔭
        rw [mem_starIdeal_iff]
        have hst : starOK hn_sq hn8 ωK = -ωK := by
          apply Subtype.ext; change star (QuadraticAlgebra.omega : K) = -(QuadraticAlgebra.omega : K)
          ext <;> simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        rw [hst]; exact 𝔭.neg_mem hω_mem_𝔭
    have hnot_p : Ideal.span {(p : 𝓞 K)} < Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hω_not_span_p (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have heq_sum : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} = 𝔭 := by
      obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
      obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : Ideal.span {(p : 𝓞 K)} ≤ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK})
      have hm1 := congrArg Ideal.absNorm hL; rw [map_mul, h𝔭_norm] at hm1
      have hm2 := congrArg Ideal.absNorm hM; rw [map_mul, hnorm_p] at hm2
      have hsum_ne_top : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≠ ⊤ := fun ht ↦ h𝔭_max.ne_top (top_le_iff.mp (ht ▸ hle))
      have hsum_ne_bot : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≠ ⊥ := by
        intro hb
        have hle' : Ideal.span {(p : 𝓞 K)} ≤ ⊥ := hb ▸ le_sup_left
        exact hp_span_ne_bot (le_bot_iff.mp hle')
      have hsum_gt1 : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) := by
        by_contra h1
        have hpos : 0 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsum_ne_bot)
        exact hsum_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
      have hL1 : Ideal.absNorm L = 1 := by
        have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) ∣ p ^ 2 := ⟨Ideal.absNorm M, hm2⟩
        have h3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) ≠ p ^ 2 := by
          intro heq
          have hM1 : Ideal.absNorm M = 1 := by rw [heq] at hm2; nlinarith [hp.two_le]
          rw [Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top] at hM
          exact hnot_p.ne hM
        rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨r, hr_le, hr_eq⟩
        have hr1 : r = 1 := by
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
          · rw [pow_zero] at hr_eq; omega
          · rfl
          · exact absurd hr_eq h3
        rw [hr1, pow_one] at hr_eq
        rw [hr_eq] at hm1; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
      exact hL
    rw [heq_sum] at hstar_le
    exact (h𝔭_max.eq_of_le hne_top hstar_le).symm
  have h𝔭_sq : 𝔭 * 𝔭 = Ideal.span {(p : 𝓞 K)} := by
    have := mul_starIdeal_prime hn_sq hn8 h𝔭_ne h𝔭_prime
    rwa [hstar_𝔭, h𝔭_norm] at this
  obtain ⟨J₀, hJ₀⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))
  have hJ₀_norm : Ideal.absNorm J₀ = n / p := by
    have hm := congrArg Ideal.absNorm hJ₀
    rw [map_mul, hω_norm, h𝔭_norm] at hm
    obtain ⟨k, hk⟩ := hpn
    have hdiv : n / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
    rw [hdiv]
    have hm' : p * k = p * Ideal.absNorm J₀ := hk.symm.trans hm
    exact mul_left_cancel₀ hp.ne_zero hm'.symm
  have hJ₀_ne : J₀ ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at hJ₀_norm
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos] at hJ₀_norm
    have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    exact hk0 hJ₀_norm.symm
  have hJ₀_odd : Odd (Ideal.absNorm J₀) := by
    rw [hJ₀_norm]
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos]
    have : Odd n := ⟨n / 2, by omega⟩
    rw [hk] at this
    exact (Nat.odd_mul.mp this).2
  have hJ₀_cop : Nat.Coprime (Ideal.absNorm J₀) p := by
    rw [hJ₀_norm]
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos] at hdvd
    obtain ⟨r, rfl⟩ := hdvd
    have hp2 : p * p ∣ n := ⟨r, by rw [hk]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2))
  let 𝔭₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne⟩
  let J₀' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩
  have hcls_eq : ClassGroup.mk0 J₀' = ClassGroup.mk0 𝔭₀ := by
    have h1 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 J₀' = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨ωK, hJ₀.symm⟩
    have h2 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 𝔭₀ = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
    exact mul_left_cancel (h1.trans h2.symm)
  exact ⟨𝔭₀, J₀', h𝔭_prime, h𝔭_norm, h𝔭_sq, hJ₀_norm, hJ₀_odd, hJ₀_cop, hcls_eq⟩

private lemma odd_coprime_rep_of_classGroup {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) ∧ Nat.Coprime (Ideal.absNorm I.1) p := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  obtain ⟨𝔭, J₀, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, hJ₀_odd, hJ₀_cop, hcls_eq⟩ :=
    ramifiedPrimeOfDvd hn_sq hn8 hp hpn
  have : Fact p.Prime := ⟨hp⟩
  have h𝔭_ne_bot : 𝔭.1 ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at h𝔭_norm; exact hp.ne_zero h𝔭_norm.symm
  have h𝔭_dvd_of_norm : ∀ (L : Ideal (𝓞 K)), L ≠ ⊥ → p ∣ Ideal.absNorm L → 𝔭.1 ∣ L := by
    intro L hL_ne hpL
    have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu
    have hnp : Ideal.absNorm L =
        ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    rw [hnp] at hpL
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpL
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have hcard : p ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hpq
      have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
      have : Finite (𝓞 K ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
      have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) p hcard
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hp.ne_one hx.symm
      have hpx : (p : 𝓞 K ⧸ 𝔮) * x = 0 := by
        rw [show (p : 𝓞 K ⧸ 𝔮) * x = p • x by rw [nsmul_eq_mul],
          ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
      rcases mul_eq_zero.mp hpx with hp0 | hx0'
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
      · exact absurd hx0' hx0
    have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
    have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne_bot).eq_of_le h𝔮_prime.ne_top h𝔭_le
    rw [h𝔭_eq]
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm I.1 = m → ClassGroup.mk0 I = A → Odd (Ideal.absNorm I.1) →
      ∃ L : nonZeroDivisors (Ideal (𝓞 K)),
        ClassGroup.mk0 L = A ∧ Odd (Ideal.absNorm L.1) ∧ Nat.Coprime (Ideal.absNorm L.1) p by
    obtain ⟨I₀, hI₀_cls, hI₀_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    exact h (Ideal.absNorm I₀.1) I₀ rfl hI₀_cls hI₀_odd
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA hI_odd
    by_cases hpdvd : p ∣ Ideal.absNorm I.1
    · have hI_ne : I.1 ≠ ⊥ := by
        intro hb; rw [hb, Ideal.absNorm_bot] at hI_odd; exact absurd hI_odd (by decide)
      obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I.1 hI_ne hpdvd
      have hI'_ne : I' ≠ ⊥ := by intro hb; rw [hb, Ideal.mul_bot] at hI'; exact hI_ne hI'
      let I'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I', mem_nonZeroDivisors_of_ne_zero hI'_ne⟩
      have hI'_norm_mul : Ideal.absNorm I.1 = p * Ideal.absNorm I' := by
        rw [hI', map_mul, h𝔭_norm]
      have hI'_odd : Odd (Ideal.absNorm I') := by
        rw [hI'_norm_mul] at hI_odd; exact (Nat.odd_mul.mp hI_odd).2
      by_cases hp_dvd' : p ∣ Ideal.absNorm I'
      · obtain ⟨I'', hI''⟩ := h𝔭_dvd_of_norm I' hI'_ne hp_dvd'
        have hI''_ne : I'' ≠ ⊥ := by intro hb; rw [hb, Ideal.mul_bot] at hI''; exact hI'_ne hI''
        let I''₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I'', mem_nonZeroDivisors_of_ne_zero hI''_ne⟩
        have hI''_norm_mul : Ideal.absNorm I' = p * Ideal.absNorm I'' := by
          rw [hI'', map_mul, h𝔭_norm]
        have hI''_lt : Ideal.absNorm I'' < m := by
          have hpos : 0 < Ideal.absNorm I'' := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI''_ne)
          rw [hm] at hI'_norm_mul; nlinarith [hp.two_le]
        have hI''_cls : ClassGroup.mk0 I''₀ = A := by
          have h1 : I = 𝔭 * 𝔭 * I''₀ := by
            apply Subtype.ext; change I.1 = 𝔭.1 * 𝔭.1 * I''; rw [hI', hI'', mul_assoc]
          have h2 : ClassGroup.mk0 (𝔭 * 𝔭) = 1 := by
            rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
          rw [← hIA, h1, map_mul, h2, one_mul]
        have hI''_odd : Odd (Ideal.absNorm I'') := by
          rw [hI''_norm_mul] at hI'_odd; exact (Nat.odd_mul.mp hI'_odd).2
        exact ih (Ideal.absNorm I'') hI''_lt I''₀ rfl hI''_cls hI''_odd
      · refine ⟨J₀ * I'₀, ?_, ?_, ?_⟩
        · rw [map_mul, hcls_eq, ← map_mul]
          have : 𝔭 * I'₀ = I := Subtype.ext hI'.symm
          rw [this, hIA]
        · change Odd (Ideal.absNorm (J₀.1 * I'))
          rw [map_mul]; exact hJ₀_odd.mul hI'_odd
        · change Nat.Coprime (Ideal.absNorm (J₀.1 * I')) p
          rw [map_mul]
          exact hJ₀_cop.mul_left (hp.coprime_iff_not_dvd.mpr hp_dvd').symm
    · exact ⟨I, hIA, hI_odd, (hp.coprime_iff_not_dvd.mpr hpdvd).symm⟩

private lemma genusChar_CW_eq_chiD_neg32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (x₀ : X n) {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    (genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
      (Finset.singleton_subset_iff.mpr hP) (classGroupNegEquivD C_W) : ℂ) =
      chiD hP_fund (-32 : ℤ) := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hP_pd := isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_fund := hP_pd.isFundamentalDiscr
  let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
  set p := primeOfPrimeDiscr P
  set C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  obtain ⟨I_W, hIW_cls, hIW_odd, hIW_cop⟩ := odd_coprime_rep_of_classGroup hn_sq hn8 hp_prime hp_dvd_n C_W
  -- Represent `I_W` at `x₀.out = (i₀, q₀)`: get `y_W ∈ bimod i₀ i₀` with `nrd y_W = N(I_W)` and `q₀ * y_W = y_W * tauEmb q₀`!
  set i₀ := x₀.out.1
  set q₀ := x₀.out.2.1
  have hq₀ : q₀ ∈ EmbPos n i₀ := x₀.out.2.2
  have hx₀_out : Quotient.mk (EmbPosEquiv n) ⟨i₀, q₀, hq₀⟩ = x₀ := Quotient.out_eq x₀
  have hact_W : clKAct hn_sq hn8 C_W (Quotient.mk (EmbPosEquiv n) ⟨i₀, q₀, hq₀⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨i₀, tauEmb q₀, tauEmb_mem_EmbPos hq₀⟩ := by
    rw [hx₀_out]
    have htau : tauX n x₀ = Quotient.mk (EmbPosEquiv n) ⟨i₀, tauEmb q₀, tauEmb_mem_EmbPos hq₀⟩ := by
      conv_lhs => rw [← hx₀_out]
      rfl
    rw [← htau]
    exact (clK_equiv_X hn_sq hn8 x₀).apply_symm_apply (tauX n x₀)
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₀.1 I_W hIW_odd
  have hny₀_val : nrd y₀ = (Ideal.absNorm I_W.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₀.1 I_W hIW_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₀ * y₀)
  have hq'_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₀.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₀ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 C_W hq₀ I_W hIW_cls hIW_odd ⟨m₀, hny₀⟩ hJ₀_ord hq'_mem] at hact_W
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hact_W
  dsimp only at hj_eq hu₀_conj
  let y_W : B2 := y₀ * star u₀
  have hyW_hur : y_W ∈ hurwitz :=
    hurwitz.mul_mem (bimod_le_hurwitz i₀ j₀ hy₀_bimod) (ord_le_hurwitz j₀ (star_mem_ord hu₀_ord))
  have hnyW : nrd y_W = (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_val, hnu₀, mul_one]
  have hnyW_pos : 0 < nrd y_W := by
    rw [hnyW]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I_W.2)))
  have hq₀_yW : q₀ * y_W = y_W * tauEmb q₀ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_val, ← hnyW]; exact hnyW_pos.ne'
    have h1 : star y_W * q₀ * y_W = nrd y_W • tauEmb q₀ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₀ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y_W * q₀ * y_W = (u₀ * star y₀) * q₀ * (y₀ * star u₀) := by simp [y_W, star_mul, hsu]
        _ = u₀ * (star y₀ * q₀ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y_W • tauEmb q₀ := by rw [hu₀_conj, hnyW, hny₀_val]
    have hy_sy : y_W * star y_W = ((nrd y_W : ℚ) : B2) := mul_star_eq_nrd y_W
    have h2 := congrArg (y_W * ·) h1
    rw [← mul_assoc y_W, ← mul_assoc y_W, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y_W)⁻¹ • ·) h2
    simpa [smul_smul, hnyW_pos.ne', mul_assoc] using h3
  -- Set `z := y_W * star w0AL`: `nrd z = 2 * N(I_W)` and `v₀ * z = -z * v₀`!
  set v₀ := sqD (-(n : ℤ)) q₀
  set z : B2 := y_W * star w0AL
  have hz_hur : z ∈ hurwitz := hurwitz.mul_mem hyW_hur
    (star_mem_hurwitz ⟨![0, 1, -1, 0], by rw [ofCoord_hurB]; ext <;> simp [w0AL]⟩)
  have hnz : nrd z = 2 * (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hnyW, show nrd w0AL = 2 by simp [nrd, w0AL]; norm_num]; ring
  have hv₀_re : v₀.re = 0 := sqD_re hD_neg hq₀.1
  have hv₀_z : v₀ * z = -(z * v₀) := by
    have hv₀_yW : v₀ * y_W = y_W * sqD (-(n : ℤ)) (tauEmb q₀) := by
      simp only [v₀, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq₀_yW]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * y_W = y_W * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
      rw [hc]
    have hw_sq : sqD (-(n : ℤ)) (tauEmb q₀) * star w0AL = -(star w0AL * v₀) := by
      have hre := hv₀_re; simp [v₀, sqD] at hre
      ext <;> simp [v₀, sqD, tauEmb, conjW0_eq, w0AL] <;> linarith
    calc v₀ * z = (v₀ * y_W) * star w0AL := by rw [mul_assoc]
      _ = y_W * (sqD (-(n : ℤ)) (tauEmb q₀) * star w0AL) := by rw [hv₀_yW, mul_assoc]
      _ = -(z * v₀) := by rw [hw_sq, mul_neg]; dsimp only [z, y_W]; simp only [mul_assoc]
  have hz_re : z.re = 0 := by
    have hsum0 : v₀ * z + z * v₀ = 0 := by rw [hv₀_z, neg_add_cancel]
    have hi := congrArg QuaternionAlgebra.imI hsum0
    have hj := congrArg QuaternionAlgebra.imJ hsum0
    have hk := congrArg QuaternionAlgebra.imK hsum0
    simp [hv₀_re] at hi hj hk
    have hv_nrd : v₀.imI ^ 2 + v₀.imJ ^ 2 + v₀.imK ^ 2 = (n : ℚ) := by
      have h1 : nrd v₀ = -(-(n : ℤ) : ℚ) := nrd_sqD hD_neg hq₀.1
      rw [nrd, hv₀_re] at h1
      push_cast at h1; linarith
    have hsq_z : z.re ^ 2 * (n : ℚ) = 0 := by
      rw [← hv_nrd]
      have h1 : z.re * v₀.imI = 0 := by linarith
      have h2 : z.re * v₀.imJ = 0 := by linarith
      have h3 : z.re * v₀.imK = 0 := by linarith
      linear_combination (z.re * v₀.imI) * h1 + (z.re * v₀.imJ) * h2 + (z.re * v₀.imK) * h3
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_z).resolve_right hn0)
  have hv₀_int : ∃ a b c : ℤ, v₀ = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    have hv_hur : v₀ ∈ hurwitz := by
      have hq_hur := ord_le_hurwitz i₀ hq₀.1.1
      simp only [v₀, sqD]
      refine hurwitz.sub_mem (hurwitz.smul_mem hq_hur 2) ?_
      convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
    obtain ⟨cc, hcc⟩ := hv_hur
    have hre_c : 2 * cc 0 + cc 3 = 0 := by
      have : ((2 * cc 0 + cc 3 : ℤ) : ℚ) = 0 := by rw [← twice_re cc, hcc, hv₀_re, mul_zero]
      exact_mod_cast this
    refine ⟨cc 1 - cc 0, cc 2 - cc 0, -cc 0, ?_⟩
    rw [← hcc, ofCoord_hurB]
    have hc3 : cc 3 = -2 * cc 0 := by omega
    ext <;> simp [hc3] <;> ring
  have h2z_int : ∃ d e f : ℤ, (2 : ℚ) • z = ⟨0, (d : ℚ), (e : ℚ), (f : ℚ)⟩ := by
    obtain ⟨cc, hcc⟩ := hz_hur
    refine ⟨2 * cc 1 + cc 3, 2 * cc 2 + cc 3, cc 3, ?_⟩
    rw [← hcc, ofCoord_hurB]
    have hre_c : 2 * cc 0 + cc 3 = 0 := by
      have : ((2 * cc 0 + cc 3 : ℤ) : ℚ) = 0 := by rw [← twice_re cc, hcc, hz_re, mul_zero]
      exact_mod_cast this
    have hreq : (2 * cc 0 + cc 3 : ℚ) = 0 := by exact_mod_cast hre_c
    ext <;> simp <;> linarith
  obtain ⟨a, b, c, hv₀_abc⟩ := hv₀_int
  obtain ⟨d, e, f, h2z_def⟩ := h2z_int
  have habc_sum : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) := by
    have h1 := nrd_sqD hD_neg hq₀.1
    rw [← show v₀ = sqD (-(n : ℤ)) q₀ from rfl, hv₀_abc, nrd] at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℚ) = ((n : ℤ) : ℚ))
  have hdef_sum : d ^ 2 + e ^ 2 + f ^ 2 = 8 * (Ideal.absNorm I_W.1 : ℤ) := by
    have h1 : nrd ((2 : ℚ) • z) = 4 * nrd z := by simp [nrd]; ring
    rw [h2z_def, nrd, hnz] at h1; dsimp only at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ℚ) = ((8 * (Ideal.absNorm I_W.1 : ℤ) : ℤ) : ℚ))
  have horth : a * d + b * e + c * f = 0 := by
    have hsum0 : v₀ * ((2 : ℚ) • z) + ((2 : ℚ) • z) * v₀ = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, hv₀_z, neg_add_cancel, smul_zero]
    have hre := congrArg QuaternionAlgebra.re hsum0
    rw [hv₀_abc, h2z_def] at hre; simp at hre
    exact_mod_cast (by push_cast; linarith : ((a * d + b * e + c * f : ℤ) : ℚ) = 0)
  -- Since `n` is squarefree and `p ∣ n`, not all of `a, b, c` are divisible by `p`!
  have hnot_all : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c) := by
    rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
    have hp2 : (p : ℤ) ^ 2 ∣ (n : ℤ) := ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by linarith⟩
    have hp2_n : p * p ∣ n := by
      have : ((p * p : ℕ) : ℤ) ∣ (n : ℤ) := by push_cast; simpa [sq] using hp2
      exact Int.natCast_dvd_natCast.mp this
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2_n))
  -- From the 1-line `ring` identity, get `x, y : ℤ` with `¬ (p : ℤ) ∣ x` and `(p : ℤ) ∣ x^2 * (8 * N(I_W)) + y^2`!
  have hcong : ∃ x y : ℤ, ¬ ((p : ℤ) ∣ x) ∧ (p : ℤ) ∣ x ^ 2 * (8 * (Ideal.absNorm I_W.1 : ℤ)) + y ^ 2 := by
    have hpn_z : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_n
    by_cases ha : (p : ℤ) ∣ a
    · by_cases hb : (p : ℤ) ∣ b
      · have hc : ¬ (p : ℤ) ∣ c := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
        refine ⟨c, b * d - a * e, hc, ?_⟩
        have hid : c ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (b * d - a * e) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2) +
              (a * d + b * e + c * f) * (c * f - a * d - b * e) := by ring
        rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
        rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
      · refine ⟨b, a * f - c * d, hb, ?_⟩
        have hid : b ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (a * f - c * d) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + f ^ 2) +
              (a * d + b * e + c * f) * (b * e - a * d - c * f) := by ring
        rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
        rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
    · refine ⟨a, c * e - b * f, ha, ?_⟩
      have hid : a ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (c * e - b * f) ^ 2 =
          (a ^ 2 + b ^ 2 + c ^ 2) * (e ^ 2 + f ^ 2) +
            (a * d + b * e + c * f) * (a * d - b * e - c * f) := by ring
      rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
      rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
  obtain ⟨x, y, hx_ndvd, hdvd_xy⟩ := hcong
  -- Apply `chiD hP_fund` to `(-8 * N(I_W)) * x^2 ≡ y^2 (mod p)`!
  have hmod : (((-8 * (Ideal.absNorm I_W.1 : ℤ)) * x ^ 2 : ℤ) : ZMod P.natAbs) =
      ((y ^ 2 : ℤ) : ZMod P.natAbs) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
    obtain ⟨k, hk⟩ := hdvd_xy
    exact ⟨k, by linarith⟩
  have hchi_eq := congrArg (chiD hP_fund) hmod
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
    map_mul, map_pow] at hchi_eq
  have hx_cop : Nat.Coprime x.natAbs P.natAbs := by
    rw [hP_natAbs]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h ↦ hx_ndvd (Int.natCast_dvd.mpr h)).symm
  have hp_ndvd_2 : ¬ p ∣ 2 := by
    intro h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
    · exact hp_prime.ne_one h1
    · rw [h2'] at hp_odd; exact absurd hp_odd (by decide)
  have h8_cop : Nat.Coprime (8 : ℤ).natAbs P.natAbs := by
    rw [hP_natAbs]
    have h2 : Nat.Coprime 2 p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_2).symm
    exact Nat.Coprime.pow_left 3 h2
  have hN_cop : Nat.Coprime (Ideal.absNorm I_W.1 : ℤ).natAbs P.natAbs := by
    rw [Int.natAbs_natCast, hP_natAbs]; exact hIW_cop
  have hy_cop : Nat.Coprime y.natAbs P.natAbs := by
    rw [hP_natAbs]
    refine (hp_prime.coprime_iff_not_dvd.mpr fun hy ↦ ?_).symm
    have hy_z : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hy
    have hprod_dvd : (p : ℤ) ∣ x ^ 2 * (8 * (Ideal.absNorm I_W.1 : ℤ)) := by
      obtain ⟨k, hk⟩ := hdvd_xy
      obtain ⟨r, rfl⟩ := hy_z
      exact ⟨k - (p : ℤ) * r ^ 2, by linarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int.dvd_or_dvd hprod_dvd with hx2 | h8N
    · rcases hp_int.dvd_or_dvd (by simpa [sq] using hx2) with hx' | hx' <;> exact hx_ndvd hx'
    · rcases hp_int.dvd_or_dvd h8N with h8 | hN
      · have h8' : p ∣ 8 := Int.natCast_dvd_natCast.mp h8
        exact hp_ndvd_2 (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8'))
      · have hN' : p ∣ Ideal.absNorm I_W.1 := Int.natCast_dvd_natCast.mp hN
        exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hN'))
  have hx_sq : (chiD hP_fund x) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hx_cop
  have hy_sq : (chiD hP_fund y) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hy_cop
  have hneg8_sq : (chiD hP_fund (-8 : ℤ)) ^ 2 = 1 :=
    chiD_sq_eq_one_of_coprime hP_fund (by simpa [Int.natAbs_neg] using h8_cop)
  have h2_sq : (chiD hP_fund (2 : ℤ)) ^ 2 = 1 :=
    chiD_sq_eq_one_of_coprime hP_fund (by
      rw [hP_natAbs]; exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_2).symm)
  -- `chiD (-8) * chiD (N(I_W)) * 1 = 1` ⇒ `chiD (N(I_W)) = chiD (-8) = chiD (-32)`!
  have hchi_IW : chiD hP_fund (Ideal.absNorm I_W.1) = chiD hP_fund (-32 : ℤ) := by
    have hprod1 : chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
      have h1 : chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1) * (chiD hP_fund x) ^ 2 =
          (chiD hP_fund y) ^ 2 := by
        simpa [map_neg, map_ofNat] using hchi_eq
      rw [hx_sq, hy_sq, mul_one] at h1; exact h1
    have h32 : chiD hP_fund (-32 : ℤ) = chiD hP_fund (-8 : ℤ) := by
      have : (-32 : ℤ) = (2 : ℤ) ^ 2 * (-8 : ℤ) := by norm_num
      rw [this, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
      have : chiD hP_fund ((2 : ℤ) : ZMod P.natAbs) ^ 2 = 1 := h2_sq
      rw [this, one_mul]
    rw [h32]
    calc chiD hP_fund (Ideal.absNorm I_W.1)
        = (chiD hP_fund (-8 : ℤ)) ^ 2 * chiD hP_fund (Ideal.absNorm I_W.1) := by rw [hneg8_sq, one_mul]
      _ = chiD hP_fund (-8 : ℤ) * (chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
      _ = chiD hP_fund (-8 : ℤ) := by rw [hprod1, mul_one]
  -- Finally transport `I_W` across `classGroupNegEquivD` and apply `genusChar_mk0_eq_chiD`!
  have htrans : ∃ I_W' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I_W' = classGroupNegEquivD C_W ∧ Ideal.absNorm I_W'.1 = Ideal.absNorm I_W.1 := by
    have hgen : ∀ (d₁ d₂ : ℚ) [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (heq : d₁ = d₂)
        (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ d₁ 0))))
        (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0))),
        ClassGroup.mk0 I = C →
        ∃ I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ d₂ 0))),
          ClassGroup.mk0 I' = classGroupNegEquivD_aux heq C ∧ Ideal.absNorm I'.1 = Ideal.absNorm I.1 := by
      intro d₁ d₂ _ _ heq I C hC; subst heq; exact ⟨I, hC, rfl⟩
    exact hgen _ _ (by push_cast; rfl) I_W C_W hIW_cls
  obtain ⟨I_W', hIW'_cls, hIW'_norm⟩ := htrans
  dsimp only
  rw [← hIW'_cls, genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I_W' (hIW'_norm ▸ hIW_cop), hIW'_norm, hchi_IW]

private lemma monoidHom_prod_apply {α G H : Type*} [CommGroup G] [CommGroup H]
    (s : Finset α) (f : α → G →* H) (x : G) :
    (∏ a ∈ s, f a) x = ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma isSquare_iff_forall_genusChar_eq_one {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))) :
    IsSquare A ↔ ∀ P (hP : P ∈ primeDiscrsOf hD_fund),
      genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
        (Finset.singleton_subset_iff.mpr hP) A = 1 := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hsum := sum_genusCharClassGroup_powerset_eq hD_neg hD_fund A
  have hprod : ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then (genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
      ∏ P ∈ primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS']
    have heval : (∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr (hS' P.property))) A =
        ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr (hS' P.property)) A :=
      monoidHom_prod_apply Finset.univ _ A
    rw [heval, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [dite_eq_left (hS' P.2)]
  rw [hprod] at hsum
  constructor
  · intro hsq P hP
    rw [ite_eq_left hsq] at hsum
    by_contra hne
    have hm1 : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = -1 := by
      rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) A) with h1 | hm1
      · exact absurd h1 hne
      · exact hm1
    have h0 : ∏ Q ∈ primeDiscrsOf hD_fund,
        (1 + if hQ : Q ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) A : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero hP ?_
      rw [dite_eq_left hP, hm1]; norm_num
    rw [h0] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum.symm
  · intro hall
    have h2t : ∏ P ∈ primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) =
        (2 : ℂ) ^ (primeDiscrsOf hD_fund).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      rw [dite_eq_left hP, hall P hP]; norm_num
    rw [h2t] at hsum
    by_contra hnsq
    rw [ite_eq_right hnsq] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum

set_option maxHeartbeats 600000 in
open Classical in
private lemma grossTraceInterior_eq_sum_classPairs {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (x₀ : X n) {m : ℕ} (_hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    grossTraceInterior 32 hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁),
        let n₂ := (m * n - n₁) / 32
        let T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W⁻¹) then
              (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)
            else 0 := by
  classical
  have hD_neg : -(n : ℤ) < 0 := by omega
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let KD := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  let C_WD : ClassGroup (𝓞 KD) := classGroupNegEquivD C_W
  dsimp only [grossTraceInterior]
  have hnatAbs : (-(n : ℤ)).natAbs = n := by simp
  simp_rw [hnatAbs]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  set n₂ := (m * n - n₁) / 32
  have hn12_eq : n₁ + 32 * n₂ = m * n := by
    have hmul : 32 * n₂ = m * n - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  set T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
  have hpow_eq : (primeDiscrsOf hD_fund).powerset.filter (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁) =
      T.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, T]
    constructor
    · rintro ⟨hS, hall⟩ P hPS
      exact Finset.mem_filter.mpr ⟨hS hPS, hall P hPS⟩
    · intro hS
      exact ⟨fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).1,
        fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).2⟩
  rw [hpow_eq]
  -- For each `S ∈ T.powerset`, rewrite `chiD D₁ (-32) * rGenus D₁ D₂ n₁ * rGenus D₁ D₂ n₂` as a sum over `C₁, C₂`!
  have hS_term : ∀ S ∈ T.powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-(32 : ℕ) : ℤ) *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
      else 0) =
      ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
        (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ) *
          (if hS : S ⊆ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) := by
    intro S hST
    have hS : S ⊆ primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS]
    simp_rw [dite_eq_left hS]
    -- Show `chiD (D₁) (-32) = genusCharClassGroup hS C_WD`!
    have hchi_CW : let D₁ := ∏ P ∈ S, P
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-32 : ℤ) =
          (genusCharClassGroup hD_neg hD_fund hS C_WD : ℂ) := by
      -- Prove by `Finset.induction` on `S` (generalizing `hS`)!
      have hind : ∀ (S₀ : Finset ℤ) (hS₀ : S₀ ⊆ primeDiscrsOf hD_fund),
          let D₁ := ∏ P ∈ S₀, P
          letI : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS₀)
          chiD (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
            (genusCharClassGroup hD_neg hD_fund hS₀ C_WD : ℂ) := by
        intro S₀
        induction S₀ using Finset.induction with
        | empty =>
          intro hS₀
          dsimp only
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, Int.cast_one]
          have h1 : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
          have hcongr : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : E = 1),
              chiD hE (-32 : ℤ) = 1 := by
            rintro E _ hE rfl
            rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
            simp [DirichletCharacter.modOne_eq_one']
          exact hcongr _ _ h1
        | @insert P S₀ hP_not ih =>
          intro hS₀
          have hP : P ∈ primeDiscrsOf hD_fund := hS₀ (Finset.mem_insert_self P S₀)
          have hS₀' : S₀ ⊆ primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS₀
          have hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
          have hS₀_fund := isFundamentalDiscr_prod_subset hD_fund hS₀'
          have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
            refine IsCoprime.prod_right fun Q hQ ↦ ?_
            exact isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀' hQ) (fun heq ↦ hP_not (heq ▸ hQ))
          have hprod : ∏ Q ∈ insert P S₀, Q = P * ∏ Q ∈ S₀, Q := Finset.prod_insert hP_not
          let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
          let : NeZero (∏ Q ∈ S₀, Q).natAbs := neZero_natAbs_of_isFundamentalDiscr hS₀_fund
          have hchi_mul : chiD (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
              chiD hP_fund (-32 : ℤ) * chiD hS₀_fund (-32 : ℤ) := by
            have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund hS₀_fund hcop (-32 : ℤ)
            have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (∏ Q ∈ insert P S₀, Q)
                (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
                TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * ∏ Q ∈ S₀, Q)
                  (hP_fund.mul hS₀_fund hcop) (-32 : ℤ) := by
              have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
                  (_ : E₁ = E₂),
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (-32 : ℤ) =
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (-32 : ℤ) := by
                rintro E₁ E₂ h₁ h₂ rfl; rfl
              exact this _ _ _ _ hprod
            rw [chiD, chiD, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, hcongr, hmul, Int.cast_mul]
          rw [hchi_mul, ih hS₀', ← genusChar_CW_eq_chiD_neg32 hn_sq hn8 hD_fund x₀ hP]
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀,
            genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀']
          have heval1 : (∏ x : ↥(insert P S₀),
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2))) C_WD =
              ∏ x : ↥(insert P S₀),
                genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_WD :=
            monoidHom_prod_apply Finset.univ _ C_WD
          have heval2 : (∏ x : ↥S₀,
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2))) C_WD =
              ∏ x : ↥S₀,
                genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_WD :=
            monoidHom_prod_apply Finset.univ _ C_WD
          rw [heval1, heval2, Units.coe_prod, Units.coe_prod, Int.cast_prod, Int.cast_prod]
          have h1 : ∏ x ∈ insert P S₀,
              (if hx : x ∈ primeDiscrsOf hD_fund then
                (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) =
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) C_WD : ℂ) *
              ∏ x ∈ S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [Finset.prod_insert hP_not, dite_eq_left hP]
          have h2 : ∏ x : ↥(insert P S₀),
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_WD : ℂ) =
              ∏ x ∈ insert P S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort (insert P S₀)]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀ x.2)]
          have h3 : ∏ x : ↥S₀,
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_WD : ℂ) =
              ∏ x ∈ S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort S₀]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀' x.2)]
          rw [h2, h3, h1]
      exact hind S hS
    dsimp only at hchi_CW
    rw [show (-(32 : ℕ) : ℤ) = (-32 : ℤ) by norm_num]
    rw [hchi_CW, ← sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₁,
      ← sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl hS_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := T.powerset)]
  -- Transport `C₁, C₂` from `ClassGroup (𝓞 KD)` to `ClassGroup (𝓞 K)`!
  have htrans_sum : ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
      ∑ S ∈ T.powerset,
        (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ) *
          (if hS : S ⊆ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
          if IsSquare (C₁ * C₂ * C_WD⁻¹) then
            (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    -- Compute `∑ S ∈ T.powerset, χ_S(C₁ * C₂ * C_WD) = ∏ P ∈ T, (1 + χ_P(C₁ * C₂ * C_WD))`!
    have hprod_T : ∑ S ∈ T.powerset,
        (if hS : S ⊆ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) =
        ∏ P ∈ T, (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) : ℂ) else 0) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hST ↦ ?_
      have hS : S ⊆ primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
      rw [dite_eq_left hS, genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS,
        monoidHom_prod_apply, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS P.2)]
    rw [hprod_T]
    by_cases hzero : idealClassCount (D := -(n : ℤ)) C₁ n₁ = 0 ∨ idealClassCount (D := -(n : ℤ)) C₂ n₂ = 0
    · rcases hzero with h | h <;> simp [h]
    · push Not at hzero
      obtain ⟨h1_ne, h2_ne⟩ := hzero
      -- There exist ideals `I₁ ∈ C₁` of norm `n₁` and `I₂ ∈ C₂` of norm `n₂`!
      obtain ⟨I₁, hI₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1_ne)
      obtain ⟨I₂, hI₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2_ne)
      have hI₁_norm : Ideal.absNorm I₁.1 = n₁ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₁).1
      have hI₁_cls : ClassGroup.mk0 I₁ = C₁ := (Finset.mem_filter.mp hI₁).2
      have hI₂_norm : Ideal.absNorm I₂.1 = n₂ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₂).1
      have hI₂_cls : ClassGroup.mk0 I₂ = C₂ := (Finset.mem_filter.mp hI₂).2
      -- For every `P ∈ primeDiscrsOf hD_fund \ T`, `χ_P(C₁ * C₂ * C_WD) = 1` automatically!
      have hnotT_one : ∀ P (hP : P ∈ primeDiscrsOf hD_fund), P ∉ T →
          genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = 1 := by
        intro P hP hP_notT
        obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
        have hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
        let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
        have hp_ndvd_n1 : ¬ primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
        have hcop_n1 : Nat.Coprime n₁ (primeOfPrimeDiscr P) := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n1).symm
        have hp_ndvd_n2 : ¬ primeOfPrimeDiscr P ∣ n₂ := by
          intro h2
          have hpn1 : primeOfPrimeDiscr P ∣ n₁ := by
            have h1 : primeOfPrimeDiscr P ∣ m * n := dvd_mul_of_dvd_right hp_dvd_n m
            have h2' : primeOfPrimeDiscr P ∣ 32 * n₂ := dvd_mul_of_dvd_right h2 32
            rw [← hn12_eq] at h1
            exact (Nat.dvd_add_left h2').mp h1
          exact hp_ndvd_n1 hpn1
        have hcop_n2 : Nat.Coprime n₂ (primeOfPrimeDiscr P) := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n2).symm
        have hval_c : (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
            (C₁ * C₂ * C_WD) : ℂ) = 1 := by
          rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
            ← hI₁_cls, ← hI₂_cls,
            genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I₁ (hI₁_norm ▸ hcop_n1),
            genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I₂ (hI₂_norm ▸ hcop_n2),
            genusChar_CW_eq_chiD_neg32 hn_sq hn8 hD_fund x₀ hP, hI₁_norm, hI₂_norm]
          -- `n₁ * n₂ * (-32) ≡ n₁^2 (mod p)`!
          have hmod : (((n₁ : ℤ) * (n₂ : ℤ) * (-32 : ℤ) : ℤ) : ZMod P.natAbs) =
              (((n₁ : ℤ) ^ 2 : ℤ) : ZMod P.natAbs) := by
            rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
            have h1 : (n₁ : ℤ) + 32 * (n₂ : ℤ) = (m : ℤ) * (n : ℤ) := by exact_mod_cast hn12_eq
            have hpn_z : (primeOfPrimeDiscr P : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_n
            obtain ⟨k, hk⟩ := hpn_z
            refine ⟨(n₁ : ℤ) * (m : ℤ) * k, ?_⟩
            linear_combination (n₁ : ℤ) * h1 + (n₁ : ℤ) * (m : ℤ) * hk
          have hchi_eq := congrArg (chiD hP_fund) hmod
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow] at hchi_eq
          have hchi_sq : (chiD hP_fund (n₁ : ℤ)) ^ 2 = 1 :=
            chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast, hP_natAbs]; exact hcop_n1)
          have hchi_eq' : chiD hP_fund n₁ * chiD hP_fund n₂ * chiD hP_fund (-32 : ℤ) =
              (chiD hP_fund (n₁ : ℤ)) ^ 2 := by simpa using hchi_eq
          rw [hchi_eq', hchi_sq]
        rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD)) with h1 | hm1
        · exact h1
        · rw [hm1] at hval_c; norm_num at hval_c
      -- Note `IsSquare (C₁ * C₂ * C_WD⁻¹) ↔ IsSquare (C₁ * C₂ * C_WD)`!
      have hsq_inv : IsSquare (C₁ * C₂ * C_WD⁻¹) ↔ IsSquare (C₁ * C₂ * C_WD) := by
        constructor
        · rintro ⟨x, hx⟩; refine ⟨x * C_WD, ?_⟩
          calc C₁ * C₂ * C_WD = (C₁ * C₂ * C_WD⁻¹) * (C_WD * C_WD) := by group
            _ = (x * x) * (C_WD * C_WD) := by rw [hx]
            _ = (x * C_WD) * (x * C_WD) := mul_mul_mul_comm x x C_WD C_WD
        · rintro ⟨x, hx⟩; refine ⟨x * C_WD⁻¹, ?_⟩
          calc C₁ * C₂ * C_WD⁻¹ = (C₁ * C₂ * C_WD) * (C_WD⁻¹ * C_WD⁻¹) := by group
            _ = (x * x) * (C_WD⁻¹ * C_WD⁻¹) := by rw [hx]
            _ = (x * C_WD⁻¹) * (x * C_WD⁻¹) := mul_mul_mul_comm x x C_WD⁻¹ C_WD⁻¹
      by_cases hsq : IsSquare (C₁ * C₂ * C_WD⁻¹)
      · rw [ite_eq_left hsq]
        have hall := (isSquare_iff_forall_genusChar_eq_one hn_sq hn8 hD_fund _).mp (hsq_inv.mp hsq)
        have hprod_val : ∏ P ∈ T, (1 + if hP : P ∈ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) : ℂ) else 0) =
            (2 : ℂ) ^ T.card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun P hPT ↦ ?_
          have hP := (Finset.mem_filter.mp hPT).1
          rw [dite_eq_left hP, hall P hP]; norm_num
        rw [hprod_val, mul_comm]
      · rw [ite_eq_right hsq]
        have hall : ¬ ∀ P (hP : P ∈ primeDiscrsOf hD_fund),
            genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = 1 :=
          fun h ↦ hsq (hsq_inv.mpr ((isSquare_iff_forall_genusChar_eq_one hn_sq hn8 hD_fund _).mpr h))
        push Not at hall
        obtain ⟨P, hP, hne⟩ := hall
        have hPT : P ∈ T := by
          by_contra hnotT
          exact hne (hnotT_one P hP hnotT)
        have hm1 : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = -1 := by
          rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
            (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD)) with h1 | hm1
          · exact absurd h1 hne
          · exact hm1
        have hprod_0 : ∏ Q ∈ T, (1 + if hQ : Q ∈ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) (C₁ * C₂ * C_WD) : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero hPT ?_
          rw [dite_eq_left hP, hm1]; norm_num
        rw [hprod_0, mul_zero, mul_zero]
  rw [htrans_sum]
  congr 1

/-! ### Section 5c-3: Two-torsion cardinality, local gluing, and interior sum -/

open Classical in
private lemma two_mul_card_twoTorsion_eq_two_pow {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    2 * (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ↦
      g * g = 1)).card = 2 ^ (primeDiscrsOf hD_fund).card := by
  classical
  have hD_neg : -(n : ℤ) < 0 := by omega
  have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  let KD := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ KD = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField.IsTotallyComplex KD :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have : Fact (¬ IsSquare (-(n : ℤ))) := ⟨by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (K := KD) hK
  have hprod : ∏ P ∈ primeDiscrsOf hD_fund, P = TauCeti.Multiquadratic.fundamentalDiscriminant d := by
    rw [primeDiscrsOf_prod hD_fund]
    have h1 : NumberField.discr KD = -(n : ℤ) :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    have h2 : NumberField.discr KD = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
      TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    exact h1.symm.trans h2
  have hcard := TauCeti.Multiquadratic.card_genusFiber_mul_two_pow hmin hgen hsf
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP) hprod
    (0 : NumberField.NarrowClassGroup.ElementaryTwoQuotient KD)
  set GD := ClassGroup (𝓞 KD)
  let e : NumberField.NarrowClassGroup KD ≃* GD := NumberField.NarrowClassGroup.toClassGroupEquiv
  have hcardG : Nat.card (NumberField.NarrowClassGroup KD) = Fintype.card GD := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  let sqHom : GD →* GD :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hcard_sq : Nat.card {A : NumberField.NarrowClassGroup KD //
      TauCeti.elementaryTwoQuotientMk A = 0} = Fintype.card sqHom.range := by
    have heq : {A : NumberField.NarrowClassGroup KD // TauCeti.elementaryTwoQuotientMk A = 0} ≃
        sqHom.range :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨e A, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff] at hA
            obtain ⟨B, hB⟩ := hA
            exact ⟨e B, by show e B * e B = e A; rw [← map_mul, ← hB]⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨e.symm g, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
            obtain ⟨x, hx⟩ := hg
            exact ⟨e.symm x, by show e.symm g = e.symm x * e.symm x; rw [← map_mul]; exact congrArg e.symm hx.symm⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hcardG, hcard_sq] at hcard
  have hker_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card GD := by
    have hq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [← hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      mul_comm, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hrange_pos : 0 < Fintype.card sqHom.range := Fintype.card_pos_iff.mpr ⟨⟨1, 1, mul_one 1⟩⟩
  have hker_eq : Fintype.card sqHom.ker = 2 ^ ((primeDiscrsOf hD_fund).card - 1) :=
    mul_left_cancel₀ hrange_pos.ne' (hker_mul.trans hcard.symm)
  have hfilt_eq : (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ↦
      g * g = 1)).card = Fintype.card sqHom.ker := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨classGroupNegEquivD g, by
          show classGroupNegEquivD g * classGroupNegEquivD g = 1
          rw [← map_mul, (Finset.mem_filter.mp hg).2, map_one]⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨classGroupNegEquivD.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← map_mul]; change classGroupNegEquivD.symm (sqHom g) = 1; rw [hg, map_one]⟩⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (classGroupNegEquivD.symm_apply_apply g)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (classGroupNegEquivD.apply_symm_apply g) }
  have ht_pos : 1 ≤ (primeDiscrsOf hD_fund).card := by
    by_contra h0
    have hempty : primeDiscrsOf hD_fund = ∅ := Finset.card_eq_zero.mp (by omega)
    have hprod1 := primeDiscrsOf_prod hD_fund
    rw [hempty, Finset.prod_empty] at hprod1
    omega
  rw [hfilt_eq, hker_eq, ← pow_succ', Nat.sub_add_cancel ht_pos]

private lemma star_mul_self_eq_nrd (x : B2) : star x * x = (nrd x : B2) := by
  have h := mul_star_eq_nrd (star x)
  rw [star_star, nrd_star_B2] at h
  exact h

private lemma ofCoord_hurB (w : Fin 4 → ℤ) :
    ofCoord hurB w = ⟨(w 0 : ℚ) + (w 3 : ℚ) / 2, (w 1 : ℚ) + (w 3 : ℚ) / 2,
      (w 2 : ℚ) + (w 3 : ℚ) / 2, (w 3 : ℚ) / 2⟩ := by
  simp only [ofCoord, Fin.sum_univ_four, hurB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ext <;> simp <;> ring

private lemma interior_gluing_p_dvd_n1 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i j : Fin 2} {q₁ q₂ : B2}
    (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    {u : B2} (hu_bimod : u ∈ bimod i j) (hu_comm : q₁ * u = u * q₂)
    {m : ℕ} (hu_nrd : nrd u = (m : ℚ)) (hpm : p ∣ m) :
    ∃ z ∈ hurwitz, sqD (-(n : ℤ)) q₁ * u = (p : ℤ) • z := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hu0 : u = 0 := by
      have h0 : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 0 := by
        simpa [nrd] using hu_nrd
      ext <;> simp <;> nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
    exact ⟨0, hurwitz.zero_mem, by rw [hu0, mul_zero, smul_zero]⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := by omega
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q₁ (sqD_sq hq₁.1)
  let x₁ : X n := Quotient.mk (EmbPosEquiv n) ⟨i, q₁, hq₁⟩
  let x₂ : X n := Quotient.mk (EmbPosEquiv n) ⟨j, q₂, hq₂⟩
  let A : ClassGroup (𝓞 K) := (clK_equiv_X hn_sq hn8 x₁).symm x₂
  have hact : clKAct hn_sq hn8 A x₁ = x₂ := (clK_equiv_X hn_sq hn8 x₁).apply_symm_apply x₂
  obtain ⟨I₀, hI₀_cls, hI₀_odd, _⟩ := odd_coprime_rep_of_classGroup hn_sq hn8 hp hpn A
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd
  have hny₀_eq : nrd y₀ = (Ideal.absNorm I₀.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₁ * y₀)
  have hconj_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₁.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₁ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 A hq₁ I₀ hI₀_cls hI₀_odd ⟨m₀, hny₀⟩ hJ₀_ord hconj_mem] at hact
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hact
  dsimp only at hj_eq hu₀_conj
  subst hj_eq
  let y : B2 := y₀ * star u₀
  have hny_eq : nrd y = (Ideal.absNorm I₀.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_eq, hnu₀, mul_one]
  have hny_pos : 0 < nrd y := by
    rw [hny_eq]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2)))
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := star_mul_self_eq_nrd y
  have hq₁y : q₁ * y = y * q₂ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_eq, ← hny_eq]; exact hny_pos.ne'
    have h1 : star y * q₁ * y = nrd y • q₂ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₁ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y * q₁ * y = (u₀ * star y₀) * q₁ * (y₀ * star u₀) := by simp [y, star_mul, hsu]
        _ = u₀ * (star y₀ * q₁ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y • q₂ := by rw [hu₀_conj, hny_eq, hny₀_eq]
    have h2 := congrArg (y * ·) h1
    rw [← mul_assoc y, ← mul_assoc y, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y)⁻¹ • ·) h2
    simpa [smul_smul, hny_pos.ne', mul_assoc] using h3
  have hJ_ord : ∀ z, (z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁.1 I₀.1) ↔ ∃ c ∈ bimod j₀ i, z = y * c := by
    intro z
    rw [hJ₀_ord z]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨u₀ * c, ord_mul_bimod_mem hu₀_ord hc, ?_⟩
      have hsu : star u₀ * u₀ = 1 := by rw [star_mul_self_eq_nrd, hnu₀]; simp
      calc y₀ * c = y₀ * ((star u₀ * u₀) * c) := by rw [hsu, one_mul]
        _ = y * (u₀ * c) := by simp only [y, mul_assoc]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, ord_mul_bimod_mem (star_mem_ord hu₀_ord) hc, by simp only [y, mul_assoc]⟩
  -- Now `y * star u ∈ ord i ∩ J_of_ideal q₁ I₀.1` and commutes with `q₁`
  have hsu_bimod : star u ∈ bimod j₀ i := star_mem_bimod hu_bimod
  have hyu_mem : y * star u ∈ ord i ∧ y * star u ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
    (hJ_ord (y * star u)).mpr ⟨star u, hsu_bimod, rfl⟩
  have hcomm_q : q₁ * (y * star u) = (y * star u) * q₁ := by
    have hsu_q : star u * q₁ = q₂ * star u := by
      have h1 := congrArg star hu_comm
      simp only [star_mul] at h1
      have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1; simp [sqD] at this; ext <;> simp; linarith
      have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1; simp [sqD] at this; ext <;> simp; linarith
      have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
      have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
      rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
      have hc : star u * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u := by
        ext <;> simp <;> ring
      rw [hc] at h1
      have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u - z) h1
      simpa using this
    rw [← mul_assoc q₁ y (star u), hq₁y, mul_assoc y q₂ (star u), ← hsu_q, ← mul_assoc y (star u) q₁]
  have hcomm_sq : sqD (-(n : ℤ)) q₁ * (y * star u) = (y * star u) * sqD (-(n : ℤ)) q₁ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm_q]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (y * star u) = (y * star u) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  obtain ⟨αK, hαK⟩ := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 _).mp hcomm_sq
  have hα_int : IsIntegral ℤ αK :=
    (embNeg_mem_hurwitz_iff hn_sq hn8 hq₁.1 αK).mp (by rw [hαK]; exact ord_le_hurwitz i hyu_mem.1)
  let α : 𝓞 K := ⟨αK, hα_int⟩
  have hα_I₀ : α ∈ I₀.1 := (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mp
    (by change φ αK ∈ J_of_ideal q₁ hq₁.1 I₀.1; rw [hαK]; exact hyu_mem.2)
  obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_I₀))
  have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
    rw [Ideal.absNorm_span_singleton]
    have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
    have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
      have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
    have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
    have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
      change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
      rw [hcoe_q]
      simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
      simp [hv_re]
      linear_combination ((α : K).im ^ 2) * hv_nrd
    have h1 := Algebra.coe_norm_int α
    have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
    have h3 := QuadraticAlgebra.norm_def (α : K)
    have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
    have hnorm_eq : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
      rw [hφ_nrd, h1', h2, h3]; push_cast; ring
    have hprod : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
      rw [← hnorm_eq]
      change nrd (φ αK) = _
      rw [hαK, nrd_mul_B2', nrd_star_B2, hny_eq, hu_nrd]
    have hprod_z : Algebra.norm ℤ α = (Ideal.absNorm I₀.1 * m : ℕ) := by
      exact_mod_cast (by push_cast; exact hprod : (Algebra.norm ℤ α : ℚ) = ((Ideal.absNorm I₀.1 * m : ℕ) : ℚ))
    rw [hprod_z, Int.natAbs_natCast]
  have hI_norm : Ideal.absNorm I = m := by
    have h1 := congrArg Ideal.absNorm hI_eq
    rw [map_mul, hα_norm] at h1
    have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
    exact mul_left_cancel₀ hI₀_pos.ne' h1.symm
  have hI_ne : I ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at hI_norm; omega
  -- Use `ramifiedPrimeOfDvd` to show `𝔭 ∣ I` and `(p) * I₀ ∣ (ωK * α)`!
  obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, _, _, _⟩ := ramifiedPrimeOfDvd hn_sq hn8 hp hpn
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have h𝔭_dvd_I : 𝔭.1 ∣ I := by
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
      obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
      have hv1 : v = 1 := Subsingleton.elim v 1
      simpa [hv1] using hv
    have hnp : Ideal.absNorm I =
        ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    have hpI : p ∣ Ideal.absNorm I := hI_norm ▸ hpm
    rw [hnp] at hpI
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpI
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have hN_mem : (Ideal.absNorm 𝔮 : 𝓞 K) ∈ 𝔮 := Ideal.absNorm_mem 𝔮
      obtain ⟨k, hk⟩ := hpq
      have hdiv : (Ideal.absNorm 𝔮 : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
      rw [hdiv] at hN_mem
      have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
      have : Fact p.Prime := ⟨hp⟩
      rcases h𝔮_prime.mem_or_mem hN_mem with hp' | hk'
      · exact hp'
      · -- `k ∈ 𝔮`, wait: `Ideal.absNorm 𝔮` is a power of the prime below `𝔮`!
        have hN_ne0 : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
        have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
          by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
        have hex : ∃ r : ℕ, 1 < r ∧ (r : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
        let r := Nat.find hex
        have hr_spec := Nat.find_spec hex
        have hr_prime : r.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨hr_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
          obtain ⟨s, hs⟩ := hdvd
          have hmul : (d : 𝓞 K) * (s : 𝓞 K) ∈ 𝔮 := by
            have : (r : 𝓞 K) = (d : 𝓞 K) * (s : 𝓞 K) := by exact_mod_cast hs
            rw [← this]; exact hr_spec.2
          rcases h𝔮_prime.mem_or_mem hmul with h | h
          · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
          · have hs1 : 1 < s := by nlinarith [hr_spec.1, hd1, hd_lt]
            have hsr : s < r := by nlinarith [hr_spec.1, hd1, hd_lt]
            exact Nat.find_min hex hsr ⟨hs1, h⟩
        have hr_norm : Ideal.absNorm (Ideal.span {(r : 𝓞 K)}) = r ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have hre : (r : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := by norm_cast
          rw [hre, Algebra.norm_algebraMap]
          have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
            have := NumberField.RingOfIntegers.rank K
            rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
          rw [hfin]; simp
        obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr_spec.2))
        have hprod' := congrArg Ideal.absNorm hL; rw [map_mul, hr_norm] at hprod'
        have hdvd_r2 : Ideal.absNorm 𝔮 ∣ r ^ 2 := ⟨Ideal.absNorm L, hprod'⟩
        have hpr : p ∣ r := hp.dvd_of_dvd_pow (dvd_trans ⟨k, hk⟩ hdvd_r2)
        have heq_pr : p = r := (Nat.dvd_prime hr_prime).mp hpr |>.resolve_left hp.ne_one
        rw [heq_pr]; exact hr_spec.2
    have h𝔭_le_𝔮 : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by
      rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_eq_𝔮 : 𝔭.1 = 𝔮 := by
      rcases h𝔮_prime.mul_le.mp h𝔭_le_𝔮 with h | h <;>
        exact (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h
    rw [h𝔭_eq_𝔮, ← hprod]
    exact Multiset.dvd_prod h𝔮_mem
  -- Now `ωK ∈ 𝔭.1` (since `ωK * ωK = -n ∈ (p) = 𝔭.1 * 𝔭.1 ⊆ 𝔭.1`)!
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨-1, 2, ?_⟩
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
      ] <;> norm_num
  let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
  have hω_mem_𝔭 : ωK ∈ 𝔭.1 := by
    have hω_sq : ωK * ωK = -(n : 𝓞 K) := by
      apply Subtype.ext; change (QuadraticAlgebra.omega : K) * QuadraticAlgebra.omega = -(n : K)
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
    have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
      have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
      exact this (Ideal.subset_span rfl)
    have hsq_mem : ωK * ωK ∈ 𝔭.1 := by
      rw [hω_sq]
      obtain ⟨k, hk⟩ := hpn
      have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by
        have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
        rw [hnk]; ring
      rw [this]; exact 𝔭.1.mul_mem_right _ hp_mem
    rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
  -- Therefore `(p) * I₀ ∣ (ωK * α)`!
  obtain ⟨I', hI'⟩ := h𝔭_dvd_I
  have hωα_mem : ωK * α ∈ Ideal.span {(p : 𝓞 K)} * I₀.1 := by
    have hle : Ideal.span {ωK * α} ≤ Ideal.span {(p : 𝓞 K)} * I₀.1 := by
      rw [← Ideal.span_singleton_mul_span_singleton, hI_eq, hI', ← h𝔭_sq]
      calc Ideal.span {ωK} * (I₀.1 * (𝔭.1 * I'))
          = (Ideal.span {ωK} * 𝔭.1) * I₀.1 * I' := by ring
        _ ≤ (𝔭.1 * 𝔭.1) * I₀.1 * ⊤ :=
            Ideal.mul_mono
              (Ideal.mul_mono_left (Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))))
              le_top
        _ = (𝔭.1 * 𝔭.1) * I₀.1 := Ideal.mul_top _
    exact hle (Ideal.subset_span rfl)
  -- Since `Ideal.span {p} * I₀ = p • I₀`, write `ωK * α = p * β` with `β ∈ I₀.1`!
  have hβ_ex : ∃ β ∈ I₀.1, ωK * α = (p : 𝓞 K) * β := by
    have hsub : Ideal.span {(p : 𝓞 K)} * I₀.1 ≤ Submodule.map (LinearMap.mulLeft (𝓞 K) (p : 𝓞 K)) I₀.1 := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨r * b, I₀.1.mul_mem_left r hb, ?_⟩
      change (p : 𝓞 K) * (r * b) = (p : 𝓞 K) * r * b
      ring
    obtain ⟨β, hβ_I₀, hβ_eq⟩ := hsub hωα_mem
    exact ⟨β, hβ_I₀, hβ_eq.symm⟩
  obtain ⟨β, hβ_I₀, hβ_eq⟩ := hβ_ex
  have hφβ_mem : φ β ∈ ord i ∧ φ β ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
    ⟨embNeg_mem_ord hn_sq hn8 hq₁.1 β, (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ β).mpr hβ_I₀⟩
  obtain ⟨c, hc_bimod, hc_eq⟩ := (hJ_ord (φ β)).mp hφβ_mem
  have hφ_eq : sqD (-(n : ℤ)) q₁ * (y * star u) = (p : ℤ) • (y * c) := by
    have h1 := congrArg (fun z : 𝓞 K ↦ φ (z : K)) hβ_eq
    simp only [map_mul, map_natCast] at h1
    have hφω : φ (ωK : K) = sqD (-(n : ℤ)) q₁ := by
      change ((((QuadraticAlgebra.omega : K).re : ℚ) : B2) +
        (QuadraticAlgebra.omega : K).im • sqD (-(n : ℤ)) q₁) = _
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    rw [hφω] at h1
    change sqD (-(n : ℤ)) q₁ * φ αK = ((p : ℕ) : B2) * φ (β : K) at h1
    rw [hαK, hc_eq] at h1
    rw [h1]
    ext <;> simp
  -- Cancel `y` on the left using `sqD (-n) q₁ * y = y * sqD (-n) q₂`!
  have hsq_y : sqD (-(n : ℤ)) q₁ * y = y * sqD (-(n : ℤ)) q₂ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq₁y]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * y = y * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  have hy_cancel : y * (sqD (-(n : ℤ)) q₂ * star u) = y * ((p : ℤ) • c) := by
    rw [← mul_assoc, ← hsq_y, mul_assoc, hφ_eq, Algebra.mul_smul_comm]
  have h2 := congrArg (star y * ·) hy_cancel
  rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
  have h3 := congrArg ((nrd y)⁻¹ • ·) h2
  simp only [smul_smul, inv_mul_cancel₀ hny_pos.ne', one_smul] at h3
  -- Take `star` of `sqD (-n) q₂ * star u = p • c`!
  have h4 := congrArg star h3
  simp only [star_mul, star_star, star_zsmul] at h4
  have hstar_v₂ : star (sqD (-(n : ℤ)) q₂) = -sqD (-(n : ℤ)) q₂ := by
    have hre := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
    ext <;> simp [hre]
  rw [hstar_v₂, mul_neg] at h4
  have hsq_u : sqD (-(n : ℤ)) q₁ * u = u * sqD (-(n : ℤ)) q₂ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu_comm]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  refine ⟨-star c, hurwitz.neg_mem (star_mem_hurwitz (bimod_le_hurwitz j₀ i hc_bimod)), ?_⟩
  rw [hsq_u, smul_neg, ← h4, neg_neg]

private lemma sqD_tauEmb_mul_WAL {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    sqD D (tauEmb q) * WAL = -WAL * sqD D q := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WAL, sqD, tauEmb_eq] <;> linarith

private lemma interior_gluing_p_not_dvd_n1 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    {u₁ u₂ : B2} (hu₁ : u₁ ∈ bimod i j) (hu₂ : u₂ ∈ bimod i j)
    (hc₁ : q₁ * u₁ = u₁ * q₂) (hc₂ : q₁ * u₂ = u₂ * tauEmb q₂)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = (n₁ : ℚ)) (hn₂ : nrd u₂ = (n₂ : ℚ))
    (hsum : n₁ + 32 * n₂ = m * n) (hp_ndvd : ¬ p ∣ n₁) :
    ∃! ε : Bool, ∃ z ∈ hurwitz,
      sqD (-(n : ℤ)) q₁ * (u₁ + (if ε then (1 : ℤ) else -1) • (u₂ * WAL)) = (p : ℤ) • z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by
    rintro rfl; omega
  have h2_ne_zmod : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp_odd h2
  have hn1_ne_zmod : (n₁ : ZMod p) ≠ 0 := by
    intro h0; exact hp_ndvd ((ZMod.natCast_eq_zero_iff n₁ p).mp h0)
  set v₁ := sqD (-(n : ℤ)) q₁
  set v₂ := sqD (-(n : ℤ)) q₂
  set r := star u₁ * (u₂ * WAL)
  have hv₁_re : v₁.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
  have hv₂_re : v₂.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
  have hv₂_nrd : nrd v₂ = (n : ℚ) := by
    have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₂.1; push_cast at this; linarith
  -- `v₂` has integer coordinates `(0, a, b, c)` with `a^2 + b^2 + c^2 = n`
  have hv₂_int : ∃ a b c : ℤ, v₂ = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    have hq₂_hur : q₂ ∈ hurwitz := ord_le_hurwitz j hq₂.1.1
    obtain ⟨w, hw⟩ := hq₂_hur
    have h2q : ∃ x₀ x₁ x₂ x₃ : ℤ, (2 : ℚ) • q₂ = ⟨x₀, x₁, x₂, x₃⟩ := by
      have h2w : (2 : ℚ) • q₂ = ⟨2 * (w 0 : ℚ) + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3⟩ := by
        rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
      exact ⟨2 * w 0 + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3, by rw [h2w]; push_cast; rfl⟩
    obtain ⟨x₀, x₁, x₂, x₃, hx⟩ := h2q
    refine ⟨x₁, x₂, x₃, ?_⟩
    ext
    · exact hv₂_re
    · simp [v₂, sqD, hx]
    · simp [v₂, sqD, hx]
    · simp [v₂, sqD, hx]
  obtain ⟨a, b, c, hv₂_eq⟩ := hv₂_int
  have habc_sq : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) := by
    have : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℚ) = ((n : ℤ) : ℚ) := by
      rw [hv₂_eq, nrd] at hv₂_nrd; push_cast at hv₂_nrd ⊢; linarith
    exact_mod_cast this
  have habc_nz : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨ha0, hb0, hc0⟩ := hall
    have ha_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hb_dvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have hc_dvd : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    obtain ⟨a', rfl⟩ := ha_dvd; obtain ⟨b', rfl⟩ := hb_dvd; obtain ⟨c', rfl⟩ := hc_dvd
    have hp2_z : (p : ℤ) * (p : ℤ) ∣ (n : ℤ) :=
      ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by rw [← habc_sq]; ring⟩
    have hp2 : p * p ∣ n := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2_z)
    exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2))
  -- Intertwining relations: `v₁ * u₁ = u₁ * v₂` and `v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂`
  have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
    simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
    have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb q₂) := by
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [hc]
    have h2 : sqD (-(n : ℤ)) (tauEmb q₂) * WAL = -WAL * v₂ :=
      sqD_tauEmb_mul_WAL hv₂_re
    calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
      _ = u₂ * (sqD (-(n : ℤ)) (tauEmb q₂) * WAL) := by rw [h1, mul_assoc]
      _ = u₂ * (-WAL * v₂) := by rw [h2]
      _ = -(u₂ * WAL) * v₂ := by simp only [mul_neg, neg_mul, mul_assoc]
  have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
    have h1 := congrArg star hv₁u₁
    simp only [star_mul] at h1
    have hsv₁ : star v₁ = -v₁ := by ext <;> simp [hv₁_re]
    have hsv₂ : star v₂ = -v₂ := by ext <;> simp [hv₂_re]
    rw [hsv₁, hsv₂, mul_neg, neg_mul] at h1
    exact neg_inj.mp h1
  have hv₂r_anti : v₂ * r = -r * v₂ := by
    calc v₂ * r = (v₂ * star u₁) * (u₂ * WAL) := by simp only [r, mul_assoc]
      _ = (star u₁ * v₁) * (u₂ * WAL) := by rw [← hsu₁_v₁]
      _ = star u₁ * (v₁ * (u₂ * WAL)) := mul_assoc _ _ _
      _ = star u₁ * (-(u₂ * WAL) * v₂) := by rw [hv₁u₂]
      _ = -r * v₂ := by simp only [r, mul_neg, neg_mul, mul_assoc]
  have hr_hur : r ∈ hurwitz :=
    hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz i j hu₁))
      (hurwitz.mul_mem (bimod_le_hurwitz i j hu₂) (ord_le_hurwitz j (WAL_mem_ord j)))
  have h2r_int : ∃ d e f : ℤ, (2 : ℚ) • r = ⟨0, (d : ℚ), (e : ℚ), (f : ℚ)⟩ := by
    obtain ⟨w, hw⟩ := hr_hur
    have hre_r : r.re = 0 := by
      have hsum0 : v₂ * r + r * v₂ = 0 := by rw [hv₂r_anti, neg_mul, neg_add_cancel]
      have h1 := congrArg QuaternionAlgebra.imI hsum0
      have h2 := congrArg QuaternionAlgebra.imJ hsum0
      have h3 := congrArg QuaternionAlgebra.imK hsum0
      rw [hv₂_eq] at h1 h2 h3
      simp at h1 h2 h3
      have hsq_pos : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = (n : ℚ) := by exact_mod_cast habc_sq
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htot : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) * r.re = 0 := by
        linear_combination (a : ℚ) / 2 * h1 + (b : ℚ) / 2 * h2 + (c : ℚ) / 2 * h3
      rw [hsq_pos] at htot
      exact (mul_eq_zero.mp htot).resolve_left hn_ne
    have h2r : (2 : ℚ) • r = ⟨2 * (w 0 : ℚ) + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3⟩ := by
      rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
    refine ⟨2 * w 1 + w 3, 2 * w 2 + w 3, w 3, ?_⟩
    ext
    · simp [hre_r]
    · rw [h2r]; push_cast; rfl
    · rw [h2r]; push_cast; rfl
    · rw [h2r]
  obtain ⟨d, e, f, h2r_eq⟩ := h2r_int
  have hdot : a * d + b * e + c * f = 0 := by
    have hsum0 : v₂ * ((2 : ℚ) • r) + ((2 : ℚ) • r) * v₂ = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv₂r_anti]; simp
    have hre0 := congrArg QuaternionAlgebra.re hsum0
    rw [hv₂_eq, h2r_eq] at hre0; simp at hre0
    exact_mod_cast (by push_cast; linarith : ((a * d + b * e + c * f : ℤ) : ℚ) = 0)
  have hdef_sq : d ^ 2 + e ^ 2 + f ^ 2 = 4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) := by
    have hnrd_2r : nrd ((2 : ℚ) • r) = 4 * (32 * (n₁ : ℚ) * (n₂ : ℚ)) := by
      have hnrd_r : nrd r = 32 * (n₁ : ℚ) * (n₂ : ℚ) := by
        simp only [r, nrd_mul_B2', nrd_star_B2, hn₁, hn₂, nrd_WAL]; ring
      rw [← hnrd_r]; simp [nrd]; ring
    rw [h2r_eq, nrd] at hnrd_2r; dsimp only at hnrd_2r
    exact_mod_cast (by push_cast at hnrd_2r ⊢; linarith :
      ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ℚ) = ((4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) : ℤ) : ℚ))
  -- Compute `v₂ * (2 • r) = ⟨0, b*f - c*e, c*d - a*f, a*e - b*d⟩` and show it's `λ • v₂ (mod p)`!
  have hcross_eq : v₂ * ((2 : ℚ) • r) = ⟨0, ((b * f - c * e : ℤ) : ℚ),
      ((c * d - a * f : ℤ) : ℚ), ((a * e - b * d : ℤ) : ℚ)⟩ := by
    rw [hv₂_eq, h2r_eq]
    have hdot_q : (a : ℚ) * d + b * e + c * f = 0 := by exact_mod_cast hdot
    ext <;> simp <;> linarith
  have habc_mod : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2) = 0 := by
    have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ZMod p) = ((n : ℤ) : ZMod p) := by rw [habc_sq]
    have h2 : ((n : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hpn
    simpa using h1.trans h2
  have hdot_mod : (a : ZMod p) * d + b * e + c * f = 0 := by
    have h1 : ((a * d + b * e + c * f : ℤ) : ZMod p) = 0 := by rw [hdot]; simp
    simpa using h1
  have hdef_mod : (d : ZMod p) ^ 2 + (e : ZMod p) ^ 2 + (f : ZMod p) ^ 2 = -((2 * (n₁ : ZMod p)) ^ 2) := by
    have h1 : ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ZMod p) = ((4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod p) := by
      rw [hdef_sq]
    have hsum_z : (n₁ : ℤ) + 32 * (n₂ : ℤ) = (m : ℤ) * (n : ℤ) := by exact_mod_cast hsum
    have hsum_m : (n₁ : ZMod p) + 32 * (n₂ : ZMod p) = 0 := by
      have : (((n₁ : ℤ) + 32 * (n₂ : ℤ) : ℤ) : ZMod p) = (((m : ℤ) * (n : ℤ) : ℤ) : ZMod p) := by rw [hsum_z]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      simpa [hn0] using this
    have h32 : (32 : ZMod p) * (n₂ : ZMod p) = -(n₁ : ZMod p) := eq_neg_of_add_eq_zero_right hsum_m
    push_cast at h1
    rw [h1]
    linear_combination (4 * (n₁ : ZMod p)) * h32
  set wx : ZMod p := (b : ZMod p) * f - c * e
  set wy : ZMod p := (c : ZMod p) * d - a * f
  set wz : ZMod p := (a : ZMod p) * e - b * d
  have hprop1 : (a : ZMod p) * wy - b * wx = 0 := by
    linear_combination (c : ZMod p) * hdot_mod - (f : ZMod p) * habc_mod
  have hprop2 : (a : ZMod p) * wz - c * wx = 0 := by
    linear_combination -(b : ZMod p) * hdot_mod + (e : ZMod p) * habc_mod
  have hprop3 : (b : ZMod p) * wz - c * wy = 0 := by
    linear_combination (a : ZMod p) * hdot_mod - (d : ZMod p) * habc_mod
  have hlam_ex : ∃ lam : ZMod p, wx = lam * a ∧ wy = lam * b ∧ wz = lam * c := by
    rcases habc_nz with ha | hb | hc
    · refine ⟨wx * (a : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · field_simp [ha]
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ ha; rw [h1]; field_simp [ha]
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2
        apply mul_left_cancel₀ ha; rw [h2]; field_simp [ha]
    · refine ⟨wy * (b : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ hb; rw [← h1]; field_simp [hb]
      · field_simp [hb]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hb; rw [h3]; field_simp [hb]
    · refine ⟨wz * (c : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2
        apply mul_left_cancel₀ hc; rw [← h2]; field_simp [hc]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hc; rw [← h3]; field_simp [hc]
      · field_simp [hc]
  obtain ⟨lam, hwx, hwy, hwz⟩ := hlam_ex
  -- Compute `lam^2 = (2 * n₁)^2` by crossing `(wx, wy, wz)` with `(d, e, f)`!
  have hlam_sq : lam ^ 2 = (2 * (n₁ : ZMod p)) ^ 2 := by
    have hcx : wy * f - wz * e = ((2 * (n₁ : ZMod p)) ^ 2) * a := by
      linear_combination (d : ZMod p) * hdot_mod - (a : ZMod p) * hdef_mod
    have hcy : wz * d - wx * f = ((2 * (n₁ : ZMod p)) ^ 2) * b := by
      linear_combination (e : ZMod p) * hdot_mod - (b : ZMod p) * hdef_mod
    have hcz : wx * e - wy * d = ((2 * (n₁ : ZMod p)) ^ 2) * c := by
      linear_combination (f : ZMod p) * hdot_mod - (c : ZMod p) * hdef_mod
    have hcx' : wy * f - wz * e = lam ^ 2 * a := by
      rw [hwy, hwz]; linear_combination lam * hwx
    have hcy' : wz * d - wx * f = lam ^ 2 * b := by
      rw [hwz, hwx]; linear_combination lam * hwy
    have hcz' : wx * e - wy * d = lam ^ 2 * c := by
      rw [hwx, hwy]; linear_combination lam * hwz
    rcases habc_nz with ha | hb | hc
    · exact mul_right_cancel₀ ha (hcx'.symm.trans hcx)
    · exact mul_right_cancel₀ hb (hcy'.symm.trans hcy)
    · exact mul_right_cancel₀ hc (hcz'.symm.trans hcz)
  -- Equivalence: `v₁ * (u₁ + s • (u₂ * WAL)) ∈ p • hurwitz ↔ (2 * n₁ + s * lam = 0 in ZMod p)`!
  have hiff : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ((∃ z ∈ hurwitz, v₁ * (u₁ + s • (u₂ * WAL)) = (p : ℤ) • z) ↔
        2 * (n₁ : ZMod p) + (s : ZMod p) * lam = 0) := by
    intro s hs
    have hkey : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) =
        ⟨0, (((2 * (n₁ : ℤ) * a + s * (b * f - c * e) : ℤ) : ℚ)),
          (((2 * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ)),
          (((2 * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ))⟩ := by
      have h1 : star u₁ * (v₁ * (u₁ + s • (u₂ * WAL))) = (n₁ : ℚ) • v₂ + s • (v₂ * r) := by
        calc star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))
            = (star u₁ * v₁) * (u₁ + s • (u₂ * WAL)) := (mul_assoc _ _ _).symm
          _ = (v₂ * star u₁) * (u₁ + s • (u₂ * WAL)) := by rw [hsu₁_v₁]
          _ = v₂ * (star u₁ * u₁ + s • (star u₁ * (u₂ * WAL))) := by
                rw [mul_assoc, mul_add, Algebra.mul_smul_comm]
          _ = v₂ * ((n₁ : ℚ) • (1 : B2) + s • r) := by
                rw [star_mul_self_eq_nrd, hn₁]
                congr 1; congr 1
                have hn1B : ((n₁ : ℚ) : B2) = ⟨(n₁ : ℚ), 0, 0, 0⟩ := by ext <;> simp
                rw [hn1B]; ext <;> simp
          _ = (n₁ : ℚ) • v₂ + s • (v₂ * r) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
      rw [h1, smul_add, smul_smul, smul_comm (2 : ℚ) s, ← Algebra.mul_smul_comm, hcross_eq, hv₂_eq]
      ext <;> simp
    constructor
    · rintro ⟨z, hz_hur, hz_eq⟩
      obtain ⟨w, hw⟩ := hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz i j hu₁)) hz_hur
      have h2sz : (2 : ℚ) • (star u₁ * z) = ⟨((2 * w 0 + w 3 : ℤ) : ℚ),
          ((2 * w 1 + w 3 : ℤ) : ℚ), ((2 * w 2 + w 3 : ℤ) : ℚ), ((w 3 : ℤ) : ℚ)⟩ := by
        rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
      have heq_p : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) =
          (p : ℤ) • ((2 : ℚ) • (star u₁ * z)) := by
        rw [hz_eq, Algebra.mul_smul_comm, smul_comm]
      rw [hkey, h2sz] at heq_p
      have hx : (2 * (n₁ : ZMod p) * a + s * (b * f - c * e)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imI heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * a + s * (b * f - c * e) = (p : ℤ) * (2 * w 1 + w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * a + s * (b * f - c * e) : ℤ) : ℚ) = (((p : ℤ) * (2 * w 1 + w 3) : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨2 * w 1 + w 3, h1z⟩
      have hy : (2 * (n₁ : ZMod p) * b + s * (c * d - a * f)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imJ heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * b + s * (c * d - a * f) = (p : ℤ) * (2 * w 2 + w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ) = (((p : ℤ) * (2 * w 2 + w 3) : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨2 * w 2 + w 3, h1z⟩
      have hz' : (2 * (n₁ : ZMod p) * c + s * (a * e - b * d)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * c + s * (a * e - b * d) = (p : ℤ) * (w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ) = (((p : ℤ) * w 3 : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨w 3, h1z⟩
      rcases habc_nz with ha | hb | hc
      · apply mul_right_cancel₀ ha
        simpa [wx, hwx, add_mul, mul_assoc] using hx
      · apply mul_right_cancel₀ hb
        simpa [wy, hwy, add_mul, mul_assoc] using hy
      · apply mul_right_cancel₀ hc
        simpa [wz, hwz, add_mul, mul_assoc] using hz'
    · intro h0
      have hdvd1 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * a + s * (b * f - c * e) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * a + s * wx) = (2 * (n₁ : ZMod p) + s * lam) * a := by
          rw [hwx]; ring
        rw [this, h0, zero_mul]
      have hdvd2 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * b + s * (c * d - a * f) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * b + s * wy) = (2 * (n₁ : ZMod p) + s * lam) * b := by
          rw [hwy]; ring
        rw [this, h0, zero_mul]
      have hdvd3 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * c + s * (a * e - b * d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * c + s * wz) = (2 * (n₁ : ZMod p) + s * lam) * c := by
          rw [hwz]; ring
        rw [this, h0, zero_mul]
      obtain ⟨t₁, ht₁⟩ := hdvd1; obtain ⟨t₂, ht₂⟩ := hdvd2; obtain ⟨t₃, ht₃⟩ := hdvd3
      let t : B2 := ⟨0, (t₁ : ℚ), (t₂ : ℚ), (t₃ : ℚ)⟩
      have ht_hur : t ∈ hurwitz := ⟨![-t₃, t₁ - t₃, t₂ - t₃, 2 * t₃], by
        rw [ofCoord_hurB]; ext <;> simp [t]⟩
      have h2t : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) = (p : ℤ) • t := by
        rw [hkey, ht₁, ht₂, ht₃]; ext <;> simp [t]
      set W := v₁ * (u₁ + s • (u₂ * WAL))
      have hW_hur : W ∈ hurwitz := by
        have hv₁_hur : v₁ ∈ hurwitz := by
          have hq₁_hur : q₁ ∈ hurwitz := ord_le_hurwitz i hq₁.1.1
          have h2q : (2 : ℚ) • q₁ ∈ hurwitz := by
            simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using hurwitz.zsmul_mem hq₁_hur 2
          have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := by
            refine ⟨![-(n : ℤ), 0, 0, 0], ?_⟩
            rw [ofCoord_hurB]; ext <;> simp
          exact hurwitz.sub_mem h2q hD
        exact hurwitz.mul_mem hv₁_hur
          (hurwitz.add_mem (bimod_le_hurwitz i j hu₁)
            (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz i j hu₂)
              (ord_le_hurwitz j (WAL_mem_ord j))) s))
      have h2n1W : ((2 * n₁ : ℕ) : ℤ) • W = (p : ℤ) • (u₁ * t) := by
        have h1 := congrArg (u₁ * ·) h2t
        rw [Algebra.mul_smul_comm, ← mul_assoc, mul_star_eq_nrd, hn₁, Algebra.mul_smul_comm] at h1
        have h2 : ((2 * n₁ : ℕ) : ℤ) • W = (2 : ℚ) • (((n₁ : ℚ) : B2) * W) := by
          rw [← smul_eq_mul_rat_B2, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
          congr 1; push_cast; ring
        rw [h2]; exact h1
      have hcop : Nat.Coprime (2 * n₁) p := by
        refine Nat.Coprime.mul_left ?_ (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
        exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp_odd)
      have hcop_z : IsCoprime ((2 * n₁ : ℕ) : ℤ) (p : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcop)
      obtain ⟨x, y, hxy⟩ := hcop_z
      refine ⟨x • (u₁ * t) + y • W,
        hurwitz.add_mem (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz i j hu₁) ht_hur) x)
          (hurwitz.zsmul_mem hW_hur y), ?_⟩
      calc W = (1 : ℤ) • W := (one_zsmul W).symm
        _ = (x * ((2 * n₁ : ℕ) : ℤ) + y * (p : ℤ)) • W := by rw [hxy]
        _ = x • (((2 * n₁ : ℕ) : ℤ) • W) + y • ((p : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = x • ((p : ℤ) • (u₁ * t)) + y • ((p : ℤ) • W) := by rw [h2n1W]
        _ = (p : ℤ) • (x • (u₁ * t) + y • W) := by rw [smul_add, smul_comm x, smul_comm y]
  -- Since `lam^2 = (2 * n₁)^2` and `2 * n₁ ≠ 0` in `ZMod p`, `lam = -2 * n₁` or `lam = 2 * n₁` exclusively!
  have h2n1_ne : 2 * (n₁ : ZMod p) ≠ 0 := mul_ne_zero h2_ne_zmod hn1_ne_zmod
  have h4n1_ne : 2 * (n₁ : ZMod p) + 2 * (n₁ : ZMod p) ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero h2_ne_zmod h2n1_ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · refine ⟨false, ?_, ?_⟩
    · exact (hiff (-1) (Or.inr rfl)).mpr (by rw [hpos]; simp)
    · intro ε hε
      cases ε
      · rfl
      · exfalso
        have h0 := (hiff 1 (Or.inl rfl)).mp (by simpa using hε)
        rw [hpos] at h0; simp at h0; exact h4n1_ne h0
  · refine ⟨true, ?_, ?_⟩
    · exact (hiff 1 (Or.inl rfl)).mpr (by rw [hneg]; simp)
    · intro ε hε
      cases ε
      · exfalso
        have h0 := (hiff (-1) (Or.inr rfl)).mp (by simpa using hε)
        rw [hneg] at h0; simp at h0; exact h4n1_ne h0
      · rfl

private lemma conjW0_mul_WAL (z : B2) : conjW0 z * WAL = WAL * z := by
  ext <;> simp [conjW0_eq, WAL] <;> ring

private lemma mem_hurwitz_div_of_dvd_primes {n : ℕ} (hn_pos : 0 < n) (hn_sq : Squarefree n)
    {W : B2} (hW : W ∈ hurwitz)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ n → ∃ z ∈ hurwitz, W = (p : ℤ) • z) :
    ∃ z ∈ hurwitz, W = (n : ℤ) • z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨W, hW, by simp⟩
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have hpn : n.minFac ∣ n := Nat.minFac_dvd n
    obtain ⟨k, hk⟩ := hpn
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_lt : k < n := by
      have := hp.two_le; nlinarith
    have hk_sq : Squarefree k := Squarefree.squarefree_of_dvd ⟨n.minFac, hk.trans (mul_comm _ _)⟩ hn_sq
    have hcop : Nat.Coprime n.minFac k := by
      refine hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      obtain ⟨r, hr⟩ := hd
      have hp2 : n.minFac * n.minFac ∣ n := ⟨r, calc n = n.minFac * k := hk
        _ = n.minFac * (n.minFac * r) := by rw [hr]
        _ = n.minFac * n.minFac * r := (mul_assoc _ _ _).symm⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq n.minFac hp2))
    obtain ⟨z₁, hz₁_hur, hz₁_eq⟩ := hdvd n.minFac hp ⟨k, hk⟩
    obtain ⟨z₂, hz₂_hur, hz₂_eq⟩ := ih k hk_lt hk_pos hk_sq fun q hq hqk ↦
      hdvd q hq (dvd_trans hqk ⟨n.minFac, hk.trans (mul_comm _ _)⟩)
    have hcop_z : IsCoprime (n.minFac : ℤ) (k : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop)
    obtain ⟨a, b, hab⟩ := hcop_z
    refine ⟨a • z₂ + b • z₁,
      hurwitz.add_mem (hurwitz.zsmul_mem hz₂_hur a) (hurwitz.zsmul_mem hz₁_hur b), ?_⟩
    calc W = (1 : ℤ) • W := (one_zsmul W).symm
      _ = (a * (n.minFac : ℤ) + b * (k : ℤ)) • W := by rw [hab]
      _ = a • ((n.minFac : ℤ) • W) + b • ((k : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = a • ((n.minFac : ℤ) • ((k : ℤ) • z₂)) + b • ((k : ℤ) • ((n.minFac : ℤ) • z₁)) := by
            congr 1
            · rw [hz₂_eq]
            · rw [hz₁_eq]
      _ = ((n.minFac : ℤ) * (k : ℤ)) • (a • z₂ + b • z₁) := by
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
            congr 1 <;> congr 1 <;> ring
      _ = (n : ℤ) • (a • z₂ + b • z₁) := by rw [← Nat.cast_mul, ← hk]

set_option maxHeartbeats 600000 in
private lemma gluing_ncard_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {m n₁ n₂ : ℕ} (hsum : n₁ + 32 * n₂ = m * n) :
    {b ∈ bimod i j | nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ)}.ncard =
    {p : B2 × B2 | p.1 ∈ bimod i j ∧ p.2 ∈ bimod i j ∧
      q₁ * p.1 = p.1 * q₂ ∧ q₁ * p.2 = p.2 * tauEmb q₂ ∧
      nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ) ∧
      ∀ pr : ℕ, pr.Prime → pr ∣ n →
        ∃ z ∈ hurwitz, sqD (-(n : ℤ)) q₁ * (p.1 + p.2 * WAL) = (pr : ℤ) • z}.ncard := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hD_neg : -(n : ℤ) < 0 := by omega
  set v₁ := sqD (-(n : ℤ)) q₁
  set v₂ := sqD (-(n : ℤ)) q₂
  have hv₁_sq : v₁ * v₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₁.1
  have hv₂_sq : v₂ * v₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₂.1
  have hv₁_nrd : nrd v₁ = (n : ℚ) := by have := nrd_sqD hD_neg hq₁.1; push_cast at this; linarith
  have hv₁_re : v₁.re = 0 := sqD_re hD_neg hq₁.1
  have hv₂_re : v₂.re = 0 := sqD_re hD_neg hq₂.1
  have hD_comm : ∀ x : B2, (((-(n : ℤ) : ℤ) : ℚ) : B2) * x = x * (((-(n : ℤ) : ℤ) : ℚ) : B2) := fun x ↦ by
    ext <;> simp <;> ring
  have hcomm_sq_iff : ∀ (u : B2) (q' : B2), (q₁ * u = u * q') ↔ (v₁ * u = u * sqD (-(n : ℤ)) q') := by
    intro u q'
    constructor
    · intro h
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, hD_comm]
    · intro h
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_comm] at h
      have h2 := congrArg (· + u * (((-(n : ℤ) : ℤ) : ℚ) : B2)) h
      simp only [sub_add_cancel] at h2
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
      simpa [smul_smul] using h3
  have hv₁_bPlus_comm : ∀ b : B2, v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = bPlus (-(n : ℤ)) q₁ q₂ b * v₂ := by
    intro b
    simp only [bPlus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_assoc]
    change (1 / 2 : ℚ) • (v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * (b * v₂)))) =
      (1 / 2 : ℚ) • (b * v₂ + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (b * (v₂ * v₂))))
    rw [← mul_assoc v₁ v₁, hv₁_sq, hv₂_sq, ← smul_eq_mul_rat_B2]
    have h1 : b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b := (hD_comm b).symm
    rw [h1, ← smul_eq_mul_rat_B2, Algebra.mul_smul_comm]
    simp only [smul_smul, one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
      one_smul, add_comm]
  have hv₁_bMinus_anti : ∀ b : B2, v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = -(bMinus (-(n : ℤ)) q₁ q₂ b * v₂) := by
    intro b
    simp only [bMinus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
    change (1 / 2 : ℚ) • (v₁ * b - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * (b * v₂)))) =
      -((1 / 2 : ℚ) • (b * v₂ - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (b * (v₂ * v₂)))))
    rw [← mul_assoc v₁ v₁, hv₁_sq, hv₂_sq, ← smul_eq_mul_rat_B2]
    have h1 : b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b := (hD_comm b).symm
    rw [h1, ← smul_eq_mul_rat_B2, Algebra.mul_smul_comm]
    simp only [smul_smul, one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
      one_smul]
    rw [← smul_neg, neg_sub]
  have hv₁_hur : v₁ ∈ hurwitz := by
    have hq₁_hur : q₁ ∈ hurwitz := ord_le_hurwitz i hq₁.1.1
    have h2q : (2 : ℚ) • q₁ ∈ hurwitz := by
      simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using hurwitz.zsmul_mem hq₁_hur 2
    have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
    exact hurwitz.sub_mem h2q hD
  have hv₁_ord : v₁ ∈ ord i := by
    have h2q : (2 : ℚ) • q₁ ∈ ord i := by
      simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using (ord i).zsmul_mem hq₁.1.1 2
    have hD : ((-(n : ℤ) : ℤ) : B2) ∈ ord i := by
      have hD_eq : ((-(n : ℤ) : ℤ) : B2) = (-(n : ℤ)) • (1 : B2) := by ext <;> simp
      rw [hD_eq]; exact
        (ord i).zsmul_mem (ord i).one_mem (-(n : ℤ))
    exact (ord i).sub_mem h2q hD
  -- Map `b ↦ (v₁ * bPlus, v₁ * bMinus * WinvAL)`!
  refine Set.ncard_congr
    (fun b _ ↦ (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b, v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) ?_ ?_ ?_
  · rintro b ⟨hb, hnb, hnbp⟩
    have hbp_mem : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b ∈ bimod i j := by
      have h1 : (n : ℤ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) ∈ bimod i j := by
        have hD := D_smul_bPlus_mem (D := -(n : ℤ)) (by omega) hq₁.1 hq₂.1 hb
        have hneg : (n : ℤ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) =
            (-1 : ℤ) • (v₁ * (((-(n : ℤ) : ℤ) : ℚ) • bPlus (-(n : ℤ)) q₁ q₂ b)) := by
          rw [Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
          push_cast; ring_nf
        rw [hneg]; exact bimod_zsmul_mem (-1) (ord_mul_bimod_mem hv₁_ord hD)
      -- Wait: `v₁ * bPlus = (1/2) • (v₁ * b + b * v₂)` = `q₁ * b + b * q₂ + n • b ∈ bimod i j` directly!!
      have hdirect : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = q₁ * b + b * q₂ + (n : ℤ) • b := by
        have h2 : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = v₁ * b + b * v₂ := by
          simp only [bPlus, Algebra.mul_smul_comm, mul_add, smul_add, smul_smul,
            mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
          have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
          rw [h1]
          change v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b + b * v₂
          rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
            Algebra.smul_mul_assoc, smul_smul,
            one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
            one_smul]
        have h3 : v₁ * b + b * v₂ = (2 : ℚ) • (q₁ * b + b * q₂ + (n : ℤ) • b) := by
          have hD_eq : (((-(n : ℤ) : ℤ) : ℚ) : B2) * b = (-(n : ℤ)) • b := by
            ext <;> simp
          simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hD_comm, smul_add]
          ext <;> simp <;> ring
        have h4 := congrArg ((2 : ℚ)⁻¹ • ·) (h2.trans h3)
        simpa [smul_smul] using h4
      rw [hdirect]
      exact bimod_add_mem (bimod_add_mem (ord_mul_bimod_mem hq₁.1.1 hb) (bimod_mul_ord_mem hb hq₂.1.1))
        (bimod_zsmul_mem n hb)
    have hbm_mem : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL ∈ bimod i j := by
      have hn_mem : (n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
        have hD := D_bMinus_mul_Winv_mem_bimod hn8 hq₁ hq₂ hb
        have hneg : (n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
            (-1 : ℤ) • (v₁ * (((-(n : ℤ) : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL))) := by
          rw [Algebra.mul_smul_comm, ← mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
            smul_smul]
          push_cast; ring_nf
        rw [hneg]; exact bimod_zsmul_mem (-1) (ord_mul_bimod_mem hv₁_ord hD)
      have h32_mem : (32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
        have hdirect : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = q₁ * b - b * q₂ := by
          have h2 : (2 : ℚ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) = v₁ * b - b * v₂ := by
            simp only [bMinus, Algebra.mul_smul_comm, mul_sub, smul_sub, smul_smul,
              mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
            have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
            rw [h1]
            change v₁ * b - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b - b * v₂
            rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
              Algebra.smul_mul_assoc, smul_smul,
              one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
              one_smul]
          have h3 : v₁ * b - b * v₂ = (2 : ℚ) • (q₁ * b - b * q₂) := by
            simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_comm]
            ext <;> simp <;> ring
          have h4 := congrArg ((2 : ℚ)⁻¹ • ·) (h2.trans h3)
          simpa [smul_smul] using h4
        have h32eq : (32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
            (q₁ * b - b * q₂) * star WAL := by
          rw [hdirect, ← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
          congr 1; ext <;> simp [WinvAL, WAL] <;> norm_num
        rw [h32eq]
        exact bimod_mul_ord_mem (bimod_sub_mem (ord_mul_bimod_mem hq₁.1.1 hb) (bimod_mul_ord_mem hb hq₂.1.1))
          (star_mem_ord (WAL_mem_ord j))
      have hcop : Nat.Coprime n 32 :=
        Nat.Coprime.pow_right 5 (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
      have hbez := Nat.gcd_eq_gcd_ab n 32
      rw [hcop.gcd_eq_one] at hbez
      have hlin : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL =
          (Nat.gcdA n 32 : ℤ) • ((n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) +
          (Nat.gcdB n 32 : ℤ) • ((32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : Nat.gcdA n 32 * (n : ℤ) + Nat.gcdB n 32 * 32 = 1 := by
          have hbez' : (1 : ℤ) = (n : ℤ) * Nat.gcdA n 32 + 32 * Nat.gcdB n 32 := by exact_mod_cast hbez
          linarith
        rw [h1, one_zsmul]
      rw [hlin]
      exact bimod_add_mem (bimod_zsmul_mem _ hn_mem) (bimod_zsmul_mem _ h32_mem)
    refine ⟨hbp_mem, hbm_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcomm_sq_iff]
      calc v₁ * (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b)
          = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b * v₂) := by rw [hv₁_bPlus_comm b]
        _ = (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) * v₂ := (mul_assoc _ _ _).symm
    · rw [hcomm_sq_iff]
      calc v₁ * (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)
          = (v₁ * (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b)) * WinvAL := by simp only [mul_assoc]
        _ = (v₁ * -(bMinus (-(n : ℤ)) q₁ q₂ b * v₂)) * WinvAL := by rw [hv₁_bMinus_anti b]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) * (-v₂ * WinvAL) := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) * (WinvAL * sqD (-(n : ℤ)) (tauEmb q₂)) := by
              rw [show -v₂ * WinvAL = WinvAL * sqD (-(n : ℤ)) (tauEmb q₂) from sqD_mul_WinvAL hv₂_re]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := (mul_assoc _ _ _).symm
    · rw [nrd_mul_B2', hv₁_nrd, hnbp]; field_simp [hn_ne]
    · have hadd := nrd_bPlus_add_bMinus hD_neg hq₁.1 hq₂.1 b
      rw [hnb, hnbp] at hadd
      have hnbm : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) := by
        have hsum_q : (n₁ : ℚ) + 32 * (n₂ : ℚ) = (m : ℚ) * (n : ℚ) := by exact_mod_cast hsum
        field_simp [hn_ne] at hadd ⊢; linarith
      rw [nrd_mul_B2', nrd_mul_B2', hv₁_nrd, hnbm, nrd_WinvAL]
      field_simp [hn_ne]
    · intro pr _ hprn
      obtain ⟨k, hk⟩ := hprn
      have hW_eq : v₁ * (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL * WAL) =
          (-(n : ℤ)) • b := by
        rw [mul_assoc _ WinvAL WAL, WinvAL_mul_WAL, mul_one, ← mul_add, bPlus_add_bMinus, ← mul_assoc, hv₁_sq,
          ← smul_eq_mul_rat_B2]
        ext <;> simp
      refine ⟨-(k : ℤ) • b, hurwitz.zsmul_mem (bimod_le_hurwitz i j hb) (-(k : ℤ)), ?_⟩
      rw [hW_eq, smul_smul, hk]; push_cast; ring_nf
  · intro b₁ b₂ _ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun p ↦ p.2 * WAL) heq
    dsimp only at h1 h2
    rw [mul_assoc _ WinvAL WAL, mul_assoc _ WinvAL WAL, WinvAL_mul_WAL, mul_one, mul_one] at h2
    have hsum_b : v₁ * b₁ = v₁ * b₂ := by
      calc v₁ * b₁ = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b₁ + bMinus (-(n : ℤ)) q₁ q₂ b₁) := by rw [bPlus_add_bMinus]
        _ = v₁ * bPlus (-(n : ℤ)) q₁ q₂ b₁ + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b₁ := mul_add _ _ _
        _ = v₁ * bPlus (-(n : ℤ)) q₁ q₂ b₂ + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b₂ := by rw [h1, h2]
        _ = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b₂ + bMinus (-(n : ℤ)) q₁ q₂ b₂) := (mul_add _ _ _).symm
        _ = v₁ * b₂ := by rw [bPlus_add_bMinus]
    have h3 := congrArg (v₁ * ·) hsum_b
    rw [← mul_assoc, ← mul_assoc, hv₁_sq, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h3
    have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ)⁻¹ • ·) h3
    simpa [smul_smul, hn_ne] using h4
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂, hc₁, hc₂, hn₁, hn₂, hdvd⟩
    set W := v₁ * (u₁ + u₂ * WAL)
    have hW_bimod : W ∈ bimod i j :=
      ord_mul_bimod_mem hv₁_ord (bimod_add_mem hu₁ (bimod_mul_ord_mem hu₂ (WAL_mem_ord j)))
    obtain ⟨z, hz_hur, hz_eq⟩ := mem_hurwitz_div_of_dvd_primes hn_pos hn_sq
      (bimod_le_hurwitz i j hW_bimod) hdvd
    let b : B2 := -z
    have hb_bimod : b ∈ bimod i j := by
      refine mem_bimod_of_odd_zsmul (m := (n : ℤ)) ⟨n / 2, by omega⟩ (hurwitz.neg_mem hz_hur) ?_
      rw [smul_neg, ← hz_eq]
      simpa using bimod_zsmul_mem (-1) hW_bimod
    have hv₁b : v₁ * b = u₁ + u₂ * WAL := by
      have h1 : (n : ℤ) • (v₁ * b) = (n : ℤ) • (u₁ + u₂ * WAL) := by
        calc (n : ℤ) • (v₁ * b) = v₁ * ((n : ℤ) • (-z)) := (Algebra.mul_smul_comm _ _ _).symm
          _ = v₁ * (-W) := by rw [smul_neg, ← hz_eq]
          _ = -(v₁ * (v₁ * (u₁ + u₂ * WAL))) := by rw [mul_neg]
          _ = -((v₁ * v₁) * (u₁ + u₂ * WAL)) := by rw [mul_assoc]
          _ = -(((-(n : ℤ) : ℤ) : ℚ) • (u₁ + u₂ * WAL)) := by rw [hv₁_sq, ← smul_eq_mul_rat_B2]
          _ = (n : ℤ) • (u₁ + u₂ * WAL) := by
                rw [← Int.cast_smul_eq_zsmul ℚ, ← _root_.neg_smul]; congr 1; push_cast; ring
      have h2 : (n : ℚ) • (v₁ * b) = (n : ℚ) • (u₁ + u₂ * WAL) := by
        simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
      have h3 := congrArg ((n : ℚ)⁻¹ • ·) h2
      simpa [smul_smul, hn_ne] using h3
    have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := (hcomm_sq_iff u₁ q₂).mp hc₁
    have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
      have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb q₂) := (hcomm_sq_iff u₂ (tauEmb q₂)).mp hc₂
      have h2 : sqD (-(n : ℤ)) (tauEmb q₂) * WAL = -WAL * v₂ := sqD_tauEmb_mul_WAL hv₂_re
      calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
        _ = u₂ * (sqD (-(n : ℤ)) (tauEmb q₂) * WAL) := by rw [h1, mul_assoc]
        _ = -(u₂ * WAL) * v₂ := by rw [h2]; simp only [mul_neg, neg_mul, mul_assoc]
    have hbp_eq : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = u₁ := by
      have h2 : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = (2 : ℚ) • u₁ := by
        have hl : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = v₁ * b + b * v₂ := by
          simp only [bPlus, Algebra.mul_smul_comm, mul_add, smul_add, smul_smul,
            mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
          have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
          rw [h1]
          change v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b + b * v₂
          rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
            Algebra.smul_mul_assoc, smul_smul,
            one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
            one_smul]
        have hbv₂ : b * v₂ = u₁ - u₂ * WAL := by
          have h1 : v₁ * (b * v₂) = v₁ * (u₁ - u₂ * WAL) := by
            have hanti : (u₂ * WAL) * v₂ = -(v₁ * (u₂ * WAL)) := by
              rw [hv₁u₂]; simp only [neg_mul, neg_neg]
            calc v₁ * (b * v₂) = (v₁ * b) * v₂ := (mul_assoc _ _ _).symm
              _ = (u₁ + u₂ * WAL) * v₂ := by rw [hv₁b]
              _ = u₁ * v₂ + (u₂ * WAL) * v₂ := add_mul _ _ _
              _ = v₁ * u₁ - v₁ * (u₂ * WAL) := by rw [← hv₁u₁, hanti, sub_eq_add_neg]
              _ = v₁ * (u₁ - u₂ * WAL) := (mul_sub _ _ _).symm
          have h3 := congrArg (v₁ * ·) h1
          rw [← mul_assoc v₁ v₁, ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h3
          have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ)⁻¹ • ·) h3
          simpa [smul_smul, hn_ne] using h4
        rw [hl, hv₁b, hbv₂]; ext <;> simp <;> ring
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
      simpa [smul_smul] using h3
    have hbm_eq : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL = u₂ := by
      have h1 : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = u₂ * WAL := by
        have hsum_v : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = u₁ + u₂ * WAL := by
          rw [← mul_add, bPlus_add_bMinus, hv₁b]
        rw [hbp_eq] at hsum_v
        exact add_left_cancel hsum_v
      rw [h1, mul_assoc, WAL_mul_WinvAL, mul_one]
    have hnbp : nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ) := by
      have h1 := congrArg nrd hbp_eq
      rw [nrd_mul_B2', hv₁_nrd, hn₁] at h1
      field_simp [hn_ne]; linarith
    have hnbm : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) := by
      have h1 := congrArg nrd hbm_eq
      rw [nrd_mul_B2', nrd_mul_B2', hv₁_nrd, nrd_WinvAL, hn₂] at h1
      field_simp [hn_ne] at h1 ⊢; linarith
    have hnb : nrd b = (m : ℚ) := by
      have hadd := nrd_bPlus_add_bMinus hD_neg hq₁.1 hq₂.1 b
      rw [hnbp, hnbm] at hadd
      have hsum_q : (n₁ : ℚ) + 32 * (n₂ : ℚ) = (m : ℚ) * (n : ℚ) := by exact_mod_cast hsum
      have hdiv : (n₁ : ℚ) / (n : ℚ) + 32 * (n₂ : ℚ) / (n : ℚ) = (m : ℚ) := by
        field_simp [hn_ne]; linarith
      linarith
    exact ⟨b, ⟨hb_bimod, hnb, hnbp⟩, Prod.ext hbp_eq hbm_eq⟩

set_option maxHeartbeats 600000 in
private lemma ramified_rep_of_embPos {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime) (h𝔭_norm : Ideal.absNorm 𝔭.1 = p)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))})
    (x : X n) :
    let x' := clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x
    ∃ z ∈ bimod x.out.1 x'.out.1,
      nrd z = (p : ℚ) ∧
      x.out.2.1 * z = z * x'.out.2.1 ∧
      (∀ w, w ∈ J_of_ideal x.out.2.1 x.out.2.2.1 𝔭.1 ↔ ∃ c ∈ hurwitz, w = z * c) ∧
      (∃ t ∈ hurwitz, sqD (-(n : ℤ)) x.out.2.1 = z * t) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hp_odd : Odd (Ideal.absNorm 𝔭.1) := by
    rw [h𝔭_norm]
    have hp2 : p ≠ 2 := by rintro rfl; omega
    exact hp.odd_of_ne_two hp2
  set i := x.out.1
  set q := x.out.2.1
  have hq : q ∈ EmbPos n i := x.out.2.2
  set x' := clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq.1 𝔭 hp_odd
  have hny₀_eq : nrd y₀ = (Ideal.absNorm 𝔭.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq.1 𝔭 hp_odd hJ₀_hur
  have hny₀_p : nrd y₀ = (p : ℚ) := by rw [hny₀_eq, h𝔭_norm]
  have hny₀_pos : 0 < nrd y₀ := by rw [hny₀_p]; exact Nat.cast_pos.mpr hp.pos
  set q' := (nrd y₀)⁻¹ • (star y₀ * q * y₀)
  have hconj_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq (by rw [← hαq]; exact hord₀ αq)
  have hact_eq : Quotient.mk (EmbPosEquiv n) ⟨j₀, q', hconj_mem⟩ = x' := by
    have hx_eq : Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x := Quotient.out_eq x
    rw [show x' = clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x from rfl, ← hx_eq]
    exact (clKAct_eq_of_rep hn_sq hn8 (ClassGroup.mk0 𝔭) hq 𝔭 rfl hp_odd ⟨m₀, hny₀⟩ hJ₀_ord hconj_mem).symm
  have hx'_eq : Quotient.mk (EmbPosEquiv n) ⟨x'.out.1, x'.out.2.1, x'.out.2.2⟩ = x' := Quotient.out_eq x'
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact (hact_eq.trans hx'_eq.symm)
  dsimp only at hj_eq hu₀_conj
  let z : B2 := y₀ * star u₀
  have hz_bimod : z ∈ bimod i x'.out.1 := by
    rw [← hj_eq]; exact bimod_mul_ord_mem hy₀_bimod (star_mem_ord hu₀_ord)
  have hnz : nrd z = (p : ℚ) := by rw [nrd_mul_B2', nrd_star_B2, hny₀_p, hnu₀, mul_one]
  have hqz : q * z = z * x'.out.2.1 := by
    have h1 : star z * q * z = nrd z • x'.out.2.1 := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_pos.ne', one_smul]
      calc star z * q * z = (u₀ * star y₀) * q * (y₀ * star u₀) := by simp [z, star_mul, hsu]
        _ = u₀ * (star y₀ * q * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd z • x'.out.2.1 := by rw [hu₀_conj, hnz, hny₀_p]
    have hz_sz : z * star z = ((nrd z : ℚ) : B2) := mul_star_eq_nrd z
    have h2 := congrArg (z * ·) h1
    rw [← mul_assoc z, ← mul_assoc z, hz_sz, ← smul_eq_mul_rat_B2,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd z)⁻¹ • ·) h2
    simpa [smul_smul, show nrd z ≠ 0 by rw [hnz]; exact Nat.cast_ne_zero.mpr hp.ne_zero, mul_assoc] using h3
  have hJ_hur : ∀ w, w ∈ J_of_ideal q hq.1 𝔭.1 ↔ ∃ c ∈ hurwitz, w = z * c := by
    intro w
    rw [hJ₀_hur w]
    have hu₀_hur : u₀ ∈ hurwitz := ord_le_hurwitz j₀ hu₀_ord
    have hsu : star u₀ * u₀ = 1 := by rw [star_mul_self_eq_nrd, hnu₀]; simp
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨u₀ * c, hurwitz.mul_mem hu₀_hur hc, by
        calc y₀ * c = y₀ * ((star u₀ * u₀) * c) := by rw [hsu, one_mul]
          _ = z * (u₀ * c) := by simp only [z, mul_assoc]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, hurwitz.mul_mem (star_mem_hurwitz hu₀_hur) hc, by simp only [z, mul_assoc]⟩
  have hv_mem : ∃ t ∈ hurwitz, sqD (-(n : ℤ)) q = z * t := by
    rw [← hJ_hur]
    have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
      rw [isIntegral_quadratic_iff hn_sq hn8]
      refine ⟨-1, 2, ?_⟩
      have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
        rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
        dsimp only [K]
        ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
      rw [h1w]
      ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
        ] <;> norm_num
    let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
    have hω_mem : ωK ∈ 𝔭.1 := by
      have hω_sq : ωK * ωK = -(n : 𝓞 K) := by
        apply Subtype.ext; change (QuadraticAlgebra.omega : K) * QuadraticAlgebra.omega = -(n : K)
        dsimp only [K]
        ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
        have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      have hsq_mem : ωK * ωK ∈ 𝔭.1 := by
        rw [hω_sq]
        obtain ⟨k, hk⟩ := hpn
        have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by
          have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
          rw [hnk]; ring
        rw [this]; exact 𝔭.1.mul_mem_right _ hp_mem
      rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
    have hφω : embNeg n q (sqD_sq hq.1) (ωK : K) = sqD (-(n : ℤ)) q := by
      change ((((QuadraticAlgebra.omega : K).re : ℚ) : B2) +
        (QuadraticAlgebra.omega : K).im • sqD (-(n : ℤ)) q) = _
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    rw [← hφω]
    exact (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq.1 𝔭 ωK).mpr hω_mem
  exact ⟨z, hz_bimod, hnz, hqz, hJ_hur, hv_mem⟩

set_option maxHeartbeats 1200000 in
open Classical in
private lemma interior_sum_eq_classPairs {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (x₀ : X n) {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁)) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    let n₂ := (m * n - n₁) / 32
    let T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
    (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          if IsSquare (C₁ * C₂ * C_W⁻¹) then
            (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)
          else 0 := by
  classical
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  set n₂ := (m * n - n₁) / 32
  set T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
  set S_notT := primeDiscrsOf hD_fund \ T
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  have hn_pos : 0 < n := by omega
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hn₁_pos : 0 < n₁ := by omega
  have hsum : n₁ + 32 * n₂ = m * n := by
    have hmul : 32 * n₂ = m * n - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0; push Not at h0; have : n₂ = 0 := by omega
    rw [this, mul_zero, add_zero] at hsum; omega
  let eX := clK_equiv_X hn_sq hn8 x₀
  set wK : ℕ := Nat.card (𝓞 K)ˣ
  have hwK_pos : 0 < wK := by rw [show wK = if n = 3 then 6 else 2 from card_units_OK hn_sq hn8]; split_ifs <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- Reindex `(x₁, x₂)` by `(A, B) ∈ Cl(K) × Cl(K)` and group by `(C₁, C₂) = (B * A⁻¹, B⁻¹ * C_W * A⁻¹)`!
  have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ p ∈ (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
            (fun p ↦ p.2 * p.1⁻¹ = C₁ ∧ p.2⁻¹ * C_W * p.1⁻¹ = C₂),
          ({b ∈ bimod (eX p.1).out.1 (eX p.2).out.1 |
            nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) (eX p.1).out.2.1 (eX p.2).out.2.1 b) =
              (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
    rw [← Equiv.sum_comp eX]
    simp_rw [← Equiv.sum_comp eX]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦ (p.2 * p.1⁻¹, p.2⁻¹ * C_W * p.1⁻¹))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1
  dsimp only
  rw [hreindex, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set Fiber := (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
    (fun p ↦ p.2 * p.1⁻¹ = C₁ ∧ p.2⁻¹ * C_W * p.1⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W⁻¹)
  · rw [ite_eq_left hsq]
    obtain ⟨r, hr⟩ := hsq
    let A₀ : ClassGroup (𝓞 K) := r⁻¹
    let B₀ : ClassGroup (𝓞 K) := C₁ * r⁻¹
    have hB₀A₀ : B₀ * A₀⁻¹ = C₁ := by simp [A₀, B₀]
    have hB₀CW : B₀⁻¹ * C_W * A₀⁻¹ = C₂ := by
      have h1 : r * r = C₁ * C₂ * C_W⁻¹ := hr.symm
      calc B₀⁻¹ * C_W * A₀⁻¹ = C₁⁻¹ * (r * r) * C_W := by
            simp only [A₀, B₀, mul_inv_rev, inv_inv, mul_assoc, mul_comm]
        _ = C₁⁻¹ * (C₁ * C₂ * C_W⁻¹) * C_W := by rw [h1]
        _ = C₂ := by
            simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    set G2 := (Finset.univ : Finset (ClassGroup (𝓞 K))).filter (fun g ↦ g * g = 1)
    have hFiber_eq : Fiber = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [Fiber, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, ?_⟩
        · have hB : B = C₁ * A := by rw [← h1]; simp only [mul_assoc, inv_mul_cancel, mul_one]
          have hA2 : A * A = A₀ * A₀ := by
            have h3 : B⁻¹ * C_W * A⁻¹ = B₀⁻¹ * C_W * A₀⁻¹ := h2.trans hB₀CW.symm
            rw [hB] at h3
            have hB0 : B₀ = C₁ * A₀ := by rw [← hB₀A₀]; simp only [mul_assoc, inv_mul_cancel, mul_one]
            rw [hB0] at h3
            have h4 : (A * A)⁻¹ = (A₀ * A₀)⁻¹ := by
              calc (A * A)⁻¹ = C₁ * C_W⁻¹ * ((C₁ * A)⁻¹ * C_W * A⁻¹) := by
                    simp [mul_assoc, mul_left_comm, mul_comm]
                _ = C₁ * C_W⁻¹ * ((C₁ * A₀)⁻¹ * C_W * A₀⁻¹) := by rw [h3]
                _ = (A₀ * A₀)⁻¹ := by
                    simp [mul_assoc, mul_left_comm, mul_comm]
            exact inv_injective h4
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by
                simp [mul_assoc, mul_left_comm, mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · ext
          · simp [mul_assoc]
          · dsimp only
            calc A * A₀⁻¹ * B₀ = A * (B₀ * A₀⁻¹) := by simp [mul_left_comm, mul_comm]
              _ = A * C₁ := by rw [hB₀A₀]
              _ = B := by rw [← h1]; simp 
      · rintro ⟨g, hg, hAB⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAB
        constructor
        · calc g * B₀ * (g * A₀)⁻¹ = (g * B₀) * (g⁻¹ * A₀⁻¹) := by rw [mul_inv_rev, mul_comm A₀⁻¹]
            _ = (g * g⁻¹) * (B₀ * A₀⁻¹) := mul_mul_mul_comm g B₀ g⁻¹ A₀⁻¹
            _ = C₁ := by rw [mul_inv_cancel, one_mul, hB₀A₀]
        · calc (g * B₀)⁻¹ * C_W * (g * A₀)⁻¹ = (g * g)⁻¹ * (B₀⁻¹ * C_W * A₀⁻¹) := by
                simp [mul_assoc, mul_left_comm, mul_comm]
            _ = 1⁻¹ * C₂ := by rw [hg, hB₀CW]
            _ = C₂ := by simp
    have hinj_G2 : Set.InjOn (fun g : ClassGroup (𝓞 K) ↦ (g * A₀, g * B₀)) (G2 : Set (ClassGroup (𝓞 K))) := by
      intro g₁ _ g₂ _ h
      exact mul_right_cancel (Prod.mk.inj h).1
    rw [hFiber_eq, Finset.sum_image hinj_G2]
    -- Rewrite each fiber term using `gluing_ncard_eq`!
    let Uset : ClassGroup (𝓞 K) → Set (B2 × B2) := fun g ↦
      let x₁ := eX (g * A₀)
      let x₂ := eX (g * B₀)
      {p : B2 × B2 | p.1 ∈ bimod x₁.out.1 x₂.out.1 ∧ p.2 ∈ bimod x₁.out.1 x₂.out.1 ∧
        x₁.out.2.1 * p.1 = p.1 * x₂.out.2.1 ∧ x₁.out.2.1 * p.2 = p.2 * tauEmb x₂.out.2.1 ∧
        nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ)}
    let GlueSet : ClassGroup (𝓞 K) → Set (B2 × B2) := fun g ↦
      let x₁ := eX (g * A₀)
      {p ∈ Uset g | ∀ pr : ℕ, pr.Prime → pr ∣ n →
        ∃ z ∈ hurwitz, sqD (-(n : ℤ)) x₁.out.2.1 * (p.1 + p.2 * WAL) = (pr : ℤ) • z}
    have hglue_rw : ∀ g ∈ G2,
        ({b ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) (eX (g * A₀)).out.2.1 (eX (g * B₀)).out.2.1 b) =
            (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
        ((GlueSet g).ncard : ℂ) := by
      intro g _
      have hnat := gluing_ncard_eq hn_sq hn8 (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2 hsum
      have hset_eq : {p : B2 × B2 | p.1 ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 ∧
          p.2 ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 ∧
          (eX (g * A₀)).out.2.1 * p.1 = p.1 * (eX (g * B₀)).out.2.1 ∧
          (eX (g * A₀)).out.2.1 * p.2 = p.2 * tauEmb (eX (g * B₀)).out.2.1 ∧
          nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ) ∧
          ∀ pr : ℕ, pr.Prime → pr ∣ n →
            ∃ z ∈ hurwitz, sqD (-(n : ℤ)) (eX (g * A₀)).out.2.1 * (p.1 + p.2 * WAL) = (pr : ℤ) • z} =
          GlueSet g := by
        ext ⟨u₁, u₂⟩; simp [GlueSet, Uset]; tauto
      rw [hset_eq] at hnat
      exact_mod_cast hnat
    rw [Finset.sum_congr rfl hglue_rw]
    -- Show `Uset g` is finite and has cardinality `wK^2 * c(C₁, n₁) * c(C₂, n₂)`!
    have hU_card : ∀ g ∈ G2, (Uset g).Finite ∧
        (Uset g).ncard = wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂ := by
      intro g hg
      set x₁ := eX (g * A₀)
      set x₂ := eX (g * B₀)
      have hU_prod : Uset g =
          {u₁ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₁ = (n₁ : ℚ) ∧ x₁.out.2.1 * u₁ = u₁ * x₂.out.2.1} ×ˢ
          {u₂ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₂ = (n₂ : ℚ) ∧ x₁.out.2.1 * u₂ = u₂ * tauEmb x₂.out.2.1} := by
        ext ⟨u₁, u₂⟩; simp [Uset]; tauto
      have hfin1 : {u₁ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₁ = (n₁ : ℚ) ∧ x₁.out.2.1 * u₁ = u₁ * x₂.out.2.1}.Finite :=
        (bimod_shell_finite x₁.out.1 x₂.out.1 n₁).subset fun u hu ↦ ⟨hu.1, hu.2.1⟩
      have hfin2 : {u₂ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₂ = (n₂ : ℚ) ∧ x₁.out.2.1 * u₂ = u₂ * tauEmb x₂.out.2.1}.Finite :=
        (bimod_shell_finite x₁.out.1 x₂.out.1 n₂).subset fun u hu ↦ ⟨hu.1, hu.2.1⟩
      refine ⟨hU_prod ▸ hfin1.prod hfin2, ?_⟩
      rw [hU_prod, Set.ncard_prod]
      have hact1 : clKAct hn_sq hn8 C₁ x₁ = x₂ := by
        show clKAct hn_sq hn8 C₁ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g * B₀) x₀
        rw [← clKAct_mul, ← hB₀A₀]; congr 1
        simp [mul_assoc, mul_left_comm, mul_comm]
      have hact2 : clKAct hn_sq hn8 C₂ x₁ = tauX n x₂ := by
        show clKAct hn_sq hn8 C₂ (clKAct hn_sq hn8 (g * A₀) x₀) = tauX n (clKAct hn_sq hn8 (g * B₀) x₀)
        rw [← clKAct_mul, tauX_clKAct]
        have htau0 : tauX n x₀ = clKAct hn_sq hn8 C_W x₀ := (clK_equiv_X hn_sq hn8 x₀).apply_symm_apply _ |>.symm
        rw [htau0, ← clKAct_mul]
        congr 1
        have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
        have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_left hg2).symm
        calc C₂ * (g * A₀) = (B₀⁻¹ * C_W * A₀⁻¹) * (g * A₀) := by rw [← hB₀CW]
          _ = (g * B₀⁻¹ * C_W) * (A₀⁻¹ * A₀) := by ac_rfl
          _ = (g * B₀)⁻¹ * C_W := by rw [inv_mul_cancel, mul_one, mul_inv_rev g B₀, hg_inv]; ac_rfl
      have hx1_out : Quotient.mk (EmbPosEquiv n) x₁.out = x₁ := Quotient.out_eq x₁
      have hx2_out : Quotient.mk (EmbPosEquiv n) x₂.out = x₂ := Quotient.out_eq x₂
      have hc1 := card_intertwining_eq hn_sq hn8 x₁.out.2.2 x₂.out.2.2 C₁
        (by rwa [hx1_out, hx2_out]) hn₁_pos
      have htau_q : Quotient.mk (EmbPosEquiv n) ⟨x₂.out.1, tauEmb x₂.out.2.1, tauEmb_mem_EmbPos x₂.out.2.2⟩ =
          tauX n x₂ := by
        conv_rhs => rw [← hx2_out]
        rfl
      have hc2 := card_intertwining_eq hn_sq hn8 x₁.out.2.2 (tauEmb_mem_EmbPos x₂.out.2.2) C₂
        (by rw [hx1_out, htau_q]; exact hact2) hn₂_pos
      rw [hc1, hc2]; ring
    -- Build the finite total type `All := Σ g : ↥G2, ↥(Uset g.1)` and the sign pattern `sig : All → (↥S_notT → Bool)`!
    let All := Σ g : ↥G2, ↥(Uset g.1)
    have : ∀ g : ↥G2, Finite ↥(Uset g.1) := fun g ↦ (hU_card g.1 g.2).1.to_subtype
    have : Finite All := inferInstance
    let : Fintype All := Fintype.ofFinite All
    -- For each `P ∈ S_notT`, extract the unique sign `ε ∈ Bool` from `interior_gluing_p_not_dvd_n1`!
    have hsig_uniq : ∀ (a : All) (P : ↥S_notT),
        ∃! ε : Bool, ∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if ε then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P, hP_sdiff⟩
      have hP : P ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP_sdiff).1
      have hP_notT : P ∉ T := (Finset.mem_sdiff.mp hP_sdiff).2
      obtain ⟨hp_prime, _, _, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
      have hp_ndvd : ¬ primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
      exact interior_gluing_p_not_dvd_n1 hn_sq hn8 (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2
        hp_prime hp_dvd_n hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hsum hp_ndvd
    let sig : All → (↥S_notT → Bool) := fun a P ↦ (hsig_uniq a P).choose
    have hsig_spec : ∀ (a : All) (P : ↥S_notT),
        ∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if sig a P then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z :=
      fun a P ↦ (hsig_uniq a P).choose_spec.1
    have hsig_eq : ∀ (a : All) (P : ↥S_notT) (ε : Bool),
        (∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if ε then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z) →
        sig a P = ε :=
      fun a P ε hε ↦ ((hsig_uniq a P).choose_spec.2 ε hε).symm
    -- Show `∑ g ∈ G2, (GlueSet g).ncard = #{a : All | sig a = fun _ ↦ true}`!
    have hglue_iff : ∀ a : All, a.2.1 ∈ GlueSet a.1.1 ↔ sig a = fun _ ↦ true := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩
      constructor
      · intro hgl
        funext ⟨P, hP_sdiff⟩
        have hP : P ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP_sdiff).1
        obtain ⟨hp_prime, _, _, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
        refine hsig_eq _ _ true ?_
        simpa using hgl.2 (primeOfPrimeDiscr P) hp_prime hp_dvd_n
      · intro htrue
        refine ⟨hu, fun pr hpr hprn ↦ ?_⟩
        by_cases hpr1 : pr ∣ n₁
        · -- `pr ∣ n₁` ⇒ `pr ∣ n₂` as well, so `interior_gluing_p_dvd_n1` handles both terms!
          have hpr2 : pr ∣ n₂ := by
            have h1 : pr ∣ 32 * n₂ := by
              have hmn : pr ∣ m * n := dvd_mul_of_dvd_right hprn m
              rw [← hsum] at hmn
              exact (Nat.dvd_add_right hpr1).mp hmn
            have hpr_odd : pr ≠ 2 := by rintro rfl; omega
            have hcop32 : Nat.Coprime pr 32 :=
              Nat.Coprime.pow_right 5 ((Nat.coprime_primes hpr Nat.prime_two).mpr hpr_odd)
            exact hcop32.dvd_of_dvd_mul_left h1
          obtain ⟨z₁, hz₁_hur, hz₁_eq⟩ := interior_gluing_p_dvd_n1 hn_sq hn8
            (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2 hpr hprn hu.1 hu.2.2.1 hu.2.2.2.2.1 hpr1
          obtain ⟨z₂, hz₂_hur, hz₂_eq⟩ := interior_gluing_p_dvd_n1 hn_sq hn8
            (eX (g * A₀)).out.2.2 (tauEmb_mem_EmbPos (eX (g * B₀)).out.2.2) hpr hprn
            hu.2.1 hu.2.2.2.1 hu.2.2.2.2.2 hpr2
          refine ⟨z₁ + z₂ * WAL,
            hurwitz.add_mem hz₁_hur (hurwitz.mul_mem hz₂_hur (ord_le_hurwitz 0 (WAL_mem_ord 0))), ?_⟩
          rw [mul_add, ← mul_assoc, hz₁_eq, hz₂_eq, Algebra.smul_mul_assoc, smul_add]
        · -- `¬ pr ∣ n₁`: find `P ∈ S_notT` with `primeOfPrimeDiscr P = pr`!
          have hP_ex : ∃ P ∈ primeDiscrsOf hD_fund, primeOfPrimeDiscr P = pr := by
            have hpr_dvd_D : (pr : ℤ) ∣ ∏ P ∈ primeDiscrsOf hD_fund, P := by
              rw [primeDiscrsOf_prod hD_fund]; exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hprn)
            have hpr_z : Prime (pr : ℤ) := Nat.prime_iff_prime_int.mp hpr
            have hfin_dvd : ∀ s : Finset ℤ, (pr : ℤ) ∣ ∏ P ∈ s, P → ∃ P ∈ s, (pr : ℤ) ∣ P := by
              intro s
              induction s using Finset.induction with
              | empty =>
                intro h; simp at h
                exact absurd (Int.natCast_dvd_natCast.mp h) hpr.not_dvd_one
              | @insert a s ha ih =>
                intro h; rw [Finset.prod_insert ha] at h
                rcases hpr_z.dvd_or_dvd h with h1 | h2
                · exact ⟨a, Finset.mem_insert_self a s, h1⟩
                · obtain ⟨P, hP, hprP⟩ := ih h2; exact ⟨P, Finset.mem_insert_of_mem hP, hprP⟩
            obtain ⟨P, hP, hprP⟩ := hfin_dvd _ hpr_dvd_D
            obtain ⟨hq_prime, _, hP_natAbs, _⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
            have hdvd_nat : pr ∣ primeOfPrimeDiscr P := by
              rw [← hP_natAbs]; exact Int.natCast_dvd.mp hprP
            have heq : pr = primeOfPrimeDiscr P := (Nat.dvd_prime hq_prime).mp hdvd_nat |>.resolve_left hpr.ne_one
            exact ⟨P, hP, heq.symm⟩
          obtain ⟨P, hP, hP_eq⟩ := hP_ex
          have hP_sdiff : P ∈ S_notT := Finset.mem_sdiff.mpr ⟨hP, fun hT ↦ hpr1 (hP_eq ▸ (Finset.mem_filter.mp hT).2)⟩
          have hspec := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨P, hP_sdiff⟩
          have hval : sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨P, hP_sdiff⟩ = true := congrFun htrue ⟨P, hP_sdiff⟩
          rw [hval, hP_eq] at hspec
          simpa using hspec
    have hsum_glue_eq : ∑ g ∈ G2, (GlueSet g).ncard =
        (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have h1 : ∀ g : ↥G2, (GlueSet g.1).ncard =
          (Finset.univ.filter (fun a : All ↦ a.1 = g ∧ sig a = fun _ ↦ true)).card := by
        intro g
        have hfin_gl : (GlueSet g.1).Finite := (hU_card g.1 g.2).1.subset fun _ h ↦ h.1
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr
          (fun p hp ↦ (⟨g, ⟨p, hp.1⟩⟩ : All))
          (fun p hp ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hglue_iff ⟨g, ⟨p, hp.1⟩⟩).mp hp)
          (fun p₁ p₂ _ _ h ↦ by cases h; rfl)
          (fun a ha ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases a with ⟨g', ⟨p, hp⟩⟩
            dsimp only at ha
            obtain ⟨hg_eq, hsig⟩ := ha
            subst hg_eq
            exact ⟨p, (hglue_iff ⟨g', ⟨p, hp⟩⟩).mpr hsig, rfl⟩)
      rw [← Finset.sum_coe_sort G2]
      simp_rw [h1]
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hne ((Finset.mem_filter.mp ha₁).2.1.symm.trans (Finset.mem_filter.mp ha₂).2.1)
    -- Construct the sign-flip injection `T_{P₀}` for each `P₀ ∈ S_notT`!
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP₀_sdiff).1
      obtain ⟨hp₀_prime, hp₀_odd, _, hp₀_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP₀
      set p₀ := primeOfPrimeDiscr P₀
      have hp₀_ne0 : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀_prime.ne_zero
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, _, _, _, _⟩ :=
        ramifiedPrimeOfDvd hn_sq hn8 hp₀_prime hp₀_dvd_n
      have h𝔭₀_ne : 𝔭₀.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭₀.2
      have hstar_𝔭₀ : starIdeal hn_sq hn8 𝔭₀.1 = 𝔭₀.1 := by
        have hst : 𝔭₀.1 * starIdeal hn_sq hn8 𝔭₀.1 = 𝔭₀.1 * 𝔭₀.1 := by
          rw [mul_starIdeal_prime hn_sq hn8 h𝔭₀_ne h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq]
        exact mul_left_cancel₀ h𝔭₀_ne hst
      let g₀ : ClassGroup (𝓞 K) := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p₀ : 𝓞 K), h𝔭₀_sq⟩
      -- Choose `z_of x` representing `𝔭₀` at every `x : X n`!
      have hz_ex : ∀ x : X n,
          let x' := clKAct hn_sq hn8 g₀ x
          ∃ z ∈ bimod x.out.1 x'.out.1,
            nrd z = (p₀ : ℚ) ∧
            x.out.2.1 * z = z * x'.out.2.1 ∧
            (∀ w, w ∈ J_of_ideal x.out.2.1 x.out.2.2.1 𝔭₀.1 ↔ ∃ c ∈ hurwitz, w = z * c) ∧
            (∃ t ∈ hurwitz, sqD (-(n : ℤ)) x.out.2.1 = z * t) :=
        fun x ↦ ramified_rep_of_embPos hn_sq hn8 hp₀_prime hp₀_dvd_n 𝔭₀ h𝔭₀_prime h𝔭₀_norm h𝔭₀_sq x
      choose z_of hz_bimod hz_nrd hz_comm hz_J hz_t using hz_ex
      -- Define `T_map : All → All`!
      have hT_ex : ∀ a : All,
          let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
          let z₁ := z_of (eX (a.1.1 * A₀))
          let z₂ := z_of (eX (a.1.1 * B₀))
          let u₁' := (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.1 * z₂)
          let u₂' := (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.2 * conjW0 z₂)
          (u₁', u₂') ∈ Uset g'.1 := by
        intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        dsimp only
        set x₁ := eX (g * A₀)
        set x₂ := eX (g * B₀)
        set z₁ := z_of x₁
        set z₂ := z_of x₂
        have hx₁' : clKAct hn_sq hn8 g₀ x₁ = eX (g₀ * g * A₀) := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g₀ * g * A₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hx₂' : clKAct hn_sq hn8 g₀ x₂ = eX (g₀ * g * B₀) := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * B₀) x₀) = clKAct hn_sq hn8 (g₀ * g * B₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hz₁_b : z₁ ∈ bimod x₁.out.1 (eX (g₀ * g * A₀)).out.1 := hx₁' ▸ hz_bimod x₁
        have hz₂_b : z₂ ∈ bimod x₂.out.1 (eX (g₀ * g * B₀)).out.1 := hx₂' ▸ hz_bimod x₂
        have hz₁_c : x₁.out.2.1 * z₁ = z₁ * (eX (g₀ * g * A₀)).out.2.1 := hx₁' ▸ hz_comm x₁
        have hz₂_c : x₂.out.2.1 * z₂ = z₂ * (eX (g₀ * g * B₀)).out.2.1 := hx₂' ▸ hz_comm x₂
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd x₁
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd x₂
        have hu₁_ne0 : u₁ ≠ 0 := by
          intro h0; rw [h0] at hn₁'; simp [nrd] at hn₁'
          exact hn₁_pos.ne' (by exact_mod_cast hn₁'.symm)
        have hu₂_ne0 : u₂ ≠ 0 := by
          intro h0; rw [h0] at hn₂'; simp [nrd] at hn₂'
          exact hn₂_pos.ne' (by exact_mod_cast hn₂'.symm)
        -- Show `u₁ * z₂ ∈ J_of_ideal q₁ 𝔭₀` ⇒ `u₁' ∈ hurwitz` ⇒ `u₁' ∈ bimod`!
        have hu₁'_hur : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) ∈ hurwitz := by
          have hz₂_J : z₂ ∈ J_of_ideal x₂.out.2.1 x₂.out.2.2.1 𝔭₀.1 :=
            (hz_J x₂ z₂).mpr ⟨1, hurwitz.one_mem, (mul_one z₂).symm⟩
          obtain ⟨S, hS_mem, hz₂_sum⟩ := hz₂_J
          have hu₁_J : u₁ * z₂ ∈ J_of_ideal x₁.out.2.1 x₁.out.2.2.1 𝔭₀.1 := by
            have hmul_left_inj : ∀ a b : B2, u₁ * a = u₁ * b → a = b := by
              intro a b hab
              have h1 := congrArg (star u₁ * ·) hab
              rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hn₁', ← smul_eq_mul_rat_B2,
                ← smul_eq_mul_rat_B2] at h1
              have h2 := congrArg ((n₁ : ℚ)⁻¹ • ·) h1
              simpa [smul_smul, (Nat.cast_ne_zero.mpr hn₁_pos.ne' : (n₁ : ℚ) ≠ 0)] using h2
            refine ⟨S.image (fun p ↦ (p.1, u₁ * p.2)), ?_, ?_⟩
            · intro p hp
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              exact ⟨(hS_mem q hq).1, hurwitz.mul_mem (bimod_le_hurwitz _ _ hu₁) (hS_mem q hq).2⟩
            · rw [Finset.sum_image (fun a _ b _ h ↦ Prod.ext (Prod.mk.inj h).1 (hmul_left_inj _ _ (Prod.mk.inj h).2))]
              rw [hz₂_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              -- `u₁ * embNeg q₂ p.1 = embNeg q₁ p.1 * u₁`
              have hv_comm : sqD (-(n : ℤ)) x₁.out.2.1 * u₁ = u₁ * sqD (-(n : ℤ)) x₂.out.2.1 := by
                simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
                  ext <;> simp <;> ring
                rw [hc]
              change u₁ * ((((p.1 : K).re : ℚ) : B2) + (p.1 : K).im • sqD (-(n : ℤ)) x₂.out.2.1) =
                ((((p.1 : K).re : ℚ) : B2) + (p.1 : K).im • sqD (-(n : ℤ)) x₁.out.2.1) * u₁
              rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv_comm]
              congr 1; ext <;> simp <;> ring
          obtain ⟨w, hw_hur, hw_eq⟩ := (hz_J x₁ (u₁ * z₂)).mp hu₁_J
          have heq : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) = w := by
            rw [mul_assoc, hw_eq, ← mul_assoc, star_mul_self_eq_nrd, hnz₁, ← smul_eq_mul_rat_B2,
              smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          rw [heq]; exact hw_hur
        have hu₁'_bimod : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) ∈
            bimod (eX (g₀ * g * A₀)).out.1 (eX (g₀ * g * B₀)).out.1 := by
          refine mem_bimod_of_odd_zsmul (m := (p₀ : ℤ)) (by exact_mod_cast hp₀_odd) hu₁'_hur ?_
          have h1 : (p₀ : ℤ) • ((p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂)) = star z₁ * u₁ * z₂ := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul]
          rw [h1]
          exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hz₁_b) hu₁) hz₂_b
        -- Show `u₂ * conjW0 z₂ ∈ J_of_ideal q₁ 𝔭₀` ⇒ `u₂' ∈ hurwitz` ⇒ `u₂' ∈ bimod`!
        have hu₂'_hur : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) ∈ hurwitz := by
          have hz₂_J : z₂ ∈ J_of_ideal x₂.out.2.1 x₂.out.2.2.1 𝔭₀.1 :=
            (hz_J x₂ z₂).mpr ⟨1, hurwitz.one_mem, (mul_one z₂).symm⟩
          obtain ⟨S, hS_mem, hz₂_sum⟩ := hz₂_J
          have hu₂_J : u₂ * conjW0 z₂ ∈ J_of_ideal x₁.out.2.1 x₁.out.2.2.1 𝔭₀.1 := by
            have hmul_left_inj : ∀ a b : B2, u₂ * conjW0 a = u₂ * conjW0 b → a = b := by
              intro a b hab
              have h1 := congrArg (star u₂ * ·) hab
              rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hn₂', ← smul_eq_mul_rat_B2,
                ← smul_eq_mul_rat_B2] at h1
              have h2 := congrArg ((n₂ : ℚ)⁻¹ • ·) h1
              simp only [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn₂_pos.ne' : (n₂ : ℚ) ≠ 0),
                one_smul] at h2
              have h3 := congrArg conjW0 h2
              simpa [conjW0_invol] using h3
            refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, u₂ * conjW0 p.2)), ?_, ?_⟩
            · intro p hp
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              refine ⟨?_, hurwitz.mul_mem (bimod_le_hurwitz _ _ hu₂) (conjW0_mem_hurwitz (hS_mem q hq).2)⟩
              have hmem : starOK hn_sq hn8 q.1 ∈ starIdeal hn_sq hn8 𝔭₀.1 := by
                rw [mem_starIdeal_iff]
                have hst2 : starOK hn_sq hn8 (starOK hn_sq hn8 q.1) = q.1 := Subtype.ext (star_star (q.1 : K))
                rw [hst2]; exact (hS_mem q hq).1
              rwa [hstar_𝔭₀] at hmem
            · rw [Finset.sum_image (fun a _ b _ h ↦ Prod.ext
                ((starOK hn_sq hn8).injective (Prod.mk.inj h).1) (hmul_left_inj _ _ (Prod.mk.inj h).2))]
              have hconj_sum : conjW0 z₂ = ∑ p ∈ S, conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1) * conjW0 p.2 := by
                rw [hz₂_sum]
                have hadd : ∀ s : Finset (𝓞 K × B2),
                    conjW0 (∑ p ∈ s, embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1 * p.2) =
                      ∑ p ∈ s, conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1) * conjW0 p.2 := by
                  intro s
                  induction s using Finset.induction with
                  | empty => simp [conjW0_eq]
                  | @insert a s ha ih =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjW0_add, conjW0_mul, ih]
                exact hadd S
              rw [hconj_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              -- `u₂ * conjW0 (embNeg q₂ p.1) = embNeg q₁ (starOK p.1) * u₂`
              have hemb_tau : conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) (p.1 : K)) =
                  embNeg n (tauEmb x₂.out.2.1) (sqD_sq (tauEmb_mem_EmbPos x₂.out.2.2).1) ((starOK hn_sq hn8 p.1 : 𝓞 K) : K) := by
                have h1 := embNeg_tauEmb hn_pos x₂.out.2.2 ((starOK hn_sq hn8 p.1 : 𝓞 K) : K)
                have h2 : star (((starOK hn_sq hn8 p.1 : 𝓞 K) : K)) = (p.1 : K) := by
                  change star (star (p.1 : K)) = (p.1 : K); exact star_star _
                rw [h2] at h1
                exact h1.symm
              rw [hemb_tau]
              have hv_comm : sqD (-(n : ℤ)) x₁.out.2.1 * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) := by
                simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
                  ext <;> simp <;> ring
                rw [hc]
              change u₂ * (((((starOK hn_sq hn8 p.1 : 𝓞 K) : K).re : ℚ) : B2) +
                ((starOK hn_sq hn8 p.1 : 𝓞 K) : K).im • sqD (-(n : ℤ)) (tauEmb x₂.out.2.1)) =
                (((((starOK hn_sq hn8 p.1 : 𝓞 K) : K).re : ℚ) : B2) +
                ((starOK hn_sq hn8 p.1 : 𝓞 K) : K).im • sqD (-(n : ℤ)) x₁.out.2.1) * u₂
              rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv_comm]
              congr 1; ext <;> simp <;> ring
          obtain ⟨w, hw_hur, hw_eq⟩ := (hz_J x₁ (u₂ * conjW0 z₂)).mp hu₂_J
          have heq : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) = w := by
            rw [mul_assoc, hw_eq, ← mul_assoc, star_mul_self_eq_nrd, hnz₁, ← smul_eq_mul_rat_B2,
              smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          rw [heq]; exact hw_hur
        have hu₂'_bimod : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) ∈
            bimod (eX (g₀ * g * A₀)).out.1 (eX (g₀ * g * B₀)).out.1 := by
          refine mem_bimod_of_odd_zsmul (m := (p₀ : ℤ)) (by exact_mod_cast hp₀_odd) hu₂'_hur ?_
          have h1 : (p₀ : ℤ) • ((p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂)) = star z₁ * u₂ * conjW0 z₂ := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul]
          rw [h1]
          exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hz₁_b) hu₂) (conjW0_mem_bimod hz₂_b)
        -- Check intertwining and norms of `u₁', u₂'`!
        have hq₁'_sz₁ : (eX (g₀ * g * A₀)).out.2.1 * star z₁ = star z₁ * x₁.out.2.1 := by
          have h1 := congrArg star hz₁_c
          simp only [star_mul] at h1
          have htr₁ : x₁.out.2.1 + star x₁.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg x₁.out.2.2.1; simp [sqD] at this; ext <;> simp; linarith
          have htr₂ : (eX (g₀ * g * A₀)).out.2.1 + star (eX (g₀ * g * A₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg (eX (g₀ * g * A₀)).out.2.2.1; simp [sqD] at this; ext <;> simp; push_cast; linarith
          have hsq₁ : star x₁.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - x₁.out.2.1 := eq_sub_of_add_eq' htr₁
          have hsq₂ : star (eX (g₀ * g * A₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - (eX (g₀ * g * A₀)).out.2.1 := eq_sub_of_add_eq' htr₂
          rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
          have hcc : star z₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star z₁ := by
            ext <;> simp <;> ring
          rw [hcc] at h1
          have := congrArg (fun w ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star z₁ - w) h1
          simpa using this.symm
        have htau_cz₂ : tauEmb x₂.out.2.1 * conjW0 z₂ = conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 := by
          have h1 := congrArg (fun w ↦ conjW0 (star w)) hz₂_c
          simp only [star_mul, conjW0_mul] at h1
          have htr₁ : x₂.out.2.1 + star x₂.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg x₂.out.2.2.1; simp [sqD] at this; ext <;> simp; linarith
          have htr₂ : (eX (g₀ * g * B₀)).out.2.1 + star (eX (g₀ * g * B₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg (eX (g₀ * g * B₀)).out.2.2.1; simp [sqD] at this; ext <;> simp; push_cast; linarith
          have h2 : tauEmb x₂.out.2.1 * conjW0 z₂ = conjW0 (star x₂.out.2.1 * z₂) := by
            rw [tauEmb, conjW0_mul]
          have h3 : conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 = conjW0 (z₂ * star (eX (g₀ * g * B₀)).out.2.1) := by
            rw [tauEmb, conjW0_mul]
          rw [h2, h3]
          congr 1
          have hsq₁ : star x₂.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - x₂.out.2.1 := eq_sub_of_add_eq' htr₁
          have hsq₂ : star (eX (g₀ * g * B₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - (eX (g₀ * g * B₀)).out.2.1 := eq_sub_of_add_eq' htr₂
          rw [hsq₁, hsq₂, sub_mul, mul_sub, hz₂_c]
          have hcc : z₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₂ := by
            ext <;> simp <;> ring
          rw [hcc]
        refine ⟨hu₁'_bimod, hu₂'_bimod, ?_, ?_, ?_, ?_⟩
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          congr 1
          calc (eX (g₀ * g * A₀)).out.2.1 * (star z₁ * u₁ * z₂)
              = ((eX (g₀ * g * A₀)).out.2.1 * star z₁) * u₁ * z₂ := by simp only [mul_assoc]
            _ = (star z₁ * x₁.out.2.1) * u₁ * z₂ := by rw [hq₁'_sz₁]
            _ = star z₁ * (x₁.out.2.1 * u₁) * z₂ := by simp only [mul_assoc]
            _ = star z₁ * (u₁ * x₂.out.2.1) * z₂ := by rw [hc₁]
            _ = star z₁ * u₁ * (x₂.out.2.1 * z₂) := by simp only [mul_assoc]
            _ = star z₁ * u₁ * z₂ * (eX (g₀ * g * B₀)).out.2.1 := by rw [hz₂_c]; simp only [mul_assoc]
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          congr 1
          calc (eX (g₀ * g * A₀)).out.2.1 * (star z₁ * u₂ * conjW0 z₂)
              = ((eX (g₀ * g * A₀)).out.2.1 * star z₁) * u₂ * conjW0 z₂ := by simp only [mul_assoc]
            _ = (star z₁ * x₁.out.2.1) * u₂ * conjW0 z₂ := by rw [hq₁'_sz₁]
            _ = star z₁ * (x₁.out.2.1 * u₂) * conjW0 z₂ := by simp only [mul_assoc]
            _ = star z₁ * (u₂ * tauEmb x₂.out.2.1) * conjW0 z₂ := by rw [hc₂]
            _ = star z₁ * u₂ * (tauEmb x₂.out.2.1 * conjW0 z₂) := by simp only [mul_assoc]
            _ = star z₁ * u₂ * conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 := by rw [htau_cz₂]; simp only [mul_assoc]
        · have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := fun c x ↦ by simp [nrd]; ring
          rw [hn_smul, nrd_mul_B2', nrd_mul_B2', nrd_star_B2, hnz₁, hn₁', hnz₂]
          field_simp [hp₀_ne0]
        · have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := fun c x ↦ by simp [nrd]; ring
          rw [hn_smul, nrd_mul_B2', nrd_mul_B2', nrd_star_B2, nrd_conjW0, hnz₁, hn₂', hnz₂]
          field_simp [hp₀_ne0]
      let T_map : All → All := fun a ↦
        let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
          calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
            _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
        let z₁ := z_of (eX (a.1.1 * A₀))
        let z₂ := z_of (eX (a.1.1 * B₀))
        ⟨g', ⟨((p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.1 * z₂), (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.2 * conjW0 z₂)), hT_ex a⟩⟩
      -- `T_map` is injective!
      have hT_inj : Function.Injective T_map := by
        intro a₁ a₂ hT
        have hg_eq : a₁.1 = a₂.1 := by
          have h1 := congrArg (fun a : All ↦ a.1.1) hT
          dsimp only [T_map] at h1
          exact Subtype.ext (mul_left_cancel h1)
        rcases a₁ with ⟨g, ⟨⟨u₁, u₂⟩, hu⟩⟩
        rcases a₂ with ⟨g', ⟨⟨v₁, v₂⟩, hv⟩⟩
        dsimp only at hg_eq
        subst hg_eq
        have hpair : ((p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * u₁ * z_of (eX (g.1 * B₀))),
            (p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * u₂ * conjW0 (z_of (eX (g.1 * B₀))))) =
            ((p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * v₁ * z_of (eX (g.1 * B₀))),
            (p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * v₂ * conjW0 (z_of (eX (g.1 * B₀))))) := by
          have h1 := congrArg (fun a : All ↦ a.2.1) hT
          exact h1
        set z₁ := z_of (eX (g.1 * A₀))
        set z₂ := z_of (eX (g.1 * B₀))
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd _
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd _
        have hcancel : ∀ (w₁ w₂ c : B2), nrd c = (p₀ : ℚ) →
            (p₀ : ℚ)⁻¹ • (star z₁ * w₁ * c) = (p₀ : ℚ)⁻¹ • (star z₁ * w₂ * c) → w₁ = w₂ := by
          intro w₁ w₂ c hnc heq
          have h1 := congrArg ((p₀ : ℚ) • ·) heq
          simp only [smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul] at h1
          have h2 := congrArg (fun x ↦ z₁ * x * star c) h1
          simp only [← mul_assoc] at h2
          have h3 : z₁ * star z₁ = (p₀ : ℚ) • (1 : B2) := by
            rw [mul_star_eq_nrd, hnz₁]; ext <;> simp
          have h4 : c * star c = (p₀ : ℚ) • (1 : B2) := by
            rw [mul_star_eq_nrd, hnc]; ext <;> simp
          have h5 : ∀ w : B2, z₁ * star z₁ * w * c * star c = ((p₀ : ℚ) * (p₀ : ℚ)) • w := by
            intro w
            rw [mul_assoc (z₁ * star z₁ * w) c (star c), h3, h4, Algebra.smul_mul_assoc, one_mul,
              Algebra.mul_smul_comm, mul_one, smul_smul]
          rw [h5 w₁, h5 w₂] at h2
          have h6 := congrArg (((p₀ : ℚ) * (p₀ : ℚ))⁻¹ • ·) h2
          have hinv : ((p₀ : ℚ) * (p₀ : ℚ))⁻¹ * ((p₀ : ℚ) * (p₀ : ℚ)) = 1 :=
            inv_mul_cancel₀ (mul_ne_zero hp₀_ne0 hp₀_ne0)
          simp only [smul_smul, hinv, one_smul] at h6
          exact h6
        have hu1v1 := hcancel u₁ v₁ z₂ hnz₂ (Prod.mk.inj hpair).1
        have hu2v2 := hcancel u₂ v₂ (conjW0 z₂) (by rw [nrd_conjW0, hnz₂]) (Prod.mk.inj hpair).2
        subst hu1v1; subst hu2v2; rfl
      -- `T_map` flips `sig` at `P₀` and preserves `sig` at all `Q ≠ P₀`!
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        rcases a with ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        set x₁ := eX (g * A₀)
        set x₂ := eX (g * B₀)
        set x₁' := eX (g₀ * g * A₀)
        set x₂' := eX (g₀ * g * B₀)
        set z₁ := z_of x₁
        set z₂ := z_of x₂
        have hx₁' : clKAct hn_sq hn8 g₀ x₁ = x₁' := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g₀ * g * A₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hx₂' : clKAct hn_sq hn8 g₀ x₂ = x₂' := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * B₀) x₀) = clKAct hn_sq hn8 (g₀ * g * B₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hz₁_b : z₁ ∈ bimod x₁.out.1 x₁'.out.1 := hx₁' ▸ hz_bimod x₁
        have hz₂_b : z₂ ∈ bimod x₂.out.1 x₂'.out.1 := hx₂' ▸ hz_bimod x₂
        have hz₁_c : x₁.out.2.1 * z₁ = z₁ * x₁'.out.2.1 := hx₁' ▸ hz_comm x₁
        have hz₂_c : x₂.out.2.1 * z₂ = z₂ * x₂'.out.2.1 := hx₂' ▸ hz_comm x₂
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd x₁
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd x₂
        set v₁ := sqD (-(n : ℤ)) x₁.out.2.1
        set v₂ := sqD (-(n : ℤ)) x₂.out.2.1
        set v₁' := sqD (-(n : ℤ)) x₁'.out.2.1
        set v₂' := sqD (-(n : ℤ)) x₂'.out.2.1
        set u₁' := (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂)
        set u₂' := (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂)
        have hv₁_z₁ : v₁ * z₁ = z₁ * v₁' := by
          simp only [v₁, v₁', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz₁_c]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₁ = z₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
        have hv₂_z₂ : v₂ * z₂ = z₂ * v₂' := by
          simp only [v₂, v₂', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz₂_c]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₂ = z₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
        have hv₁'_sz₁ : v₁' * star z₁ = star z₁ * v₁ := by
          have h1 := congrArg star hv₁_z₁
          simp only [star_mul] at h1
          have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
          have hsv₁' : star v₁' = -v₁' := by have hre := sqD_re hD_neg x₁'.out.2.2.1; ext <;> simp [v₁', hre]
          rw [hsv₁, hsv₁', mul_neg, neg_mul] at h1
          exact (neg_inj.mp h1).symm
        -- For any sign `s : ℤ`, `v₁' * (u₁' + s • (u₂' * WAL)) = (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂)`!
        have hW_conj : ∀ s : ℤ,
            v₁' * (u₁' + s • (u₂' * WAL)) =
              (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂) := by
          intro s
          have h1 : u₁' + s • (u₂' * WAL) = (p₀ : ℚ)⁻¹ • (star z₁ * (u₁ + s • (u₂ * WAL)) * z₂) := by
            simp only [u₁', u₂', Algebra.smul_mul_assoc, mul_assoc, conjW0_mul_WAL]
            rw [smul_comm s (p₀ : ℚ)⁻¹, ← smul_add]
            congr 1
            rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
          rw [h1, Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc, hv₁'_sz₁]
          simp only [mul_assoc]
        funext ⟨Q, hQ_sdiff⟩
        by_cases hQP : Q = P₀
        · -- Case `Q = P₀`: flip sign via our 6-line `v₂ = z₂ * t`, `v₂' = t * z₂` proof!
          have hQ_eq : (⟨Q, hQ_sdiff⟩ : ↥S_notT) = ⟨P₀, hP₀_sdiff⟩ := Subtype.ext hQP
          rw [hQ_eq, Function.update_self]
          set ε := sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P₀, hP₀_sdiff⟩
          obtain ⟨w₀, hw₀_hur, hw₀_eq⟩ := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P₀, hP₀_sdiff⟩
          dsimp only at hw₀_eq
          -- We prove `v₁' * (u₁' + (-s) • (u₂' * WAL)) ∈ p₀ • hurwitz` where `s = if ε then 1 else -1`!
          refine hsig_eq _ _ (!ε) ?_
          set s : ℤ := if ε then 1 else -1
          have hns_eq : (if !ε then (1 : ℤ) else -1) = -s := by cases hε : ε <;> simp [s, hε]
          rw [hns_eq]
          -- Multiply `hw₀_eq` on the left by `star u₁`: `n₁ • v₂ + s • (v₂ * r) = p₀ • (star u₁ * w₀)`!
          set r := star u₁ * (u₂ * WAL)
          set r' := star u₁' * (u₂' * WAL)
          have hr'_eq : r' = (p₀ : ℚ)⁻¹ • (star z₂ * r * z₂) := by
            simp only [r', r, u₁', u₂', Quaternion.star_smul, star_mul, star_star, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_smul, mul_assoc, conjW0_mul_WAL]
            have hz₁z₁ : z₁ * star z₁ = (p₀ : ℚ) • (1 : B2) := by rw [mul_star_eq_nrd, hnz₁]; ext <;> simp
            have hmid : star z₂ * (star u₁ * (z₁ * (star z₁ * (u₂ * (WAL * z₂))))) =
                (p₀ : ℚ) • (star z₂ * (star u₁ * (u₂ * (WAL * z₂)))) := by
              rw [← mul_assoc z₁ (star z₁), hz₁z₁, Algebra.smul_mul_assoc, one_mul,
                Algebra.mul_smul_comm, Algebra.mul_smul_comm]
            rw [hmid, smul_smul]
            congr 1
            field_simp [hp₀_ne0]
          obtain ⟨t, ht_hur, ht_eq⟩ := hz_t x₂
          have hv₂'_eq : v₂' = t * z₂ := by
            have ht_eq' : v₂ = z₂ * t := ht_eq
            have h1 : z₂ * v₂' = z₂ * (t * z₂) := by rw [← hv₂_z₂, ht_eq', mul_assoc]
            have h2 := congrArg (star z₂ * ·) h1
            rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hnz₂, ← smul_eq_mul_rat_B2,
              ← smul_eq_mul_rat_B2] at h2
            have h3 := congrArg ((p₀ : ℚ)⁻¹ • ·) h2
            simpa [smul_smul, hp₀_ne0] using h3
          have hnt : nrd t = ((n / p₀ : ℕ) : ℚ) := by
            have h1 := congrArg nrd ht_eq
            have hv₂_nrd : nrd v₂ = (n : ℚ) := by have := nrd_sqD hD_neg x₂.out.2.2.1; push_cast at this; linarith
            rw [hv₂_nrd, nrd_mul_B2', hnz₂] at h1
            obtain ⟨k, hk⟩ := hp₀_dvd_n
            rw [hk, Nat.mul_div_cancel_left k hp₀_prime.pos]
            have h1' : (p₀ : ℚ) * nrd t = (p₀ : ℚ) * (k : ℚ) := by
              have hnk : (n : ℚ) = (p₀ : ℚ) * (k : ℚ) := by exact_mod_cast hk
              linarith
            exact mul_left_cancel₀ hp₀_ne0 h1'
          have hvr_anti : v₂ * r = -r * v₂ := by
            have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
              simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
              have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
              rw [hc]
            have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
              have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) := by
                simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
                rw [hc]
              have h2 : sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) * WAL = -WAL * v₂ :=
                sqD_tauEmb_mul_WAL (sqD_re hD_neg x₂.out.2.2.1)
              calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
                _ = u₂ * (sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) * WAL) := by rw [h1, mul_assoc]
                _ = -(u₂ * WAL) * v₂ := by rw [h2]; simp only [mul_neg, neg_mul, mul_assoc]
            have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
              have h1 := congrArg star hv₁u₁
              simp only [star_mul] at h1
              have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
              have hsv₂ : star v₂ = -v₂ := by have hre := sqD_re hD_neg x₂.out.2.2.1; ext <;> simp [v₂, hre]
              rw [hsv₁, hsv₂, mul_neg, neg_mul] at h1
              exact neg_inj.mp h1
            calc v₂ * r = (v₂ * star u₁) * (u₂ * WAL) := by simp only [r, mul_assoc]
              _ = star u₁ * (v₁ * (u₂ * WAL)) := by rw [← hsu₁_v₁, mul_assoc]
              _ = -r * v₂ := by rw [hv₁u₂]; simp only [r, mul_neg, neg_mul, mul_assoc]
          have hkey1 : (n₁ : ℤ) • v₂ + s • (v₂ * r) = (p₀ : ℤ) • (star u₁ * w₀) := by
            have h1 := congrArg (star u₁ * ·) hw₀_eq
            rw [Algebra.mul_smul_comm] at h1
            have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
              have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
                simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
                rw [hc]
              have h' := congrArg star hv₁u₁; simp only [star_mul] at h'
              have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
              have hsv₂ : star v₂ = -v₂ := by have hre := sqD_re hD_neg x₂.out.2.2.1; ext <;> simp [v₂, hre]
              rw [hsv₁, hsv₂, mul_neg, neg_mul] at h'; exact neg_inj.mp h'
            calc (n₁ : ℤ) • v₂ + s • (v₂ * r)
                = v₂ * ((n₁ : ℚ) • (1 : B2) + s • r) := by
                    rw [mul_add, Algebra.mul_smul_comm, mul_one, mul_smul_comm,
                      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
              _ = v₂ * (star u₁ * u₁ + s • (star u₁ * (u₂ * WAL))) := by
                    have h1' : (n₁ : ℚ) • (1 : B2) = star u₁ * u₁ := by
                      rw [star_mul_self_eq_nrd, hn₁']; ext <;> simp
                    rw [h1']
              _ = (v₂ * star u₁) * (u₁ + s • (u₂ * WAL)) := by
                    rw [← Algebra.mul_smul_comm, ← mul_add, ← mul_assoc]
              _ = star u₁ * (v₁ * (u₁ + s • (u₂ * WAL))) := by rw [← hsu₁_v₁, mul_assoc]
              _ = (p₀ : ℤ) • (star u₁ * w₀) := h1
          -- Now apply our 6-line `t * (...) * star t` identity!
          have hv₂'r'_eq : v₂' * r' = t * r * z₂ := by
            rw [hv₂'_eq, hr'_eq, Algebra.mul_smul_comm]
            have hz₂z₂ : z₂ * star z₂ = (p₀ : ℚ) • (1 : B2) := by rw [mul_star_eq_nrd, hnz₂]; ext <;> simp
            calc (p₀ : ℚ)⁻¹ • (t * z₂ * (star z₂ * r * z₂))
                = (p₀ : ℚ)⁻¹ • (t * (z₂ * star z₂) * r * z₂) := by simp only [mul_assoc]
              _ = (p₀ : ℚ)⁻¹ • ((p₀ : ℚ) • (t * r * z₂)) := by
                    rw [hz₂z₂, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
              _ = t * r * z₂ := by rw [smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          have hkey2 : ((n / p₀ : ℕ) : ℤ) • ((n₁ : ℤ) • v₂' + (-s) • (v₂' * r')) =
              (p₀ : ℤ) • (t * (star u₁ * w₀) * star t) := by
            have hstep : (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) = (p₀ : ℤ) • (star u₁ * w₀) := by
              rw [← ht_eq, ← hkey1, hvr_anti, neg_mul, smul_neg, sub_eq_add_neg]
            have hmul := congrArg (fun w ↦ t * w * star t) hstep
            have ht_st : t * star t = ((n / p₀ : ℕ) : ℤ) • (1 : B2) := by
              have hcast : ((n / p₀ : ℕ) : ℚ) = (((n / p₀ : ℕ) : ℤ) : ℚ) := by push_cast; rfl
              rw [mul_star_eq_nrd, hnt, hcast]; ext <;> simp
            have h1 : t * ((n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t))) * star t =
                ((n / p₀ : ℕ) : ℤ) • ((n₁ : ℤ) • v₂' + (-s) • (v₂' * r')) := by
              rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
              have ha : t * (z₂ * t) * star t = ((n / p₀ : ℕ) : ℤ) • v₂' := by
                calc t * (z₂ * t) * star t = (t * z₂) * (t * star t) := by simp only [mul_assoc]
                  _ = v₂' * (((n / p₀ : ℕ) : ℤ) • (1 : B2)) := by rw [← hv₂'_eq, ht_st]
                  _ = ((n / p₀ : ℕ) : ℤ) • v₂' := by rw [Algebra.mul_smul_comm, mul_one]
              have hb : t * (r * (z₂ * t)) * star t = ((n / p₀ : ℕ) : ℤ) • (v₂' * r') := by
                calc t * (r * (z₂ * t)) * star t = (t * r * z₂) * (t * star t) := by simp only [mul_assoc]
                  _ = (v₂' * r') * (((n / p₀ : ℕ) : ℤ) • (1 : B2)) := by rw [← hv₂'r'_eq, ht_st]
                  _ = ((n / p₀ : ℕ) : ℤ) • (v₂' * r') := by rw [Algebra.mul_smul_comm, mul_one]
              rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
            rw [h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hmul
            exact hmul
          -- Now multiply on the left by `u₁'` to get `((n / p₀) * n₁) • W' = p₀ • (u₁' * t * star u₁ * w₀ * star t)`!
          set W' := v₁' * (u₁' + (-s) • (u₂' * WAL))
          have hU' := hT_ex ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          dsimp only at hU'
          have hsu₁'_W' : star u₁' * W' = (n₁ : ℤ) • v₂' + (-s) • (v₂' * r') := by
            have hc1' : x₁'.out.2.1 * u₁' = u₁' * x₂'.out.2.1 := hU'.2.2.1
            have hn1' : nrd u₁' = (n₁ : ℚ) := hU'.2.2.2.2.1
            have hv₁'u₁' : v₁' * u₁' = u₁' * v₂' := by
              simp only [v₁', v₂', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc1']
              have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁' = u₁' * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
              rw [hc]
            have hsu₁'_v₁' : star u₁' * v₁' = v₂' * star u₁' := by
              have h' := congrArg star hv₁'u₁'; simp only [star_mul] at h'
              have hsv₁' : star v₁' = -v₁' := by have hre := sqD_re hD_neg x₁'.out.2.2.1; ext <;> simp [v₁', hre]
              have hsv₂' : star v₂' = -v₂' := by have hre := sqD_re hD_neg x₂'.out.2.2.1; ext <;> simp [v₂', hre]
              rw [hsv₁', hsv₂', mul_neg, neg_mul] at h'; exact neg_inj.mp h'
            calc star u₁' * W' = (star u₁' * v₁') * (u₁' + (-s) • (u₂' * WAL)) := (mul_assoc _ _ _).symm
              _ = v₂' * (star u₁' * (u₁' + (-s) • (u₂' * WAL))) := by rw [hsu₁'_v₁', mul_assoc]
              _ = v₂' * (star u₁' * u₁' + (-s) • (star u₁' * (u₂' * WAL))) := by
                    congr 1; rw [mul_add]; congr 1; ext <;> simp <;> ring
              _ = v₂' * ((n₁ : ℤ) • (1 : B2) + (-s) • r') := by
                    have h1' : star u₁' * u₁' = (n₁ : ℤ) • (1 : B2) := by
                      rw [star_mul_self_eq_nrd, hn1']; ext <;> simp
                    rw [h1']
              _ = (n₁ : ℤ) • v₂' + (-s) • (v₂' * r') := by
                    rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
          have hW'_hur : W' ∈ hurwitz := by
            have hv₁'_hur : v₁' ∈ hurwitz := by
              have h2q : (2 : ℚ) • x₁'.out.2.1 ∈ hurwitz := by
                simpa [show (2 : ℚ) • x₁'.out.2.1 = (2 : ℤ) • x₁'.out.2.1 by norm_cast] using
                  hurwitz.zsmul_mem (ord_le_hurwitz _ x₁'.out.2.2.1.1) 2
              have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
              exact hurwitz.sub_mem h2q hD
            exact hurwitz.mul_mem hv₁'_hur
              (hurwitz.add_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.2.1)
                  (ord_le_hurwitz 0 (WAL_mem_ord 0))) (-s)))
          have hprod_W' : (((n / p₀) * n₁ : ℕ) : ℤ) • W' =
              (p₀ : ℤ) • (u₁' * (t * (star u₁ * w₀) * star t)) := by
            have h1 := congrArg (u₁' * ·) (hsu₁'_W' ▸ hkey2)
            rw [Algebra.mul_smul_comm, ← mul_assoc, mul_star_eq_nrd, hU'.2.2.2.2.1, Algebra.mul_smul_comm] at h1
            have h2 : (((n / p₀) * n₁ : ℕ) : ℤ) • W' = ((n / p₀ : ℕ) : ℤ) • (((n₁ : ℚ) : B2) * W') := by
              rw [← smul_eq_mul_rat_B2, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
              congr 1; push_cast; ring
            rw [h2]; exact h1
          have hcop_np : Nat.Coprime (n / p₀) p₀ := by
            refine (hp₀_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
            obtain ⟨k, hk⟩ := hp₀_dvd_n
            rw [hk, Nat.mul_div_cancel_left k hp₀_prime.pos] at hd
            obtain ⟨r, rfl⟩ := hd
            exact hp₀_prime.ne_one (Nat.isUnit_iff.mp (hn_sq p₀ ⟨r, by rw [hk]; ring⟩))
          have hp₀_ndvd_n1 : ¬ p₀ ∣ n₁ := fun h ↦
            (Finset.mem_sdiff.mp hP₀_sdiff).2 (Finset.mem_filter.mpr ⟨hP₀, h⟩)
          have hcop_tot : Nat.Coprime ((n / p₀) * n₁) p₀ :=
            hcop_np.mul_left (hp₀_prime.coprime_iff_not_dvd.mpr hp₀_ndvd_n1).symm
          have hcop_tot_z : IsCoprime (((n / p₀) * n₁ : ℕ) : ℤ) (p₀ : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop_tot)
          obtain ⟨a_bez, b_bez, hab⟩ := hcop_tot_z
          refine ⟨a_bez • (u₁' * (t * (star u₁ * w₀) * star t)) + b_bez • W',
            hurwitz.add_mem
              (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.mul_mem (hurwitz.mul_mem ht_hur
                  (hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz _ _ hu₁)) hw₀_hur))
                  (star_mem_hurwitz ht_hur))) a_bez)
              (hurwitz.zsmul_mem hW'_hur b_bez), ?_⟩
          calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
            _ = (a_bez * (((n / p₀) * n₁ : ℕ) : ℤ) + b_bez * (p₀ : ℤ)) • W' := by rw [hab]
            _ = a_bez • ((((n / p₀) * n₁ : ℕ) : ℤ) • W') + b_bez • ((p₀ : ℤ) • W') := by
                  rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (p₀ : ℤ) • (a_bez • (u₁' * (t * (star u₁ * w₀) * star t)) + b_bez • W') := by
                  rw [hprod_W', smul_add, smul_comm a_bez, smul_comm b_bez]
        · -- Case `Q ≠ P₀`: `p₀` is coprime to `q = primeOfPrimeDiscr Q`, so `sig` is preserved!
          have hQ_ne : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hQ_ne]
          have hQ : Q ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hQ_sdiff).1
          obtain ⟨hq_prime, _, hQ_natAbs, hq_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hQ
          set q := primeOfPrimeDiscr Q
          set ε := sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨Q, hQ_sdiff⟩
          obtain ⟨w₀, hw₀_hur, hw₀_eq⟩ := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨Q, hQ_sdiff⟩
          dsimp only at hw₀_eq
          refine hsig_eq _ _ ε ?_
          set s : ℤ := if ε then 1 else -1
          set W' := v₁' * (u₁' + s • (u₂' * WAL))
          have hU' := hT_ex ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          dsimp only at hU'
          have hW'_hur : W' ∈ hurwitz := by
            have hv₁'_hur : v₁' ∈ hurwitz := by
              have h2q : (2 : ℚ) • x₁'.out.2.1 ∈ hurwitz := by
                simpa [show (2 : ℚ) • x₁'.out.2.1 = (2 : ℤ) • x₁'.out.2.1 by norm_cast] using
                  hurwitz.zsmul_mem (ord_le_hurwitz _ x₁'.out.2.2.1.1) 2
              have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
              exact hurwitz.sub_mem h2q hD
            exact hurwitz.mul_mem hv₁'_hur
              (hurwitz.add_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.2.1)
                  (ord_le_hurwitz 0 (WAL_mem_ord 0))) s))
          have hp₀_W' : (p₀ : ℤ) • W' = (q : ℤ) • (star z₁ * w₀ * z₂) := by
            have h1 : W' = (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂) := hW_conj s
            have h2 := congrArg ((p₀ : ℚ) • ·) h1
            simp only [smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul] at h2
            rw [hw₀_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h2
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, h2]
          have hcop_pq : Nat.Coprime p₀ q := by
            have hcop_PQ : IsCoprime P₀ Q := isCoprime_of_mem_primeDiscrsOf hD_fund hP₀ hQ (Ne.symm hQP)
            have hP₀_abs := (primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP₀).2.2.1
            have := Int.isCoprime_iff_nat_coprime.mp hcop_PQ
            rwa [hP₀_abs, hQ_natAbs] at this
          have hcop_pq_z : IsCoprime (p₀ : ℤ) (q : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_pq)
          obtain ⟨a_bez, b_bez, hab⟩ := hcop_pq_z
          refine ⟨a_bez • (star z₁ * w₀ * z₂) + b_bez • W',
            hurwitz.add_mem
              (hurwitz.zsmul_mem (hurwitz.mul_mem (hurwitz.mul_mem
                (star_mem_hurwitz (bimod_le_hurwitz _ _ hz₁_b)) hw₀_hur)
                (bimod_le_hurwitz _ _ hz₂_b)) a_bez)
              (hurwitz.zsmul_mem hW'_hur b_bez), ?_⟩
          calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
            _ = (a_bez * (p₀ : ℤ) + b_bez * (q : ℤ)) • W' := by rw [hab]
            _ = a_bez • ((p₀ : ℤ) • W') + b_bez • ((q : ℤ) • W') := by
                  rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (q : ℤ) • (a_bez • (star z₁ * w₀ * z₂) + b_bez • W') := by
                  rw [hp₀_W', smul_add, smul_comm a_bez, smul_comm b_bez]
      -- Apply `Finset.card_le_card_of_injOn`!
      refine Finset.card_le_card_of_injOn T_map ?_ (fun a₁ _ a₂ _ h ↦ hT_inj h)
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- Hence ALL sign-pattern fibers have EQUAL cardinality!
    have hfib_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
        intro P₀ σ
        refine le_antisymm (hflip_le P₀ σ) ?_
        have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
        have hinv : Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
            (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)) = σ := by
          funext Q
          by_cases hQ : Q = P₀
          · subst hQ; simp
          · simp [Function.update_of_ne hQ]
        have h2' : (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ (Bool.not (σ P₀)))).card ≤
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
              (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)))).card := h2
        rw [hinv] at h2'
        exact h2'
      -- Induct on the number of coordinates where `σ P ≠ true`!
      have hind : ∀ (s : Finset ↥S_notT) (σ : ↥S_notT → Bool),
          (∀ P, σ P = false → P ∈ s) →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro σ hσ
          have htrue : σ = fun _ ↦ true := by
            funext P
            cases h : σ P
            · exact absurd (hσ P h) (Finset.notMem_empty P)
            · rfl
          rw [htrue]
        | @insert P₀ s hP₀_not ih =>
          intro σ hσ
          by_cases hval : σ P₀ = true
          · refine ih σ fun P hPf ↦ ?_
            rcases Finset.mem_insert.mp (hσ P hPf) with rfl | hs
            · rw [hval] at hPf; exact absurd hPf (by decide)
            · exact hs
          · have hfalse : σ P₀ = false := Bool.eq_false_iff.mpr hval
            rw [hflip_eq P₀ σ]
            refine ih (Function.update σ P₀ !(σ P₀)) fun P hPf ↦ ?_
            by_cases hP : P = P₀
            · subst hP; simp [hfalse] at hPf
            · rw [Function.update_of_ne hP] at hPf
              exact (Finset.mem_insert.mp (hσ P hPf)).resolve_left hP
      exact fun σ ↦ hind Finset.univ σ (fun _ _ ↦ Finset.mem_univ _)
    -- Sum over all `2^|S_notT|` sign patterns `σ`!
    have htotal : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All =
          ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro σ₁ _ σ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [hpart, Finset.sum_congr rfl fun σ _ ↦ hfib_eq σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul]
    have hAll_card : Fintype.card All =
        G2.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
      let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ Fintype.ofFinite ↥(Uset g.1)
      have hF : Fintype.card All = ∑ g : ↥G2, Fintype.card ↥(Uset g.1) := by
        convert Fintype.card_sigma
      have hterm'' : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂ := by
        intro g
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact (hU_card g.1 g.2).2
      rw [hF, Finset.sum_congr rfl fun g _ ↦ hterm'' g, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
    -- Combine `2 * G2.card = 2^t = 2^|T| * 2^|S_notT|`!
    have h2G2 : 2 * G2.card = 2 ^ (primeDiscrsOf hD_fund).card :=
      two_mul_card_twoTorsion_eq_two_pow hn_sq hn8 hD_fund
    have hpow_split : (primeDiscrsOf hD_fund).card = T.card + S_notT.card := by
      have hsub : T ⊆ primeDiscrsOf hD_fund := Finset.filter_subset _ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (primeDiscrsOf hD_fund).card = T.card + (primeDiscrsOf hD_fund \ T).card
      omega
    have hglue_nat : 2 * (∑ g ∈ G2, (GlueSet g).ncard) =
        2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
      have h1 : 2 ^ S_notT.card * (2 * ∑ g ∈ G2, (GlueSet g).ncard) =
          2 ^ S_notT.card * (2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂)) := by
        calc 2 ^ S_notT.card * (2 * ∑ g ∈ G2, (GlueSet g).ncard)
            = 2 * (2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card) := by
                rw [hsum_glue_eq]; ring
          _ = 2 * Fintype.card All := by rw [htotal]
          _ = (2 * G2.card) * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
                rw [hAll_card]; ring
          _ = 2 ^ (T.card + S_notT.card) * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
                rw [h2G2, hpow_split]
          _ = 2 ^ S_notT.card * (2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂)) := by
                rw [pow_add]; ring
      exact mul_left_cancel₀ (pow_ne_zero S_notT.card (by decide : 2 ≠ 0)) h1
    have hglue_c : (2 : ℂ) * (∑ g ∈ G2, ((GlueSet g).ncard : ℂ)) =
        (2 : ℂ) ^ T.card * ((wK : ℂ) ^ 2 * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hglue_nat
    change (2 / (wK : ℂ) ^ 2) * ∑ g ∈ G2, ((GlueSet g).ncard : ℂ) = _
    field_simp [hwK_ne]
    calc (2 : ℂ) * ∑ g ∈ G2, ((GlueSet g).ncard : ℂ)
        = (2 : ℂ) ^ T.card * ((wK : ℂ) ^ 2 * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)) := hglue_c
      _ = (wK : ℂ) ^ 2 * (2 : ℂ) ^ T.card * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ) := by ring
  · -- `¬ IsSquare (C₁ * C₂ * C_W⁻¹)`: `Fiber` is empty!
    rw [ite_eq_right hsq, mul_zero]
    have hempty : Fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hAB
      simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      apply hsq
      refine ⟨A⁻¹, ?_⟩
      calc C₁ * C₂ * C_W⁻¹ = (B * A⁻¹) * (B⁻¹ * C_W * A⁻¹) * C_W⁻¹ := by rw [hAB.1, hAB.2]
        _ = (B * B⁻¹) * (C_W * C_W⁻¹) * (A⁻¹ * A⁻¹) := by ac_rfl
        _ = A⁻¹ * A⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    rw [hempty, Finset.sum_empty, mul_zero]

end GrossProp64

/-! ## Section 5d: Public headline theorem (Gross 1987, Proposition 6.4 at level 32) -/

/-- **Gross (1987), Proposition 6.4 at level `N = 32`** for all squarefree `n ≡ 3 (mod 8)`:
the `m`-th Fourier coefficient of the weight-3/2 Gross theta series `grossTheta32 (e₁(n)/6) (e₂(n)/2)`
equals the global trace formula `grossTraceRHS 32 hD_fund m`. -/
theorem coeff32_grossTheta32_eq_grossTraceRHS {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3) (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)))
    [NeZero (-(n : ℤ)).natAbs] (m : ℕ) :
    coeff32 m (grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2)) =
      grossTraceRHS 32 hD_fund m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hsc : grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) =
        (((if n = 3 then (3 : ℂ) else 1) ^ 2)⁻¹ •
          grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1) / 6)
            ((e2 n : ℚ) * (if n = 3 then 3 else 1) / 2)) :=
      (grossTheta32_scale n).symm
    rw [hsc]
    have h0 := coeff32_zero_grossTheta32_eq_grossTraceRHS hn_sq hn8 hD_fund
    convert h0
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hn_pos : 0 < n := by omega
    have hD_neg : -(n : ℤ) < 0 := by omega
    have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg hn_pos⟩
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg hn_pos⟩
    let : Finite (X n) := X_finite hn8
    let : Fintype (X n) := Fintype.ofFinite (X n)
    have hX_nonempty : Nonempty (X n) := by
      have hcard := natCard_X_eq_classNumber hn_sq hn8
      have hpos : 0 < Nat.card (X n) := by rw [hcard]; exact Fintype.card_pos
      exact (Nat.card_pos_iff.mp hpos).1
    obtain ⟨x₀⟩ := hX_nonempty
    rw [coeff32_eq_sum_X_X hn_sq hn8 m]
    -- Partition `{b ∈ bimod i j | nrd b = m}` into `bMinus = 0`, `bPlus = 0`, and interior `n₁`!
    set I_int := (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁)
    have hpart_b : ∀ x₁ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) +
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) +
          ∑ n₁ ∈ I_int,
            ({b ∈ bimod x₁.out.1 x₂.out.1 |
              nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
      intro x₁ x₂
      set i := x₁.out.1; set j := x₂.out.1
      set q₁ := x₁.out.2.1; set q₂ := x₂.out.2.1
      set S := {b ∈ bimod i j | nrd b = (m : ℚ)}
      set S0 := {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) q₁ q₂ b = 0}
      set S1 := {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}
      set Sint : ℕ → Set B2 := fun n₁ ↦
        {b ∈ bimod i j | nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ)}
      have hfinS : S.Finite := bimod_shell_finite i j m
      have hS_nat : S.ncard = S0.ncard + S1.ncard + ∑ n₁ ∈ I_int, (Sint n₁).ncard := by
        -- Show `S = S0 ∪ S1 ∪ ⋃ n₁ ∈ I_int, Sint n₁`, pairwise disjoint!
        have hdisj01 : Disjoint S0 S1 := by
          rw [Set.disjoint_left]
          rintro b ⟨hb, hnb, hbm0⟩ ⟨_, _, hbp0⟩
          have hb0 : b = 0 := by rw [← bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b, hbp0, hbm0, add_zero]
          rw [hb0] at hnb; simp [nrd] at hnb; exact hm0 (by exact_mod_cast hnb.symm)
        have hdisj_int : Set.PairwiseDisjoint (I_int : Set ℕ) Sint := by
          intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          rintro x ⟨_, _, hxa⟩ ⟨_, _, hxb⟩
          have h1 : (a : ℚ) / (n : ℚ) = (b : ℚ) / (n : ℚ) := hxa.symm.trans hxb
          have h2 : (a : ℚ) = (b : ℚ) := by
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hn_ne] at h1; linarith
          exact hab (by exact_mod_cast h2)
        have hdisj0_int : Disjoint S0 (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁) := by
          rw [Set.disjoint_iUnion₂_right]
          intro n₁ hn₁
          rw [Set.disjoint_left]
          rintro b ⟨_, hnb, hbm0⟩ ⟨_, _, hnbp⟩
          have hbp : bPlus (-(n : ℤ)) q₁ q₂ b = b := by
            have h := bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b; rw [hbm0, add_zero] at h; exact h
          rw [hbp, hnb] at hnbp
          have h1 : (n₁ : ℚ) = (m : ℚ) * (n : ℚ) := by
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hn_ne] at hnbp; linarith
          have h2 : n₁ = m * n := by exact_mod_cast (by push_cast; exact h1 : (n₁ : ℚ) = ((m * n : ℕ) : ℚ))
          have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).2
          have : 1 ≤ m * n := Nat.mul_pos hm_pos hn_pos
          omega
        have hdisj1_int : Disjoint S1 (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁) := by
          rw [Set.disjoint_iUnion₂_right]
          intro n₁ hn₁
          rw [Set.disjoint_left]
          rintro b ⟨_, _, hbp0⟩ ⟨_, _, hnbp⟩
          rw [hbp0] at hnbp; simp [nrd] at hnbp
          have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have h1 : (n₁ : ℚ) = 0 := by field_simp [hn_ne] at hnbp; linarith
          have h2 : n₁ = 0 := by exact_mod_cast h1
          have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).1
          omega
        have hunion : S = S0 ∪ S1 ∪ ⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁ := by
          ext b
          simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe]
          constructor
          · rintro ⟨hb, hnb⟩
            obtain ⟨n₁, hn₁_eq⟩ := nrd_bPlus_eq_nat (by omega) x₁.out.2.2.1 x₂.out.2.2.1 hb
            obtain ⟨n₂, hn₂_eq⟩ := nrd_bMinus_eq_32_mul_nat hn8 x₁.out.2.2 x₂.out.2.2 hb
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            have hn₁_div : nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ) :=
              eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact hn₁_eq)
            have hn₂_div : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) :=
              eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact hn₂_eq)
            have hadd := nrd_bPlus_add_bMinus hD_neg x₁.out.2.2.1 x₂.out.2.2.1 b
            rw [hnb, hn₁_div, hn₂_div] at hadd
            have hsum_nat : n₁ + 32 * n₂ = m * n := by
              have hq : ((n₁ + 32 * n₂ : ℕ) : ℚ) = ((m * n : ℕ) : ℚ) := by
                push_cast; field_simp [hn_ne] at hadd; linarith
              exact_mod_cast hq
            by_cases hn₂0 : n₂ = 0
            · left; left; refine ⟨hb, hnb, ?_⟩
              rw [hn₂0] at hn₂_div; simp at hn₂_div
              have h0 : (bMinus (-(n : ℤ)) q₁ q₂ b).re ^ 2 + (bMinus (-(n : ℤ)) q₁ q₂ b).imI ^ 2 +
                  (bMinus (-(n : ℤ)) q₁ q₂ b).imJ ^ 2 + (bMinus (-(n : ℤ)) q₁ q₂ b).imK ^ 2 = 0 := by
                simpa [nrd] using hn₂_div
              ext <;> simp <;> nlinarith [sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).re,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imI,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imJ,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imK]
            · by_cases hn₁0 : n₁ = 0
              · left; right; refine ⟨hb, hnb, ?_⟩
                rw [hn₁0] at hn₁_div; simp at hn₁_div
                have h0 : (bPlus (-(n : ℤ)) q₁ q₂ b).re ^ 2 + (bPlus (-(n : ℤ)) q₁ q₂ b).imI ^ 2 +
                    (bPlus (-(n : ℤ)) q₁ q₂ b).imJ ^ 2 + (bPlus (-(n : ℤ)) q₁ q₂ b).imK ^ 2 = 0 := by
                  simpa [nrd] using hn₁_div
                ext <;> simp <;> nlinarith [sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).re,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imI,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imJ,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imK]
              · right
                refine ⟨n₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨n₂, by omega⟩⟩,
                  hb, hnb, hn₁_div⟩
          · rintro ((⟨hb, hnb, _⟩ | ⟨hb, hnb, _⟩) | ⟨_, _, hb, hnb, _⟩) <;> exact ⟨hb, hnb⟩
        have hfin0 : S0.Finite := hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin1 : S1.Finite := hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin_int : ∀ n₁ ∈ I_int, (Sint n₁).Finite := fun _ _ ↦ hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin_u : (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁).Finite :=
          I_int.finite_toSet.biUnion fun n₁ hn₁ ↦ hfin_int n₁ (Finset.mem_coe.mp hn₁)
        have hncard_u : (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁).ncard = ∑ n₁ ∈ I_int, (Sint n₁).ncard := by
          have hbi : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) Sint →
              (∀ k ∈ s, (Sint k).Finite) → (⋃ k ∈ (s : Set ℕ), Sint k).ncard = ∑ k ∈ s, (Sint k).ncard := by
            intro s
            induction s using Finset.induction with
            | empty => intros; simp
            | @insert a s ha ih =>
              intro hd hf
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
              have hd_a : Disjoint (Sint a) (⋃ k ∈ (s : Set ℕ), Sint k) := by
                rw [Set.disjoint_iUnion₂_right]
                intro k hk
                exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
                  (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hk)))
                  (fun h ↦ ha (h ▸ Finset.mem_coe.mp hk))
              have hfu : (⋃ k ∈ (s : Set ℕ), Sint k).Finite :=
                s.finite_toSet.biUnion fun k hk ↦ hf k (Finset.mem_insert_of_mem (Finset.mem_coe.mp hk))
              rw [Set.ncard_union_eq hd_a (hf a (Finset.mem_insert_self a s)) hfu,
                ih (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
                  (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]
          exact hbi I_int hdisj_int hfin_int
        rw [hunion, Set.ncard_union_eq (Disjoint.union_left hdisj0_int hdisj1_int) (hfin0.union hfin1) hfin_u,
          Set.ncard_union_eq hdisj01 hfin0 hfin1, hncard_u]
      exact_mod_cast hS_nat
    simp_rw [hpart_b, Finset.sum_add_distrib, mul_add]
    rw [sum_boundary_n2_zero hn_sq hn8 hD_fund hm_pos,
      sum_boundary_n1_zero hn_sq hn8 hD_fund hm_pos]
    rw [grossTraceRHS, ite_eq_right hm0]
    congr 1
    -- Swap `∑ x₁, ∑ x₂, ∑ n₁ ∈ I_int` to `∑ n₁ ∈ I_int, ∑ x₁, ∑ x₂` and apply `interior_sum_eq_classPairs`!
    have hswap : (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X n, ∑ x₂ : X n, ∑ n₁ ∈ I_int,
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
        ∑ n₁ ∈ I_int,
          (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
            ∑ x₁ : X n, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
      rw [← Finset.mul_sum]
      congr 1
      calc ∑ x₁ : X n, ∑ x₂ : X n, ∑ n₁ ∈ I_int,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ)
          = ∑ x₁ : X n, ∑ n₁ ∈ I_int, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ n₁ ∈ I_int, ∑ x₁ : X n, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) :=
              Finset.sum_comm
    rw [hswap, grossTraceInterior_eq_sum_classPairs hn_sq hn8 hD_fund x₀ hm_pos]
    exact Finset.sum_congr rfl fun n₁ hn₁ ↦
      interior_sum_eq_classPairs hn_sq hn8 hD_fund x₀ hm_pos hn₁

end TauTrack.GrossZagier.GrossHeightTunnell
