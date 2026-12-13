module

public import TauTrack.GrossZagier.GrossHeightTunnellOrders

/-!
# Free and transitive `Cl(K)`-action on level-32 oriented optimal embeddings

Part 2 of the level-32 Gross Proposition 6.4 proof (`GrossHeightTunnell`):
constructs the ideal-bimodule correspondence and proves that the ideal class group `Cl(K)` of
`K = ℚ(√-n)` acts freely and transitively on the unit-conjugacy quotient `X(n)` of oriented
optimal embeddings into Pizer's level-32 orders `R₁, R₂`.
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

/-! ## Section 4: `Cl(K)`-action on oriented optimal embeddings -/

section ClKAction

lemma four_zsmul_mem_R1 {q : B2} (hq : q ∈ hurwitz) : (4 : ℤ) • q ∈ R1 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![4 * c 0 + 4 * c 3, 4 * c 3, c 1, c 2], ?_⟩
  rw [ofCoord_R1, ← Int.cast_smul_eq_zsmul ℚ, ofCoord_hurB]
  ext <;> simp <;> ring

lemma star_mem_hurwitz {q : B2} (hq : q ∈ hurwitz) : star q ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 + c 3, -c 1, -c 2, -c 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_hurB]; ext <;> simp <;> ring

lemma gConj_mem_hurwitz : gConj ∈ hurwitz := by
  have h : gConj = ⟨(1 : ℤ), (0 : ℤ), (0 : ℤ), (2 : ℤ)⟩ := by ext <;> simp [gConj]
  rw [h]; exact mem_hurwitz_of_int 1 0 0 2

lemma four_zsmul_mem_bimod (i j : Fin 2) {q : B2} (hq : q ∈ hurwitz) :
    (4 : ℤ) • q ∈ bimod i j := by
  have hg : gConj ∈ hurwitz := gConj_mem_hurwitz
  have hsg : star gConj ∈ hurwitz := star_mem_hurwitz hg
  fin_cases i <;> fin_cases j <;> dsimp [bimod]
  · exact four_zsmul_mem_R1 hq
  · refine ⟨(4 : ℤ) • star q, ?_, by rw [← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, Quaternion.star_smul, star_star]⟩
    simp only [SetLike.mem_coe]
    rw [mem_I12_iff_star_mul_mem_R1]
    refine ⟨hurwitz.smul_mem (star_mem_hurwitz hq) 4, ?_⟩
    rw [mul_smul_comm]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem hsg (star_mem_hurwitz hq))
  · simp only [SetLike.mem_coe]
    rw [mem_I12_iff_star_mul_mem_R1]
    refine ⟨hurwitz.smul_mem hq 4, ?_⟩
    rw [mul_smul_comm]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem hsg hq)
  · simp only [SetLike.mem_coe]
    rw [mem_R2_iff_conj_mem_R1]
    refine ⟨hurwitz.smul_mem hq 4, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem (hurwitz.mul_mem hsg hq) hg)

lemma mem_bimod_of_odd_zsmul {i j : Fin 2} {m : ℤ} (hm : Odd m) {q : B2}
    (hq : q ∈ hurwitz) (hmq : m • q ∈ bimod i j) : q ∈ bimod i j := by
  have h4 : (4 : ℤ) • q ∈ bimod i j := four_zsmul_mem_bimod i j hq
  obtain ⟨k, rfl⟩ := hm
  have hbez : (1 - 2 * k : ℤ) • ((2 * k + 1 : ℤ) • q) + (k ^ 2 : ℤ) • ((4 : ℤ) • q) = q := by
    rw [smul_smul, smul_smul, ← add_smul]
    have h1 : (1 - 2 * k) * (2 * k + 1) + k ^ 2 * 4 = 1 := by ring
    rw [h1, one_zsmul]
  rw [← hbez]
  exact bimod_add_mem (bimod_zsmul_mem _ hmq) (bimod_zsmul_mem _ h4)

lemma mem_ord_of_odd_zsmul {i : Fin 2} {m : ℤ} (hm : Odd m) {q : B2}
    (hq : q ∈ hurwitz) (hmq : m • q ∈ ord i) : q ∈ ord i := by
  fin_cases i
  · exact mem_bimod_of_odd_zsmul (i := 0) (j := 0) hm hq hmq
  · exact mem_bimod_of_odd_zsmul (i := 1) (j := 1) hm hq hmq

lemma bimod_mul_bimod_mem {i j k : Fin 2} {a b : B2}
    (ha : a ∈ bimod i j) (hb : b ∈ bimod j k) : a * b ∈ bimod i k := by
  have hg : gConj ∈ hurwitz := gConj_mem_hurwitz
  have hsg : star gConj ∈ hurwitz := star_mem_hurwitz hg
  have h5' : gConj * star gConj = (5 : B2) := by
    ext <;> simp [gConj, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]; norm_num
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [bimod]
  · exact R1.mul_mem ha hb
  · exact ord_mul_bimod_mem (i := 0) (j := 1) ha hb
  · rcases ha with ⟨y, hy, rfl⟩
    have hhur : star y * b ∈ hurwitz :=
      hurwitz.mul_mem (bimod_le_hurwitz 0 1 ⟨y, hy, rfl⟩) (bimod_le_hurwitz 1 0 hb)
    have h5mem : (5 : ℤ) • (star y * b) ∈ R1 := by
      change y ∈ I12 at hy
      change b ∈ I12 at hb
      rw [mem_I12_iff_star_mul_mem_R1] at hy hb
      have hsy_g : star y * gConj ∈ R1 := by
        simpa [star_mul, star_star] using star_mem_R1_pub hy.2
      have h5eq : (5 : ℤ) • (star y * b) = (star y * gConj) * (star gConj * b) := by
        calc (5 : ℤ) • (star y * b) = star y * (5 : B2) * b := by
              rw [← Int.cast_smul_eq_zsmul ℚ]
              ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
                QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> ring
          _ = star y * (gConj * star gConj) * b := by rw [← h5']
          _ = (star y * gConj) * (star gConj * b) := by simp only [mul_assoc]
      rw [h5eq]
      exact R1.mul_mem hsy_g hb.2
    exact mem_bimod_of_odd_zsmul (i := 0) (j := 0) (m := 5) ⟨2, rfl⟩ hhur h5mem
  · exact bimod_mul_ord_mem (i := 0) (j := 1) ha hb
  · exact bimod_mul_ord_mem (i := 1) (j := 0) ha hb
  · simp only [SetLike.mem_coe]
    rw [mem_R2_iff_conj_mem_R1]
    refine ⟨hurwitz.mul_mem (bimod_le_hurwitz 1 0 ha) (bimod_le_hurwitz 0 1 hb), ?_⟩
    rcases hb with ⟨y, hy, rfl⟩
    change a ∈ I12 at ha
    change y ∈ I12 at hy
    rw [mem_I12_iff_star_mul_mem_R1] at ha hy
    have hsy_g : star y * gConj ∈ R1 := by
      simpa [star_mul, star_star] using star_mem_R1_pub hy.2
    have hassoc : star gConj * (a * star y) * gConj = (star gConj * a) * (star y * gConj) := by
      simp only [mul_assoc]
    rw [hassoc]
    exact R1.mul_mem ha.2 hsy_g
  · exact ord_mul_bimod_mem (i := 1) (j := 0) ha hb
  · exact R2.mul_mem ha hb

lemma hurwitz_nrd_nonneg (x : B2) : 0 ≤ nrd x := by
  simp only [nrd]
  nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

lemma hurwitz_nrd_pos_iff (x : B2) : 0 < nrd x ↔ x ≠ 0 := by
  constructor
  · intro hx h0; subst h0; simp [nrd] at hx
  · intro hx
    rcases lt_or_eq_of_le (hurwitz_nrd_nonneg x) with h | h
    · exact h
    · exfalso; apply hx
      have h0 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 := by
        simpa [nrd] using h.symm
      have hre : x.re = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
      have hi : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg x.imK]
      have hj : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imK]
      have hk : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ]
      ext <;> simp [hre, hi, hj, hk]

lemma hurwitz_nrd_nat {x : B2} (hx : x ∈ hurwitz) : ∃ m : ℕ, nrd x = m := by
  obtain ⟨c, rfl⟩ := hx
  have h4 : (4 : ℚ) * nrd (ofCoord hurB c) =
      (((2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 : ℤ) : ℚ) := by
    rw [ofCoord_hurB, nrd]; push_cast; ring
  have h4div : (4 : ℤ) ∣
      (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 :=
    ⟨c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 + c 3 ^ 2, by ring⟩
  obtain ⟨k, hk⟩ := h4div
  have hk0 : 0 ≤ k := by
    have : 0 ≤ (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 := by
      nlinarith [sq_nonneg (2 * c 0 + c 3), sq_nonneg (2 * c 1 + c 3),
        sq_nonneg (2 * c 2 + c 3), sq_nonneg (c 3)]
    linarith
  refine ⟨k.toNat, ?_⟩
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have : nrd (ofCoord hurB c) = ((k : ℤ) : ℚ) := by
    rw [hk] at h4; push_cast at h4; linarith
  rw [this, ← hk']; norm_cast

lemma hurwitz_left_euclidean {a b : B2} (ha : a ∈ hurwitz) (hb : b ∈ hurwitz)
    (hb0 : b ≠ 0) :
    ∃ q r : B2, q ∈ hurwitz ∧ r ∈ hurwitz ∧ a = b * q + r ∧ nrd r < nrd b := by
  have hnb : 0 < nrd b := (hurwitz_nrd_pos_iff b).mpr hb0
  let x : B2 := (nrd b)⁻¹ • (star b * a)
  have hbx : b * x = a := by
    have hmul : b * star b = ((nrd b : ℚ) : B2) := mul_star_eq_nrd b
    calc b * x = (nrd b)⁻¹ • ((b * star b) * a) := by
          simp only [x, Algebra.mul_smul_comm, mul_assoc]
      _ = (nrd b)⁻¹ • (((nrd b : ℚ) : B2) * a) := by rw [hmul]
      _ = a := by
          have hnb0 : nrd b ≠ 0 := hnb.ne'
          ext <;> simp [hnb0]
  have hround : ∀ t : ℚ, ∃ z : ℤ, |t - z| ≤ 1 / 2 := by
    intro t
    refine ⟨round t, ?_⟩
    simpa [abs_sub_comm] using abs_sub_round t
  obtain ⟨c₀, hc₀⟩ := hround x.re
  obtain ⟨c₁, hc₁⟩ := hround x.imI
  obtain ⟨c₂, hc₂⟩ := hround x.imJ
  obtain ⟨c₃, hc₃⟩ := hround x.imK
  let c : B2 := ⟨c₀, c₁, c₂, c₃⟩
  have hc_hur : c ∈ hurwitz := mem_hurwitz_of_int c₀ c₁ c₂ c₃
  have hdiff_le : nrd (x - c) ≤ 1 := by
    have h0 : (x.re - c₀) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₀).1 (abs_le.mp hc₀).2; norm_num at this ⊢; linarith
    have h1 : (x.imI - c₁) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₁).1 (abs_le.mp hc₁).2; norm_num at this ⊢; linarith
    have h2 : (x.imJ - c₂) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₂).1 (abs_le.mp hc₂).2; norm_num at this ⊢; linarith
    have h3 : (x.imK - c₃) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₃).1 (abs_le.mp hc₃).2; norm_num at this ⊢; linarith
    simp only [nrd, c]
    simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
    linarith
  rcases lt_or_eq_of_le hdiff_le with hlt | heq
  · refine ⟨c, a - b * c, hc_hur, hurwitz.sub_mem ha (hurwitz.mul_mem hb hc_hur), by abel, ?_⟩
    have hr_eq : a - b * c = b * (x - c) := by rw [mul_sub, hbx]
    rw [hr_eq, nrd_mul_B2']
    exact mul_lt_of_lt_one_right hnb hlt
  · have hhalf : ∀ t : ℚ, ∀ z : ℤ, |t - z| ≤ 1 / 2 → (t - z) ^ 2 ≤ 1 / 4 := by
      intro t z ht
      have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
      norm_num at this ⊢; linarith
    have h0' := hhalf x.re c₀ hc₀
    have h1' := hhalf x.imI c₁ hc₁
    have h2' := hhalf x.imJ c₂ hc₂
    have h3' := hhalf x.imK c₃ hc₃
    simp only [nrd, c, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub] at heq
    have he0 : (x.re - c₀) ^ 2 = 1 / 4 := by linarith
    have he1 : (x.imI - c₁) ^ 2 = 1 / 4 := by linarith
    have he2 : (x.imJ - c₂) ^ 2 = 1 / 4 := by linarith
    have he3 : (x.imK - c₃) ^ 2 = 1 / 4 := by linarith
    have hpm : ∀ t : ℚ, t ^ 2 = 1 / 4 → ∃ k : ℤ, t = (k : ℚ) + 1 / 2 := by
      intro t ht
      have hfac : (t - 1 / 2) * (t + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact ⟨0, by linarith⟩
      · exact ⟨-1, by push_cast; linarith⟩
    obtain ⟨k0, dk0⟩ := hpm (x.re - c₀) he0
    obtain ⟨k1, dk1⟩ := hpm (x.imI - c₁) he1
    obtain ⟨k2, dk2⟩ := hpm (x.imJ - c₂) he2
    obtain ⟨k3, dk3⟩ := hpm (x.imK - c₃) he3
    have hdiff_hur : x - c ∈ hurwitz := by
      refine ⟨![k0 - k3, k1 - k3, k2 - k3, 2 * k3 + 1], ?_⟩
      rw [ofCoord_hurB]
      ext <;> simp [c, dk0, dk1, dk2, dk3] <;> ring
    have hx_hur : x ∈ hurwitz := (add_sub_cancel c x) ▸ hurwitz.add_mem hc_hur hdiff_hur
    exact ⟨x, 0, hx_hur, hurwitz.zero_mem, by rw [hbx, add_zero], by simpa [nrd] using hnb⟩

lemma hurwitz_right_ideal_two {a b : B2} (ha : a ∈ hurwitz) (hb : b ∈ hurwitz) :
    ∃ g : B2, g ∈ hurwitz ∧
      (∀ x, (∃ u v : B2, u ∈ hurwitz ∧ v ∈ hurwitz ∧ x = a * u + b * v) ↔
        ∃ w : B2, w ∈ hurwitz ∧ x = g * w) := by
  obtain ⟨na, hna⟩ := hurwitz_nrd_nat ha
  obtain ⟨nb, hnb⟩ := hurwitz_nrd_nat hb
  suffices h : ∀ (N : ℕ) (a b : B2), a ∈ hurwitz → b ∈ hurwitz →
      nrd a + nrd b = (N : ℚ) →
      ∃ g : B2, g ∈ hurwitz ∧
        (∀ x, (∃ u v : B2, u ∈ hurwitz ∧ v ∈ hurwitz ∧ x = a * u + b * v) ↔
          ∃ w : B2, w ∈ hurwitz ∧ x = g * w) from
    h (na + nb) a b ha hb (by rw [hna, hnb]; push_cast; ring)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b ha hb hN
    by_cases hb0 : b = 0
    · refine ⟨a, ha, fun x ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨u, v, hu, _, rfl⟩; exact ⟨u, hu, by simp [hb0]⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, 0, hw, hurwitz.zero_mem, by simp [hb0]⟩
    · by_cases ha0 : a = 0
      · refine ⟨b, hb, fun x ↦ ⟨?_, ?_⟩⟩
        · rintro ⟨u, v, _, hv, rfl⟩; exact ⟨v, hv, by simp [ha0]⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨0, w, hurwitz.zero_mem, hw, by simp [ha0]⟩
      · obtain ⟨na', hna'⟩ := hurwitz_nrd_nat ha
        obtain ⟨nb', hnb'⟩ := hurwitz_nrd_nat hb
        rcases le_or_gt (nrd b) (nrd a) with hle | hgt
        · obtain ⟨q, r, hq, hr, hab, hlt⟩ := hurwitz_left_euclidean ha hb hb0
          obtain ⟨nr, hnr⟩ := hurwitz_nrd_nat hr
          have hlt_n : nb' + nr < N := by
            have : (nb' + nr : ℚ) < (N : ℚ) := by linarith
            exact_mod_cast this
          obtain ⟨g, hg, hiff⟩ := ih (nb' + nr) hlt_n b r hb hr (by rw [hnb', hnr]; push_cast; ring)
          refine ⟨g, hg, fun x ↦ ?_⟩
          rw [← hiff x]
          constructor
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨q * u + v, u, hurwitz.add_mem (hurwitz.mul_mem hq hu) hv, hu, ?_⟩
            rw [hab]; noncomm_ring
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨v, u - q * v, hv, hurwitz.sub_mem hu (hurwitz.mul_mem hq hv), ?_⟩
            rw [hab]; noncomm_ring
        · obtain ⟨q, r, hq, hr, hba, hlt⟩ := hurwitz_left_euclidean hb ha ha0
          obtain ⟨nr, hnr⟩ := hurwitz_nrd_nat hr
          have hlt_n : na' + nr < N := by
            have : (na' + nr : ℚ) < (N : ℚ) := by linarith
            exact_mod_cast this
          obtain ⟨g, hg, hiff⟩ := ih (na' + nr) hlt_n a r ha hr (by rw [hna', hnr]; push_cast; ring)
          refine ⟨g, hg, fun x ↦ ?_⟩
          rw [← hiff x]
          constructor
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨u + q * v, v, hurwitz.add_mem hu (hurwitz.mul_mem hq hv), hv, ?_⟩
            rw [hba]; noncomm_ring
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨u - q * v, v, hurwitz.sub_mem hu (hurwitz.mul_mem hq hv), hv, ?_⟩
            rw [hba]; noncomm_ring

lemma hurwitz_right_ideal_finset (s : Finset B2) (hs : ∀ y ∈ s, y ∈ hurwitz) :
    ∃ g : B2, g ∈ hurwitz ∧
      (∀ x, (∃ c : B2 → B2, (∀ y ∈ s, c y ∈ hurwitz) ∧ x = ∑ y ∈ s, y * c y) ↔
        ∃ w : B2, w ∈ hurwitz ∧ x = g * w) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, hurwitz.zero_mem, fun x ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨c, _, rfl⟩; exact ⟨0, hurwitz.zero_mem, by simp⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert a s has ih =>
    have ha : a ∈ hurwitz := hs a (Finset.mem_insert_self a s)
    obtain ⟨g₀, hg₀, hiff₀⟩ := ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨g, hg, hiff⟩ := hurwitz_right_ideal_two ha hg₀
    refine ⟨g, hg, fun x ↦ ?_⟩
    rw [← hiff x]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [Finset.sum_insert has]
      have hsub : ∃ w, w ∈ hurwitz ∧ ∑ y ∈ s, y * c y = g₀ * w :=
        (hiff₀ _).mp ⟨c, fun y hy ↦ hc y (Finset.mem_insert_of_mem hy), rfl⟩
      obtain ⟨w, hw, hw_eq⟩ := hsub
      exact ⟨c a, w, hc a (Finset.mem_insert_self a s), hw, by rw [hw_eq]⟩
    · rintro ⟨u, v, hu, hv, rfl⟩
      obtain ⟨c, hc, hc_eq⟩ := (hiff₀ (g₀ * v)).mpr ⟨v, hv, rfl⟩
      refine ⟨fun y ↦ if y = a then u else c y, fun y hy ↦ ?_, ?_⟩
      · by_cases hya : y = a
        · subst hya; simpa using hu
        · simp only [hya, ↓reduceIte]
          exact hc y ((Finset.mem_insert.mp hy).resolve_left hya)
      · rw [Finset.sum_insert has]; dsimp only
        rw [ite_eq_left rfl, hc_eq]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [ne_of_mem_of_not_mem hy has, ↓reduceIte]

noncomputable def embAlgHom (D : ℤ) (q : B2)
    (hq : sqD D q * sqD D q = ((D : ℚ) : B2)) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B2 where
  toFun x := ((x.re : ℚ) : B2) + x.im • sqD D q
  map_one' := by
    change (((1 : QuadraticAlgebra ℚ (D : ℚ) 0).re : ℚ) : B2) +
      (1 : QuadraticAlgebra ℚ (D : ℚ) 0).im • sqD D q = 1
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    change (((x * y).re : ℚ) : B2) + (x * y).im • sqD D q = _
    have hre : (x * y).re = x.re * y.re + (D : ℚ) * (x.im * y.im) := by
      simp [QuadraticAlgebra.re_mul]; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by
      simp [QuadraticAlgebra.im_mul]
    rw [hre, him]
    have hsmul_sq : (x.im • sqD D q) * (y.im • sqD D q) =
        ((D : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq, smul_smul]
      ext <;> simp; ring
    have hcross1 : ((x.re : ℚ) : B2) * (y.im • sqD D q) = (x.re * y.im) • sqD D q := by
      rw [Algebra.mul_smul_comm]
      ext <;> simp <;> ring
    have hcross2 : (x.im • sqD D q) * ((y.re : ℚ) : B2) = (x.im * y.re) • sqD D q := by
      rw [Algebra.smul_mul_assoc]
      ext <;> simp <;> ring
    have hre_mul : ((x.re * y.re + (D : ℚ) * (x.im * y.im) : ℚ) : B2) =
        ((x.re : ℚ) : B2) * ((y.re : ℚ) : B2) + ((D : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      ext <;> simp
    rw [mul_add, add_mul, add_mul, hsmul_sq, hcross1, hcross2, hre_mul, add_smul]
    abel
  map_zero' := by simp
  map_add' x y := by
    change (((x + y).re : ℚ) : B2) + (x + y).im • sqD D q = _
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ext <;> simp <;> ring
  commutes' r := by ext <;> simp

lemma one_add_omega_div_two_eq (D : ℤ) [Fact (¬ IsSquare (D : ℚ))] :
    (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (D : ℚ) 0)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
  refine div_eq_of_eq_mul (two_ne_zero : (2 : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0) ?_
  rw [mul_two]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num

lemma embAlgHom_omega_half {D : ℤ} (hD : D < 0) {i : Fin 2} {q : B2} (hq : q ∈ Emb D i) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
      have : (0 : ℚ) ≤ r * r := mul_self_nonneg r
      have : (D : ℚ) < 0 := by exact_mod_cast hD
      linarith⟩
    embAlgHom D q (sqD_sq hq) ((1 + QuadraticAlgebra.omega) / 2) =
      q + (((1 - D : ℤ) / 2 : ℚ) : B2) := by
  intro _
  simp only [embAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [one_add_omega_div_two_eq]
  simp only [sqD]
  ext <;> simp; ring

lemma isIntegral_quadratic_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    IsIntegral ℤ x ↔
      ∃ a b : ℤ, x = (a : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) +
        (b : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) * ((1 + QuadraticAlgebra.omega) / 2) := by
  let D : ℤ := -(n : ℤ)
  have hD_neg : D < 0 := by dsimp [D]; omega
  have hD_mod : D % 4 = 1 := by dsimp [D]; omega
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
    have : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    have : (D : ℚ) < 0 := by exact_mod_cast hD_neg
    linarith⟩
  constructor
  · intro hx
    have htr := QuadraticAlgebra.trace_mem_range_of_isIntegral hx
    have hnm := QuadraticAlgebra.norm_mem_range_of_isIntegral hx
    obtain ⟨t, ht⟩ := htr
    obtain ⟨m, hm⟩ := hnm
    have htr_eq : QuadraticAlgebra.trace x = 2 * x.re := by
      simp [QuadraticAlgebra.trace]
    have hnm_eq : QuadraticAlgebra.norm x = x.re ^ 2 - (D : ℚ) * x.im ^ 2 := by
      rw [QuadraticAlgebra.norm_def]; dsimp [D]; ring
    have h2re : 2 * x.re = (t : ℚ) := by
      have : ((t : ℤ) : ℚ) = algebraMap ℤ ℚ t := rfl
      linarith [ht]
    have h4re : 4 * x.re ^ 2 = (t : ℚ) ^ 2 := by
      linear_combination (2 * x.re + t) * h2re
    have hnm' : x.re ^ 2 - (D : ℚ) * x.im ^ 2 = (m : ℚ) := by
      rw [← hnm_eq, ← hm]; rfl
    have h4nm : (t : ℚ) ^ 2 - 4 * (D : ℚ) * x.im ^ 2 = 4 * (m : ℚ) := by
      linarith
    have him_int : ∃ b : ℤ, 2 * x.im = (b : ℚ) := by
      have hsq_q : (2 * x.im) ^ 2 * (n : ℚ) = ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hDn : (D : ℚ) = -(n : ℚ) := by push_cast [D]; ring
        rw [hDn] at h4nm
        push_cast; linear_combination h4nm
      set r := 2 * x.im
      have hnum : (r.num : ℚ) ^ 2 * (n : ℚ) = (r.den : ℚ) ^ 2 * ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        rw [hr] at hsq_q
        field_simp [hden] at hsq_q
        linarith
      have hnum_z : r.num ^ 2 * (n : ℤ) = (r.den : ℤ) ^ 2 * (4 * m - t ^ 2) := by
        exact_mod_cast hnum
      have hden_dvd : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * (n : ℤ) := ⟨4 * m - t ^ 2, by linarith⟩
      have hcop : IsCoprime ((r.den : ℤ) ^ 2) (r.num ^ 2) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using r.reduced.symm.pow 2 2)
      have hden_dvd_n : (r.den : ℤ) ^ 2 ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_left hden_dvd
      have hden_nat : r.den ^ 2 ∣ n := Int.natCast_dvd_natCast.mp hden_dvd_n
      have hden1 : r.den = 1 := by
        by_contra hne
        have hp : ∃ p, p.Prime ∧ p ∣ r.den := Nat.exists_prime_and_dvd hne
        obtain ⟨p, hp, hpd⟩ := hp
        exact hp.not_isUnit (hn_sq p (sq p ▸ (pow_dvd_pow_of_dvd hpd 2).trans hden_nat))
      refine ⟨r.num, ?_⟩
      have : r = (r.num : ℚ) := by
        rw [← Rat.num_div_den r, hden1]; simp
      exact this
    obtain ⟨b, hb⟩ := him_int
    have hpar : (2 : ℤ) ∣ t - b := by
      have hq : ((t ^ 2 - D * b ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
        push_cast
        have hb2 : 4 * (D : ℚ) * x.im ^ 2 = (D : ℚ) * (b : ℚ) ^ 2 := by
          linear_combination (D : ℚ) * (2 * x.im + b) * hb
        linarith
      have hz : t ^ 2 - D * b ^ 2 = 4 * m := by exact_mod_cast hq
      have hmod2 : (t - b) % 2 = 0 := by
        have htb : (t ^ 2 - b ^ 2) % 2 = 0 := by
          have : t ^ 2 - b ^ 2 = (t ^ 2 - D * b ^ 2) + (D - 1) * b ^ 2 := by ring
          rw [this, hz]
          have hDm1 : (D - 1) % 2 = 0 := by dsimp [D]; omega
          have hterm : ((D - 1) * b ^ 2) % 2 = 0 := by rw [Int.mul_emod, hDm1]; simp
          omega
        have : (t - b) * (t + b) % 2 = 0 := by
          have hsq : (t - b) * (t + b) = t ^ 2 - b ^ 2 := by ring
          rw [hsq, htb]
        have hsum_diff : (t + b) % 2 = (t - b) % 2 := by omega
        have : ((t - b) * (t - b)) % 2 = 0 := by
          calc ((t - b) * (t - b)) % 2 = ((t - b) % 2 * ((t - b) % 2)) % 2 := by rw [Int.mul_emod]
            _ = ((t - b) % 2 * ((t + b) % 2)) % 2 := by rw [hsum_diff]
            _ = ((t - b) * (t + b)) % 2 := by rw [← Int.mul_emod]
            _ = 0 := this
        rcases Int.emod_two_eq_zero_or_one (t - b) with h0 | h1
        · exact h0
        · rw [Int.mul_emod, h1] at this; norm_num at this
      exact Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨a, ha⟩ := hpar
    have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := inferInstanceAs (Fact (¬ IsSquare (D : ℚ)))
    have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
        ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
    refine ⟨a, b, ?_⟩
    rw [h1w]
    have haq : (t : ℚ) - b = 2 * a := by exact_mod_cast ha
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, zero_mul, add_zero]
      linarith
  · rintro ⟨a, b, rfl⟩
    refine IsIntegral.add (isIntegral_intCast a) (IsIntegral.mul (isIntegral_intCast b) ?_)
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ((1 - D) / 4 : ℤ), ?_, ?_⟩
    · monicity!
    · have h4 : (D : ℚ) = 1 - 4 * (((1 - D) / 4 : ℤ) : ℚ) := by
        have hdiv : (4 : ℤ) ∣ 1 - D := by omega
        have : (((1 - D) / 4 : ℤ) : ℚ) * 4 = (1 - D : ℚ) := by
          exact_mod_cast Int.ediv_mul_cancel hdiv
        linarith
      have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := inferInstanceAs (Fact (¬ IsSquare (D : ℚ)))
      have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
          ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
      rw [h1w]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          pow_two, QuadraticAlgebra.re_intCast, eq_intCast, QuadraticAlgebra.re_zero]
        have hDn : (D : ℚ) = -((n : ℤ) : ℚ) := Int.cast_neg n
        rw [← hDn]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          pow_two, QuadraticAlgebra.im_intCast, eq_intCast, QuadraticAlgebra.im_zero]
        ring

lemma rat_mem_hurwitz_iff (r : ℚ) : (r : B2) ∈ hurwitz ↔ ∃ z : ℤ, r = z := by
  constructor
  · rintro ⟨c, hc⟩
    have hr : ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := rfl
    have hk : (ofCoord hurB c).imK = ((r : ℚ) : B2).imK := congrArg QuaternionAlgebra.imK hc
    have hre : (ofCoord hurB c).re = ((r : ℚ) : B2).re := congrArg QuaternionAlgebra.re hc
    rw [ofCoord_hurB, hr] at hk hre
    dsimp only at hk hre
    have hc3 : c 3 = 0 := by
      have : (c 3 : ℚ) = 0 := by linarith
      exact_mod_cast this
    refine ⟨c 0, ?_⟩
    rw [hc3] at hre
    simpa using hre.symm
  · rintro ⟨z, rfl⟩
    exact hurwitz.algebraMap_mem z

lemma embAlgHom_mem_ord {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embAlgHom (-(n : ℤ)) q (sqD_sq hq) (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ∈ ord i := by
  have hint : IsIntegral ℤ (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :=
    (NumberField.RingOfIntegers.isIntegral α).algebraMap
  obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 _).mp hint
  rw [hab]
  erw [map_add, map_mul, map_intCast, map_intCast]
  have h1w_eq : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
      ⟨1 / 2, 1 / 2⟩ := by
    refine div_eq_of_eq_mul (two_ne_zero : (2 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ≠ 0) ?_
    rw [mul_two]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
  have h_eval_half : (((({ re := (1 : ℚ) / 2, im := 1 / 2 } : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).re : ℚ) : B2) +
      ({ re := (1 : ℚ) / 2, im := 1 / 2 } : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).im • sqD (-(n : ℤ)) q) =
      q + (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) := by
    rw [sqD]
    ext <;> simp; ring
  simp only [embAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h1w_eq, h_eval_half]
  have hmem_int : ∀ z : ℤ, ((z : ℚ) : B2) ∈ ord i := fun z ↦ by
    have : ((z : ℚ) : B2) = algebraMap ℤ B2 z := rfl
    rw [this]; exact (ord i).algebraMap_mem z
  have hdiv : (2 : ℤ) ∣ 1 - -(n : ℤ) := by omega
  have hhalf_mem : (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) ∈ ord i := by
    have hq_eq : ((1 - -(n : ℤ) : ℤ) / 2 : ℚ) = (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ) := by
      have hmul : (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ) * 2 = ((1 - -(n : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel hdiv
      linarith
    rw [hq_eq]
    exact hmem_int _
  exact (ord i).add_mem (hmem_int a) ((ord i).mul_mem (hmem_int b) ((ord i).add_mem hq.1 hhalf_mem))

lemma embAlgHom_mem_hurwitz_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embAlgHom (-(n : ℤ)) q (sqD_sq hq) x ∈ hurwitz ↔ IsIntegral ℤ x := by
  constructor
  · intro hy
    set y := embAlgHom (-(n : ℤ)) q (sqD_sq hq) x
    have hD_neg : (-(n : ℤ) : ℤ) < 0 := by omega
    have hre_sqD : (sqD (-(n : ℤ)) q).re = 0 := sqD_re hD_neg hq
    have hstar_sqD : star (sqD (-(n : ℤ)) q) = -sqD (-(n : ℤ)) q := by
      ext <;> simp [hre_sqD]
    have hy_add : y + star y = ((2 * x.re : ℚ) : B2) := by
      change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q) +
        star (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q) = ((2 * x.re : ℚ) : B2)
      rw [star_add, Quaternion.star_smul, hstar_sqD, star_ratCast]
      ext <;> simp; ring
    have h2re_hur : ((2 * x.re : ℚ) : B2) ∈ hurwitz := by
      rw [← hy_add]; exact hurwitz.add_mem hy (star_mem_hurwitz hy)
    obtain ⟨t, ht⟩ := (rat_mem_hurwitz_iff (2 * x.re)).mp h2re_hur
    obtain ⟨m, hm⟩ := hurwitz_nrd_nat hy
    have hnrd_y : nrd y = x.re ^ 2 - ((-(n : ℤ) : ℤ) : ℚ) * x.im ^ 2 := by
      have hn_sqD : nrd (sqD (-(n : ℤ)) q) = -((-(n : ℤ) : ℤ) : ℚ) := nrd_sqD hD_neg hq
      have hre_y : y.re = x.re := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).re = x.re
        simp [hre_sqD]
      have himI_y : y.imI = x.im * (sqD (-(n : ℤ)) q).imI := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imI = _
        simp
      have himJ_y : y.imJ = x.im * (sqD (-(n : ℤ)) q).imJ := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imJ = _
        simp
      have himK_y : y.imK = x.im * (sqD (-(n : ℤ)) q).imK := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imK = _
        simp
      simp only [nrd, hre_y, himI_y, himJ_y, himK_y]
      simp only [nrd, hre_sqD, zero_pow two_ne_zero] at hn_sqD
      nlinarith
    -- Now `2 * x.re = t` and `x.re^2 + n * x.im^2 = m` gives `IsIntegral ℤ x`!
    have h2re : 2 * x.re = (t : ℚ) := ht
    have h4re : 4 * x.re ^ 2 = (t : ℚ) ^ 2 := by linear_combination (2 * x.re + t) * h2re
    have h4nm : (t : ℚ) ^ 2 + 4 * (n : ℚ) * x.im ^ 2 = 4 * (m : ℚ) := by
      have hm' : x.re ^ 2 + (n : ℚ) * x.im ^ 2 = (m : ℚ) := by
        rw [← hm, hnrd_y]; push_cast; ring
      linarith
    have him_int : ∃ b : ℤ, 2 * x.im = (b : ℚ) := by
      have hsq_q : (2 * x.im) ^ 2 * (n : ℚ) = ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        push_cast; linear_combination h4nm
      set r := 2 * x.im
      have hnum : (r.num : ℚ) ^ 2 * (n : ℚ) = (r.den : ℚ) ^ 2 * ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        rw [hr] at hsq_q; field_simp [hden] at hsq_q; linarith
      have hnum_z : r.num ^ 2 * (n : ℤ) = (r.den : ℤ) ^ 2 * (4 * m - t ^ 2) := by
        exact_mod_cast hnum
      have hden_dvd : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * (n : ℤ) := ⟨4 * m - t ^ 2, by linarith⟩
      have hcop : IsCoprime ((r.den : ℤ) ^ 2) (r.num ^ 2) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using r.reduced.symm.pow 2 2)
      have hden_nat : r.den ^ 2 ∣ n :=
        Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left hden_dvd)
      have hden1 : r.den = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hn_sq p (sq p ▸ (pow_dvd_pow_of_dvd hpd 2).trans hden_nat))
      refine ⟨r.num, ?_⟩
      rw [← Rat.num_div_den r, hden1]; simp
    obtain ⟨b, hb⟩ := him_int
    have hpar : (2 : ℤ) ∣ t - b := by
      have hq : ((t ^ 2 + (n : ℤ) * b ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
        push_cast
        have hb2 : 4 * (n : ℚ) * x.im ^ 2 = (n : ℚ) * (b : ℚ) ^ 2 := by
          linear_combination (n : ℚ) * (2 * x.im + b) * hb
        linarith
      have hz : t ^ 2 + (n : ℤ) * b ^ 2 = 4 * m := by exact_mod_cast hq
      have hmod2 : (t - b) % 2 = 0 := by
        have htb : (t ^ 2 - b ^ 2) % 2 = 0 := by
          have : t ^ 2 - b ^ 2 = (t ^ 2 + (n : ℤ) * b ^ 2) - (n + 1 : ℤ) * b ^ 2 := by ring
          rw [this, hz]
          have hn1 : ((n + 1 : ℤ)) % 2 = 0 := by omega
          have hterm : ((n + 1 : ℤ) * b ^ 2) % 2 = 0 := by rw [Int.mul_emod, hn1]; simp
          omega
        have : (t - b) * (t + b) % 2 = 0 := by
          have hsq : (t - b) * (t + b) = t ^ 2 - b ^ 2 := by ring
          rw [hsq, htb]
        have hsum_diff : (t + b) % 2 = (t - b) % 2 := by omega
        have : ((t - b) * (t - b)) % 2 = 0 := by
          calc ((t - b) * (t - b)) % 2 = ((t - b) % 2 * ((t - b) % 2)) % 2 := by rw [Int.mul_emod]
            _ = ((t - b) % 2 * ((t + b) % 2)) % 2 := by rw [hsum_diff]
            _ = ((t - b) * (t + b)) % 2 := by rw [← Int.mul_emod]
            _ = 0 := this
        rcases Int.emod_two_eq_zero_or_one (t - b) with h0 | h1
        · exact h0
        · rw [Int.mul_emod, h1] at this; norm_num at this
      exact Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨a, ha⟩ := hpar
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
      have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
      have h2 : ((-(n : ℤ) : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega : -(n : ℤ) < 0)
      linarith⟩
    have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
        ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
    refine (isIntegral_quadratic_iff hn_sq hn8 x).mpr ⟨a, b, ?_⟩
    rw [h1w]
    have haq : (t : ℚ) - b = 2 * a := by exact_mod_cast ha
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, zero_mul, add_zero]
      linarith
  · intro hx
    have hmem := embAlgHom_mem_ord hn_sq hn8 hq ⟨x, hx⟩
    exact ord_le_hurwitz i hmem

lemma span_two_isPrime {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}).IsPrime := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := by
      simpa using (inferInstance : Fact (¬ IsSquare (-(n : ℤ) : ℚ)))
    exact one_add_omega_div_two_eq (-(n : ℤ))
  have hmem_span : ∀ α : 𝓞 K, α ∈ Ideal.span {(2 : 𝓞 K)} ↔
      ∃ a b : ℤ, (α : K) = ((2 * a : ℤ) : K) + ((2 * b : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2) := by
    intro α
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (γ : K)).mp
        (NumberField.RingOfIntegers.isIntegral γ).algebraMap
      refine ⟨a, b, ?_⟩
      have hα : (α : K) = 2 * (γ : K) := by
        have := congrArg (algebraMap (𝓞 K) K) hγ
        exact this
      rw [hα, hab]; push_cast; ring
    · rintro ⟨a, b, hα⟩
      have hint : IsIntegral ℤ ((a : K) + (b : K) * ((1 + QuadraticAlgebra.omega) / 2)) :=
        (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨a, b, rfl⟩
      refine ⟨⟨_, hint⟩, ?_⟩
      ext1
      change (α : K) = 2 * ((a : K) + (b : K) * ((1 + QuadraticAlgebra.omega) / 2))
      rw [hα]; push_cast; ring
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := (hmem_span 1).mp h1
    change (1 : K) = _ at hab
    rw [h1w] at hab
    have him := congrArg QuadraticAlgebra.im hab
    have hre := congrArg QuadraticAlgebra.re hab
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast] at hre
    rw [QuadraticAlgebra.im_one, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.im_intCast] at him
    dsimp only at hre him
    push_cast at hre him
    have hb0 : b = 0 := by
      have : ((b : ℤ) : ℚ) = 0 := by linarith
      exact_mod_cast this
    have ha : (2 * a : ℤ) = 1 := by
      have : ((2 * a : ℤ) : ℚ) = 1 := by rw [hb0] at hre; push_cast at hre ⊢; linarith
      exact_mod_cast this
    omega
  · intro α β hαβ
    obtain ⟨a₁, b₁, ha₁⟩ := (isIntegral_quadratic_iff hn_sq hn8 (α : K)).mp
      (NumberField.RingOfIntegers.isIntegral α).algebraMap
    obtain ⟨a₂, b₂, ha₂⟩ := (isIntegral_quadratic_iff hn_sq hn8 (β : K)).mp
      (NumberField.RingOfIntegers.isIntegral β).algebraMap
    obtain ⟨c, d, hcd⟩ := (hmem_span (α * β)).mp hαβ
    have hmul : (α : K) * (β : K) =
        ((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2) := by
      simpa using hcd
    rw [ha₁, ha₂, h1w] at hmul
    have hre := congrArg QuadraticAlgebra.re hmul
    have him := congrArg QuadraticAlgebra.im hmul
    have hrhs_re : (((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ⟨1 / 2, 1 / 2⟩).re =
        (2 * c : ℚ) + (2 * d : ℚ) * (1 / 2) := by
      rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      dsimp only; push_cast; ring
    have hrhs_im : (((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ⟨1 / 2, 1 / 2⟩).im =
        (2 * d : ℚ) * (1 / 2) := by
      rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_intCast]
      dsimp only; push_cast; ring
    rw [hrhs_re] at hre
    rw [hrhs_im] at him
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      zero_mul, add_zero] at hre him
    have hq_re : (4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ)) : ℤ) =
        8 * c + 4 * d := by
      have hre' : ((4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ)) : ℤ) : ℚ) =
          ((8 * c + 4 * d : ℤ) : ℚ) := by
        push_cast at hre ⊢; linarith
      exact_mod_cast hre'
    have hq_im : (2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂ : ℤ) = 4 * d := by
      have him' : ((2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂ : ℤ) : ℚ) = ((4 * d : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast him'
    have hmod_re : (a₁ * a₂ + b₁ * b₂) % 2 = 0 := by
      have hk : (8 : ℤ) ∣ 4 * a₁ * a₂ - b₁ * b₂ * (n + 1 : ℤ) := by
        have : 4 * a₁ * a₂ - b₁ * b₂ * (n + 1 : ℤ) =
            (4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ))) -
            (2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂) := by ring
        rw [this, hq_re, hq_im]
        exact ⟨c, by ring⟩
      obtain ⟨k, hk⟩ := hk
      have hn1_odd : ((n + 1 : ℤ) / 4) % 2 = 1 := by omega
      have h4div : (n + 1 : ℤ) = 4 * ((n + 1 : ℤ) / 4) := by omega
      rw [h4div] at hk
      have hmod2' : (a₁ * a₂ - b₁ * b₂ * ((n + 1 : ℤ) / 4)) = 2 * k := by linarith
      have hmul2 : (b₁ * b₂ * ((n + 1 : ℤ) / 4)) % 2 = (b₁ * b₂) % 2 := by
        rw [Int.mul_emod, hn1_odd]; simp
      omega
    have hmod_im : (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) % 2 = 0 :=
      Int.emod_eq_zero_of_dvd ⟨d, by linarith⟩
    rcases Int.emod_two_eq_zero_or_one a₁ with ha1 | ha1 <;>
    rcases Int.emod_two_eq_zero_or_one b₁ with hb1 | hb1 <;>
    rcases Int.emod_two_eq_zero_or_one a₂ with ha2 | ha2 <;>
    rcases Int.emod_two_eq_zero_or_one b₂ with hb2 | hb2
    all_goals
      try
        (left; rw [hmem_span]; refine ⟨a₁ / 2, b₁ / 2, ?_⟩; rw [ha₁]
         have ha1' : (2 * (a₁ / 2) : ℤ) = a₁ := by omega
         have hb1' : (2 * (b₁ / 2) : ℤ) = b₁ := by omega
         rw [ha1', hb1'])
      try
        (right; rw [hmem_span]; refine ⟨a₂ / 2, b₂ / 2, ?_⟩; rw [ha₂]
         have ha2' : (2 * (a₂ / 2) : ℤ) = a₂ := by omega
         have hb2' : (2 * (b₂ / 2) : ℤ) = b₂ := by omega
         rw [ha2', hb2'])
    -- For the remaining impossible cases where neither is (0,0) mod 2:
    all_goals
      exfalso
      have hre_0 : (a₁ * a₂ + b₁ * b₂) % 2 = (a₁ % 2 * (a₂ % 2) + b₁ % 2 * (b₂ % 2)) % 2 := by
        simp [Int.add_emod, Int.mul_emod]
      have him_0 : (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) % 2 =
          (a₁ % 2 * (b₂ % 2) + b₁ % 2 * (a₂ % 2) + b₁ % 2 * (b₂ % 2)) % 2 := by
        simp [Int.add_emod, Int.mul_emod]
      rw [ha1, hb1, ha2, hb2] at hre_0 him_0
      omega

lemma odd_norm_rep_of_classGroup {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let p₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hp₂_prime : p₂.IsPrime := span_two_isPrime hn_sq hn8
  have hp₂_ne : p₂ ≠ ⊥ := by
    dsimp [p₂]
    rw [Ideal.span_singleton_eq_bot]
    norm_num
  have hp₂_norm : 1 < Ideal.absNorm p₂ := by
    have h2ne : (2 : 𝓞 K) ≠ 0 := by norm_num
    have hn2 : Ideal.absNorm p₂ = (Algebra.norm ℤ (2 : 𝓞 K)).natAbs :=
      Ideal.absNorm_span_singleton 2
    have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
      have h2eq : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := rfl
      rw [h2eq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this
        exact_mod_cast this
      rw [hfin]; norm_num
    rw [hn2, hnorm2]; norm_num
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm (I : Ideal (𝓞 K)) = m →
      ClassGroup.mk0 I = A →
      ∃ J : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 J = A ∧ Odd (Ideal.absNorm (J : Ideal (𝓞 K))) by
    obtain ⟨I₀, hI₀⟩ := ClassGroup.mk0_surjective A
    exact h (Ideal.absNorm (I₀ : Ideal (𝓞 K))) I₀ rfl hI₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA
    by_cases hodd : Odd (Ideal.absNorm (I : Ideal (𝓞 K)))
    · exact ⟨I, hIA, hodd⟩
    · have h2dvd : 2 ∣ Ideal.absNorm (I : Ideal (𝓞 K)) :=
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
      have hprod : (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).prod =
          (I : Ideal (𝓞 K)) := by
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
        have hu1 : u = 1 := Subsingleton.elim u 1
        simpa [hu1] using hu
      have hnorm_prod : Ideal.absNorm (I : Ideal (𝓞 K)) =
          ((UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod, map_multiset_prod]
      rw [hnorm_prod] at h2dvd
      have hmult : ∀ M : Multiset (Ideal (𝓞 K)), 2 ∣ (M.map Ideal.absNorm).prod →
          ∃ 𝔭 ∈ M, 2 ∣ Ideal.absNorm 𝔭 := by
        intro M hM
        induction M using Multiset.induction with
        | empty => simp at hM
        | @cons a M ihM =>
          rw [Multiset.map_cons, Multiset.prod_cons] at hM
          rcases Nat.prime_two.dvd_mul.mp hM with ha | hM'
          · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
          · obtain ⟨𝔭, h𝔭, h2⟩ := ihM hM'
            exact ⟨𝔭, Multiset.mem_cons_of_mem h𝔭, h2⟩
      obtain ⟨𝔭, h𝔭_mem, hq2⟩ := hmult _ h2dvd
      have h𝔭_prime : 𝔭.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭_mem)
      have h2_mem_𝔭 : (2 : 𝓞 K) ∈ 𝔭 := by
        have hcard : 2 ∣ Nat.card (𝓞 K ⧸ 𝔭) := by
          rw [← Ideal.absNorm_eq_natCard]
          exact hq2
        have h𝔭_ne : 𝔭 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭_mem).ne_zero
        have h𝔭_pos : Ideal.absNorm 𝔭 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne
        have : Finite (𝓞 K ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
          rw [← Ideal.absNorm_eq_natCard]; exact h𝔭_pos)
        have := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
        rw [Nat.card_eq_fintype_card] at hcard
        obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hcard
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hx
        have h2x : (2 : 𝓞 K ⧸ 𝔭) * x = 0 := by
          rw [show (2 : 𝓞 K ⧸ 𝔭) * x = 2 • x by rw [nsmul_eq_mul, Nat.cast_ofNat],
            ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
        have : IsDomain (𝓞 K ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
        rcases mul_eq_zero.mp h2x with h20 | hx0'
        · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h20)
        · exact absurd hx0' hx0
      have hp₂_le : p₂ ≤ 𝔭 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2_mem_𝔭)
      have hp₂_max : p₂.IsMaximal := hp₂_prime.isMaximal hp₂_ne
      have hp₂_eq : p₂ = 𝔭 := hp₂_max.eq_of_le h𝔭_prime.ne_top hp₂_le
      have hp₂_dvd : p₂ ∣ (I : Ideal (𝓞 K)) := by
        rw [hp₂_eq]
        exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔭_mem
      obtain ⟨J, hJ⟩ := hp₂_dvd
      have hJ_ne : J ≠ ⊥ := by
        intro h0; subst h0; simp at hJ; exact hI_ne hJ
      let J₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
      have hJ_norm : Ideal.absNorm J < m := by
        have hmul_norm : Ideal.absNorm (I : Ideal (𝓞 K)) = Ideal.absNorm p₂ * Ideal.absNorm J := by
          rw [hJ, map_mul]
        have hJ_pos : 0 < Ideal.absNorm J :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ_ne)
        rw [hm] at hmul_norm
        nlinarith
      have hJ_class : ClassGroup.mk0 J₀ = A := by
        rw [← hIA]
        have hmk : ClassGroup.mk0 I = ClassGroup.mk0 ⟨p₂, mem_nonZeroDivisors_of_ne_zero hp₂_ne⟩ *
            ClassGroup.mk0 J₀ := by
          rw [← map_mul]; congr 1; ext1; exact hJ
        have hp₂_one : ClassGroup.mk0 ⟨p₂, mem_nonZeroDivisors_of_ne_zero hp₂_ne⟩ = 1 :=
          (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hp₂_ne)).mpr ⟨⟨2, rfl⟩⟩
        rw [hmk, hp₂_one, one_mul]
      exact ih (Ideal.absNorm J) hJ_norm J₀ rfl hJ_class

lemma R2_unit_eq_pm_one {u : B2} (hu : u ∈ R2) (hnu : nrd u = 1) :
    u = 1 ∨ u = -1 := by
  obtain ⟨x, rfl⟩ := hu
  have h4 : (2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 +
      (-3 * x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 4 := by
    have hq : (((2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 +
        (-3 * x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 4 := by
      have := hnu; rw [ofCoord_R2, nrd] at this; push_cast; linarith
    exact_mod_cast hq
  have hx1_le : x 1 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (-3 * x 1 + 8 * x 2),
      sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx1_bd : -2 ≤ x 1 ∧ x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2_bd : (-3 * x 1 + 8 * x 2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have h3_bd : (-3 * x 1 + 8 * x 3) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2)]
  have h0_bd : (2 * x 0 - x 1) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx2_bd : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
    have : -2 ≤ -3 * x 1 + 8 * x 2 ∧ -3 * x 1 + 8 * x 2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx3_bd : -1 ≤ x 3 ∧ x 3 ≤ 1 := by
    have : -2 ≤ -3 * x 1 + 8 * x 3 ∧ -3 * x 1 + 8 * x 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx0_bd : -2 ≤ x 0 ∧ x 0 ≤ 2 := by
    have : -2 ≤ 2 * x 0 - x 1 ∧ 2 * x 0 - x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx1_0 : x 1 = 0 := by
    rcases hx1_bd with ⟨h1, h2⟩
    interval_cases h : x 1 <;> rcases hx2_bd with ⟨a2, b2⟩ <;> interval_cases h2' : x 2 <;>
      first | rfl | nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx2_0 : x 2 = 0 := by
    rw [hx1_0] at h2_bd
    rcases hx2_bd with ⟨a2, b2⟩; interval_cases x 2 <;> first | rfl | norm_num at h2_bd
  have hx3_0 : x 3 = 0 := by
    rw [hx1_0] at h3_bd
    rcases hx3_bd with ⟨a3, b3⟩; interval_cases x 3 <;> first | rfl | norm_num at h3_bd
  rw [hx1_0, hx2_0, hx3_0] at h4
  have hx0_pm : x 0 = 1 ∨ x 0 = -1 := by
    rcases hx0_bd with ⟨a0, b0⟩; interval_cases x 0 <;> norm_num at h4 <;> simp
  rcases hx0_pm with h | h
  · left; rw [ofCoord_R2, hx1_0, hx2_0, hx3_0, h]; ext <;> simp
  · right; rw [ofCoord_R2, hx1_0, hx2_0, hx3_0, h]; ext <;> simp

noncomputable def omR1 : B2 := ofCoord basisR1 ![0, 1, 0, 0]

lemma omR1_mem : omR1 ∈ R1 := ⟨![0, 1, 0, 0], rfl⟩

lemma omR1_nrd : nrd omR1 = 1 := by
  rw [omR1, ofCoord_R1, nrd]; norm_num

lemma omR1_cube : omR1 * omR1 * omR1 = 1 := by
  rw [omR1, ofCoord_R1]; ext <;> simp <;> norm_num

lemma R1_unit_eq {u : B2} (hu : u ∈ R1) (hnu : nrd u = 1) :
    u = 1 ∨ u = -1 ∨ u = omR1 ∨ u = -omR1 ∨ u = omR1 * omR1 ∨ u = -(omR1 * omR1) := by
  obtain ⟨x, rfl⟩ := hu
  have h4 : (2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 +
      (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 4 := by
    have hq : (((2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 +
        (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 4 := by
      have := hnu; rw [ofCoord_R1, nrd] at this; push_cast; linarith
    exact_mod_cast hq
  have hx1_le : x 1 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  have h2_le : (x 1 + 8 * x 2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 3)]
  have h3_le : (x 1 + 8 * x 3) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 2)]
  have h0_le : (2 * x 0 - x 1) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  have hx1_bd : -2 ≤ x 1 ∧ x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2_bd : -2 ≤ x 1 + 8 * x 2 ∧ x 1 + 8 * x 2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h3_bd : -2 ≤ x 1 + 8 * x 3 ∧ x 1 + 8 * x 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h0_bd : -2 ≤ 2 * x 0 - x 1 ∧ 2 * x 0 - x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx2_0 : x 2 = 0 := by omega
  have hx3_0 : x 3 = 0 := by omega
  rw [hx2_0, hx3_0] at h4
  have hx0_bd : -2 ≤ x 0 ∧ x 0 ≤ 2 := by omega
  rcases hx1_bd with ⟨a1, b1⟩
  rcases hx0_bd with ⟨a0, b0⟩
  interval_cases hx1v : x 1 <;> interval_cases hx0v : x 0 <;> norm_num at h4
  · right; right; right; right; left
    rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp <;> norm_num
  · right; right; right; left; rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]
    ext <;> simp <;> norm_num
  · right; left; rw [ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · left; rw [ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · right; right; left; rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · right; right; right; right; right
    rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp <;> norm_num

lemma unit_mul_embPos_mem {n : ℕ} {i : Fin 2} {q u : B2}
    (hq : q ∈ EmbPos n i) (hu : u ∈ ord i) (hnu : nrd u = 1) :
    u * q * star u ∈ EmbPos n i := by
  have hstar_u : star u ∈ ord i := by
    fin_cases i
    · exact star_mem_R1_pub hu
    · exact star_mem_R2_pub hu
  have hustar : u * star u = 1 := by
    have := mul_star_eq_nrd u; rw [hnu] at this; exact this
  have hstaru : star u * u = 1 := by
    have := nrd_star_B2 u
    have h1 := mul_star_eq_nrd (star u)
    rw [this, hnu, star_star] at h1
    exact h1
  refine ⟨⟨(ord i).mul_mem ((ord i).mul_mem hu hq.1.1) hstar_u, ?_⟩, ?_⟩
  · have hq2 := hq.1.2
    have hmul_u : (u * q * star u) * (u * q * star u) = u * (q * q) * star u := by
      calc (u * q * star u) * (u * q * star u)
          = u * q * (star u * u) * q * star u := by simp only [mul_assoc]
        _ = u * (q * q) * star u := by rw [hstaru, mul_one]; simp only [mul_assoc]
    have hsmul_u : (((-(n : ℤ) : ℤ) : ℚ)) • (u * q * star u) =
        u * ((((-(n : ℤ) : ℤ) : ℚ)) • q) * star u := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hconst_u : ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) =
        u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * star u := by
      have hc : ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * u =
          u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) := by
        ext <;> simp <;> ring
      calc ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)
          = ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * (u * star u) := by
            rw [hustar, mul_one]
        _ = (u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)) * star u := by
            rw [← mul_assoc, hc]
    have hq2' : q * q - (((-(n : ℤ) : ℤ) : ℚ)) • q +
        ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) = 0 := by
      convert hq2 using 2
    rw [hmul_u, hsmul_u, hconst_u]
    calc u * (q * q) * star u - u * ((((-(n : ℤ) : ℤ) : ℚ)) • q) * star u +
          u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * star u
        = u * (q * q - (((-(n : ℤ) : ℤ) : ℚ)) • q +
            ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)) * star u := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
      _ = u * 0 * star u := by rw [hq2']
      _ = 0 := by simp
  · have hsq_conj : sqD (-(n : ℤ)) (u * q * star u) = u * sqD (-(n : ℤ)) q * star u := by
      simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hc : u * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have hcomm : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          ext <;> simp <;> ring
        calc u * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u
            = (((-(n : ℤ) : ℤ) : ℚ) : B2) * u * star u := by rw [← hcomm]
          _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) * (u * star u) := mul_assoc _ _ _
          _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by rw [hustar, mul_one]
      rw [hc]
    dsimp only [orientPos]
    rw [hsq_conj]
    obtain ⟨z, hz, hz4⟩ := hq.2
    fin_cases i
    · obtain ⟨x, hx⟩ := hq.1.1
      have himI : (sqD (-(n : ℤ)) q).imI = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have himJ : (sqD (-(n : ℤ)) q).imJ = ((x 1 + 8 * x 3 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have himK : (sqD (-(n : ℤ)) q).imK = ((x 1 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have hz_eq : z = x 1 + 8 * x 2 := by
        have : (z : ℚ) = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by linarith
        exact_mod_cast this
      have hx1_4 : x 1 % 4 = 1 := by omega
      have hj4 : (x 1 + 8 * x 3) % 4 = 1 := by omega
      have hconj_om : (omR1 * sqD (-(n : ℤ)) q * star omR1).imI = (sqD (-(n : ℤ)) q).imJ := by
        rw [omR1, ofCoord_R1]
        simp [sqD]
        ring
      have hconj_om2 :
          ((omR1 * omR1) * sqD (-(n : ℤ)) q * star (omR1 * omR1)).imI = (sqD (-(n : ℤ)) q).imK := by
        rw [omR1, ofCoord_R1]; simp [sqD]; ring
      rcases R1_unit_eq hu hnu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨x 1 + 8 * x 3, by rw [hconj_om, himJ], hj4⟩
      · exact ⟨x 1 + 8 * x 3, by
          have hneg : (-omR1) * sqD (-(n : ℤ)) q * star (-omR1) =
              omR1 * sqD (-(n : ℤ)) q * star omR1 := by simp
          rw [hneg, hconj_om, himJ], hj4⟩
      · exact ⟨x 1, by rw [hconj_om2, himK], hx1_4⟩
      · exact ⟨x 1, by
          have hneg : (-(omR1 * omR1)) * sqD (-(n : ℤ)) q * star (-(omR1 * omR1)) =
              (omR1 * omR1) * sqD (-(n : ℤ)) q * star (omR1 * omR1) := by simp
          rw [hneg, hconj_om2, himK], hx1_4⟩
    · rcases R2_unit_eq_pm_one hu hnu with rfl | rfl
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨z, by simpa using hz, hz4⟩

def EmbPosEquiv (n : ℕ) : Setoid (Σ i : Fin 2, EmbPos n i) where
  r a b := a.1 = b.1 ∧ ∃ u ∈ ord a.1, nrd u = 1 ∧ u * a.2.1 * star u = b.2.1
  iseqv :=
    { refl := fun a ↦ ⟨rfl, 1, (ord a.1).one_mem, by simp [nrd], by simp⟩
      symm := by
        rintro ⟨i, q₁⟩ ⟨j, q₂⟩ ⟨rfl, u, hu, hnu, hconj⟩
        have hsu : star u ∈ ord i := by
          fin_cases i
          · exact star_mem_R1_pub hu
          · exact star_mem_R2_pub hu
        have hnsu : nrd (star u) = 1 := by rw [nrd_star_B2, hnu]
        have hu1 : u * star u = 1 := by have := mul_star_eq_nrd u; rw [hnu] at this; exact this
        have hu2 : star u * u = 1 := by
          have := mul_star_eq_nrd (star u); rw [hnsu, star_star] at this; exact this
        refine ⟨rfl, star u, hsu, hnsu, ?_⟩
        calc star u * q₂.1 * star (star u) = star u * (u * q₁.1 * star u) * u := by
              rw [← hconj, star_star]
          _ = (star u * u) * q₁.1 * (star u * u) := by simp only [mul_assoc]
          _ = q₁.1 := by rw [hu2, one_mul, mul_one]
      trans := by
        rintro ⟨i, q₁⟩ ⟨j, q₂⟩ ⟨k, q₃⟩ ⟨rfl, u₁, hu₁, hnu₁, hc₁⟩ ⟨rfl, u₂, hu₂, hnu₂, hc₂⟩
        refine ⟨rfl, u₂ * u₁, (ord i).mul_mem hu₂ hu₁, by rw [nrd_mul_B2', hnu₂, hnu₁, mul_one], ?_⟩
        calc (u₂ * u₁) * q₁.1 * star (u₂ * u₁)
            = u₂ * (u₁ * q₁.1 * star u₁) * star u₂ := by rw [star_mul]; simp only [mul_assoc]
          _ = q₃.1 := by rw [hc₁, hc₂] }

def X (n : ℕ) : Type := Quotient (EmbPosEquiv n)

lemma embPos_finite_of_mod8 {n : ℕ} (hn8 : n % 8 = 3) (i : Fin 2) :
    (EmbPos n i).Finite := by
  fin_cases i
  · exact (embPos0_ncard hn8).1
  · exact (embPos1_ncard hn8).1

lemma X_finite {n : ℕ} (hn8 : n % 8 = 3) : Finite (X n) := by
  have : ∀ i : Fin 2, Finite (EmbPos n i) := fun i ↦ (embPos_finite_of_mod8 hn8 i).to_subtype
  have : Finite (Σ i : Fin 2, EmbPos n i) := Finite.instSigma
  exact Quotient.finite (EmbPosEquiv n)

lemma classNumber_quadratic_congr {a b : ℚ} (h : a = b)
    [Fact (∀ r : ℚ, r ^ 2 ≠ a + 0 * r)] [Fact (∀ r : ℚ, r ^ 2 ≠ b + 0 * r)] :
    NumberField.classNumber (QuadraticAlgebra ℚ a 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ b 0) := by
  subst h; congr!

lemma natCard_X_eq_classNumber {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    Nat.card (X n) = NumberField.classNumber (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := by
  have : Finite (X n) := X_finite hn8
  let f : (i : Fin 2) → EmbPos n i → X n := fun i q ↦ Quotient.mk (EmbPosEquiv n) ⟨i, q⟩
  let X0 : Set (X n) := Set.range (f 0)
  let X1 : Set (X n) := Set.range (f 1)
  have hdisj : Disjoint X0 X1 := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨q0, rfl⟩, ⟨q1, hq⟩⟩
    have := (Quotient.eq (r := EmbPosEquiv n)).mp hq
    exact absurd this.1.symm Fin.zero_ne_one
  have huniv : X0 ∪ X1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    induction x using Quotient.ind with
    | _ a =>
      rcases a with ⟨i, q⟩
      fin_cases i
      · left; exact ⟨q, rfl⟩
      · right; exact ⟨q, rfl⟩
  have hcard_sum : Nat.card (X n) = X0.ncard + X1.ncard := by
    rw [← Set.ncard_univ (α := X n), ← huniv, Set.ncard_union_eq hdisj
      (Set.toFinite X0) (Set.toFinite X1)]
  have hX1_card : X1.ncard = (EmbPos n 1).ncard := by
    have hinj : Function.Injective (f 1) := by
      rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
      have heq := (Quotient.eq (r := EmbPosEquiv n)).mp h
      obtain ⟨_, u, hu, hnu, hconj⟩ := heq
      rcases R2_unit_eq_pm_one hu hnu with rfl | rfl <;>
        · simp only [one_mul, mul_one, star_one, neg_mul, mul_neg, star_neg, neg_neg] at hconj
          exact Subtype.ext hconj
    have : Finite (EmbPos n 1) := (embPos1_ncard hn8).1.to_subtype
    have h1 : X1 = Set.range (f 1) := rfl
    rw [h1, Set.ncard_range_of_injective hinj, ← Set.ncard_univ (α := EmbPos n 1)]
    exact Set.ncard_congr (fun x _ ↦ x.1) (fun x _ ↦ x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩)
  have heq_cls := e1_div_six_add_e2_div_two hn_sq hn8 (isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
  have he1 := (embPos0_ncard hn8).2
  have he2 := (embPos1_ncard hn8).2
  by_cases hn3 : n = 3
  · subst hn3
    have hr3_3 : TauTrack.HurwitzQuaternions.LatticeShells.r3 3 = 8 := by
      rw [TauTrack.HurwitzQuaternions.LatticeShells.r3]
      let g3 : (Fin 3 → Bool) → (Fin 3 → ℤ) :=
        fun s i ↦ if s i then (1 : ℤ) else -1
      have hginj : Function.Injective g3 := by
        intro s₁ s₂ h
        ext i
        have hi := congrFun h i
        by_cases h1 : s₁ i <;> by_cases h2 : s₂ i <;> simp_all [g3]
      have hsub : TauTrack.HurwitzQuaternions.LatticeShells.shell 3 = Finset.univ.image g3 := by
        ext k
        rw [TauTrack.HurwitzQuaternions.LatticeShells.shell, Finset.mem_filter, Finset.mem_image]
        constructor
        · intro ⟨_, hk_norm⟩
          rw [TauTrack.HurwitzQuaternions.LatticeShells.normSq] at hk_norm
          have hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 3 := by
            have hz : ((∑ i : Fin 3, (k i).natAbs ^ 2 : ℕ) : ℤ) = 3 := by exact_mod_cast hk_norm
            simpa [Fin.sum_univ_three, sq_abs] using hz
          have h3sq_1 : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 → x = 1 ∨ x = -1 := by
            intro x y z h
            have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg y, sq_nonneg z],
              by nlinarith [sq_nonneg y, sq_nonneg z]⟩
            have hy : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith [sq_nonneg x, sq_nonneg z],
              by nlinarith [sq_nonneg x, sq_nonneg z]⟩
            have hz' : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
              by nlinarith [sq_nonneg x, sq_nonneg y]⟩
            rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl
            · right; rfl
            · rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl <;>
              rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;>
              norm_num at h
            · left; rfl
          have h1 : ∀ i : Fin 3, k i = 1 ∨ k i = -1 := fun i ↦ by
            fin_cases i
            · exact h3sq_1 (k 0) (k 1) (k 2) hsq
            · exact h3sq_1 (k 1) (k 0) (k 2) (by linarith)
            · exact h3sq_1 (k 2) (k 0) (k 1) (by linarith)
          refine ⟨fun i ↦ decide (k i = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
          rcases h1 i with hi | hi <;> simp [g3, hi]
        · rintro ⟨s, _, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [TauTrack.HurwitzQuaternions.LatticeShells.box, Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_Icc]
            have hsqrt : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
            by_cases hs : s i <;> simp [g3, hs] <;> omega
          · have hsq1 : ∀ i : Fin 3, (g3 s i).natAbs ^ 2 = 1 := fun i ↦ by
              by_cases hs : s i <;> simp [g3, hs]
            rw [TauTrack.HurwitzQuaternions.LatticeShells.normSq]
            simp [hsq1]
      rw [hsub, Finset.card_image_of_injective _ hginj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hr3_eq := r3_eq_four_mul_e1_add_three_e2 hn8
    have he1_val : e1 3 = 2 := by omega
    have he2_val : e2 3 = 0 := by omega
    have h0_1 : (EmbPos 3 0).ncard = 1 := by omega
    have h1_0 : (EmbPos 3 1).ncard = 0 := by omega
    have hX1_0 : X1.ncard = 0 := by rw [hX1_card, h1_0]
    have hX0_1 : X0.ncard = 1 := by
      obtain ⟨q0, hq0⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (EmbPos 3 0).ncard ≠ 0)
      have hsub : X0 ⊆ {f 0 ⟨q0, hq0⟩} := by
        rintro x ⟨⟨q, hq⟩, rfl⟩
        have hqq0 : q = q0 := by
          by_contra hne
          have h2 : 2 ≤ (EmbPos 3 0).ncard := by
            have hfin := (embPos0_ncard hn8).1
            have : ({q, q0} : Set B2) ⊆ EmbPos 3 0 := by
              rintro y (rfl | rfl) <;> assumption
            have := Set.ncard_le_ncard this hfin
            rw [Set.ncard_pair hne] at this
            exact this
          omega
        subst hqq0; rfl
      have hne : X0.Nonempty := ⟨f 0 ⟨q0, hq0⟩, ⟨⟨q0, hq0⟩, rfl⟩⟩
      have hle : X0.ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
      have hge : 1 ≤ X0.ncard := hne.ncard_pos
      omega
    have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
    let : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩
    let : Fact (¬ IsSquare ((-(3 : ℤ) : ℤ) : ℚ)) := ⟨by
      convert ‹Fact (¬ IsSquare (-(3 : ℤ) : ℚ))›.elim using 2
      push_cast; rfl⟩
    have hcnf := classNumber_div_card_units_eq_rK_zero (by omega : -(3 : ℤ) < 0) hD3
    have hcard_u : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0))ˣ = 6 := by
      rw [card_units_O_D (by omega : -(3 : ℤ) < 0) hD3]; simp
    have hcls_c : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0) : ℂ) = 1 := by
      have heq_c : (e1 3 : ℂ) / 6 + (e2 3 : ℂ) / 2 = 2 * thetaKConstTerm hD3 := by
        convert heq_cls
      dsimp only [thetaKConstTerm] at heq_c
      rw [he1_val, he2_val, ← hcnf, hcard_u] at heq_c
      norm_num at heq_c
      linear_combination -3 * heq_c
    have hcls_nat : NumberField.classNumber (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0) = 1 := by
      exact_mod_cast hcls_c
    rw [hcard_sum, hX0_1, hX1_0]
    exact ((classNumber_quadratic_congr (by push_cast; rfl)).symm.trans hcls_nat).symm
  · have hfree : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 ≠ q := by
      intro q hq heq
      have hD_neg : -(n : ℤ) < 0 := by omega
      have hsq_eq : omR1 * sqD (-(n : ℤ)) q * star omR1 = sqD (-(n : ℤ)) q := by
        have h1 : sqD (-(n : ℤ)) (omR1 * q * star omR1) = omR1 * sqD (-(n : ℤ)) q * star omR1 := by
          simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have hc : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1 =
              (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have hustar : omR1 * star omR1 = 1 := by
              have := mul_star_eq_nrd omR1; rw [omR1_nrd] at this; exact this
            have hcomm : (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 =
                omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
              ext <;> simp <;> ring
            calc omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1
                = (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 * star omR1 := by rw [← hcomm]
              _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) * (omR1 * star omR1) := mul_assoc _ _ _
              _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by rw [hustar, mul_one]
          rw [hc]
        rw [← h1, heq]
      have him_eq : (sqD (-(n : ℤ)) q).imI = (sqD (-(n : ℤ)) q).imJ := by
        have := congrArg QuaternionAlgebra.imI hsq_eq
        have hconj_om : (omR1 * sqD (-(n : ℤ)) q * star omR1).imI = (sqD (-(n : ℤ)) q).imJ := by
          rw [omR1, ofCoord_R1]
          simp [sqD]
          ring
        rw [hconj_om] at this; exact this.symm
      have him_eq2 : (sqD (-(n : ℤ)) q).imJ = (sqD (-(n : ℤ)) q).imK := by
        have := congrArg QuaternionAlgebra.imJ hsq_eq
        have hconj_omJ : (omR1 * sqD (-(n : ℤ)) q * star omR1).imJ = (sqD (-(n : ℤ)) q).imK := by
          rw [omR1, ofCoord_R1]
          simp [sqD]
          ring
        rw [hconj_omJ] at this; exact this.symm
      obtain ⟨x, hx⟩ := hq.1.1
      have hk : (sqD (-(n : ℤ)) q).imK = ((x 1 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have hnrd := nrd_sqD hD_neg hq.1
      have hre := sqD_re hD_neg hq.1
      have h3sq : 3 * ((x 1 : ℤ) : ℚ) ^ 2 = (n : ℚ) := by
        have h1 : nrd (sqD (-(n : ℤ)) q) = (sqD (-(n : ℤ)) q).imI ^ 2 +
            (sqD (-(n : ℤ)) q).imJ ^ 2 + (sqD (-(n : ℤ)) q).imK ^ 2 := by
          simp [nrd, hre]
        rw [him_eq, him_eq2, hk] at h1
        rw [h1] at hnrd
        push_cast at hnrd ⊢; linarith
      have h3sq_nat : 3 * (x 1).natAbs ^ 2 = n := by
        have h3z : 3 * x 1 ^ 2 = (n : ℤ) := by exact_mod_cast h3sq
        zify; simpa [sq_abs] using h3z
      have hsq_dvd : (x 1).natAbs * (x 1).natAbs ∣ n := ⟨3, by nlinarith⟩
      have hx1_1 : (x 1).natAbs = 1 := by
        by_contra h1
        exact Nat.isUnit_iff.not.mpr h1 (hn_sq (x 1).natAbs hsq_dvd)
      rw [hx1_1] at h3sq_nat
      omega
    have hX0_card : 3 * X0.ncard = (EmbPos n 0).ncard := by
      have hfree2 : ∀ q ∈ EmbPos n 0, (omR1 * omR1) * q * star (omR1 * omR1) ≠ q := by
        intro q hq heq
        apply hfree q hq
        have hustar : omR1 * star omR1 = 1 := by
          have := mul_star_eq_nrd omR1; rw [omR1_nrd] at this; exact this
        have hstar_om : star omR1 = omR1 * omR1 := by
          calc star omR1 = (omR1 * omR1 * omR1) * star omR1 := by rw [omR1_cube, one_mul]
            _ = omR1 * omR1 * (omR1 * star omR1) := by simp only [mul_assoc]
            _ = omR1 * omR1 := by rw [hustar, mul_one]
        have heq' : star omR1 * q * omR1 = q := by
          rw [← hstar_om, star_star] at heq
          exact heq
        calc omR1 * q * star omR1 = omR1 * (star omR1 * q * omR1) * star omR1 := by rw [heq']
          _ = (omR1 * star omR1) * q * (omR1 * star omR1) := by simp only [mul_assoc]
          _ = q := by rw [hustar, one_mul, mul_one]
      let g : X n × Fin 3 → B2 := fun ⟨x, k⟩ ↦
        let qx := (Quotient.out x).2.1
        match k with
        | 0 => qx
        | 1 => omR1 * qx * star omR1
        | 2 => (omR1 * omR1) * qx * star (omR1 * omR1)
      have hq_out : ∀ x ∈ X0, (Quotient.out x).1 = 0 := by
        rintro x ⟨q₀, rfl⟩
        exact ((Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq (f 0 q₀))).1
      have hqx_mem : ∀ x ∈ X0, (Quotient.out x).2.1 ∈ EmbPos n 0 := by
        intro x hx
        have h0 := hq_out x hx
        cases h_out : Quotient.out x with
        | mk fst snd =>
          rw [h_out] at h0; dsimp only at h0; subst h0; exact snd.2
      have hg_mem : ∀ x ∈ X0, ∀ k : Fin 3, g (x, k) ∈ EmbPos n 0 := by
        rintro x hx k
        have hqx := hqx_mem x hx
        fin_cases k
        · exact hqx
        · exact unit_mul_embPos_mem hqx omR1_mem omR1_nrd
        · exact unit_mul_embPos_mem hqx (R1.mul_mem omR1_mem omR1_mem)
            (by rw [nrd_mul_B2', omR1_nrd, mul_one])
      have hg_mk : ∀ (x : X n) (hx : x ∈ X0) (k : Fin 3),
          Quotient.mk (EmbPosEquiv n) ⟨0, g (x, k), hg_mem x hx k⟩ = x := by
        intro x hx k
        have hq_eq : x = Quotient.mk (EmbPosEquiv n) (Quotient.out x) := (Quotient.out_eq x).symm
        conv_rhs => rw [hq_eq]
        apply Quotient.sound
        refine ⟨(hq_out x hx).symm, ?_⟩
        fin_cases k
        · exact ⟨1, (ord 0).one_mem, by simp [nrd], by simp [g]⟩
        · refine ⟨omR1 * omR1, R1.mul_mem omR1_mem omR1_mem,
            by rw [nrd_mul_B2', omR1_nrd, mul_one], ?_⟩
          dsimp only [g]
          have hstar3 : star omR1 * star (omR1 * omR1) = 1 := by
            rw [← star_mul, omR1_cube, star_one]
          calc (omR1 * omR1) * (omR1 * (Quotient.out x).2.1 * star omR1) * star (omR1 * omR1)
              = (omR1 * omR1 * omR1) * (Quotient.out x).2.1 *
                  (star omR1 * star (omR1 * omR1)) := by simp only [mul_assoc]
            _ = (Quotient.out x).2.1 := by rw [omR1_cube, hstar3, one_mul, mul_one]
        · refine ⟨omR1, omR1_mem, omR1_nrd, ?_⟩
          dsimp only [g]
          have hstar3 : star (omR1 * omR1) * star omR1 = 1 := by
            rw [← star_mul, ← mul_assoc, omR1_cube, star_one]
          calc omR1 * ((omR1 * omR1) * (Quotient.out x).2.1 * star (omR1 * omR1)) * star omR1
              = (omR1 * omR1 * omR1) * (Quotient.out x).2.1 *
                  (star (omR1 * omR1) * star omR1) := by simp only [mul_assoc]
            _ = (Quotient.out x).2.1 := by rw [omR1_cube, hstar3, one_mul, mul_one]
      have hnc : (X0 ×ˢ (Set.univ : Set (Fin 3))).ncard = (EmbPos n 0).ncard := by
        refine Set.ncard_congr (fun p _ ↦ g p) ?_ ?_ ?_
        · rintro ⟨x, k⟩ ⟨hx, _⟩; exact hg_mem x hx k
        · rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ hge
          have hx12 : x₁ = x₂ := by
            have h1 := hg_mk x₁ hx₁ k₁
            have h2 := hg_mk x₂ hx₂ k₂
            rw [← h1, ← h2]
            congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hge))
          subst hx12
          have hqx := hqx_mem x₁ hx₁
          have h12 : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 = (omR1 * omR1) * q * star (omR1 * omR1) →
              False := by
            intro q hq heq
            apply hfree q hq
            have hstaru : star omR1 * omR1 = 1 := by
              have := mul_star_eq_nrd (star omR1); rw [nrd_star_B2, omR1_nrd, star_star] at this
              exact this
            have lhs_eq : star omR1 * ((omR1 * omR1) * q * star (omR1 * omR1)) * omR1 =
                omR1 * q * star omR1 := by
              rw [star_mul]
              calc star omR1 * (omR1 * omR1 * q * (star omR1 * star omR1)) * omR1
                  = (star omR1 * omR1) * (omR1 * q * star omR1) * (star omR1 * omR1) := by
                    simp only [mul_assoc]
                _ = omR1 * q * star omR1 := by rw [hstaru, one_mul, mul_one]
            calc omR1 * q * star omR1
                = star omR1 * ((omR1 * omR1) * q * star (omR1 * omR1)) * omR1 := lhs_eq.symm
              _ = star omR1 * (omR1 * q * star omR1) * omR1 := by rw [← heq]
              _ = (star omR1 * omR1) * q * (star omR1 * omR1) := by simp only [mul_assoc]
              _ = q := by rw [hstaru, one_mul, mul_one]
          fin_cases k₁ <;> fin_cases k₂
          · rfl
          · exact absurd hge.symm (hfree _ hqx)
          · exact absurd hge.symm (hfree2 _ hqx)
          · exact absurd hge (hfree _ hqx)
          · rfl
          · exact absurd hge (h12 _ hqx)
          · exact absurd hge (hfree2 _ hqx)
          · exact absurd hge.symm (h12 _ hqx)
          · rfl
        · intro q hq
          let x : X n := f 0 ⟨q, hq⟩
          have hx : x ∈ X0 := ⟨⟨q, hq⟩, rfl⟩
          have heq := (Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq x)
          obtain ⟨hi0, u, hu, hnu, hconj⟩ := heq
          have hi0' : (Quotient.out x).1 = 0 := hq_out x hx
          rw [hi0'] at hu
          rcases R1_unit_eq hu hnu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨(x, 0), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 0), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 1), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 1), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 2), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 2), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin] at hnc
      linarith
    have hDn : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
    let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
    let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨by
      convert ‹Fact (¬ IsSquare (-(n : ℤ) : ℚ))›.elim using 2
      push_cast; rfl⟩
    have hcnf := classNumber_div_card_units_eq_rK_zero (by omega : -(n : ℤ) < 0) hDn
    have hcard_u : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))ˣ = 2 := by
      rw [card_units_O_D (by omega : -(n : ℤ) < 0) hDn]; split_ifs <;> omega
    have hcls : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) : ℂ) =
        (Nat.card (X n) : ℂ) := by
      have heq_c : (e1 n : ℂ) / 6 + (e2 n : ℂ) / 2 = 2 * thetaKConstTerm hDn := by
        convert heq_cls
      dsimp only [thetaKConstTerm] at heq_c
      rw [← hcnf, hcard_u] at heq_c
      norm_num at heq_c
      have he1_c : (e1 n : ℂ) = 2 * ((EmbPos n 0).ncard : ℂ) := by exact_mod_cast he1.symm
      have he2_c : (e2 n : ℂ) = 2 * ((EmbPos n 1).ncard : ℂ) := by exact_mod_cast he2.symm
      have hcard_c : (Nat.card (X n) : ℂ) = (X0.ncard : ℂ) + (X1.ncard : ℂ) := by
        exact_mod_cast hcard_sum
      have hX0_c : 3 * (X0.ncard : ℂ) = ((EmbPos n 0).ncard : ℂ) := by exact_mod_cast hX0_card
      have hX1_c : (X1.ncard : ℂ) = ((EmbPos n 1).ncard : ℂ) := by exact_mod_cast hX1_card
      linear_combination -heq_c - hcard_c + (1 / 6 : ℂ) * he1_c + (1 / 2 : ℂ) * he2_c -
        (1 / 3 : ℂ) * hX0_c - hX1_c
    have hcls_nat : NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) =
        Nat.card (X n) := by exact_mod_cast hcls
    exact hcls_nat.symm.trans (classNumber_quadratic_congr (by push_cast; rfl)).symm

lemma four_zsmul_mem_ord (i : Fin 2) {q : B2} (hq : q ∈ hurwitz) :
    (4 : ℤ) • q ∈ ord i := by
  fin_cases i
  · exact four_zsmul_mem_bimod 0 0 hq
  · exact four_zsmul_mem_bimod 1 1 hq

lemma star_mem_ord {i : Fin 2} {q : B2} (hq : q ∈ ord i) : star q ∈ ord i := by
  fin_cases i
  · exact star_mem_R1_pub hq
  · exact star_mem_R2_pub hq

lemma star_mem_bimod {i j : Fin 2} {q : B2} (hq : q ∈ bimod i j) :
    star q ∈ bimod j i := by
  fin_cases i <;> fin_cases j <;> dsimp [bimod] at hq ⊢
  · exact star_mem_R1_pub hq
  · rcases hq with ⟨x, hx, rfl⟩; simpa using hx
  · exact ⟨q, hq, rfl⟩
  · exact star_mem_R2_pub hq

lemma R1_nrd_ne_five {q : B2} (hq : q ∈ R1) : nrd q ≠ 5 := by
  obtain ⟨x, rfl⟩ := hq
  intro h5
  have hn : (2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 20 := by
    have hq5 : nrd (ofCoord basisR1 x) = 5 := h5
    rw [ofCoord_R1] at hq5
    have hq5' : ((x 0 : ℚ) - (x 1 : ℚ) / 2) ^ 2 + ((x 1 : ℚ) / 2 + 4 * x 2) ^ 2 +
        ((x 1 : ℚ) / 2 + 4 * x 3) ^ 2 + ((x 1 : ℚ) / 2) ^ 2 = 5 := by
      simpa [nrd] using hq5
    exact_mod_cast (by push_cast; linear_combination 4 * hq5' :
      (((2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 20)
  have hx1_le : -4 ≤ x 1 ∧ x 1 ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  rcases (by omega : x 1 = -4 ∨ x 1 = -3 ∨ x 1 = -2 ∨ x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 ∨ x 1 = 3 ∨ x 1 = 4) with
    h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hn
  · have h2 : (-4 + 8 * x 2) ^ 2 ≥ 16 := by
      have : -4 + 8 * x 2 ≥ 4 ∨ -4 + 8 * x 2 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-4 + 8 * x 3) ^ 2 ≥ 16 := by
      have : -4 + 8 * x 3 ≥ 4 ∨ -4 + 8 * x 3 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - -4)]
  · have h2 : (-3 + 8 * x 2) ^ 2 ≥ 9 := by
      have : -3 + 8 * x 2 ≥ 3 ∨ -3 + 8 * x 2 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-3 + 8 * x 3) ^ 2 ≥ 9 := by
      have : -3 + 8 * x 3 ≥ 3 ∨ -3 + 8 * x 3 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - -3)]
  · have h2 : (-2 + 8 * x 2) ^ 2 ≥ 4 := by
      have : -2 + 8 * x 2 ≥ 2 ∨ -2 + 8 * x 2 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-2 + 8 * x 3) ^ 2 ≥ 4 := by
      have : -2 + 8 * x 3 ≥ 2 ∨ -2 + 8 * x 3 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h0 : (2 * x 0 - -2) ^ 2 ≤ 8 := by linarith
    have hx0 : -2 ≤ x 0 ∧ x 0 ≤ 0 := by constructor <;> nlinarith
    rcases (by omega : x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0) with h0' | h0' | h0' <;> rw [h0'] at hn
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (-2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h8
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 16 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 12 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h12 : (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h12
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (-2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h8
  · have h2 : (-1 + 8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - -1), sq_nonneg (-1 + 8 * x 3)]
    have h3 : (-1 + 8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - -1), sq_nonneg (-1 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have h17 : (2 * x 0 - -1) ^ 2 = 17 := by linarith
    have hb : -4 ≤ 2 * x 0 - -1 ∧ 2 * x 0 - -1 ≤ 4 := by constructor <;> nlinarith
    rcases hb with ⟨_, _⟩; interval_cases (2 * x 0 - -1) <;> norm_num at h17
  · have h2 : (8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 0), sq_nonneg (0 + 8 * x 3)]
    have h3 : (8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 0), sq_nonneg (0 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have hx0 : -2 ≤ x 0 ∧ x 0 ≤ 2 := by constructor <;> nlinarith
    rcases (by omega : x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) with
      h0' | h0' | h0' | h0' | h0' <;> rw [h0'] at hn <;> norm_num at hn
  · have h2 : (1 + 8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 1), sq_nonneg (1 + 8 * x 3)]
    have h3 : (1 + 8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 1), sq_nonneg (1 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have h17 : (2 * x 0 - 1) ^ 2 = 17 := by linarith
    have hb : -4 ≤ 2 * x 0 - 1 ∧ 2 * x 0 - 1 ≤ 4 := by constructor <;> nlinarith
    rcases hb with ⟨_, _⟩; interval_cases (2 * x 0 - 1) <;> norm_num at h17
  · have h2 : (2 + 8 * x 2) ^ 2 ≥ 4 := by
      have : 2 + 8 * x 2 ≥ 2 ∨ 2 + 8 * x 2 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (2 + 8 * x 3) ^ 2 ≥ 4 := by
      have : 2 + 8 * x 3 ≥ 2 ∨ 2 + 8 * x 3 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h0 : (2 * x 0 - 2) ^ 2 ≤ 8 := by linarith
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 2 := by constructor <;> nlinarith
    rcases (by omega : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) with h0' | h0' | h0' <;> rw [h0'] at hn
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h8
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 16 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 12 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h12 : (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h12
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h8
  · have h2 : (3 + 8 * x 2) ^ 2 ≥ 9 := by
      have : 3 + 8 * x 2 ≥ 3 ∨ 3 + 8 * x 2 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (3 + 8 * x 3) ^ 2 ≥ 9 := by
      have : 3 + 8 * x 3 ≥ 3 ∨ 3 + 8 * x 3 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - 3)]
  · have h2 : (4 + 8 * x 2) ^ 2 ≥ 16 := by
      have : 4 + 8 * x 2 ≥ 4 ∨ 4 + 8 * x 2 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - 4), sq_nonneg (4 + 8 * x 3)]

lemma zsmul_one_B2 (k : ℤ) : (k : ℤ) • (1 : B2) = ⟨(k : ℚ), 0, 0, 0⟩ := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul, mul_one, mul_zero]

lemma rat_smul_one_B2 (r : ℚ) : r • (1 : B2) = ⟨r, 0, 0, 0⟩ := by
  ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul, mul_one, mul_zero]

lemma coe_mul_OK {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K) :
    ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := rfl

lemma coe_add_OK {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K) :
    ((a + b : 𝓞 K) : K) = (a : K) + (b : K) := rfl

lemma gConj_mem_I12 : gConj ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1]
  refine ⟨gConj_mem_hurwitz, ?_⟩
  have h5 : star gConj * gConj = (5 : ℤ) • (1 : B2) := by
    rw [zsmul_one_B2]; ext <;> simp [gConj]; norm_num
  rw [h5]
  exact R1.smul_mem R1.one_mem 5

lemma bimod_mul_hurwitz_one (i j : Fin 2) :
    ∃ S : Finset (B2 × B2), (∀ p ∈ S, p.1 ∈ bimod i j ∧ p.2 ∈ hurwitz) ∧
      ∑ p ∈ S, p.1 * p.2 = 1 := by
  classical
  have h4_mem : (4 : ℤ) • (1 : B2) ∈ bimod i j := four_zsmul_mem_bimod i j hurwitz.one_mem
  fin_cases i <;> fin_cases j
  · refine ⟨{(1, 1)}, fun p hp ↦ ?_, by simp⟩
    simp only [Finset.mem_singleton] at hp; subst hp
    exact ⟨R1.one_mem, hurwitz.one_mem⟩
  · refine ⟨{(star gConj, (-3 : ℤ) • gConj), ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2))}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨⟨gConj, gConj_mem_I12, rfl⟩, hurwitz.smul_mem gConj_mem_hurwitz _⟩
      · exact ⟨h4_mem, hurwitz.smul_mem hurwitz.one_mem 4⟩
    · have hne : (star gConj, (-3 : ℤ) • gConj) ≠ ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2)) := fun h ↦ by
        have := congrArg (fun p : B2 × B2 ↦ p.1.imK) h
        rw [zsmul_one_B2] at this
        simp [gConj] at this
      rw [Finset.sum_pair hne, zsmul_one_B2, ← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [gConj] <;> norm_num
  · refine ⟨{(gConj, (-3 : ℤ) • star gConj), ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2))}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨gConj_mem_I12, hurwitz.smul_mem (star_mem_hurwitz gConj_mem_hurwitz) _⟩
      · exact ⟨h4_mem, hurwitz.smul_mem hurwitz.one_mem 4⟩
    · have hne : (gConj, (-3 : ℤ) • star gConj) ≠ ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2)) := fun h ↦ by
        have := congrArg (fun p : B2 × B2 ↦ p.1.imK) h
        rw [zsmul_one_B2] at this
        simp [gConj] at this
      rw [Finset.sum_pair hne, zsmul_one_B2, ← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [gConj] <;> norm_num
  · refine ⟨{(1, 1)}, fun p hp ↦ ?_, by simp⟩
    simp only [Finset.mem_singleton] at hp; subst hp
    exact ⟨R2.one_mem, hurwitz.one_mem⟩

lemma left_mul_bimod_mem_ord {i j : Fin 2} {w : B2} (hw_hur : w ∈ hurwitz)
    (hw_bimod : ∀ c ∈ bimod j i, w * c ∈ bimod j i) : w ∈ ord j := by
  fin_cases i <;> fin_cases j
  · simpa [ord, bimod] using hw_bimod 1 R1.one_mem
  · have hwg : w * gConj ∈ I12 := hw_bimod gConj gConj_mem_I12
    rw [mem_I12_iff_star_mul_mem_R1] at hwg
    change w ∈ R2
    rw [mem_R2_iff_conj_mem_R1]
    exact ⟨hw_hur, by simpa [mul_assoc] using hwg.2⟩
  · have hwsg : w * star gConj ∈ bimod 0 1 := hw_bimod (star gConj) ⟨gConj, gConj_mem_I12, rfl⟩
    rcases hwsg with ⟨x, hx, hxeq⟩
    have hx_eq : x = gConj * star w := by
      have := congrArg star hxeq
      simpa [star_mul] using this
    change x ∈ I12 at hx
    rw [hx_eq, mem_I12_iff_star_mul_mem_R1] at hx
    have h5 : (5 : ℤ) • star w ∈ R1 := by
      have h5eq : star gConj * (gConj * star w) = (5 : ℤ) • star w := by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        ext <;> simp [gConj] <;> ring
      rw [← h5eq]; exact hx.2
    change w ∈ R1
    simpa using star_mem_R1_pub (show star w ∈ R1 from
      mem_ord_of_odd_zsmul (i := 0) ⟨2, by ring⟩ (star_mem_hurwitz hw_hur) h5)
  · simpa [ord, bimod] using hw_bimod 1 R2.one_mem

lemma bimod_eq_mul_bimod_unique {i j₁ j₂ : Fin 2} {w : B2}
    (hw : ∀ b, b ∈ bimod j₁ i ↔ ∃ c ∈ bimod j₂ i, w * c = b) :
    j₁ = j₂ ∧ w ∈ ord j₂ ∧ nrd w = 1 := by
  obtain ⟨S₂, hS₂_mem, hS₂_sum⟩ := bimod_mul_hurwitz_one j₂ i
  have hw_hur : w ∈ hurwitz := by
    have h1 : w = ∑ p ∈ S₂, (w * p.1) * p.2 := by
      have : ∑ p ∈ S₂, w * p.1 * p.2 = w * ∑ p ∈ S₂, p.1 * p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [mul_assoc]
      rw [this, hS₂_sum, mul_one]
    rw [h1]
    refine hurwitz.sum_mem fun p hp ↦ ?_
    have hwp : w * p.1 ∈ bimod j₁ i := (hw _).mpr ⟨p.1, (hS₂_mem p hp).1, rfl⟩
    exact hurwitz.mul_mem (bimod_le_hurwitz j₁ i hwp) (hS₂_mem p hp).2
  obtain ⟨S₁, hS₁_mem, hS₁_sum⟩ := bimod_mul_hurwitz_one j₁ i
  have hwinv : ∃ h ∈ hurwitz, w * h = 1 := by
    choose c hc_mem hc_eq using fun p (hp : p ∈ S₁) ↦ (hw p.1).mp (hS₁_mem p hp).1
    refine ⟨∑ p ∈ S₁.attach, c p.1 p.2 * p.1.2,
      hurwitz.sum_mem fun p _ ↦ hurwitz.mul_mem
        (bimod_le_hurwitz j₂ i (hc_mem p.1 p.2)) (hS₁_mem p.1 p.2).2, ?_⟩
    rw [Finset.mul_sum]
    calc ∑ p ∈ S₁.attach, w * (c p.1 p.2 * p.1.2)
        = ∑ p ∈ S₁.attach, (w * c p.1 p.2) * p.1.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← mul_assoc]
      _ = ∑ p ∈ S₁.attach, p.1.1 * p.1.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [hc_eq p.1 p.2]
      _ = ∑ p ∈ S₁, p.1 * p.2 := Finset.sum_attach S₁ (fun p ↦ p.1 * p.2)
      _ = 1 := hS₁_sum
  obtain ⟨h, hh_hur, hwh⟩ := hwinv
  have hnw : nrd w = 1 := by
    have hprod : nrd w * nrd h = 1 := by rw [← nrd_mul_B2', hwh]; simp [nrd]
    obtain ⟨mw, hmw⟩ := hurwitz_nrd_nat hw_hur
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hh_hur
    have h1 : mw * mh = 1 := by
      have : ((mw * mh : ℕ) : ℚ) = 1 := by
        push_cast; rw [← hmw, ← hmh]; exact hprod
      exact_mod_cast this
    have hmw1 : mw = 1 := Nat.eq_one_of_mul_eq_one_right h1
    rw [hmw, hmw1]; norm_num
  have hj : j₁ = j₂ := by
    by_contra hne
    have hunit_I12 : ∃ u ∈ I12, nrd u = 1 := by
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> try exact absurd rfl hne
      · obtain ⟨c, hc, hcw⟩ := (hw 1).mp R1.one_mem
        exact ⟨c, hc, by
          have : nrd w * nrd c = 1 := by rw [← nrd_mul_B2', hcw]; simp [nrd]
          rw [hnw, one_mul] at this; exact this⟩
      · exact ⟨w, by simpa [bimod] using (hw (w * 1)).mpr ⟨1, R1.one_mem, rfl⟩, hnw⟩
      · rcases (hw (w * 1)).mpr ⟨1, R2.one_mem, rfl⟩ with ⟨x, hx, hxw⟩
        exact ⟨x, hx, by rw [← nrd_star_B2, hxw, mul_one, hnw]⟩
      · obtain ⟨c, hc, hcw⟩ := (hw 1).mp R2.one_mem
        rcases hc with ⟨x, hx, rfl⟩
        have hnc : nrd (star x) = 1 := by
          have : nrd w * nrd (star x) = 1 := by rw [← nrd_mul_B2', hcw]; simp [nrd]
          rw [hnw, one_mul] at this; exact this
        exact ⟨x, hx, by rwa [nrd_star_B2] at hnc⟩
    obtain ⟨u, hu, hnu⟩ := hunit_I12
    have hsg_u : star gConj * u ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hu).2
    have hn5 : nrd (star gConj * u) = 5 := by
      have h5 : nrd (star gConj) = 5 := by simp [nrd, gConj]; norm_num
      rw [nrd_mul_B2', h5, hnu, mul_one]
    exact R1_nrd_ne_five hsg_u hn5
  subst hj
  refine ⟨rfl, left_mul_bimod_mem_ord hw_hur fun c hc ↦ (hw (w * c)).mpr ⟨c, hc, rfl⟩, hnw⟩

lemma R1_conj_imI_mod4 {y v : B2} (hy : y ∈ R1) (hv : v ∈ R1) (hvre : v.re = 0) :
    ∃ k : ℤ, (star y * v * y).imI - nrd y * v.imI = 4 * k := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hv
  have hz0 : z 1 = 2 * z 0 := by
    have hre : ((z 0 : ℚ) - (z 1 : ℚ) / 2) = 0 := by
      simpa [ofCoord_R1] using hvre
    have : (z 1 : ℚ) = 2 * z 0 := by linarith
    exact_mod_cast this
  let k : ℤ := -32 * c 3 ^ 2 * z 2 - 8 * c 3 ^ 2 * z 0 + 32 * c 2 * c 3 * z 3 +
    8 * c 2 * c 3 * z 0 + 4 * c 1 * c 3 * z 3 - 8 * c 1 * c 3 * z 2 +
    4 * c 1 * c 2 * z 3 + 2 * c 1 * c 2 * z 0 - c 1 ^ 2 * z 2 -
    2 * c 0 * c 3 * z 0 + c 0 * c 1 * z 3
  refine ⟨k, ?_⟩
  have hk_rat : (star (ofCoord basisR1 c) * ofCoord basisR1 z * ofCoord basisR1 c).imI -
      nrd (ofCoord basisR1 c) * (ofCoord basisR1 z).imI = ((4 * k : ℤ) : ℚ) := by
    rw [ofCoord_R1, ofCoord_R1]
    have hz0' : (z 1 : ℚ) = 2 * z 0 := by exact_mod_cast hz0
    simp only [k, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    push_cast
    rw [hz0']
    ring
  push_cast at hk_rat ⊢
  exact hk_rat

lemma R2_conj_imI_of_R1 {w : B2} (hw : w ∈ R2) (hwre : w.re = 0) :
    ∃ k : ℤ, (star gConj * w * gConj).imI - 5 * w.imI = 4 * k := by
  obtain ⟨z, rfl⟩ := hw
  have hz0 : z 1 = 2 * z 0 := by
    have hre : ((z 0 : ℚ) - (z 1 : ℚ) / 2) = 0 := by
      simpa [ofCoord_R2] using hwre
    have : (z 1 : ℚ) = 2 * z 0 := by linarith
    exact_mod_cast this
  refine ⟨3 * z 0 - 8 * z 2 + 4 * z 3, ?_⟩
  have hk_rat : (star gConj * ofCoord basisR2 z * gConj).imI -
      5 * (ofCoord basisR2 z).imI = ((4 * (3 * z 0 - 8 * z 2 + 4 * z 3) : ℤ) : ℚ) := by
    rw [ofCoord_R2]
    have hz0' : (z 1 : ℚ) = 2 * z 0 := by exact_mod_cast hz0
    simp only [gConj, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    push_cast
    rw [hz0']
    ring
  push_cast at hk_rat ⊢
  exact hk_rat

lemma bimod_conj_imI_mod4 {n : ℕ} {i j : Fin 2} {y q : B2}
    (hy : y ∈ bimod i j) (hq : q ∈ Emb (-(n : ℤ)) i) :
    ∃ k : ℤ, (star y * sqD (-(n : ℤ)) q * y).imI -
      nrd y * (sqD (-(n : ℤ)) q).imI = 4 * k := by
  have hD_neg : -(n : ℤ) < 0 ∨ n = 0 := by omega
  have hv_re : (sqD (-(n : ℤ)) q).re = 0 := by
    rcases hD_neg with hlt | rfl
    · exact sqD_re hlt hq
    · have h0 := congrArg QuaternionAlgebra.re hq.2
      have hrt := hq.2
      have hre := congrArg QuaternionAlgebra.re (sqD_sq hq)
      -- Wait: if n = 0, q^2 = 0, sqD 0 q = 2q, (2q)^2 = 0 so (2q).re = 0 too!
      have hq2 := sqD_sq hq
      simp only [Nat.cast_zero, neg_zero, Int.cast_zero] at hq2 ⊢
      have hre_q := congrArg QuaternionAlgebra.re hrt
      have hi_q := congrArg QuaternionAlgebra.imI hrt
      have hj_q := congrArg QuaternionAlgebra.imJ hrt
      have hk_q := congrArg QuaternionAlgebra.imK hrt
      simp at hre_q hi_q hj_q hk_q
      have : q.re = 0 := by
        by_contra hre0
        have hi0 : q.imI = 0 := by
          have : 2 * q.re * q.imI = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        have hj0 : q.imJ = 0 := by
          have : 2 * q.re * q.imJ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        have hk0 : q.imK = 0 := by
          have : 2 * q.re * q.imK = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        rw [hi0, hj0, hk0] at hre_q
        exact hre0 (by nlinarith)
      simp [sqD, this]
  have hv_ord : sqD (-(n : ℤ)) q ∈ ord i := by
    have h2q : (2 : ℤ) • q ∈ ord i := (ord i).smul_mem hq.1 2
    have hn_ord : ((n : ℤ) : B2) ∈ ord i := by
      have : ((n : ℤ) : B2) = algebraMap ℤ B2 (n : ℤ) := rfl
      rw [this]; exact (ord i).algebraMap_mem (n : ℤ)
    have heq : sqD (-(n : ℤ)) q = (2 : ℤ) • q + ((n : ℤ) : B2) := by
      simp only [sqD, Int.cast_neg, Int.cast_natCast]
      rw [← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp
    rw [heq]
    exact (ord i).add_mem h2q hn_ord
  have hw_ord : star y * sqD (-(n : ℤ)) q * y ∈ ord j := by
    have hord_eq : ∀ k : Fin 2, (ord k : Set B2) = bimod k k := fun k ↦ by fin_cases k <;> rfl
    change star y * sqD (-(n : ℤ)) q * y ∈ (ord j : Set B2)
    rw [hord_eq j]
    have hv_b : sqD (-(n : ℤ)) q ∈ bimod i i := by rw [← hord_eq i]; exact hv_ord
    exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hy) hv_b) hy
  have hw_re : (star y * sqD (-(n : ℤ)) q * y).re = 0 := by
    have hsq_re : ∀ v : B2, v.re = 0 → (star y * v * y).re = 0 := fun v hv ↦ by
      have hsv : star v = -v := by ext <;> simp [hv]
      have hsym : star (star y * v * y) = -(star y * v * y) := by
        simp [star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre; linarith
    exact hsq_re _ hv_re
  have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
    rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
  have h5sg : star gConj * gConj = (5 : ℚ) • (1 : B2) := by
    rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
  have hn5 : nrd gConj = 5 := by simp [nrd, gConj]; norm_num
  have hnsg : nrd (star gConj) = 5 := by rw [nrd_star_B2, hn5]
  have him_int : ∀ {i₀ : Fin 2} {w : B2}, w ∈ ord i₀ → w.re = 0 → ∃ z : ℤ, w.imI = z := by
    intro i₀ w hw hwre
    fin_cases i₀
    · obtain ⟨x, rfl⟩ := hw; exact ⟨x 0 + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R1] using hwre
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [ofCoord_R1, hx1]; simp⟩
    · obtain ⟨x, rfl⟩ := hw; exact ⟨-(3 * x 0) + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R2] using hwre
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [ofCoord_R2, hx1]; simp; ring⟩
  obtain ⟨zv, hzv⟩ := him_int hv_ord hv_re
  obtain ⟨zw, hzw⟩ := him_int hw_ord hw_re
  obtain ⟨ny, hny⟩ := hurwitz_nrd_nat (bimod_le_hurwitz i j hy)
  set v := sqD (-(n : ℤ)) q
  set w := star y * v * y
  fin_cases i <;> fin_cases j
  · exact R1_conj_imI_mod4 hy hv_ord hv_re
  · rcases hy with ⟨b, hb, rfl⟩
    have hb_mem := mem_I12_iff_star_mul_mem_R1.mp hb
    set y₁ : B2 := star gConj * b
    have hy₁ : y₁ ∈ R1 := hb_mem.2
    have hsy₁ : star y₁ ∈ R1 := star_mem_R1_pub hy₁
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hsy₁ hv_ord hv_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hw_ord hw_re
    have hsy₁_conj : star (star y₁) * v * star y₁ = star gConj * w * gConj := by
      simp only [y₁, w, star_star, star_mul, mul_assoc]
    have hn_y₁ : nrd (star y₁) = 5 * nrd (star b) := by
      rw [nrd_star_B2, nrd_mul_B2', hnsg, nrd_star_B2]
    rw [hsy₁_conj, hn_y₁] at hk₁
    have hdiff : 5 * (zw - (ny : ℤ) * zv) = 4 * (k₁ - k₂) := by
      have : ((5 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) = ((4 * (k₁ - k₂) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]; linarith
      exact_mod_cast this
    refine ⟨k₁ - k₂ - (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd (star b) * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith : zw - (ny : ℤ) * zv = 4 * (k₁ - k₂ - (zw - (ny : ℤ) * zv)))
  · have hy_mem := mem_I12_iff_star_mul_mem_R1.mp hy
    set y₁ : B2 := star gConj * y
    set v₁ : B2 := star gConj * v * gConj
    have hv₁_ord : v₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hv_ord).2
    have hv₁_re : v₁.re = 0 := by
      have hsv : star v = -v := by ext <;> simp [hv_re]
      have hsym : star v₁ = -v₁ := by simp [v₁, star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp at hre; linarith
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hy_mem.2 hv₁_ord hv₁_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hv_ord hv_re
    have hconj_eq : star y₁ * v₁ * y₁ = (25 : ℤ) • w := by
      calc star y₁ * v₁ * y₁
          = star y * (gConj * star gConj) * v * (gConj * star gConj) * y := by
            simp only [y₁, v₁, star_mul, star_star, mul_assoc]
        _ = star y * ((5 : ℚ) • (1 : B2)) * v * ((5 : ℚ) • (1 : B2)) * y := by
            rw [h5g]
        _ = (25 : ℤ) • (star y * v * y) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
              smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
    have hn_y₁ : nrd y₁ = 5 * nrd y := by dsimp only [y₁]; rw [nrd_mul_B2', hnsg]
    rw [hconj_eq, hn_y₁] at hk₁
    have him25 : ((25 : ℤ) • w).imI = 25 * w.imI := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; simp
    rw [him25] at hk₁
    have hdiff : 25 * (zw - (ny : ℤ) * zv) = 4 * (k₁ + 5 * (ny : ℤ) * k₂) := by
      have : ((25 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) = ((4 * (k₁ + 5 * (ny : ℤ) * k₂) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]
        linear_combination hk₁ + 5 * (nrd y) * hk₂
      exact_mod_cast this
    refine ⟨k₁ + 5 * (ny : ℤ) * k₂ - 6 * (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd y * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith :
      zw - (ny : ℤ) * zv = 4 * (k₁ + 5 * (ny : ℤ) * k₂ - 6 * (zw - (ny : ℤ) * zv)))
  · set y₁ : B2 := star gConj * y * gConj
    set v₁ : B2 := star gConj * v * gConj
    have hy₁_ord : y₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hy).2
    have hv₁_ord : v₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hv_ord).2
    have hv₁_re : v₁.re = 0 := by
      have hsv : star v = -v := by ext <;> simp [hv_re]
      have hsym : star v₁ = -v₁ := by simp [v₁, star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp at hre; linarith
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hy₁_ord hv₁_ord hv₁_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hw_ord hw_re
    obtain ⟨k₃, hk₃⟩ := R2_conj_imI_of_R1 hv_ord hv_re
    have hconj_eq : star y₁ * v₁ * y₁ = (25 : ℤ) • (star gConj * w * gConj) := by
      calc star y₁ * v₁ * y₁
          = star gConj * star y * (gConj * star gConj) * v * (gConj * star gConj) * y * gConj := by
            simp only [y₁, v₁, star_mul, star_star, mul_assoc]
        _ = star gConj * star y * ((5 : ℚ) • (1 : B2)) * v * ((5 : ℚ) • (1 : B2)) * y * gConj := by
            rw [h5g]
        _ = (25 : ℤ) • (star gConj * w * gConj) := by
            simp only [w, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
              smul_smul, ← Int.cast_smul_eq_zsmul ℚ, mul_assoc]; norm_num
    have hn_y₁ : nrd y₁ = 25 * nrd y := by
      dsimp only [y₁]; rw [nrd_mul_B2', nrd_mul_B2', hnsg, hn5]; ring
    rw [hconj_eq, hn_y₁] at hk₁
    have him25 : ((25 : ℤ) • (star gConj * w * gConj)).imI = 25 * (star gConj * w * gConj).imI := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; simp
    rw [him25] at hk₁
    have hdiff : 125 * (zw - (ny : ℤ) * zv) = 4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃) := by
      have : ((125 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) =
          ((4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]
        linear_combination hk₁ - 25 * hk₂ + 25 * (nrd y) * hk₃
      exact_mod_cast this
    refine ⟨k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃ - 31 * (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd y * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith :
      zw - (ny : ℤ) * zv = 4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃ - 31 * (zw - (ny : ℤ) * zv)))

lemma smul_eq_mul_rat_B2 (r : ℚ) (q : B2) : r • q = ((r : ℚ) : B2) * q := by
  ext <;> simp

lemma embPos_conj_of_bimod {n : ℕ} (hn8 : n % 8 = 3) {i j : Fin 2} {y q : B2}
    (hy : y ∈ bimod i j) (hny_odd : ∃ m : ℤ, nrd y = 2 * m + 1)
    (hq : q ∈ EmbPos n i)
    (hq'_ord : (nrd y)⁻¹ • (star y * q * y) ∈ ord j) :
    (nrd y)⁻¹ • (star y * q * y) ∈ EmbPos n j := by
  obtain ⟨m, hm⟩ := hny_odd
  have hny_ne : nrd y ≠ 0 := by rw [hm]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y)
    rwa [nrd_star_B2, star_star] at this
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hq' : (nrd y)⁻¹ • (star y * q * y) ∈ Emb (-(n : ℤ)) j := by
    refine ⟨hq'_ord, ?_⟩
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hmul : q' * q' = (nrd y)⁻¹ • (star y * (q * q) * y) := by
      simp only [q', Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have h1 : (star y * q * y) * (star y * q * y) = star y * (q * ((nrd y : ℚ) : B2) * q) * y := by
        calc (star y * q * y) * (star y * q * y)
            = star y * q * (y * star y) * q * y := by simp only [mul_assoc]
          _ = star y * (q * ((nrd y : ℚ) : B2) * q) * y := by rw [hy_sy]; simp only [mul_assoc]
      have hcomm : ((nrd y : ℚ) : B2) * q = q * ((nrd y : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [h1, ← hcomm, ← mul_assoc _ q q, ← smul_eq_mul_rat_B2]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
      congr 1; field_simp [hny_ne]
    have hsmul : (-(n : ℤ) : ℚ) • q' = (nrd y)⁻¹ • (star y * ((-(n : ℤ) : ℚ) • q) * y) := by
      simp only [q', smul_smul, mul_comm (-(n : ℤ) : ℚ) (nrd y)⁻¹]
      rw [← smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hconst : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) =
        (nrd y)⁻¹ • (star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * y) := by
      have hcomm : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * star y =
          star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by
        ext <;> simp <;> ring
      have hcomm2 : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ((nrd y : ℚ) : B2) =
          ((nrd y : ℚ) : B2) * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by
        ext <;> simp; ring
      rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2, smul_smul,
        inv_mul_cancel₀ hny_ne, one_smul]
    have hq2 : q * q - (-(n : ℤ) : ℚ) • q +
        ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0 := hq.1.2
    show q' * q' - (-(n : ℤ) : ℚ) • q' +
      ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0
    rw [hmul, hsmul, hconst, ← smul_sub, ← smul_add]
    have hlin : star y * (q * q) * y - star y * ((-(n : ℤ) : ℚ) • q) * y +
        star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * y =
        star y * (q * q - (-(n : ℤ) : ℚ) • q +
          ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2)) * y := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    rw [hlin, hq2, mul_zero, zero_mul, smul_zero]
  refine ⟨hq', ?_⟩
  have hsq_eq : nrd y • sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) =
      star y * sqD (-(n : ℤ)) q * y := by
    simp only [sqD, smul_sub, smul_smul]
    have hcomm : ∀ (r : ℚ), ((r : ℚ) : B2) * star y = star y * ((r : ℚ) : B2) := fun r ↦ by
      ext <;> simp <;> ring
    have hcomm2 : ∀ (r : ℚ), ((r : ℚ) : B2) * ((nrd y : ℚ) : B2) =
        ((nrd y : ℚ) : B2) * ((r : ℚ) : B2) := fun r ↦ by
      ext <;> simp; ring
    have hterm : ∀ (r : ℚ), star y * ((r : ℚ) : B2) * y = nrd y • ((r : ℚ) : B2) := fun r ↦ by
      rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2]
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hterm]
    congr 1; congr 1; field_simp
  have hq'_sq_ord : sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) ∈ ord j := by
    have h2q : (2 : ℤ) • ((nrd y)⁻¹ • (star y * q * y)) ∈ ord j := (ord j).smul_mem hq'_ord 2
    have hn_ord : ((n : ℤ) : B2) ∈ ord j := by
      have : ((n : ℤ) : B2) = algebraMap ℤ B2 (n : ℤ) := rfl
      rw [this]; exact (ord j).algebraMap_mem (n : ℤ)
    have heq : sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) =
        (2 : ℤ) • ((nrd y)⁻¹ • (star y * q * y)) + ((n : ℤ) : B2) := by
      simp only [sqD, Int.cast_neg, Int.cast_natCast]
      rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
    rw [heq]; exact (ord j).add_mem h2q hn_ord
  have hq'_re : (sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y))).re = 0 :=
    sqD_re (by omega : -(n : ℤ) < 0) hq'
  have him_int : ∃ z' : ℤ, (sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y))).imI = z' := by
    fin_cases j
    · obtain ⟨x, hx⟩ := hq'_sq_ord; exact ⟨x 0 + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R1, ← hx] using hq'_re
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [← hx, ofCoord_R1]; simp [hx1]⟩
    · obtain ⟨x, hx⟩ := hq'_sq_ord; exact ⟨-(3 * x 0) + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R2, ← hx] using hq'_re
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [← hx, ofCoord_R2]; simp [hx1]; ring⟩
  obtain ⟨z', hz'⟩ := him_int
  obtain ⟨z, hz, hz4⟩ := hq.2
  obtain ⟨k, hk⟩ := bimod_conj_imI_mod4 hy hq.1
  have him_rel : (star y * sqD (-(n : ℤ)) q * y).imI = nrd y * z' := by
    rw [← hsq_eq]; simp [hz']
  have hmod : (2 * m + 1) * z' - (2 * m + 1) * z = 4 * k := by
    have : (((2 * m + 1) * z' - (2 * m + 1) * z : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
      push_cast; rw [← hm, ← hz, ← him_rel]; exact hk
    exact_mod_cast this
  refine ⟨z', hz', ?_⟩
  have hmul_odd : (2 * m + 1) * (z' - z) = 4 * k := by linarith
  have h4_dvd : (4 : ℤ) ∣ z' - z := by
    have hcop : IsCoprime (2 * m + 1 : ℤ) 4 := ⟨1 - 2 * m, m ^ 2, by ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left ⟨k, hmul_odd⟩
  omega

noncomputable def embNeg (n : ℕ) (q : B2)
    (hq : sqD (-(n : ℤ)) q * sqD (-(n : ℤ)) q = ((-(n : ℤ) : ℤ) : ℚ)) :
    QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0 →ₐ[ℚ] B2 where
  toFun x := ((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q
  map_one' := by
    change (((1 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).re : ℚ) : B2) +
      (1 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).im • sqD (-(n : ℤ)) q = 1
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    change (((x * y).re : ℚ) : B2) + (x * y).im • sqD (-(n : ℤ)) q = _
    have hre : (x * y).re = x.re * y.re + ((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) := by
      simp [QuadraticAlgebra.re_mul]; push_cast; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by
      simp [QuadraticAlgebra.im_mul]
    rw [hre, him]
    have hsmul_sq : (x.im • sqD (-(n : ℤ)) q) * (y.im • sqD (-(n : ℤ)) q) =
        (((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq, smul_smul]
      ext <;> simp; ring
    have hcross1 : ((x.re : ℚ) : B2) * (y.im • sqD (-(n : ℤ)) q) =
        (x.re * y.im) • sqD (-(n : ℤ)) q := by
      rw [Algebra.mul_smul_comm]; ext <;> simp <;> ring
    have hcross2 : (x.im • sqD (-(n : ℤ)) q) * ((y.re : ℚ) : B2) =
        (x.im * y.re) • sqD (-(n : ℤ)) q := by
      rw [Algebra.smul_mul_assoc]; ext <;> simp <;> ring
    have hre_mul : ((x.re * y.re + ((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) : B2) =
        ((x.re : ℚ) : B2) * ((y.re : ℚ) : B2) +
        (((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      ext <;> simp
    rw [mul_add, add_mul, add_mul, hsmul_sq, hcross1, hcross2, hre_mul, add_smul]
    abel
  map_zero' := by simp
  map_add' x y := by
    change (((x + y).re : ℚ) : B2) + (x + y).im • sqD (-(n : ℤ)) q = _
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ext <;> simp <;> ring
  commutes' r := by ext <;> simp

lemma embNeg_mem_ord {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embNeg n q (sqD_sq hq) α ∈ ord i := by
  have h : embNeg n q (sqD_sq hq) α = embAlgHom (-(n : ℤ)) q (sqD_sq hq) (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := rfl
  rw [h]
  exact embAlgHom_mem_ord hn_sq hn8 hq α

lemma embNeg_mem_hurwitz_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embNeg n q (sqD_sq hq) x ∈ hurwitz ↔ IsIntegral ℤ x :=
  embAlgHom_mem_hurwitz_iff hn_sq hn8 hq x

lemma embNeg_omega_half {n : ℕ} (hn : 0 < n)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) :
    embNeg n q (sqD_sq hq) ((1 + QuadraticAlgebra.omega) / 2) =
      q + (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) :=
  embAlgHom_omega_half (by omega : -(n : ℤ) < 0) hq

lemma embNeg_mem_range_int {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) :
    ∃ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0), embNeg n q (sqD_sq hq) α = q := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  let c : ℚ := (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ)
  let αK : K := (1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K c
  have hα_eval : φ αK = q := by
    change φ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K c) = q
    rw [map_sub, embNeg_omega_half (by omega : 0 < n) hq, AlgHom.commutes]
    have hc : ((1 - -(n : ℤ) : ℤ) / 2 : ℚ) = c := by
      have hdiv : (2 : ℤ) ∣ 1 - -(n : ℤ) := by omega
      have : c * 2 = ((1 - -(n : ℤ) : ℤ) : ℚ) := by
        dsimp only [c]; exact_mod_cast Int.ediv_mul_cancel hdiv
      linarith
    rw [hc]
    change q + ((c : ℚ) : B2) - ((c : ℚ) : B2) = q
    exact add_sub_cancel_right q ((c : ℚ) : B2)
  have hα_int : IsIntegral ℤ αK := (embNeg_mem_hurwitz_iff hn_sq hn8 hq αK).mp
    (by rw [hα_eval]; exact ord_le_hurwitz i hq.1)
  exact ⟨⟨αK, hα_int⟩, hα_eval⟩

def J_of_ideal {n : ℕ} {i : Fin 2} (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) : Set B2 :=
  {z : B2 | ∃ S : Finset (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) × B2),
    (∀ p ∈ S, p.1 ∈ I ∧ p.2 ∈ hurwitz) ∧
      z = ∑ p ∈ S, embNeg n q (sqD_sq hq) p.1 * p.2}

lemma ideal_bimod_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_odd : Odd (Ideal.absNorm I.1)) :
    ∃ (j : Fin 2) (y : B2), y ∈ bimod i j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
      (∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) ∧
      (∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq I.1 ↔ ∃ b ∈ bimod j i, z = y * b) ∧
      (∀ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0),
        (nrd y)⁻¹ • (star y * embNeg n q (sqD_sq hq) α * y) ∈ ord j) := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  obtain ⟨s₀, hs₀⟩ := (inferInstance : IsNoetherian (𝓞 K) (𝓞 K)).noetherian I.1
  have hs₀_mem : ∀ a ∈ s₀, a ∈ I.1 := fun a ha ↦ by rw [← hs₀]; exact Ideal.subset_span ha
  let s : Finset B2 := s₀.image (fun a : 𝓞 K ↦ φ a)
  have hs_hur : ∀ x ∈ s, x ∈ hurwitz := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq a)
  obtain ⟨g, hg_hur, hg_eq⟩ := hurwitz_right_ideal_finset s hs_hur
  have hJ_eq : ∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ w ∈ hurwitz, z = g * w := by
    intro z
    rw [← hg_eq]
    constructor
    · rintro ⟨S, hS_mem, rfl⟩
      have hterm : ∀ p ∈ S, ∃ c : B2 → B2, (∀ y ∈ s, c y ∈ hurwitz) ∧
          φ p.1 * p.2 = ∑ y ∈ s, y * c y := by
        intro ⟨a, h⟩ hp
        have haI : a ∈ Submodule.span (𝓞 K) (s₀ : Set (𝓞 K)) := by rw [hs₀]; exact (hS_mem _ hp).1
        rw [Submodule.mem_span_finset] at haI
        obtain ⟨f, _, hf⟩ := haI
        have ha_eq : φ a * h =
            ∑ b ∈ s₀, φ b * (φ (f b) * h) := by
          have hsum_coe : (a : K) = ∑ b ∈ s₀, (f b : K) * (b : K) := by
            rw [← hf]
            exact (map_sum (algebraMap (𝓞 K) K) (fun b ↦ f b • b) s₀).trans
              (Finset.sum_congr rfl fun _ _ ↦ rfl)
          rw [hsum_coe, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_comm (f b : K) (b : K), map_mul, mul_assoc]
        refine ⟨fun y ↦ ∑ b ∈ s₀.filter (fun b : 𝓞 K ↦ φ b = y),
          φ (f b) * h, fun y _ ↦ hurwitz.sum_mem fun b _ ↦
            hurwitz.mul_mem (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq _)) (hS_mem _ hp).2, ?_⟩
        rw [ha_eq]
        have hsum := Finset.sum_fiberwise_of_maps_to (s := s₀) (t := s)
          (g := fun b : 𝓞 K ↦ φ b) (fun b hb ↦ Finset.mem_image_of_mem _ hb)
          (fun b ↦ φ b * (φ (f b) * h))
        rw [← hsum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [(Finset.mem_filter.mp hb).2]
      choose c hc_hur hc_eq using hterm
      refine ⟨fun y ↦ ∑ p ∈ S.attach, c p.1 p.2 y,
        fun y hy ↦ hurwitz.sum_mem fun p _ ↦ hc_hur p.1 p.2 y hy, ?_⟩
      calc ∑ p ∈ S, φ p.1 * p.2
          = ∑ p ∈ S.attach, φ p.1.1 * p.1.2 := (Finset.sum_attach S _).symm
        _ = ∑ p ∈ S.attach, ∑ y ∈ s, y * c p.1 p.2 y :=
            Finset.sum_congr rfl fun p _ ↦ hc_eq p.1 p.2
        _ = ∑ y ∈ s, ∑ p ∈ S.attach, y * c p.1 p.2 y := Finset.sum_comm
        _ = ∑ y ∈ s, y * ∑ p ∈ S.attach, c p.1 p.2 y :=
            Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    · rintro ⟨c, hc_hur, rfl⟩
      classical
      have hs_choose : ∀ y ∈ s, ∃ a ∈ I.1, φ a = y := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact ⟨a, hs₀_mem a ha, rfl⟩
      choose a ha_mem ha_eq using hs_choose
      refine ⟨s.attach.image (fun y ↦ (a y.1 y.2, c y.1)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨y, _, rfl⟩ := hp
        exact ⟨ha_mem y.1 y.2, hc_hur y.1 y.2⟩
      · have hinj : Function.Injective (fun y : {y // y ∈ s} ↦ (a y.1 y.2, c y.1)) := by
          intro y₁ y₂ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun x : 𝓞 K ↦ φ x) h1
          rw [ha_eq y₁.1 y₁.2, ha_eq y₂.1 y₂.2] at h2
          exact Subtype.ext h2
        rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hinj h)]
        symm
        calc ∑ y ∈ s.attach, φ (a y.1 y.2) * c y.1
            = ∑ y ∈ s.attach, y.1 * c y.1 :=
              Finset.sum_congr rfl fun y _ ↦ by rw [ha_eq y.1 y.2]
          _ = ∑ y ∈ s, y * c y := Finset.sum_attach s (fun y ↦ y * c y)
  have hN_mem : ((Ideal.absNorm I.1 : ℤ) : B2) ∈ J_of_ideal q hq I.1 := by
    refine ⟨{((Ideal.absNorm I.1 : 𝓞 K), 1)}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hp; subst hp
      exact ⟨Ideal.absNorm_mem I.1, hurwitz.one_mem⟩
    · simp only [Finset.sum_singleton, mul_one]
      have h1 : (Ideal.absNorm I.1 : 𝓞 K) = algebraMap ℤ (𝓞 K) (Ideal.absNorm I.1 : ℤ) := rfl
      rw [h1]
      symm
      change φ ((Ideal.absNorm I.1 : ℤ) : K) = _
      rw [map_intCast]
  obtain ⟨wN, hwN_hur, hwN_eq⟩ := (hJ_eq _).mp hN_mem
  have hg_odd : ∃ m : ℤ, nrd g = 2 * m + 1 := by
    obtain ⟨mg, hmg⟩ := hurwitz_nrd_nat hg_hur
    obtain ⟨mw, hmw⟩ := hurwitz_nrd_nat hwN_hur
    have hN2 : mg * mw = Ideal.absNorm I.1 ^ 2 := by
      have hnrd : nrd (((Ideal.absNorm I.1 : ℤ) : B2)) = nrd (g * wN) := congrArg nrd hwN_eq
      rw [nrd_mul_B2'] at hnrd
      have h1 : nrd (((Ideal.absNorm I.1 : ℤ) : B2)) = ((Ideal.absNorm I.1 ^ 2 : ℕ) : ℚ) := by
        simp [nrd]
      rw [h1, hmg, hmw] at hnrd
      exact_mod_cast (by push_cast at hnrd ⊢; exact hnrd.symm :
        ((mg * mw : ℕ) : ℚ) = ((Ideal.absNorm I.1 ^ 2 : ℕ) : ℚ))
    have hmg_odd : Odd mg := by
      have : Odd (Ideal.absNorm I.1 ^ 2) := hI_odd.pow
      rw [← hN2] at this
      exact (Nat.odd_mul.mp this).1
    obtain ⟨m, hm⟩ := hmg_odd
    exact ⟨m, by rw [hmg, hm]; push_cast; ring⟩
  have hn5 : nrd gConj = 5 := by simp [nrd, gConj]; norm_num
  have hnsg : nrd (star gConj) = 5 := by rw [nrd_star_B2, hn5]
  have hstep2 : ∃ (j : Fin 2) (y : B2), y ∈ bimod i j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
      (∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) := by
    fin_cases i
    · rcases rightIdealOf_two_classes (star_mem_hurwitz hg_hur)
        (by rwa [nrd_star_B2]) with ⟨u, hu_hur, hnu, hu_eq⟩ | ⟨u, hu_hur, hnu, hu_eq⟩
      · have hsu_g : star u * star g ∈ R1 := by
          have hmem : star g ∈ rightIdealOf (star g) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨r, hr, hr_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hr_eq, ← mul_assoc, hus, one_mul]; exact hr
        have hgu_R1 : g * u ∈ R1 := by
          have := star_mem_R1_pub hsu_g
          simpa [star_mul, star_star] using this
        refine ⟨0, g * u, hgu_R1, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
      · have hsu_g : star u * star g ∈ I12 := by
          have hmem : star g ∈ rightIdealOf (star g) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨b, hb, hb_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hb_eq, ← mul_assoc, hus, one_mul]; exact hb
        have hgu_bimod : g * u ∈ bimod 0 1 := by
          refine ⟨star u * star g, hsu_g, ?_⟩
          simp [star_mul, star_star]
        refine ⟨1, g * u, hgu_bimod, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
    · have hsg_hur : star gConj * g ∈ hurwitz :=
        hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) hg_hur
      have hsg_odd : ∃ m : ℤ, nrd (star (star gConj * g)) = 2 * m + 1 := by
        obtain ⟨m, hm⟩ := hg_odd
        refine ⟨5 * m + 2, ?_⟩
        rw [nrd_star_B2, nrd_mul_B2', hnsg, hm]; push_cast; ring
      rcases rightIdealOf_two_classes (star_mem_hurwitz hsg_hur) hsg_odd with
          ⟨u, hu_hur, hnu, hu_eq⟩ | ⟨u, hu_hur, hnu, hu_eq⟩
      · have hmem_R1 : star u * star (star gConj * g) ∈ R1 := by
          have hmem : star (star gConj * g) ∈ rightIdealOf (star (star gConj * g)) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨r, hr, hr_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hr_eq, ← mul_assoc, hus, one_mul]; exact hr
        have hgu_I12 : g * u ∈ I12 := by
          rw [mem_I12_iff_star_mul_mem_R1]
          refine ⟨hurwitz.mul_mem hg_hur hu_hur, ?_⟩
          have heq : star gConj * (g * u) = star (star u * star (star gConj * g)) := by
            simp [star_mul, star_star, mul_assoc]
          rw [heq]; exact star_mem_R1_pub hmem_R1
        refine ⟨0, g * u, hgu_I12, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
      · have hmem_I12 : star u * star (star gConj * g) ∈ I12 := by
          have hmem : star (star gConj * g) ∈ rightIdealOf (star (star gConj * g)) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨b, hb, hb_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hb_eq, ← mul_assoc, hus, one_mul]; exact hb
        have hgu_R2 : g * u ∈ R2 := by
          rw [mem_R2_iff_conj_mem_R1]
          refine ⟨hurwitz.mul_mem hg_hur hu_hur, ?_⟩
          have h1 := (mem_I12_iff_star_mul_mem_R1.mp hmem_I12).2
          have h2 : star gConj * (g * u) * gConj = star (star gConj * (star u * star (star gConj * g))) := by
            simp [star_mul, star_star, mul_assoc]
          rw [h2]; exact star_mem_R1_pub h1
        refine ⟨1, g * u, hgu_R2, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
  obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, hy_J⟩ := hstep2
  have hord_inter : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq I.1 ↔ ∃ b ∈ bimod j i, z = y * b := by
    have hord_eq : ∀ k : Fin 2, (ord k : Set B2) = bimod k k := fun k ↦ by fin_cases k <;> rfl
    intro z
    constructor
    · rintro ⟨hz_ord, hz_J⟩
      obtain ⟨h, hh_hur, rfl⟩ := (hy_J z).mp hz_J
      have hsy_z : star y * (y * h) ∈ bimod j i := by
        have hz_b : y * h ∈ bimod i i := by rw [← hord_eq i]; exact hz_ord
        exact bimod_mul_bimod_mem (star_mem_bimod hy_bimod) hz_b
      have hny_h : (2 * m + 1 : ℤ) • h ∈ bimod j i := by
        have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
          have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
        have heq : (2 * m + 1 : ℤ) • h = star y * (y * h) := by
          rw [← mul_assoc, hsy_y, hny, ← Int.cast_smul_eq_zsmul ℚ]
          ext <;> simp
        rw [heq]; exact hsy_z
      exact ⟨h, mem_bimod_of_odd_zsmul ⟨m, rfl⟩ hh_hur hny_h, rfl⟩
    · rintro ⟨b, hb_bimod, rfl⟩
      have h1 : y * b ∈ ord i := by
        change y * b ∈ (ord i : Set B2); rw [hord_eq i]; exact bimod_mul_bimod_mem hy_bimod hb_bimod
      exact ⟨h1, (hy_J _).mpr ⟨b, bimod_le_hurwitz j i hb_bimod, rfl⟩⟩
  refine ⟨j, y, hy_bimod, ⟨m, hny⟩, hy_J, hord_inter, ?_⟩
  intro α
  set α' := (nrd y)⁻¹ • (star y * φ α * y)
  have hny_ne : nrd y ≠ 0 := by rw [hny]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hα_J : ∀ z ∈ J_of_ideal q hq I.1, φ α * z ∈ J_of_ideal q hq I.1 := by
    rintro z ⟨S, hS_mem, rfl⟩
    by_cases hα0 : α = 0
    · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
      simp [φ, hα0]
    · have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (α * p.1, p.2)) := by
        intro p₁ p₂ h
        dsimp only at h
        exact Prod.ext (mul_left_cancel₀ hα0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
      refine ⟨S.image (fun p ↦ (α * p.1, p.2)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact ⟨I.1.mul_mem_left α (hS_mem p₀ hp₀).1, (hS_mem p₀ hp₀).2⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only
        rw [coe_mul_OK, map_mul, mul_assoc]
  have hα'_hur : α' ∈ hurwitz := by
    have hy_J' : y ∈ J_of_ideal q hq I.1 := (hy_J y).mpr ⟨1, hurwitz.one_mem, (mul_one y).symm⟩
    obtain ⟨h, hh_hur, hh_eq⟩ := (hy_J _).mp (hα_J y hy_J')
    have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
      have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
    have hα'_eq : α' = h := by
      have := congrArg (fun z ↦ (nrd y)⁻¹ • (star y * z)) hh_eq
      rw [← mul_assoc, ← mul_assoc, hsy_y, ← smul_eq_mul_rat_B2, smul_smul,
        inv_mul_cancel₀ hny_ne, one_smul] at this
      exact this
    rwa [hα'_eq]
  refine left_mul_bimod_mem_ord (i := i) hα'_hur fun b hb ↦ ?_
  have hyb_mem : y * b ∈ ord i ∧ y * b ∈ J_of_ideal q hq I.1 :=
    (hord_inter (y * b)).mpr ⟨b, hb, rfl⟩
  have hprod_mem : φ α * (y * b) ∈ ord i ∧
      φ α * (y * b) ∈ J_of_ideal q hq I.1 :=
    ⟨(ord i).mul_mem (embAlgHom_mem_ord hn_sq hn8 hq α) hyb_mem.1, hα_J _ hyb_mem.2⟩
  obtain ⟨b', hb'_bimod, hb'_eq⟩ := (hord_inter _).mp hprod_mem
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
  have hα'b_eq : α' * b = b' := by
    have := congrArg (fun z ↦ (nrd y)⁻¹ • (star y * z)) hb'_eq
    rw [← mul_assoc (star y) y b', hsy_y, ← smul_eq_mul_rat_B2, smul_smul,
      inv_mul_cancel₀ hny_ne, one_smul] at this
    rw [← this]; simp only [α', Algebra.smul_mul_assoc, mul_assoc]
  rwa [hα'b_eq]

lemma div_two_mem_of_odd_norm_ideal_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I₁ I₂ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI₁ : Odd (Ideal.absNorm I₁.1)) (hI₂ : Odd (Ideal.absNorm I₂.1))
    (hcls : ClassGroup.mk0 I₁ = ClassGroup.mk0 I₂) :
    ∃ (α₁ α₂ : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)),
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      Odd (Algebra.norm ℤ α₁).natAbs ∧ Odd (Algebra.norm ℤ α₂).natAbs ∧
      Ideal.span {α₁} * I₁.1 = Ideal.span {α₂} * I₂.1 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  rw [ClassGroup.mk0_eq_mk0_iff] at hcls
  obtain ⟨α₁, α₂, hα₁_ne, hα₂_ne, hspan_eq⟩ := hcls
  suffices h : ∀ (N : ℕ) (α₁ α₂ : 𝓞 K), (Algebra.norm ℤ α₁).natAbs = N →
      α₁ ≠ 0 → α₂ ≠ 0 → Ideal.span {α₁} * I₁.1 = Ideal.span {α₂} * I₂.1 →
      ∃ (β₁ β₂ : 𝓞 K), β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
        Odd (Algebra.norm ℤ β₁).natAbs ∧ Odd (Algebra.norm ℤ β₂).natAbs ∧
        Ideal.span {β₁} * I₁.1 = Ideal.span {β₂} * I₂.1 from
    h _ α₁ α₂ rfl hα₁_ne hα₂_ne hspan_eq
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α₁ α₂ hN hα₁ hα₂ hsp
    have hnorm_eq : (Algebra.norm ℤ α₁).natAbs * Ideal.absNorm I₁.1 =
        (Algebra.norm ℤ α₂).natAbs * Ideal.absNorm I₂.1 := by
      have h1 := congrArg Ideal.absNorm hsp
      simp only [map_mul, Ideal.absNorm_span_singleton] at h1
      exact h1
    by_cases hodd : Odd (Algebra.norm ℤ α₁).natAbs
    · have hodd₂ : Odd (Algebra.norm ℤ α₂).natAbs := by
        have hprod_odd : Odd ((Algebra.norm ℤ α₁).natAbs * Ideal.absNorm I₁.1) :=
          hodd.mul hI₁
        rw [hnorm_eq] at hprod_odd
        exact (Nat.odd_mul.mp hprod_odd).1
      exact ⟨α₁, α₂, hα₁, hα₂, hodd, hodd₂, hsp⟩
    · have heven₁ : 2 ∣ (Algebra.norm ℤ α₁).natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have heven₂ : 2 ∣ (Algebra.norm ℤ α₂).natAbs := by
        have h2 : 2 ∣ (Algebra.norm ℤ α₂).natAbs * Ideal.absNorm I₂.1 := by
          rw [← hnorm_eq]; exact dvd_mul_of_dvd_left heven₁ _
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
        · exact h
        · rcases h with ⟨k, hk⟩; rcases hI₂ with ⟨j, hj⟩; omega
      have hdvd2 : ∀ α : 𝓞 K, 2 ∣ (Algebra.norm ℤ α).natAbs → ∃ β : 𝓞 K, α = 2 * β := by
        intro α h2α
        obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (α : K)).mp
          (NumberField.RingOfIntegers.isIntegral α).algebraMap
        have hnorm_val : Algebra.norm ℤ α = a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) := by
          have hq : QuadraticAlgebra.norm (α : K) =
              ((a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) : ℤ) : ℚ) := by
            rw [QuadraticAlgebra.norm_def, hab]
            have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
              rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
              dsimp only [K]
              ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
                QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
                QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
            rw [h1w]
            simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
              QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
              QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
            have h4 : (4 : ℤ) ∣ 1 + (n : ℤ) := by omega
            have h4q : (((1 + (n : ℤ)) / 4 : ℤ) : ℚ) * 4 = 1 + (n : ℚ) := by
              exact_mod_cast Int.ediv_mul_cancel h4
            push_cast; linear_combination -(b : ℚ) ^ 2 / 4 * h4q
          have hn_eq : ((Algebra.norm ℤ α : ℤ) : ℚ) = QuadraticAlgebra.norm (α : K) := by
            rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply]
          exact_mod_cast (hn_eq.trans hq)
        have h2_int : (2 : ℤ) ∣ a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) := by
          rw [← hnorm_val]
          have : (2 : ℤ) ∣ ((Algebra.norm ℤ α).natAbs : ℤ) := Int.natCast_dvd_natCast.mpr h2α
          exact Int.dvd_natAbs.mp this
        have hodd_q : ((1 + (n : ℤ)) / 4) % 2 = 1 := by omega
        have ha2 : a % 2 = 0 ∧ b % 2 = 0 := by
          have hmod : (a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4)) % 2 = 0 :=
            Int.emod_eq_zero_of_dvd h2_int
          rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
          rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
          simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb, hodd_q] at hmod ⊢
        refine ⟨⟨((a / 2 : ℤ) : K) + ((b / 2 : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2),
          (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨a / 2, b / 2, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change (α : K) = 2 * (((a / 2 : ℤ) : K) + ((b / 2 : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2))
        rw [hab]
        have ha' : (a : K) = 2 * ((a / 2 : ℤ) : K) := by
          have : a = 2 * (a / 2) := by omega
          exact_mod_cast this
        have hb' : (b : K) = 2 * ((b / 2 : ℤ) : K) := by
          have : b = 2 * (b / 2) := by omega
          exact_mod_cast this
        rw [ha', hb']; ring
      obtain ⟨β₁, rfl⟩ := hdvd2 α₁ heven₁
      obtain ⟨β₂, rfl⟩ := hdvd2 α₂ heven₂
      have hβ₁ : β₁ ≠ 0 := right_ne_zero_of_mul hα₁
      have hβ₂ : β₂ ≠ 0 := right_ne_zero_of_mul hα₂
      have hsp' : Ideal.span {β₁} * I₁.1 = Ideal.span {β₂} * I₂.1 := by
        have h2ne : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
        have hmul2 : Ideal.span {(2 : 𝓞 K)} * (Ideal.span {β₁} * I₁.1) =
            Ideal.span {(2 : 𝓞 K)} * (Ideal.span {β₂} * I₂.1) := by
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton,
            ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
          exact hsp
        exact mul_left_cancel₀ h2ne hmul2
      have hlt : (Algebra.norm ℤ β₁).natAbs < N := by
        rw [← hN, map_mul]
        have hnorm2 : (Algebra.norm ℤ (2 : 𝓞 K)).natAbs = 4 := by
          have h2eq : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := rfl
          rw [h2eq, Algebra.norm_algebraMap]
          have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
            have := NumberField.RingOfIntegers.rank K
            rw [QuadraticAlgebra.finrank_eq_two] at this
            exact_mod_cast this
          rw [hfin]; norm_num
        rw [Int.natAbs_mul, hnorm2]
        have hpos : 0 < (Algebra.norm ℤ β₁).natAbs := by
          rw [Int.natAbs_pos, Algebra.norm_ne_zero_iff]
          exact hβ₁
        omega
      exact ih (Algebra.norm ℤ β₁).natAbs hlt β₁ β₂ rfl hβ₁ hβ₂ hsp'

lemma centralizer_emb_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q y : B2}
    (hq : q ∈ Emb (-(n : ℤ)) i) (hy : y ∈ ord i) (hcomm : y * q = q * y) :
    ∃ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0),
      embNeg n q (sqD_sq hq) α = y := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  set v := sqD (-(n : ℤ)) q
  have hv_comm : y * v = v * y := by
    simp only [v, sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hcomm]
    have hc : ∀ (r : ℚ), y * ((r : ℚ) : B2) = ((r : ℚ) : B2) * y := fun r ↦ by
      ext <;> simp <;> ring
    rw [hc]
  have hv_re : v.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
  have hv2 : v * v = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
  let a : ℚ := y.re
  let b : ℚ := -((y * v).re) / (n : ℚ)
  let w : B2 := y - ((a : ℚ) : B2) - b • v
  have hw_re : w.re = 0 := by
    simp [w, a, hv_re]
  have hwv_re : (w * v).re = 0 := by
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [w, sub_mul, Algebra.smul_mul_assoc, hv2]
    have h1 : (((a : ℚ) : B2) * v).re = 0 := by
      simp [hv_re]
    have h2 : (b • (((-(n : ℤ) : ℚ) : B2))).re = b * (-(n : ℤ) : ℚ) := by simp
    simp only [QuaternionAlgebra.re_sub, h1, sub_zero, h2, b]
    push_cast; field_simp; ring
  have hw_comm : w * v = v * w := by
    simp only [w, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hv_comm]
    have hc : ((a : ℚ) : B2) * v = v * ((a : ℚ) : B2) := by ext <;> simp <;> ring
    rw [hc]
  have hw_anti : w * v = -(v * w) := by
    have hstar_pure : ∀ x : B2, x.re = 0 → star x = -x := fun x hx ↦ by ext <;> simp [hx]
    have hsw : star w = -w := hstar_pure w hw_re
    have hsv : star v = -v := hstar_pure v hv_re
    have hswv : star (w * v) = -(w * v) := hstar_pure (w * v) hwv_re
    rw [star_mul, hsw, hsv, neg_mul_neg] at hswv
    calc w * v = -(-(w * v)) := (neg_neg _).symm
      _ = -(v * w) := by rw [← hswv]
  have hwv_zero : w * v = 0 := by
    have h2 : (2 : ℚ) • (w * v) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hw_anti, ← hw_comm]
      exact add_neg_cancel _
    have := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using this
  have hw_zero : w = 0 := by
    have h1 : w * (v * v) = 0 := by rw [← mul_assoc, hwv_zero, zero_mul]
    have hc : w * ((-(n : ℤ) : ℚ) : B2) = ((-(n : ℤ) : ℚ) : B2) * w := by ext <;> simp <;> ring
    rw [hv2, hc, ← smul_eq_mul_rat_B2] at h1
    have hne : (-(n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
    have := congrArg (( (-(n : ℤ) : ℚ) )⁻¹ • ·) h1
    exact (by simpa [smul_smul, hne] using this : n = 0 ∨ w = 0).resolve_left (by omega)
  have hy_eq : y = ((a : ℚ) : B2) + b • v := by
    have h1 : y - ((a : ℚ) : B2) = b • v := sub_eq_zero.mp hw_zero
    have h2 : y = b • v + ((a : ℚ) : B2) := eq_add_of_sub_eq h1
    rw [h2, add_comm]
  let αK : K := ⟨a, b⟩
  have hα_eval : embNeg n q (sqD_sq hq) αK = y := by
    change ((αK.re : ℚ) : B2) + αK.im • v = y
    exact hy_eq.symm
  have hα_int : IsIntegral ℤ αK := (embNeg_mem_hurwitz_iff hn_sq hn8 hq αK).mp
    (by rw [hα_eval]; exact ord_le_hurwitz i hy)
  exact ⟨⟨αK, hα_int⟩, hα_eval⟩

lemma embAlgHom_ideal_mul_hurwitz_eq_one {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    {𝔠 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    (h1 : (1 : B2) ∈ J_of_ideal q hq 𝔠) : 𝔠 = ⊤ := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  by_contra hne_top
  have h𝔠_ne_bot : 𝔠 ≠ ⊥ := by
    intro hbot
    rcases h1 with ⟨S, hS, hsum⟩
    have h0 : ∑ p ∈ S, φ p.1 * p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have : p.1 = 0 := by rw [hbot] at hS; exact (hS p hp).1
      simp [φ, this]
    rw [h0] at hsum; exact one_ne_zero hsum
  obtain ⟨𝔭, h𝔭_max, h𝔠_le⟩ := Ideal.exists_le_maximal 𝔠 hne_top
  have h𝔭_prime := h𝔭_max.isPrime
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h ↦ h𝔠_ne_bot (le_antisymm (h ▸ h𝔠_le) bot_le)
  have hN_pos : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
  have hN_gt1 : 1 < Ideal.absNorm 𝔭 := by
    by_contra hle
    have h1' : Ideal.absNorm 𝔭 = 1 := by omega
    exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp h1')
  have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔭 := ⟨Ideal.absNorm 𝔭, hN_gt1, Ideal.absNorm_mem 𝔭⟩
  classical
  let p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  have hp_gt1 : 1 < p := hp_spec.1
  have hp_mem : (p : 𝓞 K) ∈ 𝔭 := hp_spec.2
  have hp_prime : p.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_gt1, fun d hd1 hd_lt hdvd ↦ ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔭 := by
      have : (p : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
      rwa [← this]
    rcases h𝔭_prime.mem_or_mem hmul with h | h
    · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
    · have hm1 : 1 < m := by nlinarith
      have hm_lt : m < p := by nlinarith
      exact Nat.find_min hex hm_lt ⟨hm1, h⟩
  have hp_dvd : 𝔭 ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  obtain ⟨𝔮, h𝔮⟩ := hp_dvd
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot] at h𝔮
    have : (p : 𝓞 K) = 0 := Ideal.span_singleton_eq_bot.mp h𝔮
    have : p = 0 := by exact_mod_cast this
    omega
  by_cases h𝔮_top : 𝔮 = ⊤
  · rw [h𝔮_top, Ideal.mul_top] at h𝔮
    have h𝔠_le_p : 𝔠 ≤ Ideal.span {(p : 𝓞 K)} := h𝔮 ▸ h𝔠_le
    rcases h1 with ⟨S, hS_mem, hsum⟩
    have hmem_p : ∀ a ∈ 𝔠, ∃ r : 𝓞 K, a = (p : 𝓞 K) * r := fun a ha ↦ by
      have ha' := h𝔠_le_p ha
      rw [Ideal.mem_span_singleton] at ha'
      exact ha'
    choose r hr using fun a (ha : a ∈ 𝔠) ↦ hmem_p a ha
    have hp_eq : (1 : B2) = ((p : ℚ) : B2) *
        ∑ s ∈ S.attach, φ (r s.1.1 (hS_mem s.1 s.2).1) * s.1.2 := by
      rw [hsum, Finset.mul_sum, ← Finset.sum_attach S (fun s ↦ φ s.1 * s.2)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs1 := hr s.1.1 (hS_mem s.1 s.2).1
      conv_lhs => rw [hs1]
      rw [coe_mul_OK, map_mul, mul_assoc]
      congr 1
      change φ ((p : ℤ) : K) = ((p : ℚ) : B2)
      rw [map_intCast]; norm_cast
    have hsum_hur : (∑ s ∈ S.attach, φ (r s.1.1 (hS_mem s.1 s.2).1) * s.1.2) ∈ hurwitz :=
      hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
        (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem s.1 s.2).2
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hsum_hur
    have hn1 : ((p : ℚ) ^ 2) * (mh : ℚ) = 1 := by
      have := congrArg nrd hp_eq
      rw [nrd_mul_B2', hmh] at this
      have hp_nrd : nrd ((p : ℚ) : B2) = (p : ℚ) ^ 2 := by simp [nrd]
      rw [hp_nrd] at this
      simpa [nrd] using this.symm
    have hn1_nat : p ^ 2 * mh = 1 := by exact_mod_cast hn1
    have hp1 : p = 1 := by
      have hp2 : p ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_right hn1_nat
      nlinarith
    omega
  · rcases h1 with ⟨S, hS_mem, hsum⟩
    have h𝔮_le : 𝔮 ≤ Ideal.span {(p : 𝓞 K)} := by
      intro b hb
      have hbp : ∀ s ∈ S, ∃ r : 𝓞 K, b * s.1 = (p : 𝓞 K) * r := by
        intro s hs
        have hmem : b * s.1 ∈ 𝔮 * 𝔭 := Ideal.mul_mem_mul hb (h𝔠_le (hS_mem s hs).1)
        rw [mul_comm, ← h𝔮, Ideal.mem_span_singleton] at hmem
        exact hmem
      choose r hr using hbp
      have hφb : φ b = ((p : ℚ) : B2) *
          ∑ s ∈ S.attach, φ (r s.1 s.2) * s.1.2 := by
        calc φ b = φ b * 1 := (mul_one _).symm
          _ = φ b * ∑ s ∈ S, φ s.1 * s.2 := by rw [← hsum]
          _ = ∑ s ∈ S.attach, φ b * (φ s.1.1 * s.1.2) := by
              rw [Finset.mul_sum, ← Finset.sum_attach S]
          _ = ∑ s ∈ S.attach, φ (b * s.1.1) * s.1.2 := by
              refine Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, ← map_mul]
          _ = ∑ s ∈ S.attach, ((p : ℚ) : B2) * (φ (r s.1 s.2) * s.1.2) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← coe_mul_OK, hr s.1 s.2, coe_mul_OK, map_mul, mul_assoc]
              congr 1
              change φ ((p : ℤ) : K) = _
              rw [map_intCast]; norm_cast
          _ = ((p : ℚ) : B2) * ∑ s ∈ S.attach, φ (r s.1 s.2) * s.1.2 :=
              (Finset.mul_sum _ _ _).symm
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hdiv_hur : φ (((p : ℚ)⁻¹ : ℚ) • (b : K)) ∈ hurwitz := by
        rw [map_smul, hφb, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
        exact hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
          (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem s.1 s.2).2
      have hdiv_int : IsIntegral ℤ (((p : ℚ)⁻¹ : ℚ) • (b : K)) :=
        (embAlgHom_mem_hurwitz_iff hn_sq hn8 hq _).mp hdiv_hur
      refine Ideal.mem_span_singleton.mpr ⟨⟨((p : ℚ)⁻¹ : ℚ) • (b : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change (b : K) = (p : K) * (((p : ℚ)⁻¹ : ℚ) • (b : K))
      rw [Algebra.smul_def]
      have h1' : (p : K) * (algebraMap ℚ K (p : ℚ)⁻¹ * (b : K)) = (b : K) := by
        rw [← mul_assoc]
        have : (p : K) = algebraMap ℚ K (p : ℚ) := by norm_cast
        rw [this, ← map_mul, mul_inv_cancel₀ hp_ne, map_one, one_mul]
      exact h1'.symm
    have h𝔮_eq : 𝔮 = 𝔭 * 𝔮 := le_antisymm (h𝔮 ▸ h𝔮_le) Ideal.mul_le_right
    have h𝔭_top : 𝔭 = ⊤ := by
      have : ⊤ * 𝔮 = 𝔭 * 𝔮 := by rw [Ideal.top_mul, ← h𝔮_eq]
      exact (mul_right_cancel₀ h𝔮_ne_bot this).symm
    exact h𝔭_max.ne_top h𝔭_top

lemma ideal_bimod_rep_unique {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ Emb (-(n : ℤ)) i) (hq₂ : q₂ ∈ Emb (-(n : ℤ)) i)
    {u : B2} (hu : u ∈ ord i) (hnu : nrd u = 1) (hconj : u * q₁ * star u = q₂)
    {I₁ I₂ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI₁ : Odd (Ideal.absNorm I₁.1)) (hI₂ : Odd (Ideal.absNorm I₂.1))
    (hcls : ClassGroup.mk0 I₁ = ClassGroup.mk0 I₂)
    {j₁ j₂ : Fin 2} {y₁ y₂ : B2}
    (hny₁ : ∃ m : ℤ, nrd y₁ = 2 * m + 1)
    (hJ₁ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁ I₁.1 ↔ ∃ b ∈ bimod j₁ i, z = y₁ * b)
    (hny₂ : ∃ m : ℤ, nrd y₂ = 2 * m + 1)
    (hJ₂ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₂ hq₂ I₂.1 ↔ ∃ b ∈ bimod j₂ i, z = y₂ * b) :
    j₁ = j₂ ∧ ∃ w ∈ ord j₂, nrd w = 1 ∧
      w * ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) * star w = (nrd y₂)⁻¹ • (star y₂ * q₂ * y₂) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ₁ := embNeg n q₁ (sqD_sq hq₁)
  let φ₂ := embNeg n q₂ (sqD_sq hq₂)
  obtain ⟨α₁, α₂, hα₁, hα₂, hodd₁, hodd₂, hsp⟩ :=
    div_two_mem_of_odd_norm_ideal_eq hn_sq hn8 hI₁ hI₂ hcls
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
  have hsu : star u * u = 1 := by
    have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
  have hφ_conj : ∀ α : K, φ₂ α = u * φ₁ α * star u := by
    intro α
    have hsq_eq : sqD (-(n : ℤ)) q₂ = u * sqD (-(n : ℤ)) q₁ * star u := by
      simp only [sqD, ← hconj, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hc : ∀ (r : ℚ), u * ((r : ℚ) : B2) * star u = ((r : ℚ) : B2) := fun r ↦ by
        have hcomm : ((r : ℚ) : B2) * u = u * ((r : ℚ) : B2) := by ext <;> simp <;> ring
        rw [← hcomm, mul_assoc, hus, mul_one]
      rw [hc]
    change ((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₂ =
      u * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₁) * star u
    rw [hsq_eq, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hc : u * ((α.re : ℚ) : B2) * star u = ((α.re : ℚ) : B2) := by
      have hcomm : ((α.re : ℚ) : B2) * u = u * ((α.re : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [← hcomm, mul_assoc, hus, mul_one]
    rw [hc]
  have hsp_mem : ∀ (α : 𝓞 K) (I : Ideal (𝓞 K)) (x : 𝓞 K),
      x ∈ Ideal.span {α} * I ↔ ∃ b ∈ I, x = α * b := fun α I x ↦ by
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨r, rfl⟩ := ha
        exact ⟨r * b, I.mul_mem_left r hb, by ring⟩
      · rintro _ _ ⟨bx, hbx, rfl⟩ ⟨by_, hby, rfl⟩
        exact ⟨bx + by_, I.add_mem hbx hby, by ring⟩
    · rintro ⟨b, hb, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
  have hord_span : ∀ (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i) (I : Ideal (𝓞 K)) (α : 𝓞 K),
      Odd (Algebra.norm ℤ α).natAbs →
      ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq (Ideal.span {α} * I) ↔
        ∃ z₀, (z₀ ∈ ord i ∧ z₀ ∈ J_of_ideal q hq I) ∧
          z = embNeg n q (sqD_sq hq) α * z₀ := by
    intro q hq I α hodd z
    let φ := embNeg n q (sqD_sq hq)
    have hα_ord : φ α ∈ ord i := embAlgHom_mem_ord hn_sq hn8 hq α
    have hα_nrd : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
      have hre_sqD : (sqD (-(n : ℤ)) q).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
      have hstar_sqD : star (sqD (-(n : ℤ)) q) = -sqD (-(n : ℤ)) q := by
        ext <;> simp [hre_sqD]
      have hnrd_φ : nrd (φ α) = (α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 := by
        have hsq : sqD (-(n : ℤ)) q * sqD (-(n : ℤ)) q = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
        have hstar_φ : star (φ α) = (((α : K).re : ℚ) : B2) - (α : K).im • sqD (-(n : ℤ)) q := by
          change star ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q) = _
          ext <;> simp [hre_sqD]
        have hmul : φ α * star (φ α) =
            (((α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 : ℚ) : B2) := by
          change ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q) * _ = _
          rw [hstar_φ]
          simp only [add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq]
          ext <;> simp <;> ring
        have h := congrArg QuaternionAlgebra.re hmul
        rw [mul_star_eq_nrd] at h
        simpa using h
      have h2 : ((Algebra.norm ℤ α : ℤ) : ℚ) = (α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 := by
        rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
        ring
      rw [hnrd_φ, h2]
    constructor
    · rintro ⟨hz_ord, S, hS_mem, rfl⟩
      choose b hb_mem hb_eq using fun p (hp : p ∈ S) ↦ (hsp_mem α I p.1).mp (hS_mem p hp).1
      classical
      let z₀ : B2 := ∑ p ∈ S.attach, φ (b p.1 p.2) * p.1.2
      have hz₀_J : z₀ ∈ J_of_ideal q hq I := by
        have hinj : Function.Injective (fun p : {p // p ∈ S} ↦ (b p.1 p.2, p.1.2)) := by
          intro p₁ p₂ h
          dsimp only at h
          have h1 : α * b p₁.1 p₁.2 = α * b p₂.1 p₂.2 := congrArg (α * ·) (Prod.mk.inj h).1
          rw [← hb_eq p₁.1 p₁.2, ← hb_eq p₂.1 p₂.2] at h1
          exact Subtype.ext (Prod.ext h1 (Prod.mk.inj h).2)
        refine ⟨S.attach.image (fun p ↦ (b p.1 p.2, p.1.2)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, _, rfl⟩ := hp
          exact ⟨hb_mem p₀.1 p₀.2, (hS_mem p₀.1 p₀.2).2⟩
        · dsimp only [z₀]; rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
      have hz_eq : ∑ p ∈ S, φ p.1 * p.2 = φ α * z₀ := by
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hb_eq p.1 p.2, coe_mul_OK, map_mul, mul_assoc]
      have hz₀_hur : z₀ ∈ hurwitz := hurwitz.sum_mem fun p _ ↦
        hurwitz.mul_mem (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem p.1 p.2).2
      have hstar_z : star (φ α) * (φ α * z₀) ∈ ord i := by
        rw [← hz_eq]
        exact (ord i).mul_mem (star_mem_ord hα_ord) hz_ord
      have hnm_z : (Algebra.norm ℤ α) • z₀ ∈ ord i := by
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        have h2 : (Algebra.norm ℤ α) • z₀ = star (φ α) * (φ α * z₀) := by
          rw [← mul_assoc, h1, hα_nrd, ← Int.cast_smul_eq_zsmul ℚ]
          ext <;> simp
        rw [h2]; exact hstar_z
      have hz₀_ord : z₀ ∈ ord i := by
        have hodd' : Odd (Algebra.norm ℤ α) := by
          rcases hodd with ⟨k, hk⟩
          rw [Int.odd_iff]; omega
        exact mem_ord_of_odd_zsmul hodd' hz₀_hur hnm_z
      exact ⟨z₀, ⟨hz₀_ord, hz₀_J⟩, hz_eq⟩
    · rintro ⟨z₀, ⟨hz₀_ord, S, hS_mem, rfl⟩, rfl⟩
      refine ⟨(ord i).mul_mem hα_ord hz₀_ord, ?_⟩
      by_cases hα0 : α = 0
      · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        simp [hα0]
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (α * p.1, p.2)) := by
          intro p₁ p₂ h
          dsimp only at h
          exact Prod.ext (mul_left_cancel₀ hα0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
        refine ⟨S.image (fun p ↦ (α * p.1, p.2)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hsp_mem α I (α * p₀.1)).mpr ⟨p₀.1, (hS_mem p₀ hp₀).1, rfl⟩, (hS_mem p₀ hp₀).2⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only
          rw [coe_mul_OK, map_mul, mul_assoc]
  have hJ_u : ∀ (I : Ideal (𝓞 K)) (z : B2), (z ∈ ord i ∧ z ∈ J_of_ideal q₂ hq₂ I) ↔
      ∃ z₀, (z₀ ∈ ord i ∧ z₀ ∈ J_of_ideal q₁ hq₁ I) ∧ z = u * z₀ * star u := by
    intro I z
    constructor
    · rintro ⟨hz_ord, S, hS_mem, rfl⟩
      refine ⟨∑ p ∈ S, φ₁ p.1 * (star u * p.2 * u), ⟨?_, ?_⟩, ?_⟩
      · have hsum_eq : ∑ p ∈ S, φ₁ p.1 * (star u * p.2 * u) =
            star u * (∑ p ∈ S, φ₂ p.1 * p.2) * u := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hφ_conj]
          calc φ₁ p.1 * (star u * p.2 * u)
              = (star u * u) * φ₁ p.1 * (star u * p.2 * u) := by rw [hsu, one_mul]
            _ = star u * ((u * φ₁ p.1 * star u) * p.2) * u := by simp only [mul_assoc]
        rw [hsum_eq]
        exact (ord i).mul_mem ((ord i).mul_mem (star_mem_ord hu) hz_ord) hu
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, star u * p.2 * u)) := by
          intro p₁ p₂ h
          dsimp only at h
          have h2 : star u * p₁.2 * u = star u * p₂.2 * u := (Prod.mk.inj h).2
          have h2' := congrArg (fun x ↦ u * x * star u) h2
          have hl : ∀ x : B2, u * (star u * x * u) * star u = x := fun x ↦ by
            calc u * (star u * x * u) * star u
                = (u * star u) * x * (u * star u) := by simp only [mul_assoc]
              _ = x := by rw [hus, one_mul, mul_one]
          rw [hl, hl] at h2'
          exact Prod.ext (Prod.mk.inj h).1 h2'
        refine ⟨S.image (fun p ↦ (p.1, star u * p.2 * u)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hurwitz.mul_mem
            (ord_le_hurwitz i (star_mem_ord hu)) (hS_mem p₀ hp₀).2) (ord_le_hurwitz i hu)⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hφ_conj]
        symm
        calc u * (φ₁ p.1 * (star u * p.2 * u)) * star u
            = (u * φ₁ p.1 * star u) * p.2 * (u * star u) := by simp only [mul_assoc]
          _ = (u * φ₁ p.1 * star u) * p.2 := by rw [hus, mul_one]
    · rintro ⟨z₀, ⟨hz₀_ord, S, hS_mem, rfl⟩, rfl⟩
      refine ⟨(ord i).mul_mem ((ord i).mul_mem hu hz₀_ord) (star_mem_ord hu), ?_⟩
      classical
      have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, u * p.2 * star u)) := by
        intro p₁ p₂ h
        dsimp only at h
        have h2 : u * p₁.2 * star u = u * p₂.2 * star u := (Prod.mk.inj h).2
        have h2' := congrArg (fun x ↦ star u * x * u) h2
        have hl : ∀ x : B2, star u * (u * x * star u) * u = x := fun x ↦ by
          calc star u * (u * x * star u) * u
              = (star u * u) * x * (star u * u) := by simp only [mul_assoc]
            _ = x := by rw [hsu, one_mul, mul_one]
        rw [hl, hl] at h2'
        exact Prod.ext (Prod.mk.inj h).1 h2'
      refine ⟨S.image (fun p ↦ (p.1, u * p.2 * star u)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hurwitz.mul_mem
          (ord_le_hurwitz i hu) (hS_mem p₀ hp₀).2) (ord_le_hurwitz i (star_mem_ord hu))⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hφ_conj]
        calc u * (φ₁ p.1 * p.2) * star u
            = u * φ₁ p.1 * (star u * u) * p.2 * star u := by rw [hsu, mul_one]; simp only [mul_assoc]
          _ = (u * φ₁ p.1 * star u) * (u * p.2 * star u) := by simp only [mul_assoc]
  let a₁ : B2 := u * φ₁ α₁ * y₁
  let a₂ : B2 := φ₂ α₂ * y₂
  have hna₁_ne : nrd a₁ ≠ 0 := by
    obtain ⟨m₁, hm₁⟩ := hny₁
    have hny₁_ne : nrd y₁ ≠ 0 := by rw [hm₁]; intro h; exact absurd (by exact_mod_cast h : 2 * m₁ + 1 = 0) (by omega)
    have hφα₁_ne : nrd (φ₁ α₁) ≠ 0 := by
      intro h0
      have : φ₁ α₁ = 0 := by
        have h := mul_star_eq_nrd (φ₁ α₁); rw [h0] at h
        have hre := congrArg QuaternionAlgebra.re h
        simp [nrd] at h0
        have : (φ₁ α₁).re = 0 ∧ (φ₁ α₁).imI = 0 ∧ (φ₁ α₁).imJ = 0 ∧ (φ₁ α₁).imK = 0 :=
          ⟨by nlinarith [sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imJ, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imJ, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imJ]⟩
        ext <;> simp [this]
      exact hα₁ (Subtype.ext (φ₁.injective (this.trans (map_zero φ₁).symm)))
    simp only [a₁, nrd_mul_B2', hnu, one_mul]
    exact mul_ne_zero hφα₁_ne hny₁_ne
  have hsa₁_a₁ : star a₁ * a₁ = ((nrd a₁ : ℚ) : B2) := by
    have := mul_star_eq_nrd (star a₁); rwa [nrd_star_B2, star_star] at this
  let w : B2 := (nrd a₁)⁻¹ • (star a₁ * a₂)
  have hlat : ∀ b, b ∈ bimod j₁ i ↔ ∃ c ∈ bimod j₂ i, w * c = b := by
    have hmul_right_B2 : ∀ (x y z : B2), z ≠ 0 → x * z = y * z → x = y := fun x y z hz h ↦ by
      have hnz : nrd z ≠ 0 := by
        intro h0
        simp [nrd] at h0
        have : z.re = 0 ∧ z.imI = 0 ∧ z.imJ = 0 ∧ z.imK = 0 :=
          ⟨by nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imJ, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imI, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imI, sq_nonneg z.imJ]⟩
        exact hz (by ext <;> simp [this])
      have hzs : z * star z = ((nrd z : ℚ) : B2) := mul_star_eq_nrd z
      have h' := congrArg (· * star z) h
      have hc : ∀ a : B2, a * ((nrd z : ℚ) : B2) = ((nrd z : ℚ) : B2) * a := fun a ↦ by
        ext <;> simp <;> ring
      rw [mul_assoc, mul_assoc, hzs, hc x, hc y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h'
      have h'' := congrArg ((nrd z)⁻¹ • ·) h'
      simpa [smul_smul, hnz] using h''
    have hJ_right_mul : ∀ (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i) (I : Ideal (𝓞 K)) (z : B2),
        z ∈ J_of_ideal q hq I → ∀ r ∈ hurwitz, z * r ∈ J_of_ideal q hq I := by
      rintro q hq I z ⟨S, hS_mem, rfl⟩ r hr
      by_cases hr0 : r = 0
      · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        simp [hr0]
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, p.2 * r)) := by
          intro p₁ p₂ h
          dsimp only at h
          exact Prod.ext (Prod.mk.inj h).1 (hmul_right_B2 _ _ r hr0 (Prod.mk.inj h).2)
        refine ⟨S.image (fun p ↦ (p.1, p.2 * r)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hS_mem p₀ hp₀).2 hr⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [mul_assoc]
    have ha₁_a₂ : ∀ z, (∃ b ∈ bimod j₁ i, a₁ * b = z) ↔ ∃ c ∈ bimod j₂ i, a₂ * c = z := by
      intro z
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hz₁ : φ₁ α₁ * (y₁ * b) ∈ ord i ∧ φ₁ α₁ * (y₁ * b) ∈ J_of_ideal q₁ hq₁ (Ideal.span {α₁} * I₁.1) :=
          (hord_span q₁ hq₁ I₁.1 α₁ hodd₁ _).mpr ⟨y₁ * b, (hJ₁ _).mpr ⟨b, hb, rfl⟩, rfl⟩
        have hz₂ : u * (φ₁ α₁ * (y₁ * b)) * star u ∈ ord i ∧
            u * (φ₁ α₁ * (y₁ * b)) * star u ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₁} * I₁.1) :=
          (hJ_u (Ideal.span {α₁} * I₁.1) _).mpr ⟨_, hz₁, rfl⟩
        rw [hsp] at hz₂
        have hz₃ : a₁ * b ∈ ord i ∧ a₁ * b ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₂} * I₂.1) := by
          have heq : a₁ * b = (u * (φ₁ α₁ * (y₁ * b)) * star u) * u := by
            calc a₁ * b = u * (φ₁ α₁ * (y₁ * b)) * (star u * u) := by
                  rw [hsu, mul_one]; simp only [a₁, mul_assoc]
              _ = (u * (φ₁ α₁ * (y₁ * b)) * star u) * u := by simp only [mul_assoc]
          rw [heq]
          exact ⟨(ord i).mul_mem hz₂.1 hu, hJ_right_mul q₂ hq₂ _ _ hz₂.2 u (ord_le_hurwitz i hu)⟩
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := (hord_span q₂ hq₂ I₂.1 α₂ hodd₂ _).mp hz₃
        obtain ⟨c, hc, hc_eq⟩ := (hJ₂ z₀).mp hz₀_mem
        exact ⟨c, hc, by rw [hz₀_eq, hc_eq]; simp only [a₂, φ₂, mul_assoc]; rfl⟩
      · rintro ⟨c, hc, rfl⟩
        have hz₁ : a₂ * c ∈ ord i ∧ a₂ * c ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₂} * I₂.1) :=
          (hord_span q₂ hq₂ I₂.1 α₂ hodd₂ _).mpr ⟨y₂ * c, (hJ₂ _).mpr ⟨c, hc, rfl⟩,
            by simp only [a₂, φ₂, mul_assoc]; rfl⟩
        rw [← hsp] at hz₁
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := (hJ_u (Ideal.span {α₁} * I₁.1) _).mp hz₁
        obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := (hord_span q₁ hq₁ I₁.1 α₁ hodd₁ z₀).mp hz₀_mem
        obtain ⟨b, hb, hb_eq⟩ := (hJ₁ z₁).mp hz₁_mem
        refine ⟨b * star u, bimod_mul_ord_mem hb (star_mem_ord hu), ?_⟩
        rw [hz₀_eq, hz₁_eq, hb_eq]
        simp only [a₁, φ₁, mul_assoc]; rfl
    intro b
    constructor
    · intro hb
      obtain ⟨c, hc, hce⟩ := (ha₁_a₂ (a₁ * b)).mp ⟨b, hb, rfl⟩
      refine ⟨c, hc, ?_⟩
      have := congrArg (fun x ↦ (nrd a₁)⁻¹ • (star a₁ * x)) hce
      rw [← mul_assoc (star a₁) a₁ b, hsa₁_a₁, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne,
        one_smul] at this
      simpa only [w, Algebra.smul_mul_assoc, mul_assoc] using this
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b', hb', hb'e⟩ := (ha₁_a₂ (a₂ * c)).mpr ⟨c, hc, rfl⟩
      have hwc : w * c = b' := by
        have := congrArg (fun x ↦ (nrd a₁)⁻¹ • (star a₁ * x)) hb'e
        rw [← mul_assoc, hsa₁_a₁, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne,
          one_smul] at this
        simpa only [w, Algebra.smul_mul_assoc, mul_assoc] using this.symm
      rwa [hwc]
  obtain ⟨hj, hw_ord, hnw⟩ := bimod_eq_mul_bimod_unique hlat
  subst hj
  have ha₁_w : a₁ * w = a₂ := by
    have ha₁_sy : a₁ * star a₁ = ((nrd a₁ : ℚ) : B2) := mul_star_eq_nrd a₁
    simp only [w, Algebra.mul_smul_comm, ← mul_assoc, ha₁_sy]
    rw [← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne, one_smul]
  have hq_comm₁ : φ₁ α₁ * q₁ = q₁ * φ₁ α₁ := by
    have hq_emb : q₁ = φ₁ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K ((1 - -(n : ℤ) : ℤ) / 2 : ℚ)) := by
      have h1w := embNeg_omega_half (by omega : 0 < n) hq₁
      rw [map_sub, h1w, AlgHom.commutes]
      exact (add_sub_cancel_right q₁ _).symm
    rw [hq_emb, ← map_mul, ← map_mul, mul_comm]
  have ha₁_q : star a₁ * q₂ * a₁ = nrd a₁ • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
    have hy₁_sy : y₁ * star y₁ = ((nrd y₁ : ℚ) : B2) := mul_star_eq_nrd y₁
    have hsy₁_y₁ : star y₁ * y₁ = ((nrd y₁ : ℚ) : B2) := by
      have := mul_star_eq_nrd (star y₁); rwa [nrd_star_B2, star_star] at this
    have hstar_φ₁_φ₁ : star (φ₁ α₁) * φ₁ α₁ = ((nrd (φ₁ α₁) : ℚ) : B2) := by
      have := mul_star_eq_nrd (star (φ₁ α₁)); rwa [nrd_star_B2, star_star] at this
    obtain ⟨m₁, hm₁⟩ := hny₁
    have hny₁_ne : nrd y₁ ≠ 0 := by rw [hm₁]; intro h; exact absurd (by exact_mod_cast h : 2 * m₁ + 1 = 0) (by omega)
    calc star a₁ * q₂ * a₁
        = star y₁ * star (φ₁ α₁) * star u * (u * q₁ * star u) * (u * φ₁ α₁ * y₁) := by
          simp only [a₁, star_mul, hconj, mul_assoc]
      _ = star y₁ * (star (φ₁ α₁) * q₁ * φ₁ α₁) * y₁ := by
          calc star y₁ * star (φ₁ α₁) * star u * (u * q₁ * star u) * (u * φ₁ α₁ * y₁)
              = star y₁ * star (φ₁ α₁) * (star u * u) * q₁ * (star u * u) * φ₁ α₁ * y₁ := by
                simp only [mul_assoc]
            _ = star y₁ * (star (φ₁ α₁) * q₁ * φ₁ α₁) * y₁ := by
                rw [hsu, mul_one, mul_one]; simp only [mul_assoc]
      _ = star y₁ * (nrd (φ₁ α₁) • q₁) * y₁ := by
          rw [mul_assoc (star (φ₁ α₁)) q₁ (φ₁ α₁), ← hq_comm₁, ← mul_assoc (star (φ₁ α₁)),
            hstar_φ₁_φ₁, ← smul_eq_mul_rat_B2]
      _ = (nrd (φ₁ α₁) * nrd y₁) • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
            mul_assoc (nrd (φ₁ α₁)) (nrd y₁), mul_inv_cancel₀ hny₁_ne, mul_one]
      _ = nrd a₁ • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
          simp only [a₁, nrd_mul_B2', hnu, one_mul]
  have ha₂_q : star a₂ * q₂ * a₂ = nrd a₂ • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
    have hq_comm₂ : φ₂ α₂ * q₂ = q₂ * φ₂ α₂ := by
      have hq_emb : q₂ = φ₂ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K ((1 - -(n : ℤ) : ℤ) / 2 : ℚ)) := by
        have h1w := embNeg_omega_half (by omega : 0 < n) hq₂
        rw [map_sub, h1w, AlgHom.commutes]
        exact (add_sub_cancel_right q₂ _).symm
      rw [hq_emb, ← map_mul, ← map_mul, mul_comm]
    have hstar_φ₂_φ₂ : star (φ₂ α₂) * φ₂ α₂ = ((nrd (φ₂ α₂) : ℚ) : B2) := by
      have := mul_star_eq_nrd (star (φ₂ α₂)); rwa [nrd_star_B2, star_star] at this
    obtain ⟨m₂, hm₂⟩ := hny₂
    have hny₂_ne : nrd y₂ ≠ 0 := by rw [hm₂]; intro h; exact absurd (by exact_mod_cast h : 2 * m₂ + 1 = 0) (by omega)
    calc star a₂ * q₂ * a₂
        = star y₂ * (star (φ₂ α₂) * q₂ * φ₂ α₂) * y₂ := by
          simp only [a₂, star_mul, mul_assoc]
      _ = star y₂ * (nrd (φ₂ α₂) • q₂) * y₂ := by
          rw [mul_assoc (star (φ₂ α₂)) q₂ (φ₂ α₂), ← hq_comm₂, ← mul_assoc (star (φ₂ α₂)),
            hstar_φ₂_φ₂, ← smul_eq_mul_rat_B2]
      _ = (nrd (φ₂ α₂) * nrd y₂) • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
            mul_assoc (nrd (φ₂ α₂)) (nrd y₂), mul_inv_cancel₀ hny₂_ne, mul_one]
      _ = nrd a₂ • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
          simp only [a₂, nrd_mul_B2']
  have hna_eq : nrd a₂ = nrd a₁ := by rw [← ha₁_w, nrd_mul_B2', hnw, mul_one]
  have hLHS : star a₂ * q₂ * a₂ = nrd a₁ • (star w * ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) * w) := by
    have h1 : star a₂ * q₂ * a₂ = star w * (star a₁ * q₂ * a₁) * w := by
      conv_lhs => rw [← ha₁_w]
      rw [star_mul]
      simp only [mul_assoc]
    rw [h1, ha₁_q, Algebra.mul_smul_comm (nrd a₁) (star w), Algebra.smul_mul_assoc]
  rw [hna_eq, hLHS] at ha₂_q
  have hcancel := congrArg ((nrd a₁)⁻¹ • ·) ha₂_q
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hna₁_ne, one_smul, one_smul] at hcancel
  refine ⟨rfl, star w, star_mem_ord hw_ord, by rwa [nrd_star_B2], ?_⟩
  simpa [star_star] using hcancel

lemma J_of_ideal_add {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} {z₁ z₂ : B2}
    (hz₁ : z₁ ∈ J_of_ideal q hq I) (hz₂ : z₂ ∈ J_of_ideal q hq I) :
    z₁ + z₂ ∈ J_of_ideal q hq I := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  rcases hz₁ with ⟨S₁, hS₁, rfl⟩
  rcases hz₂ with ⟨S₂, hS₂, rfl⟩
  classical
  let A : Finset (𝓞 K) := S₁.image Prod.fst ∪ S₂.image Prod.fst
  let c : 𝓞 K → B2 := fun a ↦
    (∑ p ∈ S₁.filter (fun p ↦ p.1 = a), p.2) +
    (∑ p ∈ S₂.filter (fun p ↦ p.1 = a), p.2)
  have hc_hur : ∀ a, c a ∈ hurwitz := fun a ↦ hurwitz.add_mem
    (hurwitz.sum_mem fun p hp ↦ (hS₁ p (Finset.mem_filter.mp hp).1).2)
    (hurwitz.sum_mem fun p hp ↦ (hS₂ p (Finset.mem_filter.mp hp).1).2)
  have hA_mem : ∀ a ∈ A, a ∈ I := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
    rcases ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hS₁ p hp).1
    · exact (hS₂ p hp).1
  have hinj : Function.Injective (fun a : 𝓞 K ↦ (a, c a)) := fun _ _ h ↦ congrArg Prod.fst h
  refine ⟨A.image (fun a ↦ (a, c a)), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨hA_mem a ha, hc_hur a⟩
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsum1 : ∑ p ∈ S₁, φ p.1 * p.2 = ∑ a ∈ A, φ a * ∑ p ∈ S₁.filter (fun p ↦ p.1 = a), p.2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := S₁) (t := A) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) (fun p ↦ φ p.1 * p.2)
      rw [← hf]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hsum2 : ∑ p ∈ S₂, φ p.1 * p.2 = ∑ a ∈ A, φ a * ∑ p ∈ S₂.filter (fun p ↦ p.1 = a), p.2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := S₂) (t := A) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) (fun p ↦ φ p.1 * p.2)
      rw [← hf]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ (mul_add (φ a) _ _).symm

lemma J_of_ideal_sum {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    {ι : Type*} (s : Finset ι) (f : ι → B2) (hf : ∀ x ∈ s, f x ∈ J_of_ideal q hq I) :
    ∑ x ∈ s, f x ∈ J_of_ideal q hq I := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact J_of_ideal_add hq (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

lemma clKAct_rep_exists {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    ∃ (j : Fin 2) (q' : B2), q' ∈ EmbPos n j ∧
      ∃ (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
        (y : B2),
        ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) ∧
        y ∈ bimod (Quotient.out x).1 j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
        (∀ z, z ∈ ord (Quotient.out x).1 ∧ z ∈ J_of_ideal (Quotient.out x).2.1 (Quotient.out x).2.2.1 I.1 ↔
          ∃ b ∈ bimod j (Quotient.out x).1, z = y * b) ∧
        q' = (nrd y)⁻¹ • (star y * (Quotient.out x).2.1 * y) := by
  let I := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose
  have hI_cls : ClassGroup.mk0 I = A := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose_spec.1
  have hI_odd : Odd (Ideal.absNorm I.1) := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose_spec.2
  let a := Quotient.out x
  obtain ⟨j, y, hy_bimod, hny_odd, _, hJ, hord⟩ := ideal_bimod_rep hn_sq hn8 a.2.2.1 I hI_odd
  have hq'_mem : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ EmbPos n j := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 a.2.2.1
    have hq'_ord : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ ord j := by
      have h1 := hord αq
      rw [hαq] at h1
      exact h1
    exact embPos_conj_of_bimod hn8 hy_bimod hny_odd a.2.2 hq'_ord
  exact ⟨j, (nrd y)⁻¹ • (star y * a.2.1 * y), hq'_mem, I, y, hI_cls, hI_odd, hy_bimod, hny_odd, hJ, rfl⟩

noncomputable def clKAct {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) : X n :=
  let h := clKAct_rep_exists hn_sq hn8 A x
  Quotient.mk (EmbPosEquiv n) ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

lemma clKAct_eq_of_rep_aux {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {a b : Σ i : Fin 2, EmbPos n i} (hab : EmbPosEquiv n a b)
    {I I₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI_cls : ClassGroup.mk0 I = ClassGroup.mk0 I₀)
    (hI_odd : Odd (Ideal.absNorm I.1)) (hI₀_odd : Odd (Ideal.absNorm I₀.1))
    {j j₀ : Fin 2} {y y₀ : B2}
    (hny : ∃ m : ℤ, nrd y = 2 * m + 1) (hny₀ : ∃ m : ℤ, nrd y₀ = 2 * m + 1)
    (hJ : ∀ z, z ∈ ord a.1 ∧ z ∈ J_of_ideal a.2.1 a.2.2.1 I.1 ↔ ∃ c ∈ bimod j a.1, z = y * c)
    (hJ₀ : ∀ z, z ∈ ord b.1 ∧ z ∈ J_of_ideal b.2.1 b.2.2.1 I₀.1 ↔ ∃ c ∈ bimod j₀ b.1, z = y₀ * c)
    {q₀ : B2} (hq₀_mem : q₀ ∈ EmbPos n j₀)
    (hq₀_eq : q₀ = (nrd y₀)⁻¹ • (star y₀ * b.2.1 * y₀))
    (hq' : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ EmbPos n j) :
    Quotient.mk (EmbPosEquiv n) ⟨j₀, q₀, hq₀_mem⟩ =
      Quotient.mk (EmbPosEquiv n) ⟨j, (nrd y)⁻¹ • (star y * a.2.1 * y), hq'⟩ := by
  rcases a with ⟨i, q, hq⟩
  rcases b with ⟨i', q', hq'_a⟩
  rcases hab with ⟨hi_eq, u, hu, hnu, hconj⟩
  dsimp only at hi_eq
  subst hi_eq
  obtain ⟨hj, w, hw_ord, hnw, hw_conj⟩ :=
    ideal_bimod_rep_unique hn_sq hn8 hq.1 hq'_a.1 hu hnu hconj hI_odd hI₀_odd
      hI_cls hny hJ hny₀ hJ₀
  apply Quotient.sound
  refine ⟨hj.symm, ?_⟩
  subst hj
  change ∃ w ∈ ord j, nrd w = 1 ∧ w * q₀ * star w = (nrd y)⁻¹ • (star y * q * y)
  rw [hq₀_eq]
  refine ⟨star w, star_mem_ord hw_ord, by rwa [nrd_star_B2], ?_⟩
  have hsw : star w * w = 1 := by
    have := mul_star_eq_nrd (star w); rwa [nrd_star_B2, hnw, star_star] at this
  calc star w * ((nrd y₀)⁻¹ • (star y₀ * q' * y₀)) * star (star w)
      = star w * (w * ((nrd y)⁻¹ • (star y * q * y)) * star w) * w := by rw [← hw_conj, star_star]
    _ = (star w * w) * ((nrd y)⁻¹ • (star y * q * y)) * (star w * w) := by simp only [mul_assoc]
    _ = (nrd y)⁻¹ • (star y * q * y) := by rw [hsw, one_mul, mul_one]

lemma clKAct_eq_of_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_cls : ClassGroup.mk0 I = A) (hI_odd : Odd (Ideal.absNorm I.1))
    {j : Fin 2} {y : B2} (hny : ∃ m : ℤ, nrd y = 2 * m + 1)
    (hJ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 I.1 ↔ ∃ b ∈ bimod j i, z = y * b)
    (hq' : (nrd y)⁻¹ • (star y * q * y) ∈ EmbPos n j) :
    clKAct hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨j, (nrd y)⁻¹ • (star y * q * y), hq'⟩ := by
  dsimp only [clKAct]
  set h := clKAct_rep_exists hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩)
  obtain ⟨hq₀_mem, I₀, y₀, hI₀_cls, hI₀_odd, _, hny₀, hJ₀, hq₀_eq⟩ := h.choose_spec.choose_spec
  have ha_eq : EmbPosEquiv n ⟨i, q, hq⟩ (Quotient.out (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩)) :=
    (Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq _).symm
  exact clKAct_eq_of_rep_aux hn_sq hn8 ha_eq (hI_cls.trans hI₀_cls.symm) hI_odd hI₀_odd
    hny hny₀ hJ hJ₀ hq₀_mem hq₀_eq hq'

lemma clKAct_one {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x : X n) :
    clKAct hn_sq hn8 1 x = x := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    have h1_odd : Odd (Ideal.absNorm (1 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))) := by
      simp
    have h1_mem : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 1 ↔ ∃ b ∈ bimod i i, z = 1 * b := by
      intro z
      have hord_i : bimod i i = ord i := by fin_cases i <;> rfl
      rw [hord_i]
      constructor
      · rintro ⟨hz, _⟩; exact ⟨z, hz, (one_mul z).symm⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨by simpa using hb, ⟨{(1, b)}, fun p hp ↦ ?_, by simp⟩⟩
        simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top, ord_le_hurwitz i hb⟩
    have hq'_eq : (nrd (1 : B2))⁻¹ • (star (1 : B2) * q * 1) = q := by simp [nrd]
    have hq' : (nrd (1 : B2))⁻¹ • (star (1 : B2) * q * 1) ∈ EmbPos n i := by rwa [hq'_eq]
    rw [clKAct_eq_of_rep hn_sq hn8 1 hq 1 (map_one ClassGroup.mk0) h1_odd
      ⟨0, by simp [nrd]⟩ h1_mem hq']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq'_eq))

lemma clKAct_mul {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    clKAct hn_sq hn8 (A * B) x = clKAct hn_sq hn8 A (clKAct hn_sq hn8 B x) := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨IB, hIB_cls, hIB_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 B
    obtain ⟨IA, hIA_cls, hIA_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, yB, hyB_bimod, ⟨mB, hnyB⟩, hJB_hur, hJB_ord, hord_B⟩ :=
      ideal_bimod_rep hn_sq hn8 hq.1 IB hIB_odd
    set q' := (nrd yB)⁻¹ • (star yB * q * yB)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hyB_bimod ⟨mB, hnyB⟩ hq (by rw [← hαq]; exact hord_B αq)
    obtain ⟨k, yA, hyA_bimod, ⟨mA, hnyA⟩, hJA_hur, hJA_ord, hord_A⟩ :=
      ideal_bimod_rep hn_sq hn8 hq'_mem.1 IA hIA_odd
    set q'' := (nrd yA)⁻¹ • (star yA * q' * yA)
    have hq''_mem : q'' ∈ EmbPos n k := by
      obtain ⟨αq', hαq'⟩ := embNeg_mem_range_int hn_sq hn8 hq'_mem.1
      exact embPos_conj_of_bimod hn8 hyA_bimod ⟨mA, hnyA⟩ hq'_mem (by rw [← hαq']; exact hord_A αq')
    rw [clKAct_eq_of_rep hn_sq hn8 B hq IB hIB_cls hIB_odd ⟨mB, hnyB⟩ hJB_ord hq'_mem]
    rw [clKAct_eq_of_rep hn_sq hn8 A hq'_mem IA hIA_cls hIA_odd ⟨mA, hnyA⟩ hJA_ord hq''_mem]
    set yAB := yB * yA
    have hyAB_bimod : yAB ∈ bimod i k := bimod_mul_bimod_mem hyB_bimod hyA_bimod
    have hnyAB : ∃ m : ℤ, nrd yAB = 2 * m + 1 :=
      ⟨2 * mB * mA + mB + mA, by simp only [yAB, nrd_mul_B2', hnyB, hnyA]; push_cast; ring⟩
    have hq''_eq : (nrd yAB)⁻¹ • (star yAB * q * yAB) = q'' := by
      simp only [q'', q', yAB, star_mul, nrd_mul_B2', mul_inv]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
      congr 1
      ring
    have hq''_mem' : (nrd yAB)⁻¹ • (star yAB * q * yAB) ∈ EmbPos n k := by rwa [hq''_eq]
    have hIAB_cls : ClassGroup.mk0 (IA * IB) = A * B := by rw [map_mul, hIA_cls, hIB_cls]
    have hIAB_odd : Odd (Ideal.absNorm (IA * IB).1) := by
      change Odd (Ideal.absNorm (IA.1 * IB.1))
      rw [map_mul]; exact hIA_odd.mul hIB_odd
    have hJAB_hur : ∀ z, z ∈ J_of_ideal q hq.1 (IA * IB).1 ↔ ∃ h ∈ hurwitz, z = yAB * h := by
      let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
      let φ := embNeg n q (sqD_sq hq.1)
      let φ' := embNeg n q' (sqD_sq hq'_mem.1)
      have hnyB_ne : nrd yB ≠ 0 := by
        rw [hnyB]; intro h; exact absurd (by exact_mod_cast h : 2 * mB + 1 = 0) (by omega)
      have hyB_syB : yB * star yB = ((nrd yB : ℚ) : B2) := mul_star_eq_nrd yB
      have hsyB_yB : star yB * yB = ((nrd yB : ℚ) : B2) := by
        have := mul_star_eq_nrd (star yB); rwa [nrd_star_B2, star_star] at this
      have hφ_conj : ∀ α : K, φ α * yB = yB * φ' α := by
        intro α
        have hsq_eq : sqD (-(n : ℤ)) q * yB = yB * sqD (-(n : ℤ)) q' := by
          have hsq' : nrd yB • sqD (-(n : ℤ)) q' = star yB * sqD (-(n : ℤ)) q * yB := by
            simp only [q', sqD, smul_sub, smul_smul]
            have hc : ∀ (r : ℚ) (v : B2), ((r : ℚ) : B2) * v = v * ((r : ℚ) : B2) := fun r v ↦ by
              ext <;> simp <;> ring
            have hterm : ∀ (r : ℚ), star yB * ((r : ℚ) : B2) * yB = nrd yB • ((r : ℚ) : B2) := fun r ↦ by
              rw [← hc r (star yB), mul_assoc, hsyB_yB, hc r ((nrd yB : ℚ) : B2), ← smul_eq_mul_rat_B2]
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [hterm]
            congr 1; congr 1; field_simp
          have h1 := congrArg (yB * ·) hsq'
          rw [Algebra.mul_smul_comm, ← mul_assoc yB, ← mul_assoc yB, hyB_syB,
            ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc] at h1
          have h2 := congrArg ((nrd yB)⁻¹ • ·) h1
          simpa [smul_smul, hnyB_ne, mul_assoc] using h2.symm
        change (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q) * yB =
          yB * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q')
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq_eq]
        have hc : ((α.re : ℚ) : B2) * yB = yB * ((α.re : ℚ) : B2) := by
          ext <;> simp <;> ring
        rw [hc]
      intro z
      constructor
      · rintro ⟨S, hS_mem, rfl⟩
        have hterm : ∀ p ∈ S, ∃ h ∈ hurwitz, φ p.1 * p.2 = yAB * h := by
          intro p hp
          have hp1 : p.1 ∈ IA.1 * IB.1 := (hS_mem p hp).1
          have hsub : ∀ x ∈ IA.1 * IB.1, ∀ h ∈ hurwitz, ∃ h' ∈ hurwitz, φ x * h = yAB * h' := by
            intro x hx
            refine Submodule.mul_induction_on hx ?_ ?_
            · intro a ha b hb h hh
              have hb_J : φ b * h ∈ J_of_ideal q hq.1 IB.1 :=
                ⟨{(b, h)}, fun p' hp' ↦ by simp only [Finset.mem_singleton] at hp'; subst hp'; exact ⟨hb, hh⟩, by simp [φ]⟩
              obtain ⟨hb', hhb', hb'_eq⟩ := (hJB_hur _).mp hb_J
              have ha_J : φ' a * hb' ∈ J_of_ideal q' hq'_mem.1 IA.1 :=
                ⟨{(a, hb')}, fun p' hp' ↦ by simp only [Finset.mem_singleton] at hp'; subst hp'; exact ⟨ha, hhb'⟩, by simp [φ']⟩
              obtain ⟨h', hh', h'_eq⟩ := (hJA_hur _).mp ha_J
              refine ⟨h', hh', ?_⟩
              calc φ (a * b) * h = φ a * (φ b * h) := by rw [map_mul, mul_assoc]
                _ = φ a * (yB * hb') := by rw [hb'_eq]
                _ = yB * (φ' a * hb') := by rw [← mul_assoc, hφ_conj, mul_assoc]
                _ = yAB * h' := by rw [h'_eq, mul_assoc]
            · intro x y hx' hy' h hh
              obtain ⟨h₁, hh₁, heq₁⟩ := hx' h hh
              obtain ⟨h₂, hh₂, heq₂⟩ := hy' h hh
              exact ⟨h₁ + h₂, hurwitz.add_mem hh₁ hh₂, by
                rw [coe_add_OK, map_add, add_mul, heq₁, heq₂, mul_add]⟩
          exact hsub p.1 hp1 p.2 (hS_mem p hp).2
        choose h hh_hur hh_eq using hterm
        refine ⟨∑ p ∈ S.attach, h p.1 p.2, hurwitz.sum_mem fun p _ ↦ hh_hur p.1 p.2, ?_⟩
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun p _ ↦ hh_eq p.1 p.2
      · rintro ⟨h, hh_hur, rfl⟩
        have hyA_J : yA ∈ J_of_ideal q' hq'_mem.1 IA.1 :=
          (hJA_hur yA).mpr ⟨1, hurwitz.one_mem, (mul_one yA).symm⟩
        obtain ⟨SA, hSA_mem, hSA_eq⟩ := hyA_J
        have hyB_J : yB ∈ J_of_ideal q hq.1 IB.1 :=
          (hJB_hur yB).mpr ⟨1, hurwitz.one_mem, (mul_one yB).symm⟩
        obtain ⟨SB, hSB_mem, hSB_eq⟩ := hyB_J
        have heq_sum : yAB * h = ∑ pA ∈ SA, ∑ pB ∈ SB, φ (pA.1 * pB.1) * (pB.2 * (pA.2 * h)) := by
          calc yAB * h = yB * (∑ pA ∈ SA, φ' pA.1 * pA.2) * h := by rw [← hSA_eq]
            _ = ∑ pA ∈ SA, (yB * φ' pA.1) * (pA.2 * h) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun pA _ ↦ by simp only [mul_assoc]
            _ = ∑ pA ∈ SA, φ pA.1 * (yB * (pA.2 * h)) := by
                refine Finset.sum_congr rfl fun pA _ ↦ by rw [← hφ_conj, mul_assoc]
            _ = ∑ pA ∈ SA, φ pA.1 * ((∑ pB ∈ SB, φ pB.1 * pB.2) * (pA.2 * h)) := by
                rw [← hSB_eq]
            _ = ∑ pA ∈ SA, ∑ pB ∈ SB, φ (pA.1 * pB.1) * (pB.2 * (pA.2 * h)) := by
                refine Finset.sum_congr rfl fun pA _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun pB _ ↦ by
                  rw [map_mul, mul_assoc, mul_assoc]
        rw [heq_sum]
        refine J_of_ideal_sum hq.1 SA _ fun pA hpA ↦ J_of_ideal_sum hq.1 SB _ fun pB hpB ↦ ?_
        refine ⟨{(pA.1 * pB.1, pB.2 * (pA.2 * h))}, fun p hp ↦ ?_, by simp [φ]⟩
        simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨Ideal.mul_mem_mul (hSA_mem pA hpA).1 (hSB_mem pB hpB).1,
          hurwitz.mul_mem (hSB_mem pB hpB).2 (hurwitz.mul_mem (hSA_mem pA hpA).2 hh_hur)⟩
    have hJAB_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 (IA * IB).1 ↔
        ∃ b ∈ bimod k i, z = yAB * b := by
      intro z
      constructor
      · rintro ⟨hz_ord, hz_J⟩
        obtain ⟨h, hh_hur, rfl⟩ := (hJAB_hur z).mp hz_J
        have hsy_z : star yAB * (yAB * h) ∈ bimod k i := by
          have hz_bimod : yAB * h ∈ bimod i i := by fin_cases i <;> exact hz_ord
          exact bimod_mul_bimod_mem (star_mem_bimod hyAB_bimod) hz_bimod
        obtain ⟨mAB, hmAB⟩ := hnyAB
        have hny_h : (2 * mAB + 1 : ℤ) • h ∈ bimod k i := by
          have hsy_y : star yAB * yAB = ((nrd yAB : ℚ) : B2) := by
            have := mul_star_eq_nrd (star yAB); rwa [nrd_star_B2, star_star] at this
          have heq : (2 * mAB + 1 : ℤ) • h = star yAB * (yAB * h) := by
            rw [← mul_assoc, hsy_y, hmAB, ← Int.cast_smul_eq_zsmul ℚ]
            ext <;> simp
          rw [heq]; exact hsy_z
        exact ⟨h, mem_bimod_of_odd_zsmul ⟨mAB, rfl⟩ hh_hur hny_h, rfl⟩
      · rintro ⟨b, hb_bimod, rfl⟩
        exact ⟨by fin_cases i <;> exact bimod_mul_bimod_mem hyAB_bimod hb_bimod,
          (hJAB_hur _).mpr ⟨b, bimod_le_hurwitz k i hb_bimod, rfl⟩⟩
    rw [clKAct_eq_of_rep hn_sq hn8 (A * B) hq (IA * IB) hIAB_cls hIAB_odd hnyAB hJAB_ord hq''_mem']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq''_eq))

lemma clKAct_free {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} {x : X n}
    (hfix : clKAct hn_sq hn8 A x = x) : A = 1 := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨I, hI_cls, hI_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, hJ_hur, hJ_ord, hord⟩ :=
      ideal_bimod_rep hn_sq hn8 hq.1 I hI_odd
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hy_bimod ⟨m, hny⟩ hq (by rw [← hαq]; exact hord αq)
    rw [clKAct_eq_of_rep hn_sq hn8 A hq I hI_cls hI_odd ⟨m, hny⟩ hJ_ord hq'_mem] at hfix
    have heq := (Quotient.eq (r := EmbPosEquiv n)).mp hfix
    obtain ⟨hj, u, hu, hnu, hconj⟩ := heq
    dsimp only at hj; subst hj
    set y' := y * star u
    have hy'_ord : y' ∈ ord j := by
      have hu_bimod : star u ∈ bimod j j := by fin_cases j <;> exact star_mem_ord hu
      have h1 := bimod_mul_bimod_mem hy_bimod hu_bimod
      fin_cases j <;> exact h1
    have hny_ne : nrd y ≠ 0 := by rw [hny]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
    have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
    have hsu : star u * u = 1 := by
      have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
    have hy'_comm : y' * q = q * y' := by
      have h1 : u * q' * star u = q := hconj
      have h2 : q * y = y * q' := by
        symm
        calc y * q' = y * ((nrd y)⁻¹ • (star y * q * y)) := rfl
          _ = (nrd y)⁻¹ • ((y * star y) * q * y) := by
              simp only [Algebra.mul_smul_comm, mul_assoc]
          _ = (nrd y)⁻¹ • (nrd y • (q * y)) := by
              rw [hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc]
          _ = q * y := by rw [smul_smul, inv_mul_cancel₀ hny_ne, one_smul]
      calc y' * q = y * star u * (u * q' * star u) := by rw [h1]
        _ = y * (star u * u) * q' * star u := by simp only [mul_assoc]
        _ = y * q' * star u := by rw [hsu, mul_one]
        _ = q * y' := by rw [← h2, mul_assoc]
    obtain ⟨α, hα_eq⟩ := centralizer_emb_eq hn_sq hn8 hq.1 hy'_ord hy'_comm
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let φ := embNeg n q (sqD_sq hq.1)
    have hα_ne : α ≠ 0 := by
      intro h0
      have hy'0 : y' = 0 := by rw [← hα_eq, h0]; simp 
      have : nrd y' = 0 := by rw [hy'0]; simp [nrd]
      have hn' : nrd y' = nrd y := by simp only [y', nrd_mul_B2', nrd_star_B2, hnu, mul_one]
      exact hny_ne (hn' ▸ this)
    have hJ_y' : ∀ z, z ∈ J_of_ideal q hq.1 I.1 ↔ ∃ h ∈ hurwitz, z = y' * h := by
      intro z; rw [hJ_hur]
      have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨u * h, hurwitz.mul_mem (ord_le_hurwitz j hu) hh, by
          simp only [y', mul_assoc]; rw [← mul_assoc (star u), hsu, one_mul]⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨star u * h, hurwitz.mul_mem (ord_le_hurwitz j (star_mem_ord hu)) hh, by
          simp only [y', mul_assoc]⟩
    have hI_le : I.1 ≤ Ideal.span {α} := by
      intro b hb
      have hb_J : φ b ∈ J_of_ideal q hq.1 I.1 :=
        ⟨{(b, 1)}, fun p hp ↦ (by
          simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hb, hurwitz.one_mem⟩), by simp [φ]⟩
      obtain ⟨h, hh_hur, hh_eq⟩ := (hJ_y' _).mp hb_J
      rw [← hα_eq] at hh_eq
      have hdiv_eq : φ (((α : K)⁻¹ : K) * (b : K)) = h := by
        have hα_ne_K : (α : K) ≠ 0 := Subtype.coe_ne_coe.mpr hα_ne
        have hmul0 : φ α * (φ (((α : K)⁻¹ : K) * (b : K)) - h) = 0 := by
          rw [mul_sub, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hα_ne_K, one_mul, hh_eq, sub_self]
        have hφα_ne : φ α ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext (φ.injective (h0.trans (map_zero φ).symm)))
        have hnz : nrd (φ α) ≠ 0 := by
          intro h0
          simp [nrd] at h0
          have : (φ α).re = 0 ∧ (φ α).imI = 0 ∧ (φ α).imJ = 0 ∧ (φ α).imK = 0 :=
            ⟨by nlinarith [sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ]⟩
          exact hφα_ne (by ext <;> simp [this])
        have hstar_mul := congrArg (star (φ α) * ·) hmul0
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        rw [← mul_assoc, h1, ← smul_eq_mul_rat_B2, mul_zero] at hstar_mul
        have h2 := congrArg ((nrd (φ α))⁻¹ • ·) hstar_mul
        simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at h2
        exact sub_eq_zero.mp h2
      have hdiv_int : IsIntegral ℤ (((α : K)⁻¹ : K) * (b : K)) :=
        (embNeg_mem_hurwitz_iff hn_sq hn8 hq.1 _).mp (hdiv_eq ▸ hh_hur)
      refine Ideal.mem_span_singleton.mpr ⟨⟨((α : K)⁻¹ : K) * (b : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change (b : K) = (α : K) * (((α : K)⁻¹ : K) * (b : K))
      have hα_ne_K : (α : K) ≠ 0 := Subtype.coe_ne_coe.mpr hα_ne
      rw [← mul_assoc, mul_inv_cancel₀ hα_ne_K, one_mul]
    obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr hI_le
    have hy'_in_J : y' ∈ J_of_ideal q hq.1 I.1 :=
      (hJ_y' y').mpr ⟨1, hurwitz.one_mem, (mul_one y').symm⟩
    rw [h𝔠] at hy'_in_J
    have h1_in_J : (1 : B2) ∈ J_of_ideal q hq.1 𝔠 := by
      rcases hy'_in_J with ⟨S, hS_mem, hsum⟩
      have hsp_mem : ∀ x, x ∈ Ideal.span {α} * 𝔠 ↔ ∃ b ∈ 𝔠, x = α * b := fun x ↦ by
        constructor
        · intro hx
          refine Submodule.mul_induction_on hx ?_ ?_
          · intro a ha b hb; rw [Ideal.mem_span_singleton] at ha; obtain ⟨r, rfl⟩ := ha
            exact ⟨r * b, 𝔠.mul_mem_left r hb, by ring⟩
          · rintro _ _ ⟨bx, hbx, rfl⟩ ⟨by_, hby, rfl⟩; exact ⟨bx + by_, 𝔠.add_mem hbx hby, by ring⟩
        · rintro ⟨b, hb, rfl⟩; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
      choose b hb_mem hb_eq using fun p (hp : p ∈ S) ↦ (hsp_mem p.1).mp (hS_mem p hp).1
      classical
      have hinj : Function.Injective (fun p : {p // p ∈ S} ↦ (b p.1 p.2, p.1.2)) := by
        intro p₁ p₂ h
        dsimp only at h
        have h1 : α * b p₁.1 p₁.2 = α * b p₂.1 p₂.2 := congrArg (α * ·) (Prod.mk.inj h).1
        rw [← hb_eq p₁.1 p₁.2, ← hb_eq p₂.1 p₂.2] at h1
        exact Subtype.ext (Prod.ext h1 (Prod.mk.inj h).2)
      refine ⟨S.attach.image (fun p ↦ (b p.1 p.2, p.1.2)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, _, rfl⟩ := hp
        exact ⟨hb_mem p₀.1 p₀.2, (hS_mem p₀.1 p₀.2).2⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
        have hmul_eq : φ α * (∑ p ∈ S.attach, φ (b p.1 p.2) * p.1.2) = φ α * 1 := by
          rw [mul_one, Finset.mul_sum]
          conv_rhs => rw [hα_eq, hsum, ← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hb_eq p.1 p.2, coe_mul_OK, map_mul, mul_assoc]
        have hφα_ne : φ α ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext (φ.injective (h0.trans (map_zero φ).symm)))
        have hnz : nrd (φ α) ≠ 0 := by
          intro h0
          simp [nrd] at h0
          have : (φ α).re = 0 ∧ (φ α).imI = 0 ∧ (φ α).imJ = 0 ∧ (φ α).imK = 0 :=
            ⟨by nlinarith [sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ]⟩
          exact hφα_ne (by ext <;> simp [this])
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        have hstar_mul := congrArg (star (φ α) * ·) hmul_eq
        rw [← mul_assoc, ← mul_assoc, h1, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at hstar_mul
        have h2 := congrArg ((nrd (φ α))⁻¹ • ·) hstar_mul
        simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h2
        exact h2.symm
    have h𝔠_top : 𝔠 = ⊤ := embAlgHom_ideal_mul_hurwitz_eq_one hn_sq hn8 hq.1 h1_in_J
    rw [h𝔠_top, Ideal.mul_top] at h𝔠
    rw [← hI_cls, ClassGroup.mk0_eq_one_iff]
    exact ⟨α, h𝔠⟩

noncomputable def clK_equiv_X {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x₀ : X n) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ≃ X n := by
  let f : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) → X n :=
    fun A ↦ clKAct hn_sq hn8 A x₀
  have hinj : Function.Injective f := by
    intro A B hAB
    have h1 : clKAct hn_sq hn8 (A⁻¹ * B) x₀ = x₀ := by
      rw [clKAct_mul]
      change clKAct hn_sq hn8 A⁻¹ (f B) = x₀
      rw [← hAB]
      dsimp only [f]
      rw [← clKAct_mul, inv_mul_cancel, clKAct_one]
    have h2 : A⁻¹ * B = 1 := clKAct_free hn_sq hn8 h1
    exact inv_mul_eq_one.mp h2
  haveI : Finite (X n) := X_finite hn8
  haveI : Fintype (X n) := Fintype.ofFinite (X n)
  have hcard : Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) =
      Fintype.card (X n) := by
    have h := natCard_X_eq_classNumber hn_sq hn8
    rw [NumberField.classNumber, Nat.card_eq_fintype_card] at h
    exact h.symm
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

end ClKAction

end TauTrack.GrossZagier.GrossHeightTunnell
