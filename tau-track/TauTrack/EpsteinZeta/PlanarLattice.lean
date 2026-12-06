module

public import TauTrack.EpsteinZeta.FunctionalEquation
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic

/-!
# A lattice in the plane is similar to its dual: each Epstein zeta function has its own
functional equation

Let `K` be an imaginary quadratic field. Its mixed space is one copy of `ℂ`, with the Euclidean
form `‖x‖² = N(x)` (`mixedInner_self_eq_norm`), and every lattice of the plane is isometric to a
full lattice `L` of it. S41 proved `Λ_L(1 − s) = covol(L)⁻¹ Λ_{L^∨}(s)` for the completed Epstein
zeta function. In rank two the dual lattice is the lattice itself, turned by a quarter and
rescaled, so the functional equation relates `Λ_L` to itself:

* `rotLin`: the quarter turn, multiplication by `I` at the complex places; it preserves
  `mixedInner` (`mixedInner_rot_rot`), and for a totally complex field it is skew
  (`mixedInner_rot_left`) with square `−1` (`rot_rot`).
* `exists_mixedDual_eq`: **`L^∨ = d⁻¹ · rot⁻¹(L)`** for some real `d ≠ 0` (the area of a basis).
* `epsteinCont_mixedDual`: **`Z_{L^∨}(s) = covol(L)^{2s} Z_L(s)`** for the continuations, `s ≠ 1`.
  The constant is identified by comparing residues at `s = 1`, not by a determinant.
* `completedEpstein_one_sub`: **`Λ_L(1 − s) = covol(L)^{2s − 1} Λ_L(s)`**.
* `completedEpstein_one_sub_of_covolume_eq_one`: `Λ_L(1 − s) = Λ_L(s)` when `covol(L) = 1`.
* `epsteinZeta_idealLattice`, `covolume_idealLattice_imagQuad`: for a fractional ideal `I`,
  `Z(s) = ∑ N(x)^{−s}` over the non-zero elements, and `covol = N(I) √|d_K| / 2`.

So the Epstein zeta function of every ideal class of `K` has a functional equation `s ↔ 1 − s`
by itself. TauCeti's `main` branch (newer than the pin used here) has the functional equation of
the partial zeta function of every ideal class of every number field
(`completedPartialZeta_one_sub`, `I ↦` the trace dual of `I`). The statement here is for all
lattices of the plane, ideals or not, and is proved from S41's Epstein functional equation.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

open Complex Filter Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions TauTrack.EpsteinZeta
open scoped Real Topology Classical nonZeroDivisors

namespace TauTrack.EpsteinZeta

variable {K : Type*} [Field K] [NumberField K]

/-! ## Bilinearity of the Euclidean pairing -/

theorem mixedInner_add_left (x y z : mixedSpace K) :
    mixedInner K (x + y) z = mixedInner K x z + mixedInner K y z := by
  rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_add,
    LinearMap.add_apply]

theorem mixedInner_smul_left (c : ℝ) (x z : mixedSpace K) :
    mixedInner K (c • x) z = c * mixedInner K x z := by
  rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

theorem mixedInner_add_right (x y z : mixedSpace K) :
    mixedInner K x (y + z) = mixedInner K x y + mixedInner K x z := by
  rw [mixedInner_comm, mixedInner_add_left, mixedInner_comm K y, mixedInner_comm K z]

theorem mixedInner_smul_right (c : ℝ) (x z : mixedSpace K) :
    mixedInner K x (c • z) = c * mixedInner K x z := by
  rw [mixedInner_comm, mixedInner_smul_left, mixedInner_comm]

theorem mixedInner_neg_right (x z : mixedSpace K) :
    mixedInner K x (-z) = -mixedInner K x z := by
  rw [← neg_one_smul ℝ z, mixedInner_smul_right, neg_one_mul]

theorem mixedInner_zero_right (x : mixedSpace K) : mixedInner K x 0 = 0 := by
  rw [← zero_smul ℝ (0 : mixedSpace K), mixedInner_smul_right, zero_mul]

/-! ## The quarter turn -/

/-- **The quarter turn** of the mixed space: multiplication by `I` at every complex place. -/
noncomputable def rotLin : mixedSpace K ≃ₗ[ℝ] mixedSpace K where
  toFun x := (x.1, fun w ↦ I * x.2 w)
  invFun x := (x.1, fun w ↦ -I * x.2 w)
  map_add' x y := Prod.ext rfl (funext fun w ↦ by simp [mul_add])
  map_smul' c x := Prod.ext rfl (funext fun w ↦ by simp [mul_left_comm])
  left_inv x := Prod.ext rfl (funext fun w ↦ by simp [← mul_assoc])
  right_inv x := Prod.ext rfl (funext fun w ↦ by simp [← mul_assoc])

omit [NumberField K] in
theorem rotLin_fst (x : mixedSpace K) : (rotLin x).1 = x.1 := rfl

omit [NumberField K] in
theorem rotLin_snd (x : mixedSpace K) (w : {w : InfinitePlace K // w.IsComplex}) :
    (rotLin x).2 w = I * x.2 w := rfl

/-- The quarter turn is an isometry of the Euclidean pairing. -/
theorem mixedInner_rot_rot (x y : mixedSpace K) :
    mixedInner K (rotLin x) (rotLin y) = mixedInner K x y := by
  rw [mixedInner_def, mixedInner_def]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [rotLin_snd, rotLin_snd, map_mul, conj_I]
  congr 1
  linear_combination (-(x.2 w * (starRingEnd ℂ) (y.2 w))) * I_mul_I

theorem mixedInner_rotSymm_rotSymm (x y : mixedSpace K) :
    mixedInner K (rotLin.symm x) (rotLin.symm y) = mixedInner K x y := by
  rw [← mixedInner_rot_rot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

section TotallyComplex

variable [IsTotallyComplex K]

omit [NumberField K] in
theorem isEmpty_real : IsEmpty {w : InfinitePlace K // w.IsReal} :=
  ⟨fun w ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1) w.2⟩

/-- For a totally complex field the quarter turn is skew. -/
theorem mixedInner_rot_left (x y : mixedSpace K) :
    mixedInner K (rotLin x) y = -mixedInner K x (rotLin y) := by
  have := isEmpty_real (K := K)
  rw [mixedInner_def, mixedInner_def, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty,
    zero_add, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [rotLin_snd, rotLin_snd, map_mul, conj_I, ← neg_re]
  congr 1
  ring

theorem mixedInner_self_rot (x : mixedSpace K) : mixedInner K x (rotLin x) = 0 := by
  have h := mixedInner_rot_left x x
  rw [mixedInner_comm] at h
  linarith

theorem mixedInner_rot_swap (x y : mixedSpace K) :
    mixedInner K y (rotLin x) = -mixedInner K x (rotLin y) := by
  rw [mixedInner_comm, mixedInner_rot_left]

omit [NumberField K] in
/-- For a totally complex field the quarter turn squares to `−1`. -/
theorem rot_rot (x : mixedSpace K) : rotLin (rotLin x) = -x := by
  have := isEmpty_real (K := K)
  refine Prod.ext (funext fun w ↦ isEmptyElim w) (funext fun w ↦ ?_)
  rw [rotLin_snd, rotLin_snd, ← mul_assoc, I_mul_I]
  simp

/-- The area form `ω(x, z) = ⟨x, rot z⟩` on integer combinations of two vectors. -/
theorem mixedInner_rot_comb (b₀ b₁ : mixedSpace K) (m n m' n' : ℝ) :
    mixedInner K (m • b₀ + n • b₁) (rotLin (m' • b₀ + n' • b₁)) =
      (m * n' - n * m') * mixedInner K b₀ (rotLin b₁) := by
  have h00 := mixedInner_self_rot b₀
  have h11 := mixedInner_self_rot b₁
  have h10 := mixedInner_rot_swap b₀ b₁
  simp only [map_add, map_smul, mixedInner_add_left, mixedInner_add_right, mixedInner_smul_left,
    mixedInner_smul_right]
  linear_combination (m * m') * h00 + (n * n') * h11 + (n * m') * h10

end TotallyComplex

/-! ## The turned lattice -/

/-- The quarter turn as a continuous linear equivalence. -/
noncomputable def rotE : mixedSpace K ≃L[ℝ] mixedSpace K := rotLin.toContinuousLinearEquiv

variable (L : Submodule ℤ (mixedSpace K))

/-- **The turned lattice** `rot⁻¹(L)`: the points `y` with `rot y ∈ L`. -/
noncomputable def rotLattice : Submodule ℤ (mixedSpace K) :=
  ZLattice.comap ℝ L (rotE (K := K)).toLinearMap

theorem mem_rotLattice {y : mixedSpace K} : y ∈ rotLattice L ↔ rotLin y ∈ L := Iff.rfl

instance [DiscreteTopology L] : DiscreteTopology (rotLattice L) := by
  unfold rotLattice
  infer_instance

instance [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ (rotLattice L) := by
  unfold rotLattice
  infer_instance

/-- **`Z_{rot⁻¹ L}(s) = Z_L(s)`**, as series. -/
theorem epsteinZeta_rot (s : ℂ) : epsteinZeta (rotLattice L) s = epsteinZeta L s := by
  let e := ZLattice.comap_equiv ℝ L (rotE (K := K)).toLinearEquiv
  let e' : {x : L // x ≠ 0} ≃ {y : rotLattice L // y ≠ 0} :=
    e.toEquiv.subtypeEquiv fun _ ↦ e.map_ne_zero_iff.symm
  rw [epsteinZeta_def, epsteinZeta_def]
  refine (e'.tsum_eq _).symm.trans (tsum_congr fun x ↦ ?_)
  have hx : (((e' x : rotLattice L)) : mixedSpace K) = rotLin.symm ((x : L) : mixedSpace K) := rfl
  rw [hx, mixedInner_rotSymm_rotSymm]

theorem mem_scaleLattice {a : ℝ} (ha : a ≠ 0) {y : mixedSpace K} :
    y ∈ scaleLattice L a ha ↔ a⁻¹ • y ∈ L := Iff.rfl

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem epsteinCont_congr {L' : Submodule ℤ (mixedSpace K)} [DiscreteTopology L']
    [IsZLattice ℝ L'] (h : L = L') (s : ℂ) : epsteinCont L s = epsteinCont L' s := by
  subst h
  rfl

/-- **`Z_{rot⁻¹ L}(s) = Z_L(s)` for the continuations**, at every `s ≠ n/2`. -/
theorem epsteinCont_rot {s : ℂ} (hs : s ≠ halfRank K) :
    epsteinCont (rotLattice L) s = epsteinCont L s := by
  refine epsteinCont_eq_of_ofReal (rotLattice L) (F := epsteinCont L)
    (fun w hw ↦ (differentiableAt_epsteinCont L hw).differentiableWithinAt) (fun t ht ↦ ?_) hs
  have ht' : halfRank K < (t : ℂ).re := by rwa [ofReal_re]
  rw [epsteinCont_eq _ ht', epsteinCont_eq _ ht', epsteinZeta_rot]

theorem completedEpstein_eq_cont {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    completedEpstein L s = (π : ℂ) ^ (-s) * Gamma s * epsteinCont L s := by
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero hs
  have hπ : (π : ℂ) ^ (-s) * (π : ℂ) ^ s = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), neg_add_cancel, cpow_zero]
  rw [epsteinCont_eq_completed L hs,
    show (π : ℂ) ^ (-s) * Gamma s * ((π : ℂ) ^ s * completedEpstein L s * (Gamma s)⁻¹) =
      ((π : ℂ) ^ (-s) * (π : ℂ) ^ s) * (Gamma s * (Gamma s)⁻¹) * completedEpstein L s by ring,
    hπ, mul_inv_cancel₀ hΓ, one_mul, one_mul]

/-! ## The dual of a lattice of the plane -/

section Planar

variable [IsTotallyComplex K]

omit [IsTotallyComplex K] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem halfRank_eq_one (h2 : Module.finrank ℚ K = 2) : halfRank K = 1 := by
  rw [halfRank, h2]
  norm_num

/-- **The dual of a lattice of the plane is the lattice, turned and rescaled**:
`L^∨ = d⁻¹ · rot⁻¹(L)`, where `d = ⟨b₀, rot b₁⟩` is the area of a basis `b₀, b₁` of `L`. -/
theorem exists_mixedDual_eq (h2 : Module.finrank ℚ K = 2) :
    ∃ d : ℝ, ∃ hd : d ≠ 0,
      mixedDual K L = scaleLattice (rotLattice L) d⁻¹ (inv_ne_zero hd) := by
  have hfin : Module.finrank ℤ L = 2 := by rw [finrank_lattice, h2]
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b : Module.Basis (Fin 2) ℤ L := Module.finBasisOfFinrankEq ℤ L hfin
  let B : Module.Basis (Fin 2) ℝ (mixedSpace K) := b.ofZLatticeBasis ℝ L
  have hB : ∀ i, B i = (b i : mixedSpace K) := fun i ↦ b.ofZLatticeBasis_apply ℝ L i
  set b₀ : mixedSpace K := (b 0 : mixedSpace K) with hb₀
  set b₁ : mixedSpace K := (b 1 : mixedSpace K) with hb₁
  set d : ℝ := mixedInner K b₀ (rotLin b₁) with hd_def
  have h00 : mixedInner K b₀ (rotLin b₀) = 0 := mixedInner_self_rot b₀
  have h11 : mixedInner K b₁ (rotLin b₁) = 0 := mixedInner_self_rot b₁
  have h10 : mixedInner K b₁ (rotLin b₀) = -d := mixedInner_rot_swap b₀ b₁
  -- every vector of `L` is an integer combination of `b₀, b₁`
  have hrepr : ∀ x : L, (x : mixedSpace K) =
      ((b.repr x 0 : ℤ) : ℝ) • b₀ + ((b.repr x 1 : ℤ) : ℝ) • b₁ := by
    intro x
    have h := congrArg (fun y : L ↦ (y : mixedSpace K)) (b.sum_repr x)
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at h
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact h.symm
  -- the area is not zero
  have hd : d ≠ 0 := by
    intro h0
    have hz : rotLin b₁ = 0 := by
      refine eq_of_forall_mixedInner_eq K B (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [hB, mixedInner_zero_right]
        exact h0
      · rw [hB, mixedInner_zero_right]
        exact h11
    have hb1 : B 1 = 0 := by
      rw [hB]
      exact rotLin.map_eq_zero_iff.mp hz
    exact B.ne_zero 1 hb1
  refine ⟨d, hd, ?_⟩
  ext y
  rw [mem_scaleLattice, inv_inv, mem_rotLattice, mem_mixedDual]
  constructor
  · intro hy
    obtain ⟨m, hm⟩ := hy b₀ (b 0).2
    obtain ⟨n, hn⟩ := hy b₁ (b 1).2
    -- `d • y = rot (−n b₀ + m b₁)`, checked against the basis
    have hz : d • y = rotLin ((-(n : ℝ)) • b₀ + (m : ℝ) • b₁) := by
      refine eq_of_forall_mixedInner_eq K B (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [hB, mixedInner_smul_right, hm, map_add, map_smul, map_smul, mixedInner_add_right,
          mixedInner_smul_right, mixedInner_smul_right, h00]
        ring
      · rw [hB, mixedInner_smul_right, hn, map_add, map_smul, map_smul, mixedInner_add_right,
          mixedInner_smul_right, mixedInner_smul_right, h10, h11]
        ring
    rw [hz, rot_rot]
    refine L.neg_mem (L.add_mem ?_ ?_)
    · rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (b 0).2
    · rw [Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (b 1).2
  · intro hu x hx
    have hx' := hrepr ⟨x, hx⟩
    have hu' := hrepr ⟨rotLin (d • y), hu⟩
    simp only at hx' hu'
    set m := b.repr ⟨x, hx⟩ 0
    set n := b.repr ⟨x, hx⟩ 1
    set m' := b.repr ⟨rotLin (d • y), hu⟩ 0
    set n' := b.repr ⟨rotLin (d • y), hu⟩ 1
    refine ⟨n * m' - m * n', ?_⟩
    -- `d • y = −rot u` with `u = rot (d • y) ∈ L`
    have hdy : d • y = -rotLin (rotLin (d • y)) := by rw [rot_rot, neg_neg]
    have key : d * mixedInner K x y = d * ((n * m' - m * n' : ℤ) : ℝ) := by
      rw [← mixedInner_smul_right, hdy, mixedInner_neg_right, hu', hx', mixedInner_rot_comb]
      push_cast
      ring
    exact mul_left_cancel₀ hd key

/-- For some `c > 0`, `Z_{L^∨}(s) = c^{−s} Z_L(s)` off `s = 1`. -/
theorem exists_epsteinCont_mixedDual (h2 : Module.finrank ℚ K = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      epsteinCont (mixedDual K L) s = (c : ℂ) ^ (-s) * epsteinCont L s := by
  obtain ⟨d, hd, hdual⟩ := exists_mixedDual_eq L h2
  refine ⟨d⁻¹ ^ 2, sq_pos_iff.mpr (inv_ne_zero hd), fun s hs ↦ ?_⟩
  · have hk : s ≠ ((halfRank K : ℝ) : ℂ) := by rwa [halfRank_eq_one h2, ofReal_one]
    rw [epsteinCont_congr _ hdual, epsteinCont_scale _ _ _ hk, epsteinCont_rot L hk]

/-- **`Z_{L^∨}(s) = covol(L)^{2s} Z_L(s)`** for a lattice of the plane, off `s = 1`. The constant
is found by comparing the residues at `s = 1`: `π · covol(L)` on the left, `c⁻¹ π / covol(L)` on
the right. -/
theorem epsteinCont_mixedDual (h2 : Module.finrank ℚ K = 2) {s : ℂ} (hs : s ≠ 1) :
    epsteinCont (mixedDual K L) s =
      ((ZLattice.covolume L ^ 2 : ℝ) : ℂ) ^ s * epsteinCont L s := by
  obtain ⟨c, hc, h⟩ := exists_epsteinCont_mixedDual L h2
  have hk : halfRank K = 1 := halfRank_eq_one h2
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hV : (ZLattice.covolume L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ZLattice.covolume_pos L).ne'
  have hA := tendsto_epsteinCont_residue (mixedDual K L)
  have hB : Tendsto (fun s : ℂ ↦ (s - halfRank K) * epsteinCont (mixedDual K L) s)
      (𝓝[≠] (halfRank K : ℂ))
      (𝓝 ((c : ℂ) ^ (-(halfRank K : ℂ)) * ((π : ℂ) ^ (halfRank K : ℂ) *
        (ZLattice.covolume L : ℂ)⁻¹ * (Gamma (halfRank K))⁻¹))) := by
    have hcont : Tendsto (fun s : ℂ ↦ (c : ℂ) ^ (-s)) (𝓝[≠] (halfRank K : ℂ))
        (𝓝 ((c : ℂ) ^ (-(halfRank K : ℂ)))) :=
      ((continuous_neg.const_cpow (Or.inl hc0)).tendsto _).mono_left nhdsWithin_le_nhds
    refine (hcont.mul (tendsto_epsteinCont_residue L)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1 : w ≠ 1 := by
      have : w ≠ ((halfRank K : ℝ) : ℂ) := hw
      rwa [hk, ofReal_one] at this
    rw [h w hw1]
    ring
  have heq := tendsto_nhds_unique hA hB
  rw [covolume_mixedDual, hk, ofReal_one, cpow_one, Gamma_one, inv_one, mul_one, mul_one,
    ofReal_inv, inv_inv, cpow_neg_one] at heq
  -- `π · V = c⁻¹ · (π · V⁻¹)`, so `c = (V²)⁻¹`
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcV : (c : ℂ) = (((ZLattice.covolume L ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv, ofReal_pow]
    field_simp at heq ⊢
    linear_combination heq
  have hc' : c = (ZLattice.covolume L ^ 2)⁻¹ := ofReal_injective hcV
  have hpos : 0 < ZLattice.covolume L ^ 2 := pow_pos (ZLattice.covolume_pos L) 2
  rw [h s hs, hc', ofReal_inv,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]

/-- **Each lattice of the plane has its own functional equation**:
`Λ_L(1 − s) = covol(L)^{2s − 1} Λ_L(s)`. -/
theorem completedEpstein_one_sub (h2 : Module.finrank ℚ K = 2) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedEpstein L (1 - s) =
      (ZLattice.covolume L : ℂ)⁻¹ * ((ZLattice.covolume L ^ 2 : ℝ) : ℂ) ^ s *
        completedEpstein L s := by
  have h := completedEpstein_sub L s
  rw [halfRank_eq_one h2, ofReal_one] at h
  rw [h, completedEpstein_eq_cont (mixedDual K L) hs, epsteinCont_mixedDual L h2 hs1,
    completedEpstein_eq_cont L hs]
  ring

/-- A lattice of the plane of covolume one: `Λ_L(1 − s) = Λ_L(s)`. -/
theorem completedEpstein_one_sub_of_covolume_eq_one (h2 : Module.finrank ℚ K = 2)
    (hV : ZLattice.covolume L = 1) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedEpstein L (1 - s) = completedEpstein L s := by
  rw [completedEpstein_one_sub L h2 hs hs1, hV]
  simp

end Planar

/-! ## Ideal lattices -/

section Ideal

variable [IsTotallyComplex K]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The Epstein zeta function of an ideal of an imaginary quadratic field** is the sum of
`N(x)^{−s}` over its non-zero elements. -/
theorem epsteinZeta_idealLattice (h2 : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    epsteinZeta (idealLattice K I) s =
      ∑' x : {x : idealLattice K I // x ≠ 0},
        ((mixedEmbedding.norm ((x : idealLattice K I) : mixedSpace K) : ℝ) : ℂ) ^ (-s) := by
  rw [epsteinZeta_def]
  exact tsum_congr fun x ↦ by rw [mixedInner_self_eq_norm h2]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **`covol(I) = N(I) √|d_K| / 2`** for a fractional ideal of an imaginary quadratic field. -/
theorem covolume_idealLattice_imagQuad (h2 : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (idealLattice K I) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * √|(discr K : ℝ)| / 2 := by
  rw [covolume_idealLattice, nrComplexPlaces_eq_one h2]
  ring

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The Epstein zeta function of each ideal has its own functional equation.** -/
theorem completedEpstein_idealLattice_one_sub (h2 : Module.finrank ℚ K = 2)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (hs1 : s ≠ 1) :
    completedEpstein (idealLattice K I) (1 - s) =
      (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ *
        ((ZLattice.covolume (idealLattice K I) ^ 2 : ℝ) : ℂ) ^ s *
          completedEpstein (idealLattice K I) s :=
  completedEpstein_one_sub (idealLattice K I) h2 hs hs1

end Ideal

end TauTrack.EpsteinZeta
