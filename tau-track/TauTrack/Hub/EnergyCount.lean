module

public import TauTrack.Hub.FrameBlocks
public import TauTrack.Hub.UnitaryCount

/-!
# The count `N(E)` in every genus

`N(E) = #{M ∈ Sp(2g, ℤ) : E(M) = E}` counts the symplectic matrices of energy `E`. This file proves:

* `sq_le_trace_energy`, `abs_le_trace_energy`: every entry of `M` is bounded by `tr E + 2g`
  (`tr E = Σ M_{kl}² − 2g`, `trace_energy`);
* `energyFibre_finite`, `realFrames_finite`: **finitely many `M` have a given energy**, so finitely many
  realised frames;
* `normSq_le_of_isFrame`, `frames_finite`: every entry of a frame has `|𝒱_{ij}|² ≤ tr E(E + 4)`, so
  **finitely many frames have a given energy**, realised or not;
* `realFrames_eq_image`: the realised frames are the image of the energy fibre under `M ↦ 𝒱(M)`;
* `ncard_energyFibre`: **`N(E) = 4^g · g! · #realFrames(E)`** in every genus.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

variable {g : Type*} [Fintype g] [DecidableEq g]

/-- The symplectic matrices of energy `E`; `N(E)` is its cardinality. -/
def energyFibre (E : Matrix g g GaussianInt) : Set (Matrix (g ⊕ g) (g ⊕ g) ℤ) :=
  {M | M ∈ symplecticGroup g ℤ ∧ energyM M = E}

theorem realFrames_eq_image (E : Matrix g g GaussianInt) : realFrames E = VtM '' energyFibre E := by
  ext V
  constructor
  · rintro ⟨M, hM, hE, rfl⟩; exact ⟨M, ⟨hM, hE⟩, rfl⟩
  · rintro ⟨M, ⟨hM, hE⟩, rfl⟩; exact ⟨M, hM, hE, rfl⟩

/-- **The square of every entry is at most `tr E + 2g`.** -/
theorem sq_le_trace_energy {M : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hM : M ∈ symplecticGroup g ℤ) (k l : g ⊕ g) :
    M k l ^ 2 ≤ (trace (energyM M)).re + 2 * Fintype.card g := by
  have hM' := hM
  rw [← fromBlocks_toBlocks M, mem_symplecticGroup_iff] at hM'
  rw [energyM, trace_energy _ _ _ _ hM'.1]
  set f : g → g → ℤ := fun i j => M.toBlocks₁₁ i j ^ 2 + M.toBlocks₁₂ i j ^ 2 +
    M.toBlocks₂₁ i j ^ 2 + M.toBlocks₂₂ i j ^ 2 with hf
  have hnn : ∀ i j, 0 ≤ f i j := fun i j => by positivity
  have hle : ∀ i j, f i j ≤ ∑ i, ∑ j, f i j := fun i j =>
    (Finset.single_le_sum (f := fun j => f i j) (fun j _ => hnn i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, f i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i))
  suffices M k l ^ 2 ≤ ∑ i, ∑ j, f i j by linarith
  have hb : ∀ i j, M.toBlocks₁₁ i j ^ 2 ≤ f i j ∧ M.toBlocks₁₂ i j ^ 2 ≤ f i j ∧
      M.toBlocks₂₁ i j ^ 2 ≤ f i j ∧ M.toBlocks₂₂ i j ^ 2 ≤ f i j := fun i j => by
    have := sq_nonneg (M.toBlocks₁₁ i j); have := sq_nonneg (M.toBlocks₁₂ i j)
    have := sq_nonneg (M.toBlocks₂₁ i j); have := sq_nonneg (M.toBlocks₂₂ i j)
    simp only [hf]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rcases k with i | i <;> rcases l with j | j
  · exact (hb i j).1.trans (hle i j)
  · exact (hb i j).2.1.trans (hle i j)
  · exact (hb i j).2.2.1.trans (hle i j)
  · exact (hb i j).2.2.2.trans (hle i j)

theorem abs_le_trace_energy {M : Matrix (g ⊕ g) (g ⊕ g) ℤ} (hM : M ∈ symplecticGroup g ℤ) (k l : g ⊕ g) :
    |M k l| ≤ (trace (energyM M)).re + 2 * Fintype.card g := by
  refine le_trans ?_ (sq_le_trace_energy hM k l)
  rcases eq_or_ne (M k l) 0 with h | h
  · rw [h]; simp
  · have : 1 ≤ |M k l| := Int.one_le_abs h
    nlinarith [sq_abs (M k l)]

/-- **Finitely many symplectic matrices have a given energy.** -/
theorem energyFibre_finite (E : Matrix g g GaussianInt) : (energyFibre E).Finite := by
  set T := (trace E).re + 2 * Fintype.card g
  have hbox : (Set.pi Set.univ fun _ : g ⊕ g => Set.pi Set.univ fun _ : g ⊕ g => Set.Icc (-T) T).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hbox.subset ?_
  rintro M ⟨hM, hE⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro k l
  have := abs_le_trace_energy hM k l
  rw [hE] at this
  exact abs_le.mp this

theorem realFrames_finite (E : Matrix g g GaussianInt) : (realFrames E).Finite := by
  rw [realFrames_eq_image]; exact (energyFibre_finite E).image _

/-- **Every entry of a frame has `|𝒱_{ij}|² ≤ tr E(E + 4)`** (the trace of `𝒱𝒱ᴴ = E(E + 4)`). -/
theorem normSq_le_of_isFrame {E V : Matrix g g GaussianInt} (hV : IsFrame E V) (i j : g) :
    (V i j).re ^ 2 + (V i j).im ^ 2 ≤ (trace (E * (E + 4))).re := by
  rw [← hV.2.2.1, trace, re_sum]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, re_sum]
  have h : ∀ k l, (V k l * star (V k l)).re = (V k l).re ^ 2 + (V k l).im ^ 2 := fun k l => by
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring
  simp only [h]
  have hnn : ∀ k l, 0 ≤ (V k l).re ^ 2 + (V k l).im ^ 2 := fun k l => by positivity
  exact (Finset.single_le_sum (f := fun l => (V i l).re ^ 2 + (V i l).im ^ 2)
    (fun l _ => hnn i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ((V k l).re ^ 2 + (V k l).im ^ 2))
        (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ i))

/-- **Finitely many frames have a given energy.** -/
theorem frames_finite (E : Matrix g g GaussianInt) : {V | IsFrame E V}.Finite := by
  set T := (trace (E * (E + 4))).re
  have hbox : {z : GaussianInt | z.re ∈ Set.Icc (-T) T ∧ z.im ∈ Set.Icc (-T) T}.Finite := by
    refine (((Set.finite_Icc (-T) T).prod (Set.finite_Icc (-T) T)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).subset ?_
    rintro z ⟨h1, h2⟩
    exact ⟨(z.re, z.im), ⟨h1, h2⟩, rfl⟩
  refine (Set.Finite.pi fun _ : g => Set.Finite.pi fun _ : g => hbox).subset ?_
  intro V hV
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, Set.mem_Icc, forall_const]
  intro i j
  have h := normSq_le_of_isFrame hV i j
  have := Int.le_self_sq (V i j).re; have := Int.le_self_sq (-(V i j).re)
  have := Int.le_self_sq (V i j).im; have := Int.le_self_sq (-(V i j).im)
  have := sq_nonneg (V i j).re; have := sq_nonneg (V i j).im
  rw [neg_sq] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **`N(E) = 4^g · g! · #realFrames(E)`, in every genus.** -/
theorem ncard_energyFibre (E : Matrix g g GaussianInt) :
    (energyFibre E).ncard = 4 ^ Fintype.card g * (Fintype.card g).factorial * (realFrames E).ncard := by
  classical
  set s := (energyFibre_finite E).toFinset
  rw [Set.ncard_eq_toFinset_card _ (energyFibre_finite E), Finset.card_eq_sum_card_image VtM s]
  have himg : s.image VtM = (realFrames_finite E).toFinset := by
    ext V; simp [s, realFrames_eq_image]
  rw [himg, Set.ncard_eq_toFinset_card _ (realFrames_finite E), mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Set.Finite.mem_toFinset] at hV
  obtain ⟨γ, hγ, hE, rfl⟩ := hV
  rw [← ncard_fibre ⟨γ, hγ⟩, ← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [s, energyFibre, hE]
  tauto

end TauTrack.Hub.SiegelCayley
