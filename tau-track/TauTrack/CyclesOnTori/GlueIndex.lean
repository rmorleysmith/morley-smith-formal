module

public import TauTrack.CyclesOnTori.NeronSeveriProduct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# S43's gap 64 as an index of lattices

`A = E_i × E_{Ni}`. In `H² = Λ²ℤ⁴ = ℤ⁶` (S43's coordinates: `inl 0, 1, 2 = e₁₂, e₁₃, e₁₄`, `inr 0, 1, 2 = e₃₄, e₂₄, e₂₃`)
the Néron–Severi lattice `NS` is `{x₁₂ = N·x₃₄, x₂₃ = N·x₁₄}` and the transcendental lattice `T = NS^⊥` is
`ℤ(e₃₄ − N e₁₂) ⊕ ℤ(e₁₄ − N e₂₃)` (S43, `mem_hodgeClasses_N`, `perp_hodgeClasses_iff`).

* `nsLattice N`, `trLattice N`: the two lattices as additive subgroups of `ℤ⁶`; `mem_nsLattice_iff_hodge`,
  `mem_trLattice_iff_perp`: they are S43's Hodge classes and their orthogonal complement for the wedge pairing.
* `nsLattice_inf_trLattice`: `NS ∩ T = 0`.
* `glue N : ℤ⁶ → ℤ/2N × ℤ/2N`, `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)`.
* `ker_glue`: **the kernel of `glue` is `NS ⊕ T`**; `glue_surjective`: it is onto.
* `glueEquiv`: **`Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`**.
* `index_ns_sup_tr`: **`[Λ²ℤ⁴ : NS ⊕ T] = 4N²`**; `index_eq_disc`: this is the determinant of the Gram matrix of `T`;
  `index_eq_index_one_mul_sq`: it is the index at `N = 1` times `N²` (the degree of the isogeny, squared).
* `gap_sixty_four_index`: **at `N = 4` the index is 64**; `index_two`, `index_one`: 16 and 4.

S48 stage 11(b) (`docs/batches/S48-progress.md`). S47's `eight_mul_eight_eq_sixty_four` was the arithmetic `8·8 = (2·2)·4²`.
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures TauTrack.CyclesOnTori TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum

/-- `Λ²ℤ⁴` in S43's coordinates. -/
abbrev L6 := StandardWeightOne.Lattice (Fin 3)

/-- **The Néron–Severi lattice of `E_i × E_{Ni}`**: `x₁₂ = N·x₃₄` and `x₂₃ = N·x₁₄`. -/
def nsLattice (N : ℕ) : AddSubgroup L6 where
  carrier := {x | x (inl 0) = N * x (inr 0) ∧ x (inr 2) = N * x (inl 2)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1]; ring
    · simp only [Pi.add_apply, hx2, hy2]; ring
  neg_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.neg_apply, hx1]; ring
    · simp only [Pi.neg_apply, hx2]; ring

/-- **The transcendental lattice of `E_i × E_{Ni}`**: the multiples of `e₃₄ − N e₁₂` and `e₁₄ − N e₂₃`. -/
def trLattice (N : ℕ) : AddSubgroup L6 where
  carrier := {y | y (inl 0) = -(N * y (inr 0)) ∧ y (inr 2) = -(N * y (inl 2)) ∧ y (inl 1) = 0 ∧ y (inr 1) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1]; ring
    · simp only [Pi.add_apply, hx2, hy2]; ring
    · simp only [Pi.add_apply, hx3, hy3, add_zero]
    · simp only [Pi.add_apply, hx4, hy4, add_zero]
  neg_mem' := by
    rintro x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, hx1]; ring
    · simp only [Pi.neg_apply, hx2]; ring
    · simp only [Pi.neg_apply, hx3, neg_zero]
    · simp only [Pi.neg_apply, hx4, neg_zero]

theorem mem_nsLattice {N : ℕ} {x : L6} :
    x ∈ nsLattice N ↔ x (inl 0) = N * x (inr 0) ∧ x (inr 2) = N * x (inl 2) :=
  Iff.rfl

theorem mem_trLattice {N : ℕ} {y : L6} :
    y ∈ trLattice N ↔
      y (inl 0) = -(N * y (inr 0)) ∧ y (inr 2) = -(N * y (inl 2)) ∧ y (inl 1) = 0 ∧ y (inr 1) = 0 :=
  Iff.rfl

/-- `nsLattice` is the lattice of Hodge classes of S43's Hodge structure on `Λ²ℤ⁴`. -/
theorem mem_nsLattice_iff_hodge (N : ℕ) (hN : 0 < N) (x : L6) :
    x ∈ nsLattice N ↔ x ∈ hodgeClasses (hodgeN N hN) 1 :=
  (mem_hodgeClasses_N N hN x).symm

/-- `trLattice` is the orthogonal complement of the Hodge classes for the wedge pairing. -/
theorem mem_trLattice_iff_perp (N : ℕ) (hN : 0 < N) (y : L6) :
    y ∈ trLattice N ↔ ∀ x ∈ hodgeClasses (hodgeN N hN) 1, wedgeZ x y = 0 := by
  rw [perp_hodgeClasses_iff, mem_trLattice]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [tN₁, tN₂, h1, h2, h3, h4] <;> ring
  · intro h
    have e1 := congrFun h (inl 0)
    have e2 := congrFun h (inr 2)
    have e3 := congrFun h (inl 1)
    have e4 := congrFun h (inr 1)
    simp [tN₁, tN₂] at e1 e2 e3 e4
    exact ⟨by linarith, by linarith, e3, e4⟩

/-- **`NS ∩ T = 0`.** -/
theorem nsLattice_inf_trLattice (N : ℕ) (hN : 0 < N) : nsLattice N ⊓ trLattice N = ⊥ := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [eq_bot_iff]
  rintro x ⟨⟨h1, h2⟩, ⟨h3, h4, h5, h6⟩⟩
  have a : x (inr 0) = 0 := by nlinarith [mul_self_nonneg (x (inr 0))]
  have b : x (inl 2) = 0 := by nlinarith [mul_self_nonneg (x (inl 2))]
  rw [AddSubgroup.mem_bot]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp_all

/-- **The glue map** `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)`, with values in `ℤ/2N × ℤ/2N`. -/
def glue (N : ℕ) : L6 →+ ZMod (2 * N) × ZMod (2 * N) where
  toFun x := (((x (inl 0) + N * x (inr 0) : ℤ) : ZMod (2 * N)),
    ((x (inr 2) + N * x (inl 2) : ℤ) : ZMod (2 * N)))
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> simp only [Pi.add_apply, Prod.mk_add_mk] <;> push_cast <;> ring

theorem glue_apply (N : ℕ) (x : L6) :
    glue N x = (((x (inl 0) + N * x (inr 0) : ℤ) : ZMod (2 * N)),
      ((x (inr 2) + N * x (inl 2) : ℤ) : ZMod (2 * N))) :=
  rfl

/-- The glue map is onto. -/
theorem glue_surjective (N : ℕ) : Function.Surjective (glue N) := by
  rintro ⟨u, v⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective v
  refine ⟨Sum.elim ![a, 0, 0] ![0, 0, b], ?_⟩
  simp [glue_apply]

/-- **The kernel of the glue map is `NS ⊕ T`.** -/
theorem ker_glue (N : ℕ) (hN : 0 < N) : (glue N).ker = nsLattice N ⊔ trLattice N := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_sup, glue_apply, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    push_cast at hs ht
    -- the transcendental part
    let y : L6 := Sum.elim ![-(N * (x (inr 0) - s)), 0, x (inl 2) - t] ![x (inr 0) - s, 0, -(N * (x (inl 2) - t))]
    refine ⟨x - y, ?_, y, ?_, sub_add_cancel x y⟩
    · rw [mem_nsLattice]
      refine ⟨?_, ?_⟩
      · simp only [Pi.sub_apply, y, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
        linear_combination hs
      · simp only [Pi.sub_apply, y, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        linear_combination ht
    · rw [mem_trLattice]
      simp [y]
  · rintro ⟨n, ⟨h1, h2⟩, y, ⟨h3, h4, -, -⟩, rfl⟩
    refine ⟨⟨n (inr 0), ?_⟩, ⟨n (inl 2), ?_⟩⟩
    · simp only [Pi.add_apply, h1, h3]; push_cast; ring
    · simp only [Pi.add_apply, h2, h4]; push_cast; ring

/-- **The glue group**: `Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`. -/
noncomputable def glueEquiv (N : ℕ) (hN : 0 < N) :
    L6 ⧸ (nsLattice N ⊔ trLattice N) ≃+ ZMod (2 * N) × ZMod (2 * N) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_glue N hN).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (glue N) (glue_surjective N))

/-- **The index of `NS ⊕ T` in `Λ²ℤ⁴` is `4N²`.** -/
theorem index_ns_sup_tr (N : ℕ) (hN : 0 < N) : (nsLattice N ⊔ trLattice N).index = 4 * N ^ 2 := by
  rw [← ker_glue N hN, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (glue_surjective N),
    AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod]
  ring

/-- **The index is the determinant of the Gram matrix of `T`** (S43's `wedgeZ_tN`: `diag(−2N, −2N)`). -/
theorem index_eq_disc (N : ℕ) (hN : 0 < N) :
    ((nsLattice N ⊔ trLattice N).index : ℤ) =
      wedgeZ (tN₁ N) (tN₁ N) * wedgeZ (tN₂ N) (tN₂ N) - wedgeZ (tN₁ N) (tN₂ N) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := wedgeZ_tN N
  rw [index_ns_sup_tr N hN, h1, h2, h3]
  push_cast
  ring

/-- **The index at `N` is the index at `N = 1` times `N²`**: the square of the degree of `E_i × E_{Ni} → E_i × E_i`. -/
theorem index_eq_index_one_mul_sq (N : ℕ) (hN : 0 < N) :
    (nsLattice N ⊔ trLattice N).index = (nsLattice 1 ⊔ trLattice 1).index * N ^ 2 := by
  rw [index_ns_sup_tr N hN, index_ns_sup_tr 1 one_pos]
  ring

/-- **S43's gap 64**: for `E_i × E_{4i}`, `[Λ²ℤ⁴ : NS ⊕ T] = 64`. -/
theorem gap_sixty_four_index : (nsLattice 4 ⊔ trLattice 4).index = 64 := by
  rw [index_ns_sup_tr 4 (by norm_num)]
  norm_num

/-- For `E_i × E_{2i}` the index is 16. -/
theorem index_two : (nsLattice 2 ⊔ trLattice 2).index = 16 := by
  rw [index_ns_sup_tr 2 (by norm_num)]
  norm_num

/-- For `E_i × E_i` the index is 4. -/
theorem index_one : (nsLattice 1 ⊔ trLattice 1).index = 4 := by
  rw [index_ns_sup_tr 1 (by norm_num)]
  norm_num

end TauTrack.CyclesOnTori
