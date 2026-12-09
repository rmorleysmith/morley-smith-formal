module

public import TauTrack.HodgeOnPowers.CodimTwoFour
public import TauTrack.WeilSeed.LefschetzData

/-!
# The Lefschetz step at the seed, for fourfolds: the classes of degree 2 and 4 killed by ten matrices of `sp₄`, in the bitmask model

Proved: the classes of degree 2 and 4 killed by ten explicit matrices are spanned by `A`, `B`, `π` and their
products. By hand: that the ten matrices span `sp₄`, that Lie-algebra invariants are group invariants, and that
`A`, `B`, `π` are divisor classes.

At the seed `X × X̂` (S51 stage 13), `H₁ = V = M* ⊕ M` with `M = ℚ^{2k}`, and the symplectic group
`Sp(M)` acts by `(g⁻ᵀ, g)`. It fixes the Weil classes (`lefAct_kLinear_det_one`, S51). Stage 13
then quoted Milne's theorem: the invariants of this group are spanned by products of divisor
classes. This file proves that step for `k = 2` (the fourfold `X × X̂`, `X` an abelian surface) in
degrees 2 and 4, in the coordinate model of S51's `HodgeOnPowers/CodimTwo.lean`.

* `spE`, `spPi`, `spC`: the ten generators `X = [[A, B], [C, −Aᵀ]]` of the Lie algebra `sp₄`, and
  their action `(−Xᵀ, X)` on the eight basis vectors of `V`. `spE_mem`: each satisfies
  `XᵀJ + JX = 0`. `tables_spec`: the tables are that action.
* `spInv k N`: the classes of `Λ^k ℚ⁸` killed by the ten derivations: the invariants.
* `lefDiv`: the three invariant classes of degree 2, in the letters of `WeilClasses/HodgeOnProduct.lean`:
  `B ∈ Λ²M*` (the dual polarisation, the class of the polarisation of `X̂`), `A ∈ Λ²M` (the polarisation of `X`), and
  `π = Σ e*_j ∧ e_j` (the pairing of `M*` with `M`, the Poincaré bundle) (`[hand]`, S48). In `lefDiv` the order is
  `B, A, π`.
* `iInf_ker_eq_span_sel`: S51's squeeze for a family of matrices.
* `spInv_two`: **the invariants of degree 2 are spanned by `B`, `A`, `π`**, of dimension 3.
* `spInv_four`: **the invariants of degree 4 are spanned by the six products of two of them**, of
  dimension 6.
* `weilRe_model_mem`, `weilIm_model_mem`: the two combinations `(A − dB)² − dπ²` and `(A − dB)·π` are
  invariants. For `d > 0` they are `d²·Re w` and `−(d√d/2)·Im w` with `w = (B − d⁻¹A + √−d⁻¹·π)²`: the real and
  imaginary Weil classes of `WeilClasses/HodgeOnProduct.lean` (S48 6(a)) for `d⁻¹` in place of `d`, which defines
  the same field `K = ℚ(√−d)` and so the same pair of Weil classes up to these factors (`[hand]`). That they are the
  Weil classes of S48's exterior algebra is `[script]` (S48), not Lean.

Certificates: `WeilSeed/LefschetzData.lean`, from `scripts/numerics/lefschetz_seed_certs.py`.
S52 step 6 (`docs/batches/S52-progress.md`; general `k` is the sheet CS-Lef).
-/

@[expose] public section

namespace TauTrack.WeilSeed.LefschetzSeed

open TauTrack.HodgeOnPowers

open Matrix Module TauTrack.HodgeOnPowers.CodimTwo TauTrack.HodgeOnPowers.CodimTwoFour

/-! ## The generators of `sp₄` and their action on `V = M* ⊕ M` -/

/-- The entry `(i, j)` of the `t`-th generator of `sp₄`. -/
def spE (t i j : ℕ) : ℤ := ((spMatL.getD t []).getD i []).getD j 0

/-- The standard alternating matrix on `M = ℤ⁴` (basis `p₁, p₂, q₁, q₂`). -/
def jE (i j : ℕ) : ℤ := if i + 2 = j then -1 else if j + 2 = i then 1 else 0

/-- Each generator lies in `sp₄`: `XᵀJ + JX = 0`. -/
theorem spE_mem : ∀ t < 10, ∀ i < 4, ∀ j < 4,
    (∑ k ∈ Finset.range 4, spE t k i * jE k j) + (∑ k ∈ Finset.range 4, jE i k * spE t k j) = 0 := by
  decide +kernel

/-- Where the `t`-th generator sends the `s`-th basis vector of `V`. -/
def spPi (t s : ℕ) : ℕ := (piTab.getD t []).getD s 0

/-- The coefficient of the `t`-th generator on the `s`-th basis vector of `V`. -/
def spC (t s : ℕ) : ℤ := (cTab.getD t []).getD s 0

/-- The action `(−Xᵀ, X)` of a generator on `V = M* ⊕ M` (coordinates `0, …, 3` for `M*` and
`4, …, 7` for `M`), entry `(r, s)`. -/
def bigE (t r s : ℕ) : ℤ :=
  if r < 4 ∧ s < 4 then -spE t s r else if 4 ≤ r ∧ 4 ≤ s then spE t (r - 4) (s - 4) else 0

/-- **The tables are the action of `sp₄`**: the `t`-th generator sends the basis vector `s` to
`spC t s` times the basis vector `spPi t s`. -/
theorem tables_spec : ∀ t < 10, ∀ s < 8, ∀ r < 8,
    bigE t r s = if r = spPi t s then spC t s else 0 := by decide +kernel

/-- **The invariants of `sp₄` in `Λ^k ℚ⁸`**: the classes killed by the ten derivations. -/
noncomputable def spInv (k N : ℕ) : Submodule ℚ (Fin N → ℚ) :=
  ⨅ t : Fin 10, LinearMap.ker
    ((derMat (2 * 4) k N (spPi t) (spC t)).map (Int.castRingHom ℚ)).mulVecLin

/-! ## The three divisor classes and their products -/

/-- **The three invariant classes of degree 2**, in this order: `B` (in `Λ²M*`), `A` (in `Λ²M`), `π` (the
pairing); letters as in `WeilClasses/HodgeOnProduct.lean`. -/
def lefDiv : Fin 3 → Fin 28 → ℤ :=
  ![basisVec2 8 0 2 28 + basisVec2 8 1 3 28, basisVec2 8 4 6 28 + basisVec2 8 5 7 28,
    basisVec2 8 0 4 28 + basisVec2 8 1 5 28 + basisVec2 8 2 6 28 + basisVec2 8 3 7 28]

/-- The six pairs: `B², BA, Bπ, A², Aπ, π²`. -/
def lefPairs : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- The product of two of the three classes, in `Λ⁴ℚ⁸`. -/
def lefProd (p : Fin 3 × Fin 3) : Fin 70 → ℤ :=
  wedge (2 * 4) 2 2 28 28 70 (lefDiv p.1) (lefDiv p.2)

/-! ## The squeeze for a family of matrices -/

/-- **S51's squeeze for a family.** If `M_t·B = 0` for every `t`, `C·B = d` and
`d − B·C = Σ_t X_t·M_t` with `d ≠ 0`, then over `ℚ` the common kernel of the `M_t` is the span of
the columns of `B`, of dimension the number of columns. -/
theorem iInf_ker_eq_span_sel {ι : Type*} {g N r : ℕ} (M X : Fin g → Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin N) (Fin r) ℤ) (C : Matrix (Fin r) (Fin N) ℤ) (d : ℤ) (P : ι → Fin N → ℤ)
    (sel : Fin r → ι) (hd : d ≠ 0) (hMB : ∀ t, M t * B = 0)
    (hCB : C * B = d • (1 : Matrix (Fin r) (Fin r) ℤ))
    (hX : d • (1 : Matrix (Fin N) (Fin N) ℤ) - B * C = ∑ t, X t * M t)
    (hB : B = Matrix.of fun a b ↦ P (sel b) a) :
    (⨅ t, LinearMap.ker ((M t).map (Int.castRingHom ℚ)).mulVecLin) =
        Submodule.span ℚ (Set.range fun b ↦ Int.castRingHom ℚ ∘ P (sel b)) ∧
      finrank ℚ (⨅ t, LinearMap.ker ((M t).map (Int.castRingHom ℚ)).mulVecLin :
        Submodule ℚ (Fin N → ℚ)) = r := by
  let Mbig : Matrix (Fin g × Fin N) (Fin N) ℤ := Matrix.of fun p j ↦ M p.1 p.2 j
  let Xbig : Matrix (Fin N) (Fin g × Fin N) ℤ := Matrix.of fun i p ↦ X p.1 i p.2
  have hker : LinearMap.ker (Mbig.map (Int.castRingHom ℚ)).mulVecLin =
      ⨅ t, LinearMap.ker ((M t).map (Int.castRingHom ℚ)).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_iInf]
    constructor
    · intro h t
      funext i
      exact congrFun h (t, i)
    · intro h
      funext p
      exact congrFun (h p.1) p.2
  have h1 : Mbig * B = 0 := by
    ext p j
    exact congrFun (congrFun (hMB p.1) p.2) j
  have h2 : d • (1 : Matrix (Fin N) (Fin N) ℤ) - B * C = Xbig * Mbig := by
    rw [hX]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Mbig, Xbig, Matrix.of_apply,
      Fintype.sum_prod_type]
  have h := eq_span_sel_of_cert Mbig B C Xbig d P sel hd h1 hCB h2 hB
  rw [hker, Fintype.card_fin] at h
  exact h

theorem forall_mem_getD {α : Type*} {p : α → Prop} (l : List (List α)) (h : ∀ x ∈ l, ∀ y ∈ x, p y)
    (t : ℕ) : ∀ y ∈ l.getD t [], p y := by
  intro y hy
  by_cases ht : t < l.length
  · rw [getD_of_lt _ _ ht] at hy
    exact h _ (List.getElem_mem ht) y hy
  · rw [getD_of_ge _ _ (not_lt.mp ht)] at hy
    simp at hy

/-- **The squeeze for the invariants of `sp₄`**, with every matrix given by sparse rows. -/
theorem lef_cert {ι : Type*} (k N r : ℕ) (L : List ℕ) (hL : masks 8 k = L)
    (Ms Xs : List (List (List (ℕ × ℤ)))) (B C : List (List (ℕ × ℤ))) (d : ℤ)
    (P : ι → Fin N → ℤ) (sel : Fin r → ι) (hd : d ≠ 0)
    (hM : ∀ t < 10, ∀ i < N, ∀ j < N, derEntry 8 (spPi t) (spC t) (L.getD i 0) (L.getD j 0) =
      rowEntry ((Ms.getD t []).getD i []) j)
    (vM : ∀ M ∈ Ms, ∀ x ∈ M, ∀ e ∈ x, e.1 < N) (vX : ∀ M ∈ Xs, ∀ x ∈ M, ∀ e ∈ x, e.1 < N)
    (vC : ∀ x ∈ C, ∀ e ∈ x, e.1 < N) (vB : ∀ x ∈ B, ∀ e ∈ x, e.1 < r)
    (hMB : ∀ t < 10, ∀ i < N, ∀ j < r, rowEntry ((mulR (Ms.getD t []) B).getD i []) j = 0)
    (hCB : ∀ i < r, ∀ j < r, rowEntry ((mulR C B).getD i []) j = if i = j then d else 0)
    (hX : ∀ i < N, ∀ j < N, (if i = j then d else 0) - rowEntry ((mulR B C).getD i []) j =
      ∑ t ∈ Finset.range 10, rowEntry ((mulR (Xs.getD t []) (Ms.getD t [])).getD i []) j)
    (hB : toMatR N r B = Matrix.of fun a b ↦ P (sel b) a) :
    spInv k N = Submodule.span ℚ (Set.range fun b ↦ Int.castRingHom ℚ ∘ P (sel b)) ∧
      finrank ℚ (spInv k N) = r := by
  have hMt : ∀ t : Fin 10, derMat (2 * 4) k N (spPi t) (spC t) = toMatR N N (Ms.getD t []) :=
    fun t ↦ derMat_eq_toMatR k N L hL _ _ _ (hM t t.2)
  refine iInf_ker_eq_span_sel (fun t : Fin 10 ↦ derMat (2 * 4) k N (spPi t) (spC t))
    (fun t : Fin 10 ↦ toMatR N N (Xs.getD t [])) (toMatR N r B) (toMatR r N C) d P sel hd ?_ ?_ ?_ hB
  · intro t
    change derMat (2 * 4) k N (spPi t) (spC t) * toMatR N r B = 0
    rw [hMt t, toMatR_mul _ _ _ _ _ (forall_mem_getD Ms vM t)]
    ext i j
    exact hMB t t.2 i i.2 j j.2
  · rw [toMatR_mul _ _ _ _ _ vC]
    ext i j
    rw [toMatR_apply, hCB i i.2 j j.2, Matrix.smul_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  · have hsum : (∑ t : Fin 10, toMatR N N (Xs.getD t []) * derMat (2 * 4) k N (spPi t) (spC t)) =
        ∑ t : Fin 10, toMatR N N (mulR (Xs.getD t []) (Ms.getD t [])) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [hMt t, toMatR_mul _ _ _ _ _ (forall_mem_getD Xs vX t)]
    change _ = ∑ t : Fin 10, toMatR N N (Xs.getD t []) * derMat (2 * 4) k N (spPi t) (spC t)
    rw [hsum, toMatR_mul _ _ _ _ _ vB]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, toMatR_apply, Matrix.sum_apply]
    simp only [toMatR_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ rowEntry ((mulR (Xs.getD t []) (Ms.getD t [])).getD i []) j)
      10, ← hX i i.2 j j.2]
    simp [Fin.ext_iff]

/-! ## The results -/

/-- **The invariants of `sp₄` of degree 2 are spanned by `A`, `B`, `π`**, of dimension 3. -/
theorem spInv_two :
    spInv 2 28 = Submodule.span ℚ (Set.range fun b : Fin 3 ↦ Int.castRingHom ℚ ∘ lefDiv b) ∧
      finrank ℚ (spInv 2 28) = 3 := by
  refine lef_cert 2 28 3 L2 masks_two Msp2 XLef2 BLef2 CLef2 dLef2 lefDiv (fun b ↦ b)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have hdec : ∀ a : Fin 28, ∀ b : Fin 3, rowEntry (BLef2.getD a []) b = lefDiv b a := by
    decide +kernel
  ext a b
  exact hdec a b

theorem suppLef_spec : ∀ p : Fin 3, ∀ i : Fin 28, i ∉ suppLef p → lefDiv p i = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- **The invariants of `sp₄` of degree 4 are spanned by the six products of two of `A`, `B`,
`π`**, of dimension 6. -/
theorem spInv_four :
    spInv 4 70 =
        Submodule.span ℚ (Set.range fun b : Fin 6 ↦ Int.castRingHom ℚ ∘ lefProd (lefPairs b)) ∧
      finrank ℚ (spInv 4 70) = 6 := by
  refine lef_cert 4 70 6 L4 masks_four Msp4 XLef4 BLef4 CLef4 dLef4 lefProd lefPairs
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have hdec : ∀ b : Fin 6, ∀ a : Fin 70,
      (∑ i ∈ suppLef (lefPairs b).1, ∑ j ∈ suppLef (lefPairs b).2,
        if L2.getD i 0 &&& L2.getD j 0 = 0 ∧ L2.getD i 0 ||| L2.getD j 0 = L4.getD a 0 then
          wsign (2 * 4) (L2.getD i 0) (L2.getD j 0) * lefDiv (lefPairs b).1 i *
            lefDiv (lefPairs b).2 j else 0) = rowEntry (BLef4.getD a []) b := by
    decide +kernel
  ext a b
  change rowEntry (BLef4.getD a []) b = wedge (2 * 4) 2 2 28 28 70 (lefDiv (lefPairs b).1)
    (lefDiv (lefPairs b).2) a
  rw [wedge_support _ _ (suppLef (lefPairs b).1) (suppLef (lefPairs b).2) (suppLef_spec _)
    (suppLef_spec _)]
  simp only [mk_eq2, mk_eq4]
  exact (hdec b a).symm

/-- The six products as rational vectors: `A², AB, Aπ, B², Bπ, π²`. -/
noncomputable def lefProdQ (b : Fin 6) : Fin 70 → ℚ := Int.castRingHom ℚ ∘ lefProd (lefPairs b)

theorem lefProdQ_mem (b : Fin 6) : lefProdQ b ∈ spInv 4 70 := by
  rw [spInv_four.1]
  exact Submodule.subset_span ⟨b, rfl⟩

/-- **The real Weil class of the model**, `(A − dB)² − dπ²`, is an invariant of `sp₄`: by `spInv_four` it is a
combination of products of the divisor classes. For `d > 0` it is `d²·Re (B − d⁻¹A + √−d⁻¹·π)²`, the real Weil class
of `WeilClasses/HodgeOnProduct.lean` for `d⁻¹` (the same field `ℚ(√−d)`). -/
theorem weilRe_model_mem (d : ℚ) :
    (d ^ 2) • lefProdQ 0 - (2 * d) • lefProdQ 1 + lefProdQ 3 - d • lefProdQ 5 ∈ spInv 4 70 :=
  Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (lefProdQ_mem 0)) (Submodule.smul_mem _ _ (lefProdQ_mem 1)))
    (lefProdQ_mem 3)) (Submodule.smul_mem _ _ (lefProdQ_mem 5))

/-- **The imaginary Weil class of the model**, `(A − dB)·π`: for `d > 0`, `−(d√d/2)·Im (B − d⁻¹A + √−d⁻¹·π)²`. -/
theorem weilIm_model_mem (d : ℚ) : lefProdQ 4 - d • lefProdQ 2 ∈ spInv 4 70 :=
  Submodule.sub_mem _ (lefProdQ_mem 4) (Submodule.smul_mem _ _ (lefProdQ_mem 2))

end TauTrack.WeilSeed.LefschetzSeed
