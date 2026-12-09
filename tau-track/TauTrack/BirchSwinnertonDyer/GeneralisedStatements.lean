module

public import TauTrack.BirchSwinnertonDyer.AnalyticRank37
public import TauTrack.HodgeOnPowers.CodimTwo
public import TauTrack.TatePoles.PoleCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.ToClass
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import Mathlib.Tactic

/-!
# S51: statements of the generalised Birch–Swinnerton-Dyer conjecture that the two ladders reach

For a motive `M = H^{2k−1}(X)(k)` the Beilinson–Bloch–Kato conjecture has two columns (Deligne's `Ext¹` and `Hom`):
the **centre**, where the order of vanishing of `L(M, s)` is the rank of `CH^k(X)_hom` (the null-homologous cycles of
codimension `k`, up to rational equivalence), and the **edge**, where the order of the pole of `L(H^{2k}(X), s)` is the
rank of the algebraic classes (Tate). Classical BSD is the centre at `k = 1`, `X = E`. The centre clause is stated
against an abelian group `CH`; in codimension 1 on an elliptic curve the group exists in Lean, as the ideal class
group of the affine coordinate ring.

* `CentreClause F s₀ CH`: `CH` is finitely generated and `ord_{s₀} F = rank CH`, invariant under isomorphism of `CH` (`CentreClause.congr`).
* `centreClause_classGroup_iff`, `centreClause_classGroup`: **BSD's rank clause is the centre
  clause in codimension 1 with `CH¹ = Cl(ℚ[E])`**, through TauCeti's `E(ℚ) ≃+ Cl(ℚ[E])` (`Point.toClassEquiv`, the
  Riemann–Roch argument of genus one). The identification `Cl(ℚ[E]) = CH¹(E ∖ O) = CH¹(E)_hom` is `[source, S]`.
* `centreClause_witness`, `not_centreClause_witness`: the clause can hold and can fail.
* `exists_not_isTorsion_of_centreClause`: an odd order forces an element of infinite order in `CH`.
* `exists_not_isTorsion_of_rootNumber_eq_neg_one`: **at every level and weight, with trivial nebentypus, root number
  `−1` makes the conjecture predict a cycle of infinite order** (for weight `k ≥ 4`, in the `f`-part of `CH^{k/2}` of a
  Kuga–Sato variety; for `k = 2`, a point of infinite order). `exists_not_isTorsion_of_coeff_prime`: the same read off `a_p` at prime level.
* `tripleProduct_local`: **the Euler factor of `f ⊗ f ⊗ f` at a good prime is `Sym³` times the square of the factor of
  `f` at `s − 1`**, the identity behind the Gross–Kudla–Schoen statements of construction sheet CS-R2.
* `lambdaFourLocal_three`, `lambdaFourLocal_four`: **the Euler factor of `H⁴(Eⁿ)` at a good prime, `n = 3, 4`**: the
  factor `(1 − p²X)` of `ζ(s − 2)` occurs `d₀` times, with `d₀ = 6 = dim Hdg⁴(E³)` (the dimension proved in
  `HodgeOnPowers/CodimTwo.lean`, written into the exponent) and `d₀ = 20 = dim Hdg⁴(E⁴)` (proved in
  `HodgeOnPowers/CodimTwoFour.lean`, `hodgeNoCM_four_four`), next to `Sym²` at `s − 1`
  (3 and 15 times) and `Sym⁴` (0 and 1 times).
* `hasPoleOfOrder_zeta_pow_mul`: **`ζ(s − 2)^d·G(s)` has a pole of order exactly `d` at the edge `s = 3`** when `G` is
  continuous there with `G(3) ≠ 0`; for `H⁴(Eⁿ)`, `G` is the product of the `Sym²` and `Sym⁴` factors, whose values at
  the edge are non-zero by Shahidi and Kim–Shahidi (`[source, P]`, not formalised).

S51, `docs/batches/S51-progress.md`, stage 11 addendum (b).
-/

@[expose] public section

namespace TauTrack.BirchSwinnertonDyer

open TauTrack.HodgeOnPowers TauTrack.Descent

open HeckeRing.GL2 UpperHalfPlane Filter Topology

/-! ### The centre clause -/

/-- **The centre clause of the Beilinson–Bloch–Kato conjecture** for one analytic function `F` (a continuation of
`L(M, s)`) at the centre `s₀`, against an abelian group `CH` standing for `CH^k(X)_hom`: `CH` is finitely generated,
and the order of vanishing of `F` at `s₀` is its rank. (Without the first clause, `Module.finrank` would read an
infinite rank as 0.) -/
def CentreClause (F : ℂ → ℂ) (s₀ : ℂ) (CH : Type*) [AddCommGroup CH] : Prop :=
  Module.Finite ℤ CH ∧ analyticOrderAt F s₀ = (Module.finrank ℤ CH : ℕ∞)

/-- The clause sees `CH` only up to isomorphism. -/
theorem CentreClause.congr {F : ℂ → ℂ} {s₀ : ℂ} {CH CH' : Type*} [AddCommGroup CH] [AddCommGroup CH']
    (e : CH ≃+ CH') : CentreClause F s₀ CH ↔ CentreClause F s₀ CH' := by
  unfold CentreClause
  rw [e.toIntLinearEquiv.finrank_eq]
  exact and_congr_left' ⟨fun _ => Module.Finite.equiv e.toIntLinearEquiv,
    fun _ => Module.Finite.equiv e.toIntLinearEquiv.symm⟩

/-- **An odd order forces a cycle of infinite order.** -/
theorem exists_not_isTorsion_of_centreClause {F : ℂ → ℂ} {s₀ : ℂ} {CH : Type*} [AddCommGroup CH]
    (h : CentreClause F s₀ CH) (hodd : Odd (analyticOrderNatAt F s₀)) :
    ∃ c : CH, ∀ n : ℤ, n ≠ 0 → n • c ≠ 0 := by
  have hr : analyticOrderNatAt F s₀ = Module.finrank ℤ CH := by
    rw [analyticOrderNatAt, h.2, ENat.toNat_coe]
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := CH) (n := 1) (hr ▸ hodd.pos)
  refine ⟨f 0, fun n hn hc => hn ?_⟩
  exact linearIndependent_iff'.1 hf Finset.univ (fun _ => n) (by simpa using hc) 0 (Finset.mem_univ _)

/-- **Witnesses**: the clause can hold (a simple zero against `ℤ`) and can fail (a simple zero against `0`), so
as a hypothesis it is neither vacuous nor automatic. -/
theorem centreClause_witness (s₀ : ℂ) : CentreClause (fun s => s - s₀) s₀ ℤ := by
  refine ⟨inferInstance, ?_⟩
  rw [analyticOrderAt_id_sub_const_self, Module.finrank_self, Nat.cast_one]

theorem not_centreClause_witness (s₀ : ℂ) : ¬ CentreClause (fun s => s - s₀) s₀ PUnit := by
  rintro ⟨-, h⟩
  rw [analyticOrderAt_id_sub_const_self, Module.finrank_zero_of_subsingleton] at h
  exact absurd h (by decide)

/-! ### Codimension 1: BSD -/

section BSD

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **BSD's rank clause is the centre clause in codimension 1, with `CH¹` the ideal class group of the affine
coordinate ring `ℚ[E]`.** The finiteness half of the clause is TauCeti's Mordell–Weil theorem
(`moduleFinite_point_of_numberField`). -/
theorem centreClause_classGroup_iff (F : ℂ → ℂ) :
    analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ↔
      CentreClause F 1 (Additive (ClassGroup E.toAffine.CoordinateRing)) := by
  classical
  exact (and_iff_right (inferInstance : Module.Finite ℤ E.toAffine.Point)).symm.trans
    (CentreClause.congr WeierstrassCurve.Affine.Point.toClassEquiv)

/-- Under TauCeti's statement of BSD, every continuation of `L(E, s)` satisfies the centre clause with
`CH¹ = Cl(ℚ[E])`. -/
theorem centreClause_classGroup (h : E.BirchSwinnertonDyer) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    CentreClause F 1 (Additive (ClassGroup E.toAffine.CoordinateRing)) :=
  (centreClause_classGroup_iff E F).1 (h.analyticOrderAt_eq_finrank hF h₁)

end BSD

/-! ### Every weight: the sign predicts a cycle -/

/-- **Root number `−1` ⇒ the conjecture predicts a cycle of infinite order**, at every level `N` and weight `k`, with
trivial nebentypus. If the centre clause holds for `L(f, s)` at `k/2` against `CH` (for `k ≥ 4`, the `f`-part of
`CH^{k/2}(W_{k−2})_hom` of the Kuga–Sato variety; for `k = 2`, `E(ℚ)` when `f` has rational coefficients, and in
general the `f`-part of `A_f(ℚ)`, whose rank is `[K_f : ℚ]` times the order), then `CH` has an element of infinite
order. -/
theorem exists_not_isTorsion_of_rootNumber_eq_neg_one {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (f : Newform N k)
    (hχ : f.χ = 1) (hε : Complex.I ^ k * f.frickeSign hχ = -1) {CH : Type*} [AddCommGroup CH]
    (h : CentreClause (ModularForm.L hk f.toCuspForm) ((k : ℂ) / 2) CH) :
    ∃ c : CH, ∀ n : ℤ, n ≠ 0 → n • c ≠ 0 := by
  refine exists_not_isTorsion_of_centreClause h ?_
  have hr := f.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign hχ hk
  rw [hε] at hr
  rw [← Newform.analyticRank_def f hk]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 hr

/-- **The same, read off `a_p` at prime level**: `a_p(f) = i^k·p^{(k−2)/2}` is root number `−1` (at `k = 2`,
`a_p = −1`; at `k = 4`, `a_p = p`). -/
theorem exists_not_isTorsion_of_coeff_prime {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (hk : 0 < k)
    (f : Newform p k) (hχ : f.χ = 1)
    (ha : (qExpansion 1 f.toCuspForm).coeff p = Complex.I ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2))
    {CH : Type*} [AddCommGroup CH] (h : CentreClause (ModularForm.L hk f.toCuspForm) ((k : ℂ) / 2) CH) :
    ∃ c : CH, ∀ n : ℤ, n ≠ 0 → n • c ≠ 0 := by
  refine exists_not_isTorsion_of_centreClause h ?_
  have hc : Complex.I ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2) ≠ 0 := by
    refine mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (zpow_ne_zero _ ?_)
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hp.pos))
  have hr := coeff_prime_mul_neg_one_pow_analyticRank hp hk f hχ
  rw [ha] at hr
  have hr' : (-1 : ℂ) ^ f.analyticRank hk = -1 := by
    have := mul_left_cancel₀ hc (hr.trans (by ring : _ = (Complex.I ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2)) * -1))
    exact this
  rw [← Newform.analyticRank_def f hk]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 hr'

/-! ### Local factors -/

section Local

variable {R : Type*} [CommRing R]

/-- **The Euler factor of the triple product `f ⊗ f ⊗ f` at a good prime.** With Satake parameters `α, β`
(`αβ = p` in weight 2), the eight eigenvalues `e_i e_j e_l` give `Sym³` (`α³, α²β, αβ², β³`) and twice `αβ·α, αβ·β`,
the factor of `f` at `s − 1`: `L(f ⊗ f ⊗ f, s) = L(Sym³ f, s)·L(f, s − 1)²` away from the level. -/
theorem tripleProduct_local (α β X : R) :
    ∏ t : Fin 2 × Fin 2 × Fin 2, (1 - ![α, β] t.1 * ![α, β] t.2.1 * ![α, β] t.2.2 * X) =
      ((1 - α ^ 3 * X) * (1 - α ^ 2 * β * X) * (1 - α * β ^ 2 * X) * (1 - β ^ 3 * X)) *
        ((1 - α * β * α * X) * (1 - α * β * β * X)) ^ 2 := by
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The Frobenius eigenvalue on the `j`-th coordinate of `H¹(Eⁿ)` (`CodimTwo`'s order: `x_j` even, `y_j` odd). -/
def eig {m : ℕ} (α β : R) (j : Fin m) : R := if j.val % 2 = 0 then α else β

/-- **`det(1 − X·Frob | H⁴(Eⁿ))`**: the product over the 4-element subsets of the coordinates of `H¹(Eⁿ)`. -/
def lambdaFourLocal (n : ℕ) (α β X : R) : R :=
  ∏ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4, (1 - (∏ j ∈ S, eig α β j) * X)

theorem prod_eig {m : ℕ} (α β : R) (S : Finset (Fin m)) :
    ∏ j ∈ S, eig α β j =
      α ^ (S.filter fun j => j.val % 2 = 0).card * β ^ (S.filter fun j => ¬ j.val % 2 = 0).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => j.val % 2 = 0)]
  congr 1
  · rw [Finset.prod_congr rfl (fun j hj => (by simp [eig, (Finset.mem_filter.1 hj).2] : eig α β j = α)),
      Finset.prod_const]
  · rw [Finset.prod_congr rfl (fun j hj => (by simp [eig, (Finset.mem_filter.1 hj).2] : eig α β j = β)),
      Finset.prod_const]

/-- The factor of a 4-subset with `a` even coordinates: `1 − α^a β^{4−a} X`. -/
def fourFactor (α β X : R) (a : ℕ) : R := 1 - α ^ a * β ^ (4 - a) * X

/-- `det(1 − X·Λ⁴Frob)` grouped by the number of even coordinates. -/
theorem lambdaFourLocal_eq (n : ℕ) (α β X : R) :
    lambdaFourLocal n α β X =
      ∏ a ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard 4).image
          (fun S => (S.filter fun j => j.val % 2 = 0).card),
        fourFactor α β X a ^ (((Finset.univ : Finset (Fin (2 * n))).powersetCard 4).filter
          (fun S => (S.filter fun j => j.val % 2 = 0).card = a)).card := by
  rw [← Finset.prod_comp (fourFactor α β X) (fun S : Finset (Fin (2 * n)) => (S.filter fun j => j.val % 2 = 0).card)]
  refine Finset.prod_congr rfl fun S hS => ?_
  have hcard := (Finset.mem_powersetCard.1 hS).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun j : Fin (2 * n) => j.val % 2 = 0)
  rw [prod_eig, fourFactor, show (S.filter fun j => ¬ j.val % 2 = 0).card = 4 - (S.filter fun j => j.val % 2 = 0).card
    by omega]

/-- **`H⁴(E³)` at a good prime**: `(1 − (αβ)²X)^{d₀}·(Sym²-factor at αβX)³`, with `d₀ = dim Hdg⁴(E³) = 6`, the
dimension proved in `HodgeOnPowers/CodimTwo.lean`. -/
theorem lambdaFourLocal_three (α β X : R) :
    lambdaFourLocal 3 α β X =
      (1 - (α * β) ^ 2 * X) ^ Module.finrank ℚ (CodimTwo.hodgeNoCM 3 4 15) *
        ((1 - α ^ 2 * (α * β) * X) * (1 - (α * β) * (α * β) * X) * (1 - β ^ 2 * (α * β) * X)) ^ 3 := by
  rw [CodimTwo.hodgeNoCM_three_four.2, lambdaFourLocal_eq]
  have himg : ((Finset.univ : Finset (Fin (2 * 3))).powersetCard 4).image
      (fun S => (S.filter fun j => j.val % 2 = 0).card) = {1, 2, 3} := by decide +kernel
  have c1 : (((Finset.univ : Finset (Fin (2 * 3))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 1)).card = 3 := by decide +kernel
  have c2 : (((Finset.univ : Finset (Fin (2 * 3))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 2)).card = 9 := by decide +kernel
  have c3 : (((Finset.univ : Finset (Fin (2 * 3))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 3)).card = 3 := by decide +kernel
  rw [himg, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, c1, c2, c3]
  have h1 : 1 - α ^ 2 * (α * β) * X = fourFactor α β X 3 := by simp only [fourFactor] <;> ring
  have h2 : 1 - (α * β) ^ 2 * X = fourFactor α β X 2 := by simp only [fourFactor] <;> ring
  have h2' : 1 - (α * β) * (α * β) * X = fourFactor α β X 2 := by simp only [fourFactor] <;> ring
  have h3 : 1 - β ^ 2 * (α * β) * X = fourFactor α β X 1 := by simp only [fourFactor] <;> ring
  rw [h1, h2, h2', h3]
  ring

/-- **`H⁴(E⁴)` at a good prime**: `(1 − (αβ)²X)^{20}·(Sym²-factor at αβX)^{15}·Sym⁴-factor`; `20 = dim Hdg⁴(E⁴)` is
`hodgeNoCM_four_four` (`HodgeOnPowers/CodimTwoFour.lean`). -/
theorem lambdaFourLocal_four (α β X : R) :
    lambdaFourLocal 4 α β X =
      (1 - (α * β) ^ 2 * X) ^ 20 *
        ((1 - α ^ 2 * (α * β) * X) * (1 - (α * β) * (α * β) * X) * (1 - β ^ 2 * (α * β) * X)) ^ 15 *
        ((1 - α ^ 4 * X) * (1 - α ^ 3 * β * X) * (1 - α ^ 2 * β ^ 2 * X) * (1 - α * β ^ 3 * X) *
          (1 - β ^ 4 * X)) := by
  rw [lambdaFourLocal_eq]
  have himg : ((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).image
      (fun S => (S.filter fun j => j.val % 2 = 0).card) = {0, 1, 2, 3, 4} := by decide +kernel
  rw [himg]
  have c0 : (((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 0)).card = 1 := by decide +kernel
  have c1 : (((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 1)).card = 16 := by decide +kernel
  have c2 : (((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 2)).card = 36 := by decide +kernel
  have c3 : (((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 3)).card = 16 := by decide +kernel
  have c4 : (((Finset.univ : Finset (Fin (2 * 4))).powersetCard 4).filter
      (fun S => (S.filter fun j => j.val % 2 = 0).card = 4)).card = 1 := by decide +kernel
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, c0, c1, c2, c3, c4]
  have e4 : 1 - α ^ 4 * X = fourFactor α β X 4 := by simp only [fourFactor] <;> ring
  have e3 : 1 - α ^ 3 * β * X = fourFactor α β X 3 := by simp only [fourFactor] <;> ring
  have e3' : 1 - α ^ 2 * (α * β) * X = fourFactor α β X 3 := by simp only [fourFactor] <;> ring
  have e2 : 1 - (α * β) ^ 2 * X = fourFactor α β X 2 := by simp only [fourFactor] <;> ring
  have e2' : 1 - (α * β) * (α * β) * X = fourFactor α β X 2 := by simp only [fourFactor] <;> ring
  have e2'' : 1 - α ^ 2 * β ^ 2 * X = fourFactor α β X 2 := by simp only [fourFactor] <;> ring
  have e1 : 1 - α * β ^ 3 * X = fourFactor α β X 1 := by simp only [fourFactor] <;> ring
  have e1' : 1 - β ^ 2 * (α * β) * X = fourFactor α β X 1 := by simp only [fourFactor] <;> ring
  have e0 : 1 - β ^ 4 * X = fourFactor α β X 0 := by simp only [fourFactor] <;> ring
  rw [e4, e3, e3', e2, e2', e2'', e1, e1', e0]
  ring

end Local

/-! ### The edge -/

/-- **The pole at the edge.** If `G` is continuous at `3` with `G(3) ≠ 0`, then `ζ(s − 2)^d·G(s)` has a pole of order
exactly `d` at `s = 3`. -/
theorem hasPoleOfOrder_zeta_pow_mul {G : ℂ → ℂ} (hG : ContinuousAt G 3) (hG3 : G 3 ≠ 0) (d : ℕ) :
    TauTrack.TatePoles.HasPoleOfOrder (fun s => riemannZeta (s - 2) ^ d * G s) 3 d := by
  have h1 : TauTrack.TatePoles.HasPoleOfOrder (fun s => riemannZeta s ^ d * G (s + 2)) 1 d := by
    refine ⟨G 3, hG3, ?_⟩
    have hG' : Tendsto (fun s : ℂ => G (s + 2)) (𝓝[≠] 1) (𝓝 (G 3)) := by
      have hc : ContinuousAt (fun s : ℂ => G (s + 2)) 1 := by
        have : (1 : ℂ) + 2 = 3 := by norm_num
        exact ContinuousAt.comp (g := G) (by rw [this]; exact hG) (continuous_id.add continuous_const).continuousAt
      have := hc.tendsto
      simp only [show (1 : ℂ) + 2 = 3 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (riemannZeta_residue_one.pow d).mul hG'
    rw [one_pow, one_mul] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    simp only [mul_pow, mul_assoc]
  have h2 := h1.comp_sub 2
  rw [show (1 : ℂ) + 2 = 3 by norm_num] at h2
  simpa only [sub_add_cancel] using h2

end TauTrack.BirchSwinnertonDyer
