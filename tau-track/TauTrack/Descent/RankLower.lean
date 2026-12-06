module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.InfiniteOrder
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

/-!
# Lower bounds for the rank by reduction modulo primes

The certificate that `r` integral points `P₁, …, P_r` of an elliptic curve `E/ℚ` are independent over `ℤ`.

* `even_sum_mul_of_sum_zsmul_eq_zero`: **a parity functional.** In an abelian group, let `T ≠ 0` with `2T = 0`,
  and let `m·R_i = e_i·T` for all `i`. Then every relation `Σ a_i R_i = 0` has `Σ a_i e_i` even.
* `linearIndependent_of_forall_even`: **descent.** In an abelian group without 2-torsion, if every relation
  `Σ a_i P_i = 0` has all `a_i` even, the `P_i` are linearly independent over `ℤ`.
* `sum_zsmul_some_zmod_eq_zero`: **relations reduce.** For `E` over `ℤ`, a prime `p ∤ Δ` and integral points
  `(X_i, Y_i)`: a relation `Σ a_i (X_i, Y_i) = 0` in `E(ℚ)` holds in `E(𝔽_p)` for the points
  `(X_i mod p, Y_i mod p)`. (TauCeti's reduction homomorphism, and its comparison of the residue field with
  `ZMod p`.)
* `torsion_eq_bot_of_coprime`: `E(ℚ)` is torsion-free when `p·#E(𝔽_p)` and `q·#E(𝔽_q)` are coprime for two primes of
  good reduction (TauCeti's two-prime certificate, for every curve over `ℤ`).
* `two_nsmul_eq_zero_of_torsion_eq_bot`: then `E(ℚ)` has no 2-torsion.

The finite groups `E(𝔽_p)` enter only through multiples of explicit points, which the kernel evaluates. With
`m = #E(𝔽_p)/2` and the 2-part of `E(𝔽_p)` cyclic, the parity functional is the map `E(𝔽_p) → E(𝔽_p)/2E(𝔽_p)`; a
smaller `m` gives a functional of the same kind on a subgroup containing the points.

S51 stage 8(a) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing

namespace TauTrack.Descent

/-! ### Two lemmas on abelian groups -/

/-- **A parity functional.** If `T ≠ 0`, `2T = 0` and `m·R_i = e_i·T` for all `i`, then every relation
`Σ a_i R_i = 0` has `Σ a_i e_i` even. -/
theorem even_sum_mul_of_sum_zsmul_eq_zero {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (R : ι → G) (T : G) (m : ℕ) (e : ι → ℕ) (hT : T ≠ 0) (h2 : 2 • T = 0)
    (hR : ∀ i, m • R i = e i • T) (a : ι → ℤ) (h : ∑ i, a i • R i = 0) :
    Even (∑ i, a i * (e i : ℤ)) := by
  have key : (∑ i, a i * (e i : ℤ)) • T = 0 := by
    calc (∑ i, a i * (e i : ℤ)) • T = ∑ i, (a i * (e i : ℤ)) • T := Finset.sum_smul
      _ = ∑ i, m • (a i • R i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm m (a i) (R i), hR i, mul_smul, natCast_zsmul]
      _ = m • ∑ i, a i • R i := Finset.smul_sum.symm
      _ = 0 := by rw [h, smul_zero]
  have h2' : (2 : ℤ) • T = 0 := by
    rw [two_zsmul]
    rwa [two_nsmul] at h2
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2', smul_zero, zero_add] at key
  exact hT key

/-- **Descent.** In an abelian group without 2-torsion, if every relation among the `P_i` has all its
coefficients even, the `P_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_of_forall_even {A ι : Type*} [AddCommGroup A] [Fintype ι] (P : ι → A)
    (h2 : ∀ x : A, 2 • x = 0 → x = 0)
    (heven : ∀ a : ι → ℤ, ∑ i, a i • P i = 0 → ∀ i, Even (a i)) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  suffices H : ∀ N : ℕ, ∀ g : ι → ℤ, ∑ i, (g i).natAbs = N → ∑ i, g i • P i = 0 → ∀ i, g i = 0 from
    fun g hg => H _ g rfl hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hN hg
    have hev := heven g hg
    choose g' hg' using hev
    have hg'0 : ∑ i, g' i • P i = 0 := by
      apply h2
      rw [Finset.smul_sum, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg' i, add_smul, two_nsmul]
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hj' : g' j ≠ 0 := by
      intro h0
      apply hj
      rw [hg' j, h0, add_zero]
    have hlt : ∑ i, (g' i).natAbs < N := by
      rw [← hN]
      apply Finset.sum_lt_sum
      · intro i _
        rw [hg' i]
        omega
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        rw [hg' j]
        omega
    have hz := ih _ hlt g' rfl hg'0 j
    exact hj' hz

/-! ### Relations reduce modulo a prime of good reduction -/

/-- Along an injective homomorphism of fields, a relation among the images of points holds among the points. -/
theorem sum_zsmul_eq_zero_of_mapAlong {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    {W : WeierstrassCurve F} (f : F →+* K) (hf : Function.Injective f) {ι : Type*} [Fintype ι]
    (Q : ι → W.toAffine.Point) (a : ι → ℤ)
    (h : ∑ i, a i • Point.mapAlong f hf (Q i) = 0) : ∑ i, a i • Q i = 0 := by
  apply Point.mapAlong_injective f hf
  let φ : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong f hf) (Point.mapAlong_add f hf)
  change φ (∑ i, a i • Q i) = Point.mapAlong f hf 0
  rw [map_sum, Point.mapAlong_zero, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- The transport: a relation among points with coordinates in the image of `ZMod p` holds over `ZMod p`. -/
private theorem sum_zsmul_some_eq_zero_of_castHom {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [DecidableEq k] [CharP k p] {W₀ : WeierstrassCurve (ZMod p)} {V : WeierstrassCurve k}
    (hV : V = W₀.map (ZMod.castHom dvd_rfl k)) {ι : Type*} [Fintype ι]
    (x y : ι → k) (hn : ∀ i, V.toAffine.Nonsingular (x i) (y i))
    (x₀ y₀ : ι → ZMod p) (hn₀ : ∀ i, W₀.toAffine.Nonsingular (x₀ i) (y₀ i))
    (hx : ∀ i, x i = ZMod.castHom dvd_rfl k (x₀ i)) (hy : ∀ i, y i = ZMod.castHom dvd_rfl k (y₀ i))
    (a : ι → ℤ) (hrel : ∑ i, a i • (Point.some _ _ (hn i) : V.toAffine.Point) = 0) :
    ∑ i, a i • (Point.some _ _ (hn₀ i) : W₀.toAffine.Point) = 0 := by
  subst hV
  obtain rfl : x = fun i => ZMod.castHom dvd_rfl k (x₀ i) := funext hx
  obtain rfl : y = fun i => ZMod.castHom dvd_rfl k (y₀ i) := funext hy
  apply sum_zsmul_eq_zero_of_mapAlong (ZMod.castHom dvd_rfl k) (RingHom.injective _)
  simpa only [Point.mapAlong_some] using hrel

/-- **Relations reduce.** Let `E` be a Weierstrass curve over `ℤ`, `p` a prime not dividing its discriminant,
and `(X_i, Y_i)` integral points. A relation `Σ a_i·(X_i, Y_i) = 0` in `E(ℚ)` holds in `E(𝔽_p)` among the points
`(X_i mod p, Y_i mod p)`. -/
theorem sum_zsmul_some_zmod_eq_zero (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hΔ : ¬(p : ℤ) ∣ E.Δ) {ι : Type*} [Fintype ι] (X Y : ι → ℤ)
    (h : ∀ i, (E.baseChange ℚ).toAffine.Nonsingular (X i : ℚ) (Y i : ℚ))
    (h₀ : ∀ i, (E.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (X i : ZMod p) (Y i : ZMod p))
    (a : ι → ℤ)
    (hrel : ∑ i, a i • (Point.some _ _ (h i) : (E.baseChange ℚ).toAffine.Point) = 0) :
    ∑ i, a i • (Point.some _ _ (h₀ i) : (E.map (Int.castRingHom (ZMod p))).toAffine.Point) = 0 := by
  classical
  let v : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)))
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := rfl
  have hp : (p : ℤ) ∈ v.asIdeal := hv ▸ Ideal.mem_span_singleton_self _
  have := E.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hΔ)
  have hchar : CharP (ResidueField (v.valuation ℚ).valuationSubring) p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
    rwa [← map_natCast (residue (v.valuation ℚ).valuationSubring), residue_eq_zero_iff,
      ← map_natCast (algebraMap ℤ _), v.algebraMap_mem_maximalIdeal_valuationSubring_iff]
  have hV := E.map_integralModel_baseChange_eq_map v
    (ZMod.castHom dvd_rfl (ResidueField (v.valuation ℚ).valuationSubring))
  have hval : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
    simpa using v.valuation_le_one (K := ℚ) n
  have hres : ∀ n : ℤ, residue (v.valuation ℚ).valuationSubring
      ⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ =
      ZMod.castHom dvd_rfl (ResidueField (v.valuation ℚ).valuationSubring) (n : ZMod p) := by
    intro n
    have hn : (⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ :
        (v.valuation ℚ).valuationSubring) = ((n : ℤ) : (v.valuation ℚ).valuationSubring) :=
      Subtype.ext (by simp)
    rw [hn, map_intCast, map_intCast]
  have h' : ∀ i, ((integralModel (v.valuation ℚ).valuationSubring (E.baseChange ℚ)).map
      (residue (v.valuation ℚ).valuationSubring)).toAffine.Nonsingular
      (residue _ ⟨(X i : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval (X i))⟩)
      (residue _ ⟨(Y i : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval (Y i))⟩) := by
    intro i
    rw [hV, hres, hres]
    exact (map_nonsingular _ (ZMod.castHom dvd_rfl
      (ResidueField (v.valuation ℚ).valuationSubring)).injective _ _).mpr (h₀ i)
  have hpt : ∀ i, Point.reductionHom (v.valuation ℚ) (Point.some _ _ (h i)) = Point.some _ _ (h' i) :=
    fun i => Point.reductionHom_some_of_valuation_le_one _ (h i) (hval (X i)) (h' i)
  have hred := congrArg (Point.reductionHom (v.valuation ℚ)) hrel
  rw [map_sum, map_zero] at hred
  have hred' : ∑ i, a i • (Point.some _ _ (h' i) :
      ((integralModel (v.valuation ℚ).valuationSubring (E.baseChange ℚ)).map
        (residue (v.valuation ℚ).valuationSubring)).toAffine.Point) = 0 := by
    rw [← hred]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hpt i]
  exact sum_zsmul_some_eq_zero_of_castHom hV _ _ h' _ _ h₀ (fun i => hres (X i)) (fun i => hres (Y i)) a hred'

/-! ### Torsion -/

/-- **The two-prime certificate for trivial torsion**, for a Weierstrass curve over `ℤ`: if `p` and `q` do not
divide the discriminant and `p·#E(𝔽_p)`, `q·#E(𝔽_q)` are coprime, then `E(ℚ)` is torsion-free. -/
theorem torsion_eq_bot_of_coprime (E : WeierstrassCurve ℤ) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : ¬(p : ℤ) ∣ E.Δ) (hq : ¬(q : ℤ) ∣ E.Δ) {m n : ℕ}
    (hm : Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point = m)
    (hn : Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point = n)
    (hmn : (p * m).Coprime (q * n)) :
    AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point = ⊥ := by
  classical
  let v : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)))
  let w : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)))
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := rfl
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := rfl
  have := E.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hp)
  have := E.isElliptic_integralModel_baseChange (K := ℚ) w (by
    rw [hw, Ideal.mem_span_singleton]; exact hq)
  apply le_antisymm ?_ bot_le
  intro P hP
  apply AddSubgroup.mem_bot.mpr
  by_contra hP0
  exact Point.not_isOfFinAddOrder_of_coprime v w (p := p) (q := q) (m := m) (n := n) hP0
    (hv ▸ Ideal.mem_span_singleton_self _) (hw ▸ Ideal.mem_span_singleton_self _) hmn
    (by simpa only [hm] using E.card_nsmul_reductionHom_baseChange_eq_zero v p hv P)
    (by simpa only [hn] using E.card_nsmul_reductionHom_baseChange_eq_zero w q hw P) hP

/-- A torsion-free group has no 2-torsion (in the form `linearIndependent_of_forall_even` takes). -/
theorem two_nsmul_eq_zero_of_torsion_eq_bot {A : Type*} [AddCommGroup A]
    (h : AddCommGroup.torsion A = ⊥) (x : A) (hx : 2 • x = 0) : x = 0 := by
  have hmem : x ∈ AddCommGroup.torsion A := by
    rw [AddCommGroup.mem_torsion]
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, hx⟩
  rw [h] at hmem
  exact AddSubgroup.mem_bot.mp hmem

end TauTrack.Descent
