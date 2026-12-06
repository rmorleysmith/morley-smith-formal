module

public import TauTrack.CauchyDirichlet.Bell
public import TauTrack.CauchyDirichlet.Basic
public import TauCeti.RingTheory.WittVector.Big.Basic
import Mathlib.Tactic

/-!
# Local factors are big Witt vectors

TauCeti's big Witt ring `W(R) = BigWittVector ⊤ R` has coordinates `x_1, x_2, …` and ghost
components `w_n(x) = ∑_{d ∣ n} d x_d^{n/d}`. This file connects it to the local factors of the
Dirichlet algebra, the power series with constant term `1`:

  `E(x) = ∏_{n ≥ 1} (1 − x_n Xⁿ)`   (`wittSeries`).

* `theta_wittSeries`: **the ghost components are the logarithmic derivative.**
  `θ E(x) = −(∑_n w_n(x) Xⁿ) · E(x)`, with `θ = X d/dX`.
* `wittSeries_add`: **Witt addition is multiplication of local factors**,
  `E(x + y) = E(x) E(y)`, over every commutative ring. Over a ring without additive torsion this
  follows from the ghost identity, because the logarithmic derivative determines a series with
  constant term `1` (`eq_of_theta_eq`). The general case follows by naturality from the universal
  ring `ℤ[x_n, y_n]`.
* `wittSeries_injective`: `E` is injective.
* `wittSeries_teichmuller`, `teichmuller_mul`: the Teichmüller vector `[a]` has `E([a]) = 1 − aX`,
  and `[a][b] = [ab]`.
* `wittSeries_rankinSelberg`: **the Witt product is the Rankin–Selberg product of local factors.**
  `E(([α] + [β])([γ] + [δ])) = (1 − αγX)(1 − αδX)(1 − βγX)(1 − βδX)`. With
  `heckePoly_eq_wittSeries` (`1 − (α + β)X + αβX² = E([α] + [β])`), the local `L`-polynomial of
  an eigenform with Satake parameters `α, β` is the Witt vector `[α] + [β]`, and the local
  `L`-polynomial of the Rankin–Selberg product of two eigenforms is the Witt product.
* `wittSeries_versch`: **the Verschiebung is the substitution `q ↦ qⁿ`.** With
  `(V_n x)_m = x_{m/n}` for `n ∣ m` and `0` otherwise, `E(V_n x) = V_n E(x)`, the operator `V_n` of
  `CauchyDirichlet/Basic.lean`. In particular `E(V_n [a]) = 1 − a Xⁿ` (`wittSeries_versch_teichmuller`),
  the local factor of a prime of residue degree `n`.
* `ghostPolynomial_versch_teichmuller`: the ghost components of `V_n [a]` are `n a^{m/n}` at
  multiples of `n` and `0` elsewhere.

The identification of `W(R)` with `(1 + X R⟦X⟧, ×)` is classical (Witt 1937; Cartier; see
Hazewinkel, *Witt vectors. Part 1*, 2009). The big Witt ring and its ghost map are TauCeti's.
-/

@[expose] public section

open PowerSeries TauCeti TauCeti.BigWitt

namespace TauTrack.CauchyDirichlet

variable {R : Type*} [CommRing R]

/-! ## The operator `θ = X d/dX` -/

/-- `θ F = X F'`, by coefficients: `n a_n`. -/
noncomputable def theta (F : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => (n : R) * coeff n F

@[simp] theorem coeff_theta (F : R⟦X⟧) (n : ℕ) : coeff n (theta F) = (n : R) * coeff n F :=
  coeff_mk _ _

/-- `θ` is a derivation. -/
theorem theta_mul (F G : R⟦X⟧) : theta (F * G) = theta F * G + F * theta G := by
  ext n
  simp only [coeff_theta, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← hij]
  push_cast
  ring

/-- If each factor satisfies `θ fᵢ = −gᵢ fᵢ`, the product satisfies `θ ∏ fᵢ = −(∑ gᵢ) ∏ fᵢ`. -/
theorem theta_prod {ι : Type*} (s : Finset ι) (f g : ι → R⟦X⟧)
    (h : ∀ i ∈ s, theta (f i) = -(g i * f i)) :
    theta (∏ i ∈ s, f i) = -((∑ i ∈ s, g i) * ∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp +contextual [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, theta_mul, h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    ring

/-! ## The factors `1 − a Xᵈ` -/

/-- `∑_{k ≥ 1} d aᵏ X^{dk}`, the ghost series of one factor `1 − a Xᵈ`. -/
noncomputable def factorGhost (a : R) (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (d : R) * a ^ (n / d) else 0

theorem factorGhost_mul (a : R) {d : ℕ} (hd : d ≠ 0) :
    factorGhost a d * (1 - C a * X ^ d) = C ((d : R) * a) * X ^ d := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  ext n
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (factorGhost a d) (C a), mul_assoc,
    coeff_C_mul, coeff_mul_X_pow', coeff_C_mul_X_pow]
  simp only [factorGhost, coeff_mk]
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    rcases m with _ | _ | m
    · simp [hd, Ne.symm hd]
    · simp [hd, Nat.div_self hpos]
    · have h1 : d * (m + 1 + 1) - d = d * (m + 1) := Nat.sub_eq_of_eq_add (by ring)
      have hne : d * (m + 1 + 1) ≠ d := fun h => by
        have := Nat.eq_of_mul_eq_mul_left hpos (h.trans (mul_one d).symm)
        omega
      rw [ite_eq_left (show d ≤ d * (m + 1 + 1) from Nat.le_mul_of_pos_right d (by omega)), h1,
        ite_eq_left ⟨dvd_mul_right _ _, mul_ne_zero hd (by omega)⟩,
        ite_eq_left ⟨dvd_mul_right _ _, mul_ne_zero hd (by omega)⟩, Nat.mul_div_cancel_left _ hpos,
        Nat.mul_div_cancel_left _ hpos, ite_eq_right hne, pow_succ]
      ring
  · have h2 : ¬ (d ∣ n ∧ n ≠ 0) := fun h => hdn h.1
    have hne : n ≠ d := fun h => hdn (h ▸ dvd_refl d)
    rw [ite_eq_right h2, ite_eq_right hne]
    split_ifs with h3 h4
    · refine absurd ?_ hdn
      have := Nat.dvd_add h4.1 (dvd_refl d)
      rwa [Nat.sub_add_cancel h3] at this
    all_goals ring

theorem theta_factor (a : R) {d : ℕ} (hd : d ≠ 0) :
    theta (1 - C a * X ^ d) = -(factorGhost a d * (1 - C a * X ^ d)) := by
  rw [factorGhost_mul a hd]
  ext n
  rw [coeff_theta, map_neg, map_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases h : n = d
  · subst h
    simp [hd]
  · simp +contextual [h]

/-! ## The series `E(x) = ∏ (1 − x_n Xⁿ)` -/

/-- The finite product `∏_{n=1}^{M} (1 − x_n Xⁿ)`. -/
noncomputable def wittProd (x : ℕ → R) (M : ℕ) : R⟦X⟧ :=
  ∏ n ∈ Finset.Icc 1 M, (1 - C (x n) * X ^ n)

theorem constantCoeff_wittProd (x : ℕ → R) (M : ℕ) : constantCoeff (wittProd x M) = 1 := by
  rw [wittProd, map_prod]
  exact Finset.prod_eq_one fun n hn => by
    rw [Finset.mem_Icc] at hn
    simp [zero_pow (show n ≠ 0 by omega)]

theorem wittProd_succ (x : ℕ → R) (M : ℕ) :
    wittProd x (M + 1) = wittProd x M * (1 - C (x (M + 1)) * X ^ (M + 1)) := by
  rw [wittProd, wittProd, Finset.prod_Icc_succ_top (by omega)]

/-- Coefficients up to `m` of the finite products stabilise from `M = m` on. -/
theorem coeff_wittProd_of_le (x : ℕ → R) {m M : ℕ} (h : m ≤ M) :
    coeff m (wittProd x M) = coeff m (wittProd x m) := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    rw [wittProd_succ, mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ (C _), mul_assoc,
      coeff_C_mul, coeff_mul_X_pow', ite_eq_right (by omega), mul_zero, sub_zero, ih]

theorem wittProd_congr {x y : ℕ → R} {M : ℕ} (h : ∀ n, 1 ≤ n → n ≤ M → x n = y n) :
    wittProd x M = wittProd y M :=
  Finset.prod_congr rfl fun n hn => by
    rw [Finset.mem_Icc] at hn
    rw [h n hn.1 hn.2]

/-- `E(x) = ∏_{n ≥ 1} (1 − x_n Xⁿ)`: its coefficient of `Xᵐ` is that of the finite product up to
`m`. -/
noncomputable def wittSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun m => coeff m (wittProd x m)

theorem coeff_wittSeries (x : ℕ → R) {m M : ℕ} (h : m ≤ M) :
    coeff m (wittSeries x) = coeff m (wittProd x M) := by
  rw [wittSeries, coeff_mk, coeff_wittProd_of_le x h]

theorem constantCoeff_wittSeries (x : ℕ → R) : constantCoeff (wittSeries x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wittSeries x le_rfl]
  simp [wittProd]

theorem wittSeries_congr {x y : ℕ → R} (h : ∀ n, 1 ≤ n → x n = y n) :
    wittSeries x = wittSeries y := by
  ext m
  rw [wittSeries, wittSeries, coeff_mk, coeff_mk, wittProd_congr fun n hn _ => h n hn]

/-- The coefficient of `Xⁿ` separates the top coordinate: `[Xⁿ] E(x) = [Xⁿ] ∏_{k<n} − x_n`. -/
theorem coeff_wittSeries_succ (x : ℕ → R) (n : ℕ) :
    coeff (n + 1) (wittSeries x) = coeff (n + 1) (wittProd x n) - x (n + 1) := by
  rw [coeff_wittSeries x le_rfl, wittProd_succ, mul_sub, mul_one, map_sub, ← mul_assoc,
    mul_comm _ (C _), mul_assoc, coeff_C_mul, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_wittProd, mul_one]

theorem wittSeries_map {R' : Type*} [CommRing R'] (f : R →+* R') (x : ℕ → R) :
    PowerSeries.map f (wittSeries x) = wittSeries (f ∘ x) := by
  ext m
  rw [coeff_map, coeff_wittSeries x le_rfl, coeff_wittSeries _ le_rfl, ← coeff_map, wittProd,
    wittProd, map_prod]
  simp

/-! ## The ghost identity -/

/-- The ghost series `∑_{n ≥ 1} w_n(x) Xⁿ`. -/
noncomputable def ghostSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ghostPolynomial n x

theorem theta_wittProd (x : ℕ → R) (M : ℕ) :
    theta (wittProd x M) =
      -((∑ d ∈ Finset.Icc 1 M, factorGhost (x d) d) * wittProd x M) :=
  theta_prod _ _ _ fun d hd => theta_factor (x d) (by rw [Finset.mem_Icc] at hd; omega)

theorem coeff_sum_factorGhost (x : ℕ → R) {n M : ℕ} (h : n ≤ M) :
    coeff n (∑ d ∈ Finset.Icc 1 M, factorGhost (x d) d) = coeff n (ghostSeries x) := by
  rw [map_sum]
  simp only [factorGhost, coeff_mk, ghostSeries]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ite_eq_right hn.ne', ghostPolynomial_eq_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun d _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hd, -⟩
    exact ⟨hd, hn.ne'⟩
  · rintro ⟨hd, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, (Nat.le_of_dvd hn hd).trans h⟩, hd, hn.ne'⟩

/-- **The ghost identity.** `θ E(x) = −(∑ w_n(x) Xⁿ) · E(x)`: the ghost components are the
coefficients of the logarithmic derivative `−θ log E(x)`. -/
theorem theta_wittSeries (x : ℕ → R) :
    theta (wittSeries x) = -(ghostSeries x * wittSeries x) := by
  ext n
  have h := congrArg (coeff n) (theta_wittProd x n)
  rw [coeff_theta, ← coeff_wittSeries x le_rfl] at h
  rw [coeff_theta, h, map_neg, map_neg, coeff_mul, coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_sum_factorGhost x (by omega), coeff_wittSeries x (show ij.2 ≤ n by omega)]

/-- **A series with constant term `1` is determined by its logarithmic derivative** when the ring
has no additive torsion. -/
theorem eq_of_theta_eq (hR : ∀ (n : ℕ) (r : R), n ≠ 0 → (n : R) * r = 0 → r = 0)
    {F H g : R⟦X⟧} (hg : constantCoeff g = 0) (h0 : constantCoeff F = constantCoeff H)
    (hF : theta F = -(g * F)) (hH : theta H = -(g * H)) : F = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h0
    have eF := congrArg (coeff n) hF
    have eH := congrArg (coeff n) hH
    rw [coeff_theta, map_neg, coeff_mul] at eF eH
    have hs : ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 g * coeff ij.2 F =
        ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 g * coeff ij.2 H := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with h1 | h1
      · rw [h1, coeff_zero_eq_constantCoeff_apply, hg, zero_mul, zero_mul]
      · rw [ih ij.2 (by omega)]
    refine sub_eq_zero.mp (hR n _ hn.ne' ?_)
    rw [mul_sub, eF, eH, hs, sub_self]

/-! ## Witt addition is multiplication of local factors -/

theorem ghostSeries_add (x y : BigWittVector ⊤ R) :
    ghostSeries (x + y).coeff = ghostSeries x.coeff + ghostSeries y.coeff := by
  ext n
  simp only [ghostSeries, coeff_mk, map_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [ite_eq_right hn.ne']
  have hmem : n ∈ (⊤ : TruncationSet) := TruncationSet.mem_top.mpr hn
  have := congrFun (map_add BigWittVector.ghostMap x y) ⟨n, hmem⟩
  simpa only [BigWittVector.ghostMap_apply, Pi.add_apply] using this

theorem wittSeries_add_of_torsionFree
    (hR : ∀ (n : ℕ) (r : R), n ≠ 0 → (n : R) * r = 0 → r = 0) (x y : BigWittVector ⊤ R) :
    wittSeries (x + y).coeff = wittSeries x.coeff * wittSeries y.coeff := by
  have hg : constantCoeff (ghostSeries (x + y).coeff) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [ghostSeries]
  refine eq_of_theta_eq hR hg ?_ (theta_wittSeries _) ?_
  · rw [map_mul, constantCoeff_wittSeries, constantCoeff_wittSeries, constantCoeff_wittSeries,
      mul_one]
  · rw [theta_mul, theta_wittSeries, theta_wittSeries, ghostSeries_add]
    ring

/-- The universal pair of Witt vectors, over `ℤ[x_n, y_n]`. -/
noncomputable def univPair (b : Bool) : BigWittVector ⊤ (MvPolynomial (Bool × ℕ) ℤ) :=
  BigWittVector.mk' fun n => MvPolynomial.X (b, n)

theorem torsionFree_mvPolynomial (n : ℕ) (r : MvPolynomial (Bool × ℕ) ℤ) (hn : n ≠ 0)
    (h : (n : MvPolynomial (Bool × ℕ) ℤ) * r = 0) : r = 0 :=
  (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- **Witt addition is multiplication of local factors**: `E(x + y) = E(x) E(y)`. -/
theorem wittSeries_add (x y : BigWittVector ⊤ R) :
    wittSeries (x + y).coeff = wittSeries x.coeff * wittSeries y.coeff := by
  let φ : MvPolynomial (Bool × ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun bn => if bn.1 then y.coeff bn.2 else x.coeff bn.2
  have hmap : ∀ (b : Bool) (z : BigWittVector ⊤ R),
      (∀ n, z.coeff n = if b then y.coeff n else x.coeff n) →
      BigWittVector.map φ (univPair b) = z := by
    intro b z hz
    ext n
    rw [BigWittVector.coeff_map, univPair, BigWittVector.coeff_mk', hz]
    by_cases hn : n ∈ (⊤ : TruncationSet)
    · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hn)]
      simp [φ]
    · rw [Set.indicator_of_notMem (by exact hn), map_zero]
      cases b
      · exact (x.coeff_eq_zero_of_notMem n hn).symm
      · exact (y.coeff_eq_zero_of_notMem n hn).symm
  have hx := hmap false x fun n => by simp
  have hy := hmap true y fun n => by simp
  have hu := wittSeries_add_of_torsionFree torsionFree_mvPolynomial (univPair false)
    (univPair true)
  have := congrArg (PowerSeries.map φ) hu
  rw [map_mul, wittSeries_map, wittSeries_map, wittSeries_map] at this
  have e : ∀ z : BigWittVector ⊤ (MvPolynomial (Bool × ℕ) ℤ),
      φ ∘ z.coeff = (BigWittVector.map φ z).coeff := fun z => by
    funext n
    rw [Function.comp_apply, BigWittVector.coeff_map]
  rw [e, e, e, map_add, hx, hy] at this
  exact this

/-! ## Injectivity -/

/-- **`E` is injective** on Witt vectors. -/
theorem wittSeries_injective {x y : BigWittVector ⊤ R}
    (h : wittSeries x.coeff = wittSeries y.coeff) : x = y := by
  have key : ∀ n, ∀ k, 1 ≤ k → k ≤ n → x.coeff k = y.coeff k := by
    intro n
    induction n with
    | zero => intro k hk hk'; omega
    | succ n ih =>
      intro k hk hk'
      rcases Nat.lt_or_ge k (n + 1) with hlt | hge
      · exact ih k hk (by omega)
      · obtain rfl : k = n + 1 := by omega
        have e := congrArg (coeff (n + 1)) h
        rw [coeff_wittSeries_succ, coeff_wittSeries_succ, wittProd_congr ih] at e
        exact sub_right_injective e
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [x.coeff_eq_zero_of_notMem 0 (TruncationSet.zero_notMem _),
      y.coeff_eq_zero_of_notMem 0 (TruncationSet.zero_notMem _)]
  · exact key k k hk le_rfl

/-! ## Teichmüller vectors and the Rankin–Selberg product -/

/-- The Teichmüller vector `[a] = (a, 0, 0, …)`. -/
noncomputable def teichmuller (a : R) : BigWittVector ⊤ R := BigWittVector.mk' (Pi.single 1 a)

theorem coeff_teichmuller (a : R) (n : ℕ) :
    (teichmuller a).coeff n = (Pi.single 1 a : ℕ → R) n := by
  rw [teichmuller, BigWittVector.coeff_mk']
  by_cases hn : n ∈ (⊤ : TruncationSet)
  · exact Set.indicator_of_mem (SetLike.mem_coe.2 hn) _
  · rw [Set.indicator_of_notMem (by exact hn)]
    have : n = 0 := by
      by_contra h
      exact hn (TruncationSet.mem_top.mpr (Nat.pos_of_ne_zero h))
    subst this
    simp

/-- **`E([a]) = 1 − aX`.** -/
theorem wittSeries_teichmuller (a : R) : wittSeries (teichmuller a).coeff = 1 - C a * X := by
  ext m
  rw [coeff_wittSeries _ (le_max_left m 1), wittProd,
    ← Finset.prod_erase_mul _ _ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right m 1⟩),
    Finset.prod_eq_one fun n hn => ?_]
  · simp [coeff_teichmuller]
  · rw [Finset.mem_erase] at hn
    simp [coeff_teichmuller, Pi.single_eq_of_ne hn.1]

theorem ghostPolynomial_teichmuller (a : R) {n : ℕ} (hn : n ≠ 0) :
    ghostPolynomial n (teichmuller a).coeff = a ^ n := by
  rw [ghostPolynomial_eq_sum, Finset.sum_eq_single 1]
  · simp [coeff_teichmuller]
  · intro d _ hd
    rw [coeff_teichmuller, Pi.single_eq_of_ne hd]
    have hd' : d ∣ n := Nat.dvd_of_mem_divisors ‹_›
    rw [zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd')
      (Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hn))).ne', mul_zero]
  · simp [hn]

theorem teichmuller_mul_of_torsionFree
    (hR : ∀ p : ℕ, p.Prime → IsSMulRegular R (p : R)) (a b : R) :
    teichmuller a * teichmuller b = teichmuller (a * b) := by
  refine BigWittVector.ghostMap_injective (fun p _ hp => hR p hp) (funext fun n => ?_)
  have hn : (n : ℕ) ≠ 0 := TruncationSet.ne_zero_of_mem n.2
  rw [map_mul, Pi.mul_apply, BigWittVector.ghostMap_apply, BigWittVector.ghostMap_apply,
    BigWittVector.ghostMap_apply, ghostPolynomial_teichmuller _ hn, ghostPolynomial_teichmuller _ hn,
    ghostPolynomial_teichmuller _ hn, mul_pow]

/-- **`[a][b] = [ab]`**, over every commutative ring. -/
theorem teichmuller_mul (a b : R) : teichmuller a * teichmuller b = teichmuller (a * b) := by
  let φ : MvPolynomial Bool ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => if i then b else a
  have hmap : ∀ c : MvPolynomial Bool ℤ, BigWittVector.map φ (teichmuller c) = teichmuller (φ c) := fun c => by
    ext n
    rw [BigWittVector.coeff_map, coeff_teichmuller, coeff_teichmuller]
    by_cases h : n = 1
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hA : ∀ p : ℕ, p.Prime →
      IsSMulRegular (MvPolynomial Bool ℤ) (p : MvPolynomial Bool ℤ) := fun p hp =>
    IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hu := congrArg (BigWittVector.map φ)
    (teichmuller_mul_of_torsionFree hA (MvPolynomial.X false) (MvPolynomial.X true))
  have ha : φ (MvPolynomial.X false) = a := by simp [φ, MvPolynomial.eval₂Hom_X']
  have hb : φ (MvPolynomial.X true) = b := by simp [φ, MvPolynomial.eval₂Hom_X']
  rwa [map_mul, hmap, hmap, hmap, map_mul, ha, hb] at hu

/-- The local `L`-polynomial with Satake parameters `α, β` is the Witt vector `[α] + [β]`. -/
theorem heckePoly_eq_wittSeries (α β : R) :
    heckePoly (α + β) (α * β) = wittSeries (teichmuller α + teichmuller β).coeff := by
  rw [wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller, heckePoly, map_add, map_mul]
  ring

/-- **The Witt product is the Rankin–Selberg product of local factors.** -/
theorem wittSeries_rankinSelberg (α β γ δ : R) :
    wittSeries ((teichmuller α + teichmuller β) * (teichmuller γ + teichmuller δ)).coeff =
      (1 - C (α * γ) * X) * (1 - C (α * δ) * X) * (1 - C (β * γ) * X) *
        (1 - C (β * δ) * X) := by
  rw [add_mul, mul_add, mul_add, teichmuller_mul, teichmuller_mul, teichmuller_mul,
    teichmuller_mul, wittSeries_add, wittSeries_add, wittSeries_add, wittSeries_teichmuller,
    wittSeries_teichmuller, wittSeries_teichmuller, wittSeries_teichmuller]
  ring

/-! ## Verschiebung -/

/-- The Verschiebung on coordinates: `(V_n x)_m = x_{m/n}` if `n ∣ m`, else `0`. -/
def vers (n : ℕ) (x : ℕ → R) : ℕ → R := fun m => if n ∣ m then x (m / n) else 0

theorem wittProd_vers {n : ℕ} (hn : n ≠ 0) (x : ℕ → R) (M : ℕ) :
    wittProd (vers n x) (n * M) = V n (wittProd x M) := by
  have hpos := Nat.pos_of_ne_zero hn
  rw [V_eq_expand hn, wittProd, wittProd, map_prod]
  have himg : (Finset.Icc 1 M).image (n * ·) ⊆ Finset.Icc 1 (n * M) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_Icc] at hk ⊢
    obtain ⟨i, ⟨hi1, hiM⟩, rfl⟩ := hk
    exact ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hn (by omega)), Nat.mul_le_mul_left n hiM⟩
  rw [← Finset.prod_subset himg, Finset.prod_image fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hpos h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [vers, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hpos, map_sub, map_one,
      map_mul, expand_C, map_pow, expand_X, pow_mul]
  · intro k _ hk
    have : ¬ n ∣ k := by
      rintro ⟨i, rfl⟩
      refine hk (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
      simp only [Finset.mem_Icc] at *
      exact ⟨Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at *,
        (Nat.mul_le_mul_left_iff hpos).mp ‹_ ∧ _›.2⟩
    simp [vers, this]

/-- **The Verschiebung is the substitution `q ↦ qⁿ`**: `E(V_n x) = V_n E(x)`. -/
theorem wittSeries_vers {n : ℕ} (hn : n ≠ 0) (x : ℕ → R) :
    wittSeries (vers n x) = V n (wittSeries x) := by
  have hpos := Nat.pos_of_ne_zero hn
  ext m
  rw [coeff_wittSeries _ (show m ≤ n * m from Nat.le_mul_of_pos_left m hpos), wittProd_vers hn,
    coeff_V, coeff_V]
  split_ifs with h
  · exact (coeff_wittSeries x (Nat.div_le_self m n)).symm
  · rfl

/-- The Verschiebung on Witt vectors. -/
noncomputable def versch (n : ℕ) (x : BigWittVector ⊤ R) : BigWittVector ⊤ R :=
  BigWittVector.mk' (vers n x.coeff)

theorem coeff_versch_of_pos (n : ℕ) (x : BigWittVector ⊤ R) {m : ℕ} (hm : 0 < m) :
    (versch n x).coeff m = vers n x.coeff m := by
  rw [versch, BigWittVector.coeff_mk']
  exact Set.indicator_of_mem (SetLike.mem_coe.2 (TruncationSet.mem_top.mpr hm)) _

theorem wittSeries_versch {n : ℕ} (hn : n ≠ 0) (x : BigWittVector ⊤ R) :
    wittSeries (versch n x).coeff = V n (wittSeries x.coeff) := by
  rw [← wittSeries_vers hn]
  exact wittSeries_congr fun m hm => coeff_versch_of_pos n x hm

theorem vers_teichmuller {n : ℕ} (hn : n ≠ 0) (a : R) {m : ℕ} (hm : 0 < m) :
    vers n (teichmuller a).coeff m = (Pi.single n a : ℕ → R) m := by
  simp only [vers, coeff_teichmuller]
  by_cases h : n ∣ m
  · obtain ⟨j, rfl⟩ := h
    rw [ite_eq_left ⟨j, rfl⟩, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
    by_cases hj : j = 1
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne]
      intro h'
      exact hj (by
        have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (h'.trans (mul_one n).symm)
        exact this)
  · rw [ite_eq_right h, Pi.single_eq_of_ne]
    rintro rfl
    exact h dvd_rfl

/-- **`E(V_n [a]) = 1 − a Xⁿ`**: the local factor of a prime of residue degree `n`. -/
theorem wittSeries_versch_teichmuller {n : ℕ} (hn : n ≠ 0) (a : R) :
    wittSeries (versch n (teichmuller a)).coeff = 1 - C a * X ^ n := by
  rw [wittSeries_versch hn, wittSeries_teichmuller, V_eq_expand hn, map_sub, map_one, map_mul,
    expand_C, expand_X]

/-- The ghost components of `V_n [a]`: `n a^{m/n}` if `n ∣ m`, else `0`. -/
theorem ghostPolynomial_versch_teichmuller {n : ℕ} (hn : n ≠ 0) (a : R) {m : ℕ} (hm : m ≠ 0) :
    ghostPolynomial m (versch n (teichmuller a)).coeff = if n ∣ m then (n : R) * a ^ (m / n) else 0 := by
  rw [ghostPolynomial_eq_sum]
  have hc : ∀ d ∈ m.divisors, (versch n (teichmuller a)).coeff d = (Pi.single n a : ℕ → R) d :=
    fun d hd => by
      rw [coeff_versch_of_pos n _ (Nat.pos_of_mem_divisors hd), vers_teichmuller hn a
        (Nat.pos_of_mem_divisors hd)]
  rw [Finset.sum_congr rfl fun d hd => by rw [hc d hd]]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro d _ hd
      rw [Pi.single_eq_of_ne hd, zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
        (Nat.dvd_of_mem_divisors ‹_›)) (Nat.pos_of_mem_divisors ‹_›)).ne', mul_zero]
    · intro hn'
      exact absurd (Nat.mem_divisors.mpr ⟨h, hm⟩) hn'
  · refine Finset.sum_eq_zero fun d hd => ?_
    have : d ≠ n := by rintro rfl; exact h (Nat.dvd_of_mem_divisors hd)
    rw [Pi.single_eq_of_ne this, zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)).ne', mul_zero]

end TauTrack.CauchyDirichlet
