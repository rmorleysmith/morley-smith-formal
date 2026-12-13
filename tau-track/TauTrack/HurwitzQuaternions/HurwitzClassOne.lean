module

public import TauTrack.HurwitzQuaternions.QuaternionOrders
public import TauTrack.HurwitzQuaternions.HurwitzEmbeddings
public import Mathlib.Tactic

/-!
# The Hurwitz order has class number one (S73 route B, B2)

The Hurwitz order `𝒪 = ℤ⟨1, i, j, ζ⟩`, `ζ = (1 + i + j + k)/2`, as a `ℤ`-subalgebra of Hamilton's
quaternions `ℍ[ℚ, −1, 0, −1]` (`hurwitz`, on B1's basis `hurB`).

* `ofCoord_hurB_mul`: the product in coordinates, with integer coefficients, so `𝒪` is a ring.
* `mem_hurwitz_of_int`, `mem_hurwitz_of_odd`: the Lipschitz points `ℤ⁴` and the points with all
  four coordinates in `ℤ + ½` lie in `𝒪`.
* `exists_nrd_eq_nat`: norms on `𝒪` are natural numbers (B1's `two_nrd`, `even_hurQ`).
* **`euclid`**: every `q` has `h ∈ 𝒪` with `nrd(q − h) < 1`. Round each coordinate. The error is
  at most `1/4 + 1/4 + 1/4 + 1/4 = 1`, with equality only when every coordinate of `q` lies in
  `ℤ + ½`, and then `q ∈ 𝒪`.
* **`classNumberOne`**: `OptimalEmbeddingsPic.ClassNumberOne hurwitz` (Hurwitz 1896), by
  `QuaternionOrders.classNumberOne_of_euclid`.
-/

@[expose] public section

open Quaternion

namespace TauTrack.HurwitzQuaternions.HurwitzClassOne

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.HurwitzQuaternions.QuaternionOrders
  TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic

/-- The product of two Hurwitz elements in coordinates. -/
def hurMul (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - x 1 * y 2 - x 1 * y 3 + x 2 * y 1 - x 2 * y 2 - x 3 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1,
    x 0 * y 3 + 2 * x 1 * y 2 + x 1 * y 3 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 - x 3 * y 1
      + x 3 * y 2 + x 3 * y 3]

theorem ofCoord_hurB_mul (x y : Fin 4 → ℤ) :
    ofCoord hurB x * ofCoord hurB y = ofCoord hurB (hurMul x y) := by
  rw [ofCoord_hurB, ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [hurMul] <;> ring

/-- **The Hurwitz order** as a `ℤ`-subalgebra of `ℍ[ℚ]`. -/
def hurwitz : Subalgebra ℤ ℍ[ℚ, -1, 0, -1] where
  carrier := Set.range (ofCoord hurB)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨hurMul x y, (ofCoord_hurB_mul x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add hurB x y⟩
  algebraMap_mem' n := ⟨![n, 0, 0, 0], by
    rw [ofCoord_hurB]
    ext <;> simp⟩

theorem mem_hurwitz {q : ℍ[ℚ, -1, 0, -1]} : q ∈ hurwitz ↔ ∃ x, ofCoord hurB x = q := Iff.rfl

/-- The Lipschitz points lie in `𝒪`. -/
theorem mem_hurwitz_of_int (a b c d : ℤ) :
    (⟨a, b, c, d⟩ : ℍ[ℚ, -1, 0, -1]) ∈ hurwitz := by
  refine ⟨![a - d, b - d, c - d, 2 * d], ?_⟩
  rw [ofCoord_hurB]
  ext <;> simp

/-- The points with all four coordinates in `ℤ + ½` lie in `𝒪`. -/
theorem mem_hurwitz_of_odd {a b c d : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hd : d % 2 = 1) :
    (⟨a / 2, b / 2, c / 2, d / 2⟩ : ℍ[ℚ, -1, 0, -1]) ∈ hurwitz := by
  obtain ⟨k, hk⟩ : ∃ k, a - d = 2 * k := ⟨(a - d) / 2, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, b - d = 2 * l := ⟨(b - d) / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, c - d = 2 * m := ⟨(c - d) / 2, by omega⟩
  have hk' : (a : ℚ) = 2 * k + d := by exact_mod_cast (by omega : a = 2 * k + d)
  have hl' : (b : ℚ) = 2 * l + d := by exact_mod_cast (by omega : b = 2 * l + d)
  have hm' : (c : ℚ) = 2 * m + d := by exact_mod_cast (by omega : c = 2 * m + d)
  refine ⟨![k, l, m, d], ?_⟩
  rw [ofCoord_hurB]
  ext <;> simp [hk', hl', hm'] <;> ring

/-- **Norms on `𝒪` are natural numbers.** -/
theorem exists_nrd_eq_nat {q : ℍ[ℚ, -1, 0, -1]} (hq : q ∈ hurwitz) : ∃ n : ℕ, nrd q = n := by
  obtain ⟨x, rfl⟩ := hq
  obtain ⟨k, hk⟩ := even_hurQ x
  have h2 := two_nrd x
  rw [hk] at h2
  have hq : nrd (ofCoord hurB x) = k := by push_cast at h2; linarith
  have hk0 : 0 ≤ k := by
    have := nrd_nonneg (by norm_num) (by norm_num) (ofCoord hurB x)
    rw [hq] at this
    exact_mod_cast this
  exact ⟨k.toNat, by rw [hq]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm⟩

theorem nrd_hamilton (q : ℍ[ℚ, -1, 0, -1]) :
    nrd q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  unfold nrd
  ring

/-- A rational at distance exactly `½` from its rounding is half an odd integer. -/
theorem half_odd_of_sq {t : ℚ} (h : (t - round t) ^ 2 = 1 / 4) :
    ∃ a : ℤ, a % 2 = 1 ∧ t = a / 2 := by
  have h' : (t - round t - 1 / 2) * (t - round t + 1 / 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · refine ⟨2 * round t + 1, by omega, ?_⟩
    push_cast
    linarith
  · refine ⟨2 * round t - 1, by omega, ?_⟩
    push_cast
    linarith

theorem sq_sub_round_le (t : ℚ) : (t - round t) ^ 2 ≤ 1 / 4 := by
  have h := abs_sub_round t
  have h' : |t - round t| ^ 2 ≤ (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  linarith

/-- **Hurwitz's Euclidean property.** -/
theorem euclid (q : ℍ[ℚ, -1, 0, -1]) : ∃ h ∈ hurwitz, nrd (q - h) < 1 := by
  set L : ℍ[ℚ, -1, 0, -1] :=
    ⟨(round q.re : ℤ), (round q.imI : ℤ), (round q.imJ : ℤ), (round q.imK : ℤ)⟩ with hL
  have hn : nrd (q - L) = (q.re - round q.re) ^ 2 + (q.imI - round q.imI) ^ 2 +
      (q.imJ - round q.imJ) ^ 2 + (q.imK - round q.imK) ^ 2 := by
    rw [nrd_hamilton]
    simp [hL]
  by_cases hlt : nrd (q - L) < 1
  · exact ⟨L, mem_hurwitz_of_int _ _ _ _, hlt⟩
  · refine ⟨q, ?_, by rw [sub_self, nrd_zero]; norm_num⟩
    have e0 := sq_sub_round_le q.re
    have e1 := sq_sub_round_le q.imI
    have e2 := sq_sub_round_le q.imJ
    have e3 := sq_sub_round_le q.imK
    rw [hn] at hlt
    obtain ⟨a, ha, hqa⟩ := half_odd_of_sq (t := q.re) (by linarith)
    obtain ⟨b, hb, hqb⟩ := half_odd_of_sq (t := q.imI) (by linarith)
    obtain ⟨c, hc, hqc⟩ := half_odd_of_sq (t := q.imJ) (by linarith)
    obtain ⟨d, hd, hqd⟩ := half_odd_of_sq (t := q.imK) (by linarith)
    have : q = ⟨a / 2, b / 2, c / 2, d / 2⟩ := by ext <;> simp [hqa, hqb, hqc, hqd]
    rw [this]
    exact mem_hurwitz_of_odd ha hb hc hd

/-- **The Hurwitz order has class number one** (Hurwitz 1896). -/
theorem classNumberOne : ClassNumberOne hurwitz :=
  classNumberOne_of_euclid (by norm_num) (by norm_num) hurwitz (fun _ hx => exists_nrd_eq_nat hx)
    euclid

instance : Fact (ClassNumberOne hurwitz) := ⟨classNumberOne⟩

end TauTrack.HurwitzQuaternions.HurwitzClassOne
