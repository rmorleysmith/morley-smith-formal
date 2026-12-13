module

public import Mathlib
public import TauTrack.HurwitzQuaternions.QuaternionNeighbours
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
public import Mathlib.Tactic

/-!
# Pall's neighbour count for every odd prime (S73 §12, round 8)

S73-PLAN §12. For an odd prime `p`, every `y ∈ ℤ³` with `|y|² = p²n` is `γxγ̄` for exactly
`8(1 + (−n/p)[p ∣ y] + p[p² ∣ y])` pairs `(γ, x)` with `N(γ) = p` and `|x|² = n`
(`neighbourCount_pall`). This is the named input `NeighbourCount` of `QuaternionNeighbours`,
which there had `decide` witnesses for `p = 3, 5` and small `n` only.

The proof is the geometry of the conic `x² + y² + z² = 0` over `𝔽_p`.

* **Lines.** If `p ∣ N(γ)`, the image of `x ↦ γxγ̄` is a line mod `p`: `gx × gz = N(γ) g(x × z)`
  (`cross_qact`, `par_qact`). The line is isotropic (`gx · gz = N(γ)² x · z`). For `N(γ) = p`,
  `wv p γ` is a column spanning it (`wv_spec`; `coords_zero_of_diag`: the diagonal of `g`
  detects `p ∣ γ`).
* **Uniqueness** (`exists_unit_of_par`): two quaternions of norm `p` with the same line differ by
  one of the eight units on the right, since the diagonal of `γ̄δ` is `(γeᵢγ̄)·(δeᵢδ̄) ≡ 0`, so
  `p ∣ γ̄δ`.
* **Existence** (`exists_of_isotropic`): every isotropic line is the line of a quaternion of
  norm `p`. Start at the pure quaternion `v` (balanced residues, `N(v) = mp`, `m < p`), whose
  image `x ↦ 2(v·x)v − |v|²x` is the line of `v`, and run the descent of Euler and Lagrange
  (`descent`): `α ↦ αβ̄/m` with `β ≡ α mod m` balanced, or `α ↦ α(1 + u)/2` for even `m`
  (`exists_half`). Right multiplication keeps the line.
* **Eight per line** (`card_filter_par`) and the **double count** (`card_filter_mul`): the
  quaternions of norm `p` with a property of their line number `8/(p − 1)` times the nonzero
  isotropic vectors with that property.
* **Counting on the conic** with Tau Ceti's point counts on quadrics: `p²` isotropic vectors in
  `𝔽_p³` (`card_isotropic`), so `r₄(p) = 8(p + 1)` (`card_lipschitz_prime`, Jacobi's count for
  a prime); `p + (−|y|²/p)(p − 1)` in a nondegenerate plane `y^⊥` (`card_isotropic_perp`); one
  line in a tangent plane (`par_of_isotropic`).
* **The three cases** (`card_fibre_eq`, `G`): `y ∈ γℤ³γ̄` iff `p² ∣ γ̄yγ`. If `p ∤ y`, this says
  `y` lies on the line of `γ` (`dvdAll_iff_of_not_dvd`, lifting from `p` to `p²` with
  `|y|² ≡ 0 mod p²`): `8` pairs. If `y = py'` with `p ∤ y'`, it says the line is orthogonal to
  `y'` (`dvdAll_iff_of_smul`): `8(1 + (−n/p))` pairs. If `p² ∣ y`, every `γ`: `8(p + 1)`.
* `hurwitzRecAt_prime`: **Hurwitz's recursion for every odd prime** and every `n`.

Classical: Hurwitz (1896, 1919) for the arithmetic of the quaternion orders; Venkov (1929) and
Pall (1940) for the neighbour counts and `r₃`; Euler and Lagrange (1770) for the descent; Jacobi
(1829) for `r₄`. The point counts on quadrics are Tau Ceti's
(`TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one`,
`Matrix.IsSymm.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two`). No novelty is claimed.
-/

@[expose] public section

open Finset

namespace TauTrack.HurwitzQuaternions.PallCount

open QuaternionNeighbours GalerkinEnergy LatticeShells

/-! ### Quaternion arithmetic on `Quat = ℤ⁴` -/

/-- The Hamilton product. -/
def qmul (α β : Quat) : Quat :=
  (α.1 * β.1 - α.2.1 * β.2.1 - α.2.2.1 * β.2.2.1 - α.2.2.2 * β.2.2.2,
   α.1 * β.2.1 + α.2.1 * β.1 + α.2.2.1 * β.2.2.2 - α.2.2.2 * β.2.2.1,
   α.1 * β.2.2.1 - α.2.1 * β.2.2.2 + α.2.2.1 * β.1 + α.2.2.2 * β.2.1,
   α.1 * β.2.2.2 + α.2.1 * β.2.2.1 - α.2.2.1 * β.2.1 + α.2.2.2 * β.1)

/-- The conjugate `ᾱ`. -/
def qconj (α : Quat) : Quat := (α.1, -α.2.1, -α.2.2.1, -α.2.2.2)

/-- `c α`. -/
def qsmul (c : ℤ) (α : Quat) : Quat := (c * α.1, c * α.2.1, c * α.2.2.1, c * α.2.2.2)

theorem qnorm_qmul (α β : Quat) : qnorm (qmul α β) = qnorm α * qnorm β := by
  obtain ⟨a, b, c, d⟩ := α; obtain ⟨e, f, g, h⟩ := β
  simp only [qnorm, qmul]; ring

theorem qnorm_qsmul (c : ℤ) (α : Quat) : qnorm (qsmul c α) = c ^ 2 * qnorm α := by
  obtain ⟨a, b, c, d⟩ := α
  simp only [qnorm, qsmul]; ring

theorem qnorm_qconj (α : Quat) : qnorm (qconj α) = qnorm α := by
  obtain ⟨a, b, c, d⟩ := α
  simp only [qnorm, qconj]; ring

theorem qmul_assoc (α β δ : Quat) : qmul α (qmul β δ) = qmul (qmul α β) δ := by
  obtain ⟨a, b, c, d⟩ := α; obtain ⟨e, f, g, h⟩ := β; obtain ⟨i, j, k, l⟩ := δ
  simp only [qmul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qmul_qconj_self (α : Quat) : qmul α (qconj α) = (qnorm α, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := α
  simp only [qmul, qconj, qnorm, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qconj_qmul_self (α : Quat) : qmul (qconj α) α = (qnorm α, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := α
  simp only [qmul, qconj, qnorm, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qmul_scalar (c : ℤ) (β : Quat) : qmul (c, 0, 0, 0) β = qsmul c β := by
  obtain ⟨e, f, g, h⟩ := β
  simp only [qmul, qsmul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qmul_qsmul (c : ℤ) (α β : Quat) : qmul α (qsmul c β) = qsmul c (qmul α β) := by
  obtain ⟨a, b, c', d⟩ := α; obtain ⟨e, f, g, h⟩ := β
  simp only [qmul, qsmul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem qsmul_injective {c : ℤ} (hc : c ≠ 0) {α β : Quat} (h : qsmul c α = qsmul c β) :
    α = β := by
  obtain ⟨a, b, c', d⟩ := α; obtain ⟨e, f, g, h'⟩ := β
  simp only [qsmul, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hc h.1, mul_left_cancel₀ hc h.2.1, mul_left_cancel₀ hc h.2.2.1,
    mul_left_cancel₀ hc h.2.2.2⟩

theorem qmul_left_cancel {γ : Quat} (hγ : qnorm γ ≠ 0) {u u' : Quat}
    (h : qmul γ u = qmul γ u') : u = u' := by
  have := congrArg (qmul (qconj γ)) h
  rw [qmul_assoc, qmul_assoc, qconj_qmul_self, qmul_scalar, qmul_scalar] at this
  exact qsmul_injective hγ this

/-- A Lipschitz quaternion lies in `lipschitz m` exactly when its norm is `m`. -/
theorem mem_lipschitz_iff {m : ℕ} {γ : Quat} : γ ∈ lipschitz m ↔ qnorm γ = m := by
  refine ⟨qnorm_of_mem, fun h => ?_⟩
  obtain ⟨a, b, c, d⟩ := γ
  simp only [qnorm] at h
  have hb : ∀ t : ℤ, t ^ 2 ≤ m → t ∈ Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m) := by
    intro t ht
    rw [← Int.natAbs_sq] at ht
    have h1 : t.natAbs ^ 2 ≤ m := by exact_mod_cast ht
    have h2 : t.natAbs ≤ Nat.sqrt m := Nat.le_sqrt'.mpr h1
    rw [mem_Icc]
    constructor <;> omega
  refine mem_filter.mpr ⟨?_, h⟩
  simp only [mem_product]
  refine ⟨hb a ?_, hb b ?_, hb c ?_, hb d ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b,
    sq_nonneg c, sq_nonneg d]

/-! ### The action on `ℤ³` -/

/-- The coordinate vector `eᵢ`. -/
def ev : Fin 3 → Wave := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The dot product in three variables. -/
def dot3 {R : Type*} [CommRing R] (u w : Fin 3 → R) : R := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- The cross product, written out. -/
def crs (x z : Wave) : Wave :=
  ![x 1 * z 2 - x 2 * z 1, x 2 * z 0 - x 0 * z 2, x 0 * z 1 - x 1 * z 0]

theorem qact_qmul (α β : Quat) (x : Wave) : qact (qmul α β) x = qact α (qact β x) := by
  obtain ⟨a, b, c, d⟩ := α; obtain ⟨e, f, g, h⟩ := β
  funext i
  fin_cases i <;> simp only [qact, qmul, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

theorem qact_qsmul (c : ℤ) (α : Quat) (x : Wave) : qact (qsmul c α) x = c ^ 2 • qact α x := by
  obtain ⟨a, b, c', d⟩ := α
  funext i
  fin_cases i <;> simp only [qact, qsmul, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;> ring

theorem qact_smul (γ : Quat) (c : ℤ) (x : Wave) : qact γ (c • x) = c • qact γ x := by
  funext i
  fin_cases i <;> simp only [qact, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;> ring

/-- `γ̄ (γ x γ̄) γ = N(γ)² x`. -/
theorem qact_qconj_qact (γ : Quat) (x : Wave) : qact (qconj γ) (qact γ x) = qnorm γ ^ 2 • x := by
  obtain ⟨a, b, c, d⟩ := γ
  funext i
  fin_cases i <;> simp only [qact, qconj, qnorm, qx, qy, qz, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;> ring

/-- `γ (γ̄ y γ) γ̄ = N(γ)² y`. -/
theorem qact_qact_qconj (γ : Quat) (y : Wave) : qact γ (qact (qconj γ) y) = qnorm γ ^ 2 • y := by
  obtain ⟨a, b, c, d⟩ := γ
  funext i
  fin_cases i <;> simp only [qact, qconj, qnorm, qx, qy, qz, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **The transpose**: the matrix of `γ̄` is the transpose of the matrix of `γ`,
`(γ̄yγ)ᵢ = (γeᵢγ̄) · y`. -/
theorem qact_qconj_apply (γ : Quat) (y : Wave) (i : Fin 3) :
    qact (qconj γ) y i = dot3 (qact γ (ev i)) y := by
  obtain ⟨a, b, c, d⟩ := γ
  fin_cases i <;> simp only [qact, qconj, qx, qy, qz, dot3, ev, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem dot3_smul_smul {R : Type*} [CommRing R] (s t : R) (u w : Fin 3 → R) :
    dot3 (s • u) (t • w) = s * t * dot3 u w := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_smul_left {R : Type*} [CommRing R] (s : R) (u w : Fin 3 → R) :
    dot3 (s • u) w = s * dot3 u w := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_ev (i : Fin 3) : dot3 (ev i) (ev i) = 1 := by
  fin_cases i <;> rfl

theorem dot3_qact (γ : Quat) (x z : Wave) :
    dot3 (qact γ x) (qact γ z) = qnorm γ ^ 2 * dot3 x z := by
  simp only [dot3, qact_zero, qact_one, qact_two]
  linear_combination dot_qact γ x z

/-- **`gx × gz = N(γ) g(x × z)`**, the three components. -/
theorem cross_qact (γ : Quat) (x z : Wave) :
    qy γ x * qz γ z - qz γ x * qy γ z = qnorm γ * qx γ (crs x z) ∧
      qz γ x * qx γ z - qx γ x * qz γ z = qnorm γ * qy γ (crs x z) ∧
        qx γ x * qy γ z - qy γ x * qx γ z = qnorm γ * qz γ (crs x z) := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [qx, qy, qz, qnorm, crs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **A pure quaternion** `w` acts by `x ↦ 2(w·x)w − |w|²x`. -/
theorem qact_pure (w : Wave) (x : Wave) :
    qact (0, w 0, w 1, w 2) x = (2 * dot3 w x) • w - dot3 w w • x := by
  funext i
  fin_cases i <;> simp [qact, qx, qy, qz, dot3] <;> ring

/-! ### Lines modulo `p` -/

section Field

variable {K : Type*} [Field K]

/-- `u` and `w` are parallel: all `2 × 2` minors of `(u | w)` vanish. -/
def Par (u w : Fin 3 → K) : Prop := ∀ i j, u i * w j = u j * w i

instance [DecidableEq K] (u w : Fin 3 → K) : Decidable (Par u w) :=
  inferInstanceAs (Decidable (∀ i j, u i * w j = u j * w i))

theorem par_symm {u w : Fin 3 → K} (h : Par u w) : Par w u := fun i j => by
  rw [mul_comm, h j i, mul_comm]

theorem par_smul (c : K) (w : Fin 3 → K) : Par (c • w) w := fun i j => by
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem par_of_smul {c : K} (hc : c ≠ 0) {u w : Fin 3 → K} (h : Par (c • u) w) : Par u w :=
  fun i j => by
    have := h i j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at this
    exact mul_left_cancel₀ hc this

theorem exists_eq_smul_of_par {u w : Fin 3 → K} (hw : w ≠ 0) (h : Par u w) :
    ∃ c : K, u = c • w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! H
    exact hw (funext H)
  refine ⟨u i / w i, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [h j i]

theorem par_trans {a b c : Fin 3 → K} (hb : b ≠ 0) (h1 : Par a b) (h2 : Par b c) : Par a c := by
  obtain ⟨s, rfl⟩ := exists_eq_smul_of_par hb h1
  intro i j
  have := h2 i j
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination s * this

theorem par_of_par_left {a b c : Fin 3 → K} (hc : c ≠ 0) (h1 : Par a c) (h2 : Par b c) :
    Par a b := by
  obtain ⟨s, rfl⟩ := exists_eq_smul_of_par hc h1
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_par hc h2
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Vanishing of the three components of `u × v` gives `Par u v`. -/
theorem par_of_minors {u v : Fin 3 → K} (h0 : u 1 * v 2 - u 2 * v 1 = 0)
    (h1 : u 2 * v 0 - u 0 * v 2 = 0) (h2 : u 0 * v 1 - u 1 * v 0 = 0) : Par u v := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
      | linear_combination h0
      | linear_combination -h0
      | linear_combination h1
      | linear_combination -h1
      | linear_combination h2
      | linear_combination -h2

/-- **Two orthogonal isotropic vectors are parallel** for `x² + y² + z²`: `c = w × y` is parallel to
`w` and to `y`, so `c = st (c × c) = 0`. -/
theorem par_of_isotropic {w y : Fin 3 → K} (hww : dot3 w w = 0) (hyy : dot3 y y = 0)
    (hwy : dot3 w y = 0) : Par w y := by
  simp only [dot3] at hww hyy hwy
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → K,
      c = ![w 1 * y 2 - w 2 * y 1, w 2 * y 0 - w 0 * y 2, w 0 * y 1 - w 1 * y 0] := ⟨_, rfl⟩
  have e0 : c 0 = w 1 * y 2 - w 2 * y 1 := by rw [hc]; rfl
  have e1 : c 1 = w 2 * y 0 - w 0 * y 2 := by rw [hc]; rfl
  have e2 : c 2 = w 0 * y 1 - w 1 * y 0 := by rw [hc]; rfl
  suffices h : c = 0 by
    have h0 : w 1 * y 2 - w 2 * y 1 = 0 := by rw [← e0, h]; rfl
    have h1 : w 2 * y 0 - w 0 * y 2 = 0 := by rw [← e1, h]; rfl
    have h2 : w 0 * y 1 - w 1 * y 0 = 0 := by rw [← e2, h]; rfl
    exact par_of_minors h0 h1 h2
  by_contra hc0
  have hyc : Par y c := par_of_minors (by rw [e1, e2]; linear_combination w 0 * hyy - y 0 * hwy)
    (by rw [e0, e2]; linear_combination w 1 * hyy - y 1 * hwy)
    (by rw [e0, e1]; linear_combination w 2 * hyy - y 2 * hwy)
  have hwc : Par w c := par_of_minors (by rw [e1, e2]; linear_combination w 0 * hwy - y 0 * hww)
    (by rw [e0, e2]; linear_combination w 1 * hwy - y 1 * hww)
    (by rw [e0, e1]; linear_combination w 2 * hwy - y 2 * hww)
  obtain ⟨s, hs⟩ := exists_eq_smul_of_par hc0 hyc
  obtain ⟨t, ht⟩ := exists_eq_smul_of_par hc0 hwc
  have hyi : ∀ i, y i = s * c i := fun i => by rw [hs]; rfl
  have hwi : ∀ i, w i = t * c i := fun i => by rw [ht]; rfl
  apply hc0
  funext i
  fin_cases i
  · show c 0 = 0
    rw [e0, hwi 1, hyi 2, hwi 2, hyi 1]; ring
  · show c 1 = 0
    rw [e1, hwi 2, hyi 0, hwi 0, hyi 2]; ring
  · show c 2 = 0
    rw [e2, hwi 0, hyi 1, hwi 1, hyi 0]; ring

end Field


/-! ### Reduction modulo `p` -/

section ModP

variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction of `x ∈ ℤ³` modulo `p`. -/
def red (p : ℕ) (x : Wave) : Fin 3 → ZMod p := fun i => (x i : ZMod p)

theorem red_dot3 (x y : Wave) : ((dot3 x y : ℤ) : ZMod p) = dot3 (red p x) (red p y) := by
  simp [dot3, red]

theorem red_smul (c : ℤ) (x : Wave) : red p (c • x) = (c : ZMod p) • red p x := by
  funext i; simp [red]

theorem red_eq_zero_iff (x : Wave) : red p x = 0 ↔ DvdAll p x := by
  constructor
  · intro h i
    have := congrFun h i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  · intro h
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

/-- **The image of `x ↦ γxγ̄` is a line mod `p`** when `p ∣ N(γ)`: `gx × gz = N(γ) g(x × z)`. -/
theorem par_qact {γ : Quat} (hN : ((qnorm γ : ℤ) : ZMod p) = 0) (x z : Wave) :
    Par (red p (qact γ x)) (red p (qact γ z)) := by
  obtain ⟨h0, h1, h2⟩ := cross_qact γ x z
  have c0 := congrArg (Int.cast : ℤ → ZMod p) h0
  have c1 := congrArg (Int.cast : ℤ → ZMod p) h1
  have c2 := congrArg (Int.cast : ℤ → ZMod p) h2
  push_cast at c0 c1 c2
  rw [hN, zero_mul] at c0 c1 c2
  exact par_of_minors (by simpa [red] using c0) (by simpa [red] using c1) (by simpa [red] using c2)

/-- **The image line is isotropic**: `gx · gz = N(γ)² x · z ≡ 0`. -/
theorem dot3_red_qact {γ : Quat} (hN : ((qnorm γ : ℤ) : ZMod p) = 0) (x z : Wave) :
    dot3 (red p (qact γ x)) (red p (qact γ z)) = 0 := by
  rw [← red_dot3, dot3_qact]; push_cast; rw [hN]; ring

/-- If `p ∣ N(μ)` and `p` divides the three diagonal entries of `x ↦ μxμ̄`, then `p ∣ μ`. -/
theorem coords_zero_of_diag (hp2 : p ≠ 2) {μ : Quat} (hN : ((qnorm μ : ℤ) : ZMod p) = 0)
    (h0 : ((qact μ (ev 0) 0 : ℤ) : ZMod p) = 0) (h1 : ((qact μ (ev 1) 1 : ℤ) : ZMod p) = 0)
    (h2 : ((qact μ (ev 2) 2 : ℤ) : ZMod p) = 0) :
    (μ.1 : ZMod p) = 0 ∧ (μ.2.1 : ZMod p) = 0 ∧ (μ.2.2.1 : ZMod p) = 0 ∧
      (μ.2.2.2 : ZMod p) = 0 := by
  obtain ⟨a, b, c, d⟩ := μ
  simp only [qnorm, qact, qx, qy, qz, ev, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hN h0 h1 h2
  push_cast at hN h0 h1 h2
  have h2' := two_ne_zero_zmod (p := p) hp2
  have sq0 : ∀ t : ZMod p, 2 * t ^ 2 = 0 → t = 0 := fun t ht =>
    pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp ht).resolve_left h2')
  have h4 : 2 * (2 * (a : ZMod p) ^ 2) = 0 := by linear_combination hN + h0 + h1 + h2
  have ha : (a : ZMod p) = 0 := sq0 _ ((mul_eq_zero.mp h4).resolve_left h2')
  refine ⟨ha, sq0 _ ?_, sq0 _ ?_, sq0 _ ?_⟩
  · linear_combination hN + h0 - 2 * (a : ZMod p) * ha
  · linear_combination hN + h1 - 2 * (a : ZMod p) * ha
  · linear_combination hN + h2 - 2 * (a : ZMod p) * ha

/-- A Lipschitz quaternion of norm `p` is not divisible by `p`. -/
theorem coords_ne_zero {γ : Quat} (hγ : qnorm γ = p) :
    ¬((γ.1 : ZMod p) = 0 ∧ (γ.2.1 : ZMod p) = 0 ∧ (γ.2.2.1 : ZMod p) = 0 ∧
      (γ.2.2.2 : ZMod p) = 0) := by
  rintro ⟨h0, h1, h2, h3⟩
  obtain ⟨a, b, c, d⟩ := γ
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 h1 h2 h3
  obtain ⟨a', rfl⟩ := h0; obtain ⟨b', rfl⟩ := h1; obtain ⟨c', rfl⟩ := h2; obtain ⟨d', rfl⟩ := h3
  simp only [qnorm] at hγ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : (p : ℤ) * (p * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)) = p * 1 := by
    linear_combination hγ
  have e' := mul_left_cancel₀ hp0 e
  have h1 : (p : ℤ) ∣ 1 := ⟨_, e'.symm⟩
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact hp.out.one_lt.ne' (by exact_mod_cast this)

/-- **The line of `γ`**: a column of `x ↦ γxγ̄`, the first whose diagonal entry is a unit
mod `p`. -/
def wv (p : ℕ) (γ : Quat) : Wave :=
  if ((qact γ (ev 0) 0 : ℤ) : ZMod p) ≠ 0 then qact γ (ev 0)
  else if ((qact γ (ev 1) 1 : ℤ) : ZMod p) ≠ 0 then qact γ (ev 1) else qact γ (ev 2)

theorem qnorm_zmod {γ : Quat} (hγ : qnorm γ = p) : ((qnorm γ : ℤ) : ZMod p) = 0 := by
  rw [hγ]; simp

theorem wv_spec (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) :
    (∃ i, wv p γ = qact γ (ev i)) ∧ red p (wv p γ) ≠ 0 := by
  unfold wv
  split_ifs with h0 h1
  · exact ⟨⟨0, rfl⟩, fun h => h0 (congrFun h 0)⟩
  · exact ⟨⟨1, rfl⟩, fun h => h1 (congrFun h 1)⟩
  · refine ⟨⟨2, rfl⟩, fun h => ?_⟩
    simp only [ne_eq, not_not] at h0 h1
    exact coords_ne_zero hγ (coords_zero_of_diag hp2 (qnorm_zmod hγ) h0 h1 (congrFun h 2))

theorem red_wv_ne_zero (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) : red p (wv p γ) ≠ 0 :=
  (wv_spec hp2 hγ).2

/-- **Every image vector lies on the line of `γ`.** -/
theorem par_wv (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) (x : Wave) :
    Par (red p (qact γ x)) (red p (wv p γ)) := by
  obtain ⟨i, hi⟩ := (wv_spec hp2 hγ).1
  rw [hi]
  exact par_qact (qnorm_zmod hγ) x (ev i)

/-- The line of `γ` is isotropic. -/
theorem dot3_wv (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) (x : Wave) :
    dot3 (red p (qact γ x)) (red p (wv p γ)) = 0 := by
  obtain ⟨i, hi⟩ := (wv_spec hp2 hγ).1
  rw [hi]
  exact dot3_red_qact (qnorm_zmod hγ) x (ev i)

/-- **Uniqueness**: two quaternions of norm `p` with the same line differ by a unit on the right,
`δ = γu` with `N(u) = 1`. The diagonal of `γ̄δ` is `(γeᵢγ̄)·(δeᵢδ̄) ≡ 0`, so `p ∣ γ̄δ`. -/
theorem exists_unit_of_par (hp2 : p ≠ 2) {γ δ : Quat} (hγ : qnorm γ = p) (hδ : qnorm δ = p)
    (h : Par (red p (wv p γ)) (red p (wv p δ))) : ∃ u ∈ lipschitz 1, δ = qmul γ u := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = qmul (qconj γ) δ := ⟨_, rfl⟩
  have hNμ : qnorm μ = p * p := by rw [hμ, qnorm_qmul, qnorm_qconj, hγ, hδ]
  have hN : ((qnorm μ : ℤ) : ZMod p) = 0 := by rw [hNμ]; simp
  have hw := red_wv_ne_zero hp2 hγ
  have hdiag : ∀ i, ((qact μ (ev i) i : ℤ) : ZMod p) = 0 := by
    intro i
    rw [hμ, qact_qmul, qact_qconj_apply, red_dot3]
    obtain ⟨s, hs⟩ := exists_eq_smul_of_par hw (par_wv hp2 hγ (ev i))
    obtain ⟨t, ht⟩ := exists_eq_smul_of_par hw
      (par_trans (red_wv_ne_zero hp2 hδ) (par_wv hp2 hδ (ev i)) (par_symm h))
    rw [hs, ht, dot3_smul_smul]
    obtain ⟨j, hj⟩ := (wv_spec hp2 hγ).1
    rw [hj, dot3_red_qact (qnorm_zmod hγ), mul_zero]
  obtain ⟨e0, e1, e2, e3⟩ := coords_zero_of_diag hp2 hN (hdiag 0) (hdiag 1) (hdiag 2)
  obtain ⟨m0, m1, m2, m3⟩ := μ
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at e0 e1 e2 e3
  obtain ⟨n0, rfl⟩ := e0; obtain ⟨n1, rfl⟩ := e1; obtain ⟨n2, rfl⟩ := e2; obtain ⟨n3, rfl⟩ := e3
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hsm : ((p : ℤ) * n0, (p : ℤ) * n1, (p : ℤ) * n2, (p : ℤ) * n3) =
      qsmul p (n0, n1, n2, n3) := rfl
  rw [hsm] at hμ hNμ
  refine ⟨(n0, n1, n2, n3), mem_lipschitz_iff.mpr ?_, ?_⟩
  · rw [qnorm_qsmul] at hNμ
    have : (p : ℤ) ^ 2 * qnorm (n0, n1, n2, n3) = p ^ 2 * 1 := by linear_combination hNμ
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 hp0) this
  · refine (qsmul_injective hp0 ?_).symm
    rw [← qmul_qsmul, hμ, qmul_assoc, qmul_qconj_self, hγ, qmul_scalar]

/-! ### Existence: the descent of Euler and Lagrange, run inside a line -/

/-- **Halving**: a quaternion of even norm is `2α'(1 + u)⁻¹`, i.e. `α(1 + u) = 2α'` for one of
`u = i, j, k`. -/
theorem exists_half (α : Quat) (h : Even (qnorm α)) :
    ∃ u α' : Quat, qnorm u = 2 ∧ qmul α u = qsmul 2 α' := by
  obtain ⟨a, b, c, d⟩ := α
  have hs : Even (a + b + c + d) := by
    have e : a + b + c + d = qnorm (a, b, c, d) -
        (a * (a - 1) + b * (b - 1) + c * (c - 1) + d * (d - 1)) := by
      simp only [qnorm]; ring
    rw [e]
    exact h.sub ((((Int.even_mul_pred_self a).add (Int.even_mul_pred_self b)).add
      (Int.even_mul_pred_self c)).add (Int.even_mul_pred_self d))
  rw [Int.even_iff] at hs
  by_cases h1 : (a - b) % 2 = 0 ∧ (c - d) % 2 = 0
  · refine ⟨(1, 1, 0, 0), ((a - b) / 2, (a + b) / 2, (c + d) / 2, (d - c) / 2),
      by simp [qnorm], ?_⟩
    simp only [qmul, qsmul, Prod.mk.injEq, mul_one, mul_zero, sub_zero, add_zero, zero_add]
    refine ⟨by omega, by omega, by omega, by omega⟩
  by_cases h2 : (a - c) % 2 = 0 ∧ (b - d) % 2 = 0
  · refine ⟨(1, 0, 1, 0), ((a - c) / 2, (b - d) / 2, (a + c) / 2, (b + d) / 2),
      by simp [qnorm], ?_⟩
    simp only [qmul, qsmul, Prod.mk.injEq, mul_one, mul_zero, sub_zero, add_zero, zero_add]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨(1, 0, 0, 1), ((a - d) / 2, (b + c) / 2, (c - b) / 2, (a + d) / 2),
      by simp [qnorm], ?_⟩
    simp only [qmul, qsmul, Prod.mk.injEq, mul_one, mul_zero, sub_zero, add_zero, zero_add]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- `0 < m < p` is a unit mod `p`. -/
theorem natCast_ne_zero_of_lt {m : ℕ} (hm0 : 0 < m) (hmp : m < p) : ((m : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)

/-- **The descent.** If `N(α) = mp` with `0 < m < p` and the image of `x ↦ αxᾱ` lies on the line
`v` mod `p`, there is a quaternion of norm `p` with the same property. -/
theorem descent (hp2 : p ≠ 2) (v : Fin 3 → ZMod p) (m : ℕ) :
    0 < m → m < p → ∀ α : Quat, qnorm α = m * p → (∀ x, Par (red p (qact α x)) v) →
      ∃ γ : Quat, qnorm γ = p ∧ ∀ x, Par (red p (qact γ x)) v := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm0 hmp α hα hpar
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨α, by rw [hα]; push_cast; ring, hpar⟩
  rcases Nat.even_or_odd m with hev | ⟨k, hk⟩
  · -- `m` even: halve.
    obtain ⟨u, α', hu, hαu⟩ := exists_half α (by
      rw [hα]; exact ((Int.even_natCast m).mpr hev).mul_right _)
    obtain ⟨k, rfl⟩ := hev
    have hα' : qnorm α' = (k : ℕ) * p := by
      have := congrArg qnorm hαu
      rw [qnorm_qmul, qnorm_qsmul, hα, hu] at this
      push_cast at this
      linarith
    refine ih k (by omega) (by omega) (by omega) α' hα' fun x => ?_
    have h := hpar (qact u x)
    rw [← qact_qmul, hαu, qact_qsmul, red_smul] at h
    have h4 : (((2 : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_pow]; exact pow_ne_zero 2 (by exact_mod_cast two_ne_zero_zmod hp2)
    exact par_of_smul h4 h
  · -- `m = 2k + 1` odd: Euler's step `α' = α β̄ / m` with `β ≡ α` the balanced residues.
    obtain ⟨a, b, c, d⟩ := α
    have hb : ∀ t : ℤ, (t.bmod m) ^ 2 ≤ (k : ℤ) ^ 2 ∧ ∃ κ, t = t.bmod m + m * κ := fun t => by
      have h1 := Int.le_bmod (x := t) hm0
      have h2 := Int.bmod_le (x := t) hm0
      have hmod : Int.ModEq m (t.bmod m) t := Int.bmod_emod
      obtain ⟨κ, hκ⟩ := hmod.dvd
      refine ⟨?_, κ, by linarith⟩
      have : -(k : ℤ) ≤ t.bmod m ∧ t.bmod m ≤ k := by subst hk; push_cast at h1 h2 ⊢; omega
      nlinarith
    obtain ⟨B0, κ0, h0⟩ := hb a
    obtain ⟨B1, κ1, h1⟩ := hb b
    obtain ⟨B2, κ2, h2⟩ := hb c
    obtain ⟨B3, κ3, h3⟩ := hb d
    generalize a.bmod m = β0 at B0 h0
    generalize b.bmod m = β1 at B1 h1
    generalize c.bmod m = β2 at B2 h2
    generalize d.bmod m = β3 at B3 h3
    subst h0 h1 h2 h3
    set r : ℤ := p - 2 * (β0 * κ0 + β1 * κ1 + β2 * κ2 + β3 * κ3) -
      m * (κ0 ^ 2 + κ1 ^ 2 + κ2 ^ 2 + κ3 ^ 2) with hr
    have hβr : qnorm (β0, β1, β2, β3) = m * r := by
      simp only [qnorm] at hα ⊢; rw [hr]; linear_combination hα
    set κβ := qmul (κ0, κ1, κ2, κ3) (qconj (β0, β1, β2, β3)) with hκβ
    set α' : Quat := (r + κβ.1, κβ.2.1, κβ.2.2.1, κβ.2.2.2) with hα'
    have hαβ : qmul (β0 + m * κ0, β1 + m * κ1, β2 + m * κ2, β3 + m * κ3)
        (qconj (β0, β1, β2, β3)) = qsmul m α' := by
      simp only [hα', hκβ, qmul, qconj, qsmul, Prod.mk.injEq]
      simp only [qnorm] at hβr
      refine ⟨by linear_combination hβr, by ring, by ring, by ring⟩
    have hm0' : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hNα' : qnorm α' = r * p := by
      have := congrArg qnorm hαβ
      rw [qnorm_qmul, qnorm_qconj, qnorm_qsmul, hα, hβr] at this
      refine mul_left_cancel₀ (pow_ne_zero 2 hm0') ?_
      linear_combination -this
    have hβ0 : 0 ≤ qnorm (β0, β1, β2, β3) := by simp only [qnorm]; positivity
    have hβle : qnorm (β0, β1, β2, β3) ≤ 4 * k ^ 2 := by simp only [qnorm]; linarith
    have hr0 : 0 ≤ r := by
      by_contra h; push Not at h
      nlinarith [show (0 : ℤ) < m by exact_mod_cast hm0]
    have hrm : r < m := by
      by_contra h; push Not at h
      have hm : (m : ℤ) = 2 * k + 1 := by exact_mod_cast hk
      nlinarith
    have hr1 : r ≠ 0 := by
      intro hr0'
      rw [hr0', mul_zero] at hβr
      simp only [qnorm] at hβr
      have e0 : β0 = 0 := by nlinarith [sq_nonneg β0, sq_nonneg β1, sq_nonneg β2, sq_nonneg β3]
      have e1 : β1 = 0 := by nlinarith [sq_nonneg β0, sq_nonneg β1, sq_nonneg β2, sq_nonneg β3]
      have e2 : β2 = 0 := by nlinarith [sq_nonneg β0, sq_nonneg β1, sq_nonneg β2, sq_nonneg β3]
      have e3 : β3 = 0 := by nlinarith [sq_nonneg β0, sq_nonneg β1, sq_nonneg β2, sq_nonneg β3]
      subst e0 e1 e2 e3
      simp only [qnorm, zero_add] at hα
      have e : (m : ℤ) * (m * (κ0 ^ 2 + κ1 ^ 2 + κ2 ^ 2 + κ3 ^ 2)) = m * p := by
        linear_combination hα
      have hdvd : (m : ℤ) ∣ p := ⟨_, (mul_left_cancel₀ hm0' e).symm⟩
      rcases (Nat.prime_def.mp hp.out).2 m (by exact_mod_cast hdvd) with h | h <;> omega
    refine ih r.toNat (by omega) (by omega) (by omega) α' (by rw [hNα', Int.toNat_of_nonneg hr0])
      fun x => ?_
    have h := hpar (qact (qconj (β0, β1, β2, β3)) x)
    rw [← qact_qmul, hαβ, qact_qsmul, red_smul] at h
    have hm2 : (((m : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_pow]; exact pow_ne_zero 2 (natCast_ne_zero_of_lt hm0 hmp)
    exact par_of_smul hm2 h

/-- **Existence**: every isotropic line mod `p` is the line of a quaternion of norm `p`. Start the
descent at the pure quaternion of the balanced residues of `v`. -/
theorem exists_of_isotropic (hp2 : p ≠ 2) (v : Wave) (hv : red p v ≠ 0)
    (hvv : dot3 (red p v) (red p v) = 0) :
    ∃ γ : Quat, qnorm γ = p ∧ ∀ x, Par (red p (qact γ x)) (red p v) := by
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
  have hp0 : 0 < p := hp.out.pos
  set w : Wave := fun i => (v i).bmod p with hw
  have hwv : red p w = red p v := funext fun i =>
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr Int.bmod_emod
  have hwb : ∀ i, (w i) ^ 2 ≤ (k : ℤ) ^ 2 := fun i => by
    have h1 := Int.le_bmod (x := v i) hp0
    have h2 := Int.bmod_le (x := v i) hp0
    have : -(k : ℤ) ≤ w i ∧ w i ≤ k := by
      simp only [hw]; subst hk; push_cast at h1 h2 ⊢; omega
    nlinarith
  set α₀ : Quat := (0, w 0, w 1, w 2) with hα₀
  have hN : qnorm α₀ = dot3 w w := by simp only [hα₀, qnorm, dot3]; ring
  have hdvd : (p : ℤ) ∣ qnorm α₀ := by
    rw [hN, ← ZMod.intCast_zmod_eq_zero_iff_dvd, red_dot3, hwv, hvv]
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < qnorm α₀ := by
    rw [hN]
    by_contra h; push Not at h
    apply hv
    rw [← hwv]
    funext i
    have : w i = 0 := by
      simp only [dot3] at h
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    simp [red, this]
  have hq0 : 0 < q := by
    have : (0 : ℤ) < p * q := hq ▸ hpos
    exact pos_of_mul_pos_right this (by positivity)
  have hqp : q < p := by
    have hle : qnorm α₀ ≤ 3 * k ^ 2 := by
      rw [hN]; simp only [dot3]; nlinarith [hwb 0, hwb 1, hwb 2]
    have hpk : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    nlinarith
  refine descent hp2 (red p v) q.toNat (by omega) (by omega) α₀
    (by rw [hq, Int.toNat_of_nonneg hq0.le]; ring) fun x => ?_
  rw [hα₀, qact_pure, ← hwv]
  have : red p ((2 * dot3 w x) • w - dot3 w w • x) =
      ((2 * dot3 w x : ℤ) : ZMod p) • red p w := by
    funext i
    have h0 : ((dot3 w w : ℤ) : ZMod p) = 0 := by rw [red_dot3, hwv, hvv]
    simp only [red, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [h0]; ring
  rw [this]
  exact par_smul _ _

/-! ### The quaternions of norm `p` on a line: exactly eight -/

theorem card_lipschitz_one : (lipschitz 1).card = 8 := by decide +kernel

/-- **Eight quaternions on each isotropic line**: the quaternions of norm `p` whose line is the
isotropic line `w` are `γ₀u`, `u ∈ {±1, ±i, ±j, ±k}`. -/
theorem card_filter_par (hp2 : p ≠ 2) {w : Fin 3 → ZMod p} (hw : w ≠ 0) (hww : dot3 w w = 0) :
    ((lipschitz p).filter fun γ => Par (red p (wv p γ)) w).card = 8 := by
  set v : Wave := fun i => ((w i).val : ℤ) with hv
  have hvw : red p v = w := funext fun i => by simp [red, hv]
  obtain ⟨γ₀, hγ₀, hpar₀⟩ := exists_of_isotropic hp2 v (hvw ▸ hw) (hvw ▸ hww)
  rw [hvw] at hpar₀
  have hw₀ : Par (red p (wv p γ₀)) w := by
    obtain ⟨i, hi⟩ := (wv_spec hp2 hγ₀).1; rw [hi]; exact hpar₀ _
  have hp0 : qnorm γ₀ ≠ 0 := by rw [hγ₀]; exact_mod_cast hp.out.ne_zero
  have key : (lipschitz p).filter (fun γ => Par (red p (wv p γ)) w) =
      (lipschitz 1).image (qmul γ₀) := by
    ext γ
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hγ, hpar⟩
      obtain ⟨u, hu, rfl⟩ := exists_unit_of_par hp2 hγ₀ (qnorm_of_mem hγ)
        (par_of_par_left hw hw₀ hpar)
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hN : qnorm (qmul γ₀ u) = p := by rw [qnorm_qmul, hγ₀, qnorm_of_mem hu]; ring
      refine ⟨mem_lipschitz_iff.mpr hN, ?_⟩
      obtain ⟨i, hi⟩ := (wv_spec hp2 hN).1
      rw [hi, qact_qmul]
      exact par_trans (red_wv_ne_zero hp2 hγ₀) (par_wv hp2 hγ₀ _) hw₀
  rw [key, card_image_of_injective _ (fun u u' h => qmul_left_cancel hp0 h), card_lipschitz_one]

/-- The line of `γ` is isotropic. -/
theorem dot3_wv_self (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) :
    dot3 (red p (wv p γ)) (red p (wv p γ)) = 0 := by
  obtain ⟨i, hi⟩ := (wv_spec hp2 hγ).1
  rw [hi]; exact dot3_red_qact (qnorm_zmod hγ) _ _

/-- **Double counting.** For a property `P` of lines, `#{γ : P(line γ)}·(p − 1)` is eight times the
number of nonzero isotropic vectors with `P`. -/
theorem card_filter_mul (hp2 : p ≠ 2) (P : (Fin 3 → ZMod p) → Prop) [DecidablePred P]
    (hP : ∀ c : ZMod p, c ≠ 0 → ∀ w, P (c • w) ↔ P w) :
    ((lipschitz p).filter fun γ => P (red p (wv p γ))).card * (p - 1) =
      8 * (univ.filter fun w : Fin 3 → ZMod p => w ≠ 0 ∧ dot3 w w = 0 ∧ P w).card := by
  set A := (lipschitz p).filter fun γ => P (red p (wv p γ))
  set U := (univ : Finset (ZMod p)).filter (· ≠ 0)
  set T := univ.filter fun w : Fin 3 → ZMod p => w ≠ 0 ∧ dot3 w w = 0 ∧ P w
  have hU : U.card = p - 1 := by
    have : U = univ.erase 0 := by ext; simp [U]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hmaps : ∀ z ∈ A ×ˢ U, z.2 • red p (wv p z.1) ∈ T := by
    intro z hz
    obtain ⟨hA, hU'⟩ := mem_product.mp hz
    obtain ⟨hγ, hPγ⟩ := mem_filter.mp hA
    have hc : z.2 ≠ 0 := (mem_filter.mp hU').2
    have hγ' := qnorm_of_mem hγ
    refine mem_filter.mpr ⟨mem_univ _, smul_ne_zero hc (red_wv_ne_zero hp2 hγ'), ?_,
      (hP _ hc _).mpr hPγ⟩
    rw [dot3_smul_smul, dot3_wv_self hp2 hγ', mul_zero]
  rw [← hU, ← card_product, card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨-, hw0, hww, hPw⟩ := mem_filter.mp hw
  rw [← card_filter_par hp2 hw0 hww]
  refine card_bij (fun z _ => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_) (fun γ hγ => ?_)
  · obtain ⟨hz1, rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp hz1).1).1,
      par_symm (par_smul _ _)⟩
  · obtain ⟨hz1, hzw⟩ := mem_filter.mp hz
    obtain ⟨-, hzw'⟩ := mem_filter.mp hz'
    have h1 : z.1 = z'.1 := h
    have hγ := qnorm_of_mem (mem_filter.mp (mem_product.mp hz1).1).1
    rw [h1] at hzw
    have h2 : z.2 = z'.2 := smul_left_injective (ZMod p) (red_wv_ne_zero hp2 (h1 ▸ hγ))
      (hzw.trans hzw'.symm)
    exact Prod.ext h1 h2
  · obtain ⟨hγ, hpar⟩ := mem_filter.mp hγ
    have hγ' := qnorm_of_mem hγ
    obtain ⟨c, hc⟩ := exists_eq_smul_of_par (red_wv_ne_zero hp2 hγ') (par_symm hpar)
    have hc0 : c ≠ 0 := by rintro rfl; exact hw0 (by rw [hc, zero_smul])
    refine ⟨(γ, c), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hγ, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hc0⟩⟩, hc.symm⟩, rfl⟩
    exact (hP c hc0 _).mp (hc ▸ hPw)

/-! ### Isotropic vectors in `𝔽_p³` (Tau Ceti's point counts on quadrics) -/

theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp2

/-- **`p²` isotropic vectors** for `x² + y² + z²` in `𝔽_p³`. -/
theorem card_isotropic (hp2 : p ≠ 2) :
    (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0).card = p ^ 2 := by
  have h := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one (ringChar_ne_two hp2)
    (ι := Fin 3) (m := 1) (by simp) (w := fun _ => (1 : ZMod p)) (fun _ => one_ne_zero) 0
  simp only [mul_zero, quadraticChar_zero, zero_mul, add_zero, one_mul, ZMod.card] at h
  have e : (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0) =
      univ.filter fun x : Fin 3 → ZMod p => ∑ i, x i ^ 2 = 0 := by
    refine filter_congr fun x _ => ?_
    simp only [dot3, Fin.sum_univ_three, sq]
  rw [e]; exact_mod_cast h

/-- The isotropic vectors orthogonal to `y`, for `y₀ ≠ 0`: the plane `y^⊥` is parametrised by
`(a, b) ↦ (−(y₁a + y₂b)/y₀, a, b)`, on which `y₀²(w·w) = (a, b) A (a, b)ᵀ` with
`det A = y₀²|y|²`. -/
theorem card_isotropic_perp_of (hp2 : p ≠ 2) {y : Fin 3 → ZMod p} (hy0 : y 0 ≠ 0)
    (hyy : dot3 y y ≠ 0) :
    ((univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w y = 0).card : ℤ) =
      p + quadraticChar (ZMod p) (-dot3 y y) * (p - 1) := by
  set A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![y 0 ^ 2 + y 1 ^ 2, y 1 * y 2; y 1 * y 2, y 0 ^ 2 + y 2 ^ 2] with hAdef
  have hA : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = y 0 ^ 2 * dot3 y y := by
    rw [hAdef, Matrix.det_fin_two_of]; simp only [dot3]; ring
  have hdet0 : A.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hy0) hyy
  have h := hA.card_dotProduct_mulVec_eq_of_card_eq_two_mul_add_two (ringChar_ne_two hp2) hdet0
    (m := 0) (by simp) 0
  simp only [ZMod.card, ite_true, pow_zero, mul_one, zero_add, pow_one] at h
  have hχ : quadraticChar (ZMod p) (-1 * A.det) = quadraticChar (ZMod p) (-dot3 y y) := by
    rw [hdet, show (-1 : ZMod p) * (y 0 ^ 2 * dot3 y y) = y 0 ^ 2 * (-dot3 y y) by ring, map_mul,
      quadraticChar_sq_one' hy0, one_mul]
  have hform : ∀ x : Fin 2 → ZMod p, dotProduct x (A.mulVec x) =
      (y 0 ^ 2 + y 1 ^ 2) * x 0 ^ 2 + 2 * (y 1 * y 2) * x 0 * x 1 +
        (y 0 ^ 2 + y 2 ^ 2) * x 1 ^ 2 := fun x => by
    simp only [hAdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  have hbij : (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w y = 0).card =
      (univ.filter fun x : Fin 2 → ZMod p => dotProduct x (A.mulVec x) = 0).card := by
    refine card_nbij' (fun w => ![w 1, w 2])
      (fun x => ![-(y 1 * x 0 + y 2 * x 1) / y 0, x 0, x 1]) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
      simp only [dot3] at h1 h2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hform]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination y 0 ^ 2 * h1 + (y 1 * w 1 + y 2 * w 2 - y 0 * w 0) * h2
    · intro x hx
      have h1 := (mem_filter.mp hx).2
      rw [hform] at h1
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp
        linear_combination h1
      · simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp
        ring
    · intro w hw
      have h2 := (mem_filter.mp hw).2.2
      simp only [dot3] at h2
      funext i
      fin_cases i
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
        field_simp
        linear_combination -h2
      · rfl
      · rfl
    · intro x _
      funext i
      fin_cases i <;> rfl
  rw [hbij, h, hχ]
  push_cast
  ring

/-- Cyclic rotation of coordinates. -/
def rot (u : Fin 3 → ZMod p) : Fin 3 → ZMod p := ![u 1, u 2, u 0]

theorem dot3_rot (u w : Fin 3 → ZMod p) : dot3 (rot u) (rot w) = dot3 u w := by
  simp only [rot, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

theorem card_perp_rot (y : Fin 3 → ZMod p) :
    (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w y = 0).card =
      (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w (rot y) = 0).card := by
  refine card_nbij' rot (fun u => ![u 2, u 0, u 1]) (fun w hw => ?_) (fun w hw => ?_)
    (fun w _ => ?_) (fun w _ => ?_)
  · obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [dot3_rot, h1], by rw [dot3_rot, h2]⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [← h1]; simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [← h2]; simp only [rot, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

/-- **Isotropic vectors in a nondegenerate plane** `y^⊥`: `p + χ(−|y|²)(p − 1)`. -/
theorem card_isotropic_perp (hp2 : p ≠ 2) {y : Fin 3 → ZMod p} (hyy : dot3 y y ≠ 0) :
    ((univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w y = 0).card : ℤ) =
      p + quadraticChar (ZMod p) (-dot3 y y) * (p - 1) := by
  by_cases h0 : y 0 ≠ 0
  · exact card_isotropic_perp_of hp2 h0 hyy
  by_cases h1 : y 1 ≠ 0
  · rw [card_perp_rot, card_isotropic_perp_of hp2 (y := rot y) h1 (by rwa [dot3_rot]), dot3_rot]
  have h2 : y 2 ≠ 0 := by
    intro h2; apply hyy; simp only [not_not] at h0 h1; simp [dot3, h0, h1, h2]
  rw [card_perp_rot, card_perp_rot, card_isotropic_perp_of hp2 (y := rot (rot y)) h2
    (by rwa [dot3_rot, dot3_rot]), dot3_rot, dot3_rot]

/-! ### Pall's count -/

/-- **Jacobi's four-square count for a prime**: `r₄(p) = 8(p + 1)`, from the `p + 1` isotropic
lines and eight quaternions on each. -/
theorem card_lipschitz_prime (hp2 : p ≠ 2) : (lipschitz p).card = 8 * (p + 1) := by
  have h := card_filter_mul hp2 (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [filter_true, and_true] at h
  have e : (univ.filter fun w : Fin 3 → ZMod p => w ≠ 0 ∧ dot3 w w = 0) =
      (univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0).erase 0 := by
    ext w; simp [and_comm]
  rw [e, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by simp [dot3]⟩),
    card_isotropic hp2] at h
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := hp.out.two_le
    zify [Nat.one_le_pow 2 p (by omega), (by omega : 1 ≤ p)]; ring
  rw [this, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right hp1 h

/-- The quaternions `γ` of norm `p` with `y ∈ γℤ³γ̄`, that is `p² ∣ γ̄yγ`. -/
def G (p : ℕ) (y : Wave) : Finset Quat :=
  (lipschitz p).filter fun γ => DvdAll ((p : ℤ) ^ 2) (qact (qconj γ) y)

theorem qact_div_eq {γ : Quat} (hγ : qnorm γ = p) {y : Wave}
    (h : DvdAll ((p : ℤ) ^ 2) (qact (qconj γ) y)) :
    qact γ (fun i => qact (qconj γ) y i / (p : ℤ) ^ 2) = y := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero)
  have hx : (p : ℤ) ^ 2 • (fun i => qact (qconj γ) y i / (p : ℤ) ^ 2) = qact (qconj γ) y :=
    funext fun i => Int.mul_ediv_cancel' (h i)
  have := qact_qact_qconj γ y
  rw [← hx, qact_smul, hγ] at this
  exact smul_right_injective Wave hp0 this

/-- **The fibre is `G(y)`**: `x = γ̄yγ/p²` is determined by `γ`. -/
theorem card_fibre_eq {n : ℕ} {y : Wave} (hy : y ∈ shell (p ^ 2 * n)) :
    (fibre p n y).card = (G p y).card := by
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero)
  refine card_bij (fun z _ => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_) (fun γ hγ => ?_)
  · obtain ⟨hz1, hzy⟩ := mem_filter.mp hz
    obtain ⟨hγ, -⟩ := mem_product.mp hz1
    refine mem_filter.mpr ⟨hγ, fun i => ?_⟩
    rw [← hzy, qact_qconj_qact, qnorm_of_mem hγ, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · obtain ⟨hz1, hzy⟩ := mem_filter.mp hz
    obtain ⟨-, hzy'⟩ := mem_filter.mp hz'
    have h1 : z.1 = z'.1 := h
    have hγ := qnorm_of_mem (mem_product.mp hz1).1
    have e : qnorm z.1 ^ 2 • z.2 = qnorm z.1 ^ 2 • z'.2 := by
      rw [← qact_qconj_qact, ← qact_qconj_qact, hzy, h1, hzy']
    rw [hγ] at e
    exact Prod.ext h1 (smul_right_injective Wave hp0 e)
  · obtain ⟨hγ1, hdvd⟩ := mem_filter.mp hγ
    have hγ' := qnorm_of_mem hγ1
    have hqx := qact_div_eq hγ' hdvd
    refine ⟨(γ, _), mem_filter.mpr ⟨mem_product.mpr ⟨hγ1, ?_⟩, hqx⟩, rfl⟩
    rw [mem_shell_iff] at hy ⊢
    have h := normSq_qact γ (fun i => qact (qconj γ) y i / (p : ℤ) ^ 2)
    rw [hqx, hγ', hy] at h
    push_cast at h
    exact_mod_cast (mul_left_cancel₀ hp0 h).symm

theorem dot3_eq_normSq (y : Wave) : dot3 y y = (normSq y : ℤ) := by
  rw [normSq_cast]; simp only [dot3]; ring

/-- **`p ∣ y`**: `y = py'` lies in `γℤ³γ̄` exactly when the line of `γ` is orthogonal to `y'`. -/
theorem dvdAll_iff_of_smul (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) (y' : Wave) :
    DvdAll ((p : ℤ) ^ 2) (qact (qconj γ) ((p : ℤ) • y')) ↔
      dot3 (red p (wv p γ)) (red p y') = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (wv_spec hp2 hγ).1
    have h' := h i
    rw [qact_smul, Pi.smul_apply, smul_eq_mul, qact_qconj_apply, sq] at h'
    rw [hi, ← red_dot3]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((mul_dvd_mul_iff_left hp0).mp h')
  · intro h i
    rw [qact_smul, Pi.smul_apply, smul_eq_mul, qact_qconj_apply, sq]
    apply mul_dvd_mul_left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, red_dot3]
    obtain ⟨s, hs⟩ := exists_eq_smul_of_par (red_wv_ne_zero hp2 hγ) (par_wv hp2 hγ (ev i))
    rw [hs, dot3_smul_left, h, mul_zero]

/-- **`p ∤ y`, `p² ∣ |y|²`**: `y ∈ γℤ³γ̄` exactly when `y` lies on the line of `γ`. The lift from
`p` to `p²` uses `|y|² ≡ 0 mod p²`. -/
theorem dvdAll_iff_of_not_dvd (hp2 : p ≠ 2) {γ : Quat} (hγ : qnorm γ = p) {y : Wave}
    (hy : red p y ≠ 0) (hyy : (p : ℤ) ^ 2 ∣ dot3 y y) :
    DvdAll ((p : ℤ) ^ 2) (qact (qconj γ) y) ↔ Par (red p (wv p γ)) (red p y) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  constructor
  · intro h
    rw [← qact_div_eq hγ h]
    exact par_symm (par_wv hp2 hγ _)
  · intro h i
    obtain ⟨i₀, hi₀⟩ := (wv_spec hp2 hγ).1
    have hw0 := red_wv_ne_zero hp2 hγ
    have hpar : ∀ x, Par (red p (qact γ x)) (red p (wv p γ)) := par_wv hp2 hγ
    generalize hw : wv p γ = w at h hw0 hpar hi₀
    obtain ⟨μ, hμ⟩ := exists_eq_smul_of_par hw0 (par_symm h)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact hy (by rw [hμ, zero_smul])
    set M : ℤ := ((μ.val : ℕ) : ℤ) with hM
    have hMμ : ((M : ℤ) : ZMod p) = μ := by simp [hM]
    have hdvd : DvdAll p (y - M • w) := (red_eq_zero_iff _).mp (by
      funext j
      have := congrFun hμ j
      simp only [red, Pi.smul_apply, smul_eq_mul] at this
      simp only [red, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      push_cast
      rw [this, hMμ, sub_self])
    set t : Wave := fun j => (y j - M * w j) / p with ht
    have hyt : y = M • w + (p : ℤ) • t := funext fun j => by
      have := Int.mul_ediv_cancel' (hdvd j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]; ring
    have hww : dot3 w w = (p : ℤ) ^ 2 := by
      rw [hi₀, dot3_qact, hγ, dot3_ev, mul_one]
    have hwt : dot3 (red p w) (red p t) = 0 := by
      have e : dot3 y y = M ^ 2 * dot3 w w + (p : ℤ) * (2 * M * dot3 w t) +
          (p : ℤ) ^ 2 * dot3 t t := by
        rw [hyt]; simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e, hww] at hyy
      have h1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (2 * M * dot3 w t) := by
        have h2 : (p : ℤ) ^ 2 ∣ M ^ 2 * (p : ℤ) ^ 2 + (p : ℤ) ^ 2 * dot3 t t :=
          dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
        have := dvd_sub hyy h2
        rwa [show M ^ 2 * (p : ℤ) ^ 2 + (p : ℤ) * (2 * M * dot3 w t) + (p : ℤ) ^ 2 * dot3 t t -
          (M ^ 2 * (p : ℤ) ^ 2 + (p : ℤ) ^ 2 * dot3 t t) = (p : ℤ) * (2 * M * dot3 w t) by ring]
          at this
      rw [sq] at h1
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((mul_dvd_mul_iff_left hp0).mp h1)
      push_cast at h3
      rw [hMμ, red_dot3] at h3
      exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (two_ne_zero_zmod hp2) hμ0)
    rw [qact_qconj_apply, hyt]
    have e : dot3 (qact γ (ev i)) (M • w + (p : ℤ) • t) =
        M * dot3 (qact γ (ev i)) w + (p : ℤ) * dot3 (qact γ (ev i)) t := by
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    apply dvd_add
    · apply Dvd.dvd.mul_left
      rw [hi₀, dot3_qact, hγ]
      exact dvd_mul_right _ _
    · rw [sq]; apply mul_dvd_mul_left
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, red_dot3]
      obtain ⟨s, hs⟩ := exists_eq_smul_of_par hw0 (hpar (ev i))
      rw [hs, dot3_smul_left, hwt, mul_zero]

/-- `(n/p)` is the quadratic character of `n` mod `p`. -/
theorem jacobiSym_eq_quadraticChar (a : ℤ) :
    jacobiSym a p = quadraticChar (ZMod p) (a : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl

/-- **Pall's count** (Venkov 1929, Pall 1940): for every odd prime `p` and every `n`, each `y` with
`|y|² = p²n` is `γxγ̄` for exactly `8(1 + (−n/p)[p ∣ y] + p[p² ∣ y])` pairs `(γ, x)` with
`N(γ) = p` and `|x|² = n`. -/
theorem neighbourCount_pall (hp2 : p ≠ 2) (n : ℕ) :
    NeighbourCount p n (jacobiSym (-(n : ℤ)) p) := by
  intro y hy
  rw [card_fibre_eq hy]
  have hyn : dot3 y y = (p : ℤ) ^ 2 * n := by
    rw [dot3_eq_normSq, mem_shell_iff.mp hy]; push_cast; ring
  have hχ : jacobiSym (-(n : ℤ)) p = quadraticChar (ZMod p) (-(n : ZMod p)) := by
    rw [jacobiSym_eq_quadraticChar]; push_cast; rfl
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpZ : ((p : ℤ) : ZMod p) = 0 := by simp
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  by_cases hA : DvdAll (p : ℤ) y
  · by_cases hC : DvdAll ((p : ℤ) ^ 2) y
    · -- `p² ∣ y`: every `γ`, and `p ∣ n`.
      have hG : G p y = lipschitz p := filter_true_of_mem fun γ _ i => by
        rw [qact_qconj_apply]; simp only [dot3]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hC 0) _) (dvd_mul_of_dvd_right (hC 1) _))
          (dvd_mul_of_dvd_right (hC 2) _)
      have hn : (n : ZMod p) = 0 := by
        set y'' : Wave := fun i => y i / (p : ℤ) ^ 2
        have hy'' : y = ((p : ℤ) ^ 2) • y'' := funext fun i => (Int.mul_ediv_cancel' (hC i)).symm
        have e : (p : ℤ) ^ 2 * n = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 * dot3 y'' y'') := by
          rw [← hyn, hy'', dot3_smul_smul]; ring
        have e' := mul_left_cancel₀ (pow_ne_zero 2 hp0) e
        have := congrArg (Int.cast : ℤ → ZMod p) e'
        push_cast at this
        rw [this]; simp
      rw [hG, card_lipschitz_prime hp2, hχ, hn, neg_zero, quadraticChar_zero]
      simp only [nbWeight, hA, hC, ↓reduceIte]
      push_cast; ring
    · -- `y = py'` with `p ∤ y'`.
      set y' : Wave := fun i => y i / p
      have hyy' : y = (p : ℤ) • y' := funext fun i => (Int.mul_ediv_cancel' (hA i)).symm
      have hy'0 : red p y' ≠ 0 := by
        rw [Ne, red_eq_zero_iff]
        intro h; apply hC; intro i
        rw [hyy', Pi.smul_apply, smul_eq_mul, sq]
        exact mul_dvd_mul_left _ (h i)
      have hy'n : dot3 y' y' = n := by
        have : (p : ℤ) ^ 2 * dot3 y' y' = (p : ℤ) ^ 2 * n := by
          rw [← hyn, hyy', dot3_smul_smul]; ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
      have hred : dot3 (red p y') (red p y') = (n : ZMod p) := by
        rw [← red_dot3, hy'n]; push_cast; rfl
      have hG : G p y = (lipschitz p).filter fun γ => dot3 (red p (wv p γ)) (red p y') = 0 := by
        refine filter_congr fun γ hγ => ?_
        rw [hyy']; exact dvdAll_iff_of_smul hp2 (qnorm_of_mem hγ) y'
      rw [hG, hχ]
      simp only [nbWeight, hA, hC, ↓reduceIte, add_zero]
      by_cases hpn : (n : ZMod p) = 0
      · -- `p ∣ n`: the tangent plane holds one isotropic line.
        have hG' : ((lipschitz p).filter fun γ => dot3 (red p (wv p γ)) (red p y') = 0) =
            (lipschitz p).filter fun γ => Par (red p (wv p γ)) (red p y') := by
          refine filter_congr fun γ hγ =>
            ⟨fun h => par_of_isotropic (dot3_wv_self hp2 (qnorm_of_mem hγ)) (hred ▸ hpn) h,
              fun h => ?_⟩
          obtain ⟨c, hc⟩ := exists_eq_smul_of_par hy'0 h
          rw [hc, dot3_smul_left, hred, hpn, mul_zero]
        rw [hG', card_filter_par hp2 hy'0 (hred ▸ hpn), hpn, neg_zero, quadraticChar_zero]
        norm_num
      · -- `p ∤ n`: the nondegenerate plane `y'^⊥` holds `1 + (−n/p)` isotropic lines.
        have h := card_filter_mul hp2 (fun w => dot3 w (red p y') = 0) (fun c hc w => by
          rw [dot3_smul_left]
          exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, mul_zero]⟩)
        set B := univ.filter fun w : Fin 3 → ZMod p => dot3 w w = 0 ∧ dot3 w (red p y') = 0
          with hB
        have h0B : (0 : Fin 3 → ZMod p) ∈ B :=
          mem_filter.mpr ⟨mem_univ _, by simp [dot3], by simp [dot3]⟩
        have e : (univ.filter fun w : Fin 3 → ZMod p =>
            w ≠ 0 ∧ dot3 w w = 0 ∧ dot3 w (red p y') = 0) = B.erase 0 := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, hB]
        rw [e, card_erase_of_mem h0B] at h
        have hB1 : 1 ≤ B.card := card_pos.mpr ⟨0, h0B⟩
        have hcount := card_isotropic_perp hp2 (y := red p y') (by rw [hred]; exact hpn)
        rw [hred] at hcount
        have h' : (((lipschitz p).filter fun γ => dot3 (red p (wv p γ)) (red p y') = 0).card : ℤ) *
            ((p : ℤ) - 1) = 8 * ((B.card : ℤ) - 1) := by
          have := congrArg (Nat.cast : ℕ → ℤ) h
          push_cast [Nat.cast_sub hB1, Nat.cast_sub hp1] at this
          exact this
        rw [hcount] at h'
        have hp1' : (p : ℤ) - 1 ≠ 0 := by
          have := hp.out.two_le; omega
        refine mul_right_cancel₀ hp1' ?_
        rw [h']; ring
  · -- `p ∤ y`: one line, the line of `y`.
    have hy0 : red p y ≠ 0 := by rwa [Ne, red_eq_zero_iff]
    have hC : ¬DvdAll ((p : ℤ) ^ 2) y := fun h =>
      hA fun i => dvd_trans (dvd_pow_self _ two_ne_zero) (h i)
    have hdvd : (p : ℤ) ^ 2 ∣ dot3 y y := by rw [hyn]; exact dvd_mul_right _ _
    have hiso : dot3 (red p y) (red p y) = 0 := by
      rw [← red_dot3, hyn]; push_cast; simp
    have hG : G p y = (lipschitz p).filter fun γ => Par (red p (wv p γ)) (red p y) :=
      filter_congr fun γ hγ => dvdAll_iff_of_not_dvd hp2 (qnorm_of_mem hγ) hy0 hdvd
    rw [hG, card_filter_par hp2 hy0 hiso]
    simp only [nbWeight, hA, hC, ↓reduceIte]
    norm_num

/-- **Hurwitz's recursion for every odd prime** (`F = 1` in Pall's count):
`r₃(p²n) = (p + 1 − (−n/p)) r₃(n) − p r₃(n/p²)`. -/
theorem hurwitzRecAt_prime (hp2 : p ≠ 2) (n : ℕ) :
    RayEuler.HurwitzRecAt (fun n => r3 n) p n :=
  hurwitzRecAt_of_neighbourCount hp.out.pos (neighbourCount_pall hp2 n) (card_lipschitz_prime hp2)

end ModP

end TauTrack.HurwitzQuaternions.PallCount
