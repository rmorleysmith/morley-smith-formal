module

public import Mathlib.Algebra.Quaternion
public import TauTrack.LevelThirtySeven.Shells
public import Mathlib.Tactic

/-!
# Embeddings of imaginary quadratic orders in quaternion orders, counted by ternary forms

For a definite quaternion algebra `(c₁, c₃)` over `ℚ` (Mathlib's `ℍ[ℚ, c₁, 0, c₃]`, `i² = c₁`,
`j² = c₃`, `k = ij`) and an order with a `ℤ`-basis `b`, the embeddings of `O_D = ℤ[(D + √D)/2]`
(`D < 0`) into the order are the order's elements that are roots of `X² − DX + (D² − D)/4`.
Gross's ternary form `T = 4·nrd − tr²` on the order modulo `ℤ` counts them.

* `nrd`: the reduced norm `t² − c₁x² − c₃y² + c₁c₃z²`; `mul_star_eq_nrd`, and `mul_self_eq`:
  **every `q` is a root of `X² − tr(q)·X + nrd(q)`**, `tr q = 2·re q`.
* `ofCoord b x`: the element with integer coordinates `x` in the basis `b`.
* `embSet b D`: the coordinate vectors of the roots of `X² − DX + (D² − D)/4` in the order; each
  root is the image of `(D + √D)/2` under one ring embedding of `O_D`, and conversely.
* `root_iff`: **for `D < 0`, `q` is such a root iff `tr q = D` and `nrd q = (D² − D)/4`** (a
  rational root would make `D` a square).
* `tf S`, `ternSet S n`, `ternCount S b₀ b₁ b₂ n`: the ternary form `yᵀSy`, its level set, and the
  count over a box; `ncard_ternSet_eq`: **the level set is counted by the box** once every
  solution lies in it.
* `ncard_embSet_eq`: **`#embSet b D = #{y : T(y) = |D|}`** for an order whose trace is
  `2x₀ + s(x₁, x₂, x₃)` and whose `2·nrd` is an even integral form `Q` with `2Q − tr² = T`.
  The map forgets the coordinate on `1`; the trace fixes it back.

Optimal embeddings and the ternary form are Eichler's and Gross's (Gross, *Heights and special
values of L-series*, CMS Conf. Proc. 7 (1987), §§ 1–3, `[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`); used at 37 (`Orders37`,
`GrossPoints37`) and at 11 (`Orders11`, `GrossPoints11`).
-/

@[expose] public section

open Quaternion

namespace TauTrack.GrossZagier

open TauTrack.LevelThirtySeven

variable {c₁ c₃ : ℚ}

/-! ## The reduced norm and coordinates -/

/-- The reduced norm `nrd(t + xi + yj + zk) = t² − c₁x² − c₃y² + c₁c₃z²` of `(c₁, c₃)`. -/
def nrd (q : ℍ[ℚ, c₁, 0, c₃]) : ℚ :=
  q.re ^ 2 - c₁ * q.imI ^ 2 - c₃ * q.imJ ^ 2 + c₁ * c₃ * q.imK ^ 2

theorem mul_star_eq_nrd (q : ℍ[ℚ, c₁, 0, c₃]) :
    q * star q = ((nrd q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold nrd) <;> ring

/-- **Every quaternion is a root of `X² − tr(q)·X + nrd(q)`**, with `tr q = 2·re q`. -/
theorem mul_self_eq (q : ℍ[ℚ, c₁, 0, c₃]) :
    q * q = (2 * q.re) • q - ((nrd q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold nrd) <;> ring

/-- The element with integer coordinates `x` in the basis `b`. -/
def ofCoord (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (x : Fin 4 → ℤ) : ℍ[ℚ, c₁, 0, c₃] :=
  ∑ i, ((x i : ℚ)) • b i

theorem ofCoord_add (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (x y : Fin 4 → ℤ) :
    ofCoord b (x + y) = ofCoord b x + ofCoord b y := by
  simp [ofCoord, add_smul, Finset.sum_add_distrib]

theorem ofCoord_neg (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (x : Fin 4 → ℤ) :
    ofCoord b (-x) = -ofCoord b x := by
  simp [ofCoord, neg_smul, Finset.sum_neg_distrib]

theorem ofCoord_zero (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) : ofCoord b 0 = 0 := by
  simp [ofCoord]

/-! ## Embeddings of quadratic orders -/

/-- **The `D`-embeddings into the order with basis `b`**: the integer points `x` with
`q = ofCoord b x` a root of `X² − DX + (D² − D)/4`, the minimal polynomial of `(D + √D)/2`. -/
def embSet (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (D : ℤ) : Set (Fin 4 → ℤ) :=
  {x | ofCoord b x * ofCoord b x - (D : ℚ) • ofCoord b x +
    (((D ^ 2 - D) / 4 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = 0}

/-- **For `D < 0`, `q` is a root of `X² − DX + (D² − D)/4` iff `tr q = D` and
`nrd q = (D² − D)/4`.** A rational root would make the discriminant `D` a square. -/
theorem root_iff (q : ℍ[ℚ, c₁, 0, c₃]) {D : ℚ} (hD : D < 0) :
    q * q - D • q + (((D ^ 2 - D) / 4 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = 0 ↔
      2 * q.re = D ∧ nrd q = (D ^ 2 - D) / 4 := by
  constructor
  · intro h
    have h0 := congrArg QuaternionAlgebra.re h
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    simp at h0 h1 h2 h3
    have hre : 2 * q.re = D := by
      by_contra hne
      have hne' : 2 * q.re - D ≠ 0 := sub_ne_zero.mpr hne
      have hI : q.imI = 0 := by
        have : (2 * q.re - D) * q.imI = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hne'
      have hJ : q.imJ = 0 := by
        have : (2 * q.re - D) * q.imJ = 0 := by linear_combination h2
        exact (mul_eq_zero.mp this).resolve_left hne'
      have hK : q.imK = 0 := by
        have : (2 * q.re - D) * q.imK = 0 := by linear_combination h3
        exact (mul_eq_zero.mp this).resolve_left hne'
      have h0' : (2 * q.re - D) ^ 2 = D := by
        rw [hI, hJ, hK] at h0
        linear_combination 4 * h0
      nlinarith [sq_nonneg (2 * q.re - D)]
    refine ⟨hre, ?_⟩
    unfold nrd
    linear_combination (-1 : ℚ) * h0 + q.re * hre
  · rintro ⟨hre, hn⟩
    rw [mul_self_eq, hre, hn]
    abel

/-! ## Ternary forms -/

/-- The ternary quadratic form `yᵀSy`. -/
def tf (S : Matrix (Fin 3) (Fin 3) ℤ) (a b c : ℤ) : ℤ :=
  S 0 0 * a * a + S 1 1 * b * b + S 2 2 * c * c + (S 0 1 + S 1 0) * a * b +
    (S 0 2 + S 2 0) * a * c + (S 1 2 + S 2 1) * b * c

/-- The integer points where the ternary form takes the value `n`. -/
def ternSet (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {y | tf S y.1 y.2.1 y.2.2 = n}

/-- The number of points of the box `|yᵢ| ≤ bᵢ` with `yᵀSy = n`. -/
def ternCount (S : Matrix (Fin 3) (Fin 3) ℤ) (b0 b1 b2 : ℕ) (n : ℤ) : ℕ :=
  sumZ b0 fun a ↦ sumZ b1 fun b ↦ sumZ b2 fun c ↦ if tf S a b c = n then 1 else 0

/-- **A count over a box**, when every point with `yᵀSy = n` lies in it. -/
theorem ncard_ternSet_eq (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) (b0 b1 b2 : ℕ)
    (hbox : ∀ a b c, tf S a b c = n →
      (-(b0 : ℤ) ≤ a ∧ a ≤ b0) ∧ (-(b1 : ℤ) ≤ b ∧ b ≤ b1) ∧ (-(b2 : ℤ) ≤ c ∧ c ≤ b2)) :
    (ternSet S n).ncard = ternCount S b0 b1 b2 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2).filter
      fun y ↦ tf S y.1 y.2.1 y.2.2 = n with hF
  have hset : ternSet S n = (F : Set (ℤ × ℤ × ℤ)) := by
    ext y
    simp only [ternSet, Set.mem_ofPred_eq, hF, Finset.coe_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨hbox _ _ _ h, h⟩
    · intro h
      exact h.2
  rw [hset, Set.ncard_coe_finset, hF, Finset.card_filter, Finset.sum_product, ternCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sumZ_eq]

/-- From `y² < (b + 1)²` to `|y| ≤ b`. -/
theorem abs_le_of_sq_lt {y : ℤ} {b : ℕ} (h : y ^ 2 < ((b : ℤ) + 1) ^ 2) :
    -(b : ℤ) ≤ y ∧ y ≤ b := by
  have habs := abs_lt_of_sq_lt_sq h (by positivity)
  rw [abs_lt] at habs
  constructor <;> omega

/-! ## Embeddings and ternary vectors -/

/-- **The embeddings of `O_D` are counted by the ternary form**, for an order whose trace is
`2x₀ + s(x₁, x₂, x₃)` and whose `2·nrd` is an even form `Q` with `2Q − tr² = T`. -/
theorem ncard_embSet_eq {b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {S : Matrix (Fin 3) (Fin 3) ℤ}
    (s : ℤ → ℤ → ℤ → ℤ) (Q : (Fin 4 → ℤ) → ℤ)
    (htr : ∀ x, 2 * (ofCoord b x).re = ((2 * x 0 + s (x 1) (x 2) (x 3) : ℤ) : ℚ))
    (hQ : ∀ x, 2 * nrd (ofCoord b x) = (Q x : ℚ))
    (hS : ∀ x, 2 * Q x - (2 * x 0 + s (x 1) (x 2) (x 3)) ^ 2 = tf S (x 1) (x 2) (x 3))
    (hQe : ∀ x, Even (Q x)) {D : ℤ} (hD : D < 0) :
    (embSet b D).ncard = (ternSet S (-D)).ncard := by
  have hmem : ∀ x, x ∈ embSet b D ↔ 2 * x 0 + s (x 1) (x 2) (x 3) = D ∧ 2 * Q x = D ^ 2 - D := by
    intro x
    rw [embSet, Set.mem_ofPred_eq, root_iff _ (by exact_mod_cast hD), htr x]
    have hq := hQ x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have : ((2 * Q x : ℤ) : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) := by
        push_cast
        linear_combination 4 * h2 - 2 * hq
      exact_mod_cast this
    · rintro ⟨h1, h2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have h2' : ((2 * Q x : ℤ) : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) := by rw [h2]
      push_cast at h2'
      linear_combination h2' / 4 + hq / 2
  let π : (Fin 4 → ℤ) → ℤ × ℤ × ℤ := fun x ↦ (x 1, x 2, x 3)
  have hinj : Set.InjOn π (embSet b D) := by
    intro x hx x' hx' h
    simp only [π, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have t1 := ((hmem x).mp hx).1
    have t2 := ((hmem x').mp hx').1
    rw [h1, h2, h3] at t1
    funext i
    fin_cases i
    · show x 0 = x' 0
      linarith
    · exact h1
    · exact h2
    · exact h3
  have himage : π '' embSet b D = ternSet S (-D) := by
    ext ⟨a, c, d⟩
    simp only [Set.mem_image, ternSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hxy⟩
      simp only [π, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl, rfl⟩ := hxy
      obtain ⟨h1, h2⟩ := (hmem x).mp hx
      rw [← hS x, h1, h2]
      ring
    · intro hT
      have h0 : 2 * Q ![0, a, c, d] - (2 * 0 + s a c d) ^ 2 = tf S a c d := hS ![0, a, c, d]
      rw [hT] at h0
      set sv := s a c d with hsv
      obtain ⟨k, hk⟩ := hQe ![0, a, c, d]
      have hev : Even (D - sv) := by
        have e : D - sv = sv * (sv - 1) - 2 * Q ![0, a, c, d] := by
          linear_combination h0
        rw [e]
        exact (Int.even_mul_pred_self sv).sub (even_two_mul _)
      obtain ⟨t, ht⟩ := hev
      refine ⟨![t, a, c, d], ?_, rfl⟩
      rw [hmem]
      have h1 : 2 * t + sv = D := by linarith
      refine ⟨by simpa [← hsv] using h1, ?_⟩
      have h2 : 2 * Q ![t, a, c, d] - (2 * t + s a c d) ^ 2 = tf S a c d := hS ![t, a, c, d]
      rw [← hsv, h1, hT] at h2
      linarith
  rw [← himage, hinj.ncard_image]

end TauTrack.GrossZagier
