module

public import TauTrack.LatticeLadder.AtRho
public import TauTrack.LatticeLadder.Multiplicative
public import TauTrack.CMCurves.Gauss27
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The rungs at `ρ` are multiplicative: the instance of `LadderMul` for `ℤ[ω]`

`ℤ[ω]` is Mathlib's `QuadraticAlgebra ℤ (-1) (-1)` (`ω² = −1 − ω`; elements `a + bω` with
`re = a`, `im = b`; `star` is the conjugation; the norm is `a² − ab + b²`, `nrmE`). It is made a
`LadderRing` (`ladderRho`) with conductor `3`:

* `exists_div`, `bez`: division with remainder for the norm (round `x·ȳ/N(y)` in both
  coordinates; the remainder has norm `≤ ¾·N(y)`), hence Bézout's identity by Euclid's algorithm;
* `primary_unit_rho`: the only unit `≡ 1 (mod 3)` is 1; `exists_primary_rho`: an element of norm
  prime to 3 has an associate `≡ 1 (mod 3)` (the six units `±1, ±ω, ±ω²`).

The lattice points of `y² + y = x³` of norm `N` (`heckeFibre N`: `(A, B)` with `A² + 27B² = 4N`,
`A ≡ 2 (mod 3)`) are the `α = (A + 3B)/2 + 3B·ω` (`toE`), that is the elements of norm `N` that
are `≡ 1 (mod 3)` (`toE_mem`, `ofE_mem`). So `rung j N = 2·c_j(N)` (`rung_cast`) and the uniform
theorems of `LatticeLadder/Multiplicative.lean` give, for every `j`:

* `rung_mul_coprime`: **`2·rung j (M·N) = rung j M · rung j N`** for coprime `M`, `N`;
* `rung_split_pow`: `2·rung j p^{e+2} = rung j p · rung j p^{e+1} − 2pʲ·rung j pᵉ` for a prime
  `p ≡ 1 (mod 3)`;
* `rung_inert_even`, `rung_inert_odd`: `rung j p^{2e} = 2(−p)^{ej}`, `rung j p^{2e+1} = 0` for a
  prime `p ≡ 2 (mod 3)`;
* `rung_three_pow`: `rung j 3^{e+1} = 0`.

These are the same statements as `rungI_mul_coprime`, `rungI_split_pow`, `rungI_inert_even`,
`rungI_inert_odd`, `rungI_two_pow` at `i`, from the same abstract proof.

Library record (28 Nov 2026). Looked for the Eisenstein integers as a Euclidean or principal
ideal domain: grep of Mathlib, TauCeti and `TauTrack` for `EisensteinInt`, `Eisenstein integers`,
`three_pid`, `QuadraticAlgebra`. Found: Mathlib `IsCyclotomicExtension.Rat.three_pid` (the ring
of integers of `ℚ(ζ₃)` is a principal ideal domain; used by Mathlib's Fermat cubic), TauCeti
`NumberField/Cyclotomic/Three/Basic.lean` and `Three/Primary.lean` (norm of `a + bζ`, units,
primary `≡ 2 (mod 3)`, unique primary associate) for that abstract ring of integers; Mathlib
`QuadraticAlgebra` (the concrete ring with two coordinates, `star` and `norm`, with no Euclidean
or principal-ideal instance). The concrete ring is used here because the fibre is given in
coordinates, and the division with remainder is proved directly.
-/

@[expose] public section

open Finset

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.CMCurves.Lattice

/-- The Eisenstein integers `ℤ[ω]`, `ω² = −1 − ω`. -/
abbrev Zω : Type := QuadraticAlgebra ℤ (-1) (-1)

open Lean.Parser.Tactic in
/-- Unfold the coordinates of a product, a conjugate, a sum, a cast. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### The norm -/

/-- The norm `a² − ab + b²` of `a + bω`. -/
def nrmE (z : Zω) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

theorem nrmE_nonneg (z : Zω) : 0 ≤ nrmE z := by
  unfold nrmE
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

theorem nrmE_eq_zero {z : Zω} (h : nrmE z = 0) : z = 0 := by
  unfold nrmE at h
  have h1 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have h2 : z.re = 0 := by
    rw [h1] at h
    nlinarith [sq_nonneg z.re]
  exact QuadraticAlgebra.ext h2 h1

theorem nrmE_mul (z w : Zω) : nrmE (z * w) = nrmE z * nrmE w := by
  unfold nrmE
  qs
  ring

theorem mul_star_eqE (z : Zω) : z * star z = ((nrmE z : ℤ) : Zω) := by
  unfold nrmE
  ext
  · qs
    ring
  · qs
    ring

theorem intCast_injE : Function.Injective (Int.cast : ℤ → Zω) := by
  intro m n h
  have := congrArg QuadraticAlgebra.re h
  qs at this
  exact this

instance : CharZero Zω where
  cast_injective := by
    intro m n h
    have := congrArg QuadraticAlgebra.re h
    qs at this
    exact_mod_cast this

instance : NoZeroDivisors Zω where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    have h1 : nrmE a * nrmE b = 0 := by rw [← nrmE_mul, h]; rfl
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (nrmE_eq_zero h2)
    · exact Or.inr (nrmE_eq_zero h2)

instance : IsDomain Zω := NoZeroDivisors.to_isDomain _

/-- The norm is never `2 (mod 3)`. -/
theorem nrmE_mod_three (z : Zω) : nrmE z % 3 ≠ 2 := by
  unfold nrmE
  obtain ⟨k, hk⟩ : ∃ k, z.re + z.im = 3 * k ∨ z.re + z.im = 3 * k + 1 ∨ z.re + z.im = 3 * k + 2 :=
    ⟨(z.re + z.im) / 3, by omega⟩
  have e : z.re ^ 2 - z.re * z.im + z.im ^ 2 = (z.re + z.im) ^ 2 - 3 * (z.re * z.im) := by ring
  rw [e]
  rcases hk with hk | hk | hk <;> rw [hk]
  · have : (3 * k) ^ 2 - 3 * (z.re * z.im) = 3 * (3 * k ^ 2 - z.re * z.im) := by ring
    rw [this]
    omega
  · have : (3 * k + 1) ^ 2 - 3 * (z.re * z.im) = 3 * (3 * k ^ 2 + 2 * k - z.re * z.im) + 1 := by
      ring
    rw [this]
    omega
  · have : (3 * k + 2) ^ 2 - 3 * (z.re * z.im) =
        3 * (3 * k ^ 2 + 4 * k + 1 - z.re * z.im) + 1 := by ring
    rw [this]
    omega

/-! ### Division with remainder and Bézout's identity -/

theorem exists_round (u N : ℤ) (hN : 0 < N) : ∃ q : ℤ, -N ≤ 2 * (u - N * q) ∧ 2 * (u - N * q) ≤ N :=
  ⟨(2 * u + N) / (2 * N), by
    have h1 := Int.emod_add_mul_ediv (2 * u + N) (2 * N)
    have h2 := Int.emod_nonneg (2 * u + N) (by omega : 2 * N ≠ 0)
    have h3 := Int.emod_lt_of_pos (2 * u + N) (by omega : 0 < 2 * N)
    constructor <;> nlinarith⟩

/-- **Division with remainder** in `ℤ[ω]`. -/
theorem exists_div (x y : Zω) (hy : y ≠ 0) : ∃ q r : Zω, x = y * q + r ∧ nrmE r < nrmE y := by
  have hN : 0 < nrmE y := lt_of_le_of_ne (nrmE_nonneg y) fun h ↦ hy (nrmE_eq_zero h.symm)
  obtain ⟨q1, h1a, h1b⟩ := exists_round (x * star y).re (nrmE y) hN
  obtain ⟨q2, h2a, h2b⟩ := exists_round (x * star y).im (nrmE y) hN
  refine ⟨⟨q1, q2⟩, x - y * ⟨q1, q2⟩, by ring, ?_⟩
  set r : Zω := x - y * ⟨q1, q2⟩ with hr
  set s := (x * star y).re - nrmE y * q1 with hs
  set t := (x * star y).im - nrmE y * q2 with ht
  have hrs : r * star y = ⟨s, t⟩ := by
    have e : r * star y = x * star y - ((nrmE y : ℤ) : Zω) * ⟨q1, q2⟩ := by
      rw [hr, ← mul_star_eqE]
      ring
    rw [e]
    ext
    · qs
      rw [hs]
      qs
      ring
    · qs
      rw [ht]
      qs
      ring
  have hn : nrmE r * nrmE y = s ^ 2 - s * t + t ^ 2 := by
    have h1 : nrmE (star y) = nrmE y := by
      unfold nrmE
      qs
      ring
    rw [← h1, ← nrmE_mul, hrs]
    rfl
  have hb : 4 * (s ^ 2 - s * t + t ^ 2) ≤ 3 * nrmE y ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ nrmE y - 2 * s) (by linarith : (0 : ℤ) ≤ nrmE y + 2 * s),
      mul_nonneg (by linarith : (0 : ℤ) ≤ nrmE y - 2 * t) (by linarith : (0 : ℤ) ≤ nrmE y + 2 * t),
      mul_nonneg (by linarith : (0 : ℤ) ≤ nrmE y - 2 * s) (by linarith : (0 : ℤ) ≤ nrmE y + 2 * t),
      mul_nonneg (by linarith : (0 : ℤ) ≤ nrmE y + 2 * s) (by linarith : (0 : ℤ) ≤ nrmE y - 2 * t)]
  by_contra hlt
  have hlt' : nrmE y ≤ nrmE r := not_lt.mp hlt
  nlinarith [nrmE_nonneg r]

/-- **Bézout's identity** in `ℤ[ω]`, by Euclid's algorithm. -/
theorem bezE : ∀ x y : Zω, ∃ g a b : Zω, g ∣ x ∧ g ∣ y ∧ a * x + b * y = g := by
  have key : ∀ (n : ℕ) (x y : Zω), (nrmE y).toNat = n →
      ∃ g a b : Zω, g ∣ x ∧ g ∣ y ∧ a * x + b * y = g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn
      by_cases hy : y = 0
      · subst hy
        exact ⟨x, 1, 0, dvd_rfl, dvd_zero _, by ring⟩
      · obtain ⟨q, r, hx, hr⟩ := exists_div x y hy
        have hr0 := nrmE_nonneg r
        obtain ⟨g, a, b, hgy, hgr, hab⟩ := ih (nrmE r).toNat (by omega) y r rfl
        refine ⟨g, b, a - b * q, ?_, hgy, ?_⟩
        · rw [hx]
          exact dvd_add (hgy.mul_right q) hgr
        · rw [hx]
          linear_combination hab
  exact fun x y ↦ key _ x y rfl

/-! ### Primary elements: `≡ 1 (mod 3)` -/

theorem three_dvd_iff (z : Zω) : (3 : Zω) ∣ z ↔ (3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · refine ⟨w.re, ?_⟩
      qs
      ring
    · refine ⟨w.im, ?_⟩
      qs
      ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · qs
      rw [ha]
      ring
    · qs
      rw [hb]
      ring

theorem primary_unit_rho (u : Zω) (hu : u * star u = 1) (hp : (3 : Zω) ∣ u - 1) : u = 1 := by
  rw [mul_star_eqE] at hu
  have hn : nrmE u = 1 := intCast_injE (by rw [hu]; norm_num)
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (three_dvd_iff _).mp hp
  qs at hk hl
  unfold nrmE at hn
  have hy1 : u.im ≤ 1 := by nlinarith [sq_nonneg (2 * u.re - u.im), sq_nonneg (u.im - 1)]
  have hy2 : -1 ≤ u.im := by nlinarith [sq_nonneg (2 * u.re - u.im), sq_nonneg (u.im + 1)]
  have hx1 : u.re ≤ 1 := by nlinarith [sq_nonneg (2 * u.im - u.re), sq_nonneg (u.re - 1)]
  have hx2 : -1 ≤ u.re := by nlinarith [sq_nonneg (2 * u.im - u.re), sq_nonneg (u.re + 1)]
  have hre : u.re = 1 := by omega
  have him : u.im = 0 := by omega
  exact QuadraticAlgebra.ext hre him

theorem coprime_of_primary_rho (a : Zω) (h : (3 : Zω) ∣ a - 1) : IsCoprime (nrmE a) 3 := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (three_dvd_iff _).mp h
  qs at hk hl
  refine ⟨1, -(3 * k ^ 2 + 2 * k - 3 * k * l - l + 3 * l ^ 2), ?_⟩
  unfold nrmE
  rw [show a.re = 3 * k + 1 by omega, show a.im = 3 * l by omega]
  ring

/-- An element of norm prime to 3 has an associate `≡ 1 (mod 3)`. -/
theorem exists_primary_rho (g : Zω) (h : IsCoprime (nrmE g) 3) :
    ∃ u u' : Zω, u * u' = 1 ∧ u * star u = 1 ∧ (3 : Zω) ∣ u * g - 1 := by
  have hs : (g.re + g.im) % 3 ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ : (3 : ℤ) ∣ g.re + g.im := Int.dvd_of_emod_eq_zero h0
    have hd : (3 : ℤ) ∣ nrmE g := by
      refine ⟨3 * k ^ 2 - g.re * g.im, ?_⟩
      unfold nrmE
      have e : g.re ^ 2 - g.re * g.im + g.im ^ 2 = (g.re + g.im) ^ 2 - 3 * (g.re * g.im) := by ring
      rw [e, hk]
      ring
    have := h.isUnit_of_dvd' hd dvd_rfl
    rw [Int.isUnit_iff] at this
    omega
  have hcase : (g.re % 3 = 1 ∧ g.im % 3 = 0) ∨ (g.re % 3 = 2 ∧ g.im % 3 = 0) ∨
      (g.re % 3 = 0 ∧ g.im % 3 = 1) ∨ (g.re % 3 = 0 ∧ g.im % 3 = 2) ∨
      (g.re % 3 = 1 ∧ g.im % 3 = 1) ∨ (g.re % 3 = 2 ∧ g.im % 3 = 2) := by omega
  have unit : ∀ a b c d : ℤ, a * c - b * d = 1 → a * d + b * c - b * d = 0 →
      (⟨a, b⟩ : Zω) * ⟨c, d⟩ = 1 := by
    intro a b c d h1 h2
    ext
    · qs
      linarith
    · qs
      linarith
  have prim : ∀ a b : ℤ, (3 : ℤ) ∣ a * g.re - b * g.im - 1 → (3 : ℤ) ∣ a * g.im + b * g.re - b * g.im →
      (3 : Zω) ∣ (⟨a, b⟩ : Zω) * g - 1 := by
    intro a b h1 h2
    refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
    · qs
      convert h1 using 1
      ring
    · qs
      convert h2 using 1
      ring
  rcases hcase with hc | hc | hc | hc | hc | hc
  · exact ⟨⟨1, 0⟩, ⟨1, 0⟩, unit 1 0 1 0 (by norm_num) (by norm_num),
      unit 1 0 _ _ (by norm_num) (by norm_num), prim 1 0 (by omega) (by omega)⟩
  · exact ⟨⟨-1, 0⟩, ⟨-1, 0⟩, unit (-1) 0 (-1) 0 (by norm_num) (by norm_num),
      unit (-1) 0 _ _ (by norm_num) (by norm_num), prim (-1) 0 (by omega) (by omega)⟩
  · exact ⟨⟨-1, -1⟩, ⟨0, 1⟩, unit (-1) (-1) 0 1 (by norm_num) (by norm_num),
      unit (-1) (-1) _ _ (by norm_num) (by norm_num), prim (-1) (-1) (by omega) (by omega)⟩
  · exact ⟨⟨1, 1⟩, ⟨0, -1⟩, unit 1 1 0 (-1) (by norm_num) (by norm_num),
      unit 1 1 _ _ (by norm_num) (by norm_num), prim 1 1 (by omega) (by omega)⟩
  · exact ⟨⟨0, -1⟩, ⟨1, 1⟩, unit 0 (-1) 1 1 (by norm_num) (by norm_num),
      unit 0 (-1) _ _ (by norm_num) (by norm_num), prim 0 (-1) (by omega) (by omega)⟩
  · exact ⟨⟨0, 1⟩, ⟨-1, -1⟩, unit 0 1 (-1) (-1) (by norm_num) (by norm_num),
      unit 0 1 _ _ (by norm_num) (by norm_num), prim 0 1 (by omega) (by omega)⟩

theorem finite_fibre_rho (N : ℤ) : {a : Zω | a * star a = (N : Zω) ∧ (3 : Zω) ∣ a - 1}.Finite := by
  have hinj : Function.Injective fun z : Zω ↦ (z.re, z.im) := fun a b h ↦
    QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.subset (Set.Finite.preimage hinj.injOn
    ((Set.finite_Icc (-(2 * N)) (2 * N)).prod (Set.finite_Icc (-(2 * N)) (2 * N)))) ?_
  rintro a ⟨ha, -⟩
  rw [mul_star_eqE] at ha
  have hn : nrmE a = N := intCast_injE ha
  unfold nrmE at hn
  have h1 := Int.le_self_sq a.re
  have h2 : -a.re ≤ a.re ^ 2 := by
    have := Int.le_self_sq (-a.re)
    rwa [neg_sq] at this
  have h3 := Int.le_self_sq a.im
  have h4 : -a.im ≤ a.im ^ 2 := by
    have := Int.le_self_sq (-a.im)
    rwa [neg_sq] at this
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * a.re - a.im), sq_nonneg (2 * a.im - a.re), sq_nonneg a.re,
      sq_nonneg a.im]

/-- **`ℤ[ω]` with conductor 3** as a ring of lattice points. -/
noncomputable def ladderRho : LadderRing Zω where
  nrm := nrmE
  mul_star := mul_star_eqE
  nrm_nonneg := nrmE_nonneg
  bez := bezE
  c := 3
  c_dvd_star := ⟨1, by
    ext
    · qs
      ring
    · qs
      ring⟩
  f := 3
  primary_unit := primary_unit_rho
  coprime_of_primary := coprime_of_primary_rho
  exists_primary := exists_primary_rho
  fin := finite_fibre_rho

/-! ### The fibre as elements `≡ 1 (mod 3)` -/

/-- The lattice point `α = (A + 3B)/2 + 3B·ω = (A + 3B√−3)/2` of the pair `(A, B)`. -/
def toE (v : ℤ × ℤ) : Zω := ⟨(v.1 + 3 * v.2) / 2, 3 * v.2⟩

/-- The pair of a lattice point. -/
def ofE (z : Zω) : ℤ × ℤ := (2 * z.re - z.im, z.im / 3)

theorem parity_of_mem {N : ℤ} {v : ℤ × ℤ} (hv : v ∈ heckeFibre N) : (v.1 + 3 * v.2) % 2 = 0 := by
  obtain ⟨h, -⟩ := hv
  have h1 : (v.1 + 3 * v.2) ^ 2 = 2 * (2 * N - 9 * v.2 ^ 2 + 3 * (v.1 * v.2)) := by
    linear_combination h
  by_contra hodd
  obtain ⟨k, hk⟩ : ∃ k, v.1 + 3 * v.2 = 2 * k + 1 := ⟨(v.1 + 3 * v.2) / 2, by omega⟩
  rw [hk] at h1
  have h2 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  rw [h2] at h1
  omega

theorem toE_mem {N : ℤ} {v : ℤ × ℤ} (hv : v ∈ heckeFibre N) :
    toE v ∈ ladderRho.fib N ∧ ofE (toE v) = v := by
  have hpar := parity_of_mem hv
  obtain ⟨h, h3⟩ := hv
  obtain ⟨a, ha⟩ : ∃ a, v.1 + 3 * v.2 = 2 * a := ⟨(v.1 + 3 * v.2) / 2, by omega⟩
  have hre : (toE v).re = a := by
    show (v.1 + 3 * v.2) / 2 = a
    omega
  have him : (toE v).im = 3 * v.2 := rfl
  refine ⟨ladderRho.mem_fib.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mul_star_eqE]
    congr 1
    unfold nrmE
    rw [hre, him]
    have hv1 : v.1 = 2 * a - 3 * v.2 := by linarith
    rw [hv1] at h
    have h4 : 4 * (a ^ 2 - a * (3 * v.2) + (3 * v.2) ^ 2) = 4 * N := by linear_combination h
    linarith
  · show (3 : Zω) ∣ toE v - 1
    refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
    · qs
      rw [hre]
      omega
    · qs
      rw [him]
      omega
  · show (2 * (toE v).re - (toE v).im, (toE v).im / 3) = v
    rw [hre, him]
    ext
    · show 2 * a - 3 * v.2 = v.1
      omega
    · show 3 * v.2 / 3 = v.2
      omega

theorem ofE_mem {N : ℤ} {z : Zω} (hz : z ∈ ladderRho.fib N) :
    ofE z ∈ heckeFibre N ∧ toE (ofE z) = z := by
  obtain ⟨hn, hp⟩ := ladderRho.mem_fib.mp hz
  rw [mul_star_eqE] at hn
  have hN : nrmE z = N := intCast_injE hn
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (three_dvd_iff _).mp hp
  qs at hk hl
  unfold nrmE at hN
  have hl' : z.im / 3 = l := by omega
  constructor
  · show (2 * z.re - z.im) ^ 2 + 27 * (z.im / 3) ^ 2 = 4 * N ∧ (2 * z.re - z.im) % 3 = 2
    rw [hl']
    refine ⟨?_, by omega⟩
    have hl2 : z.im = 3 * l := by omega
    rw [← hN, hl2]
    ring
  · show (⟨(2 * z.re - z.im + 3 * (z.im / 3)) / 2, 3 * (z.im / 3)⟩ : Zω) = z
    rw [hl']
    exact QuadraticAlgebra.ext (by show (2 * z.re - z.im + 3 * l) / 2 = z.re; omega)
      (by show 3 * l = z.im; omega)

/-- **`rung j N = 2·c_j(N)`**: the sum of `αʲ` over the fibre is fixed by conjugation. -/
theorem rung_cast (j N : ℕ) : ((rung j N : ℤ) : Zω) = 2 * ladderRho.cS j (N : ℤ) := by
  rw [rung, finsum_mem_eq_finite_toFinset_sum _ (heckeFibre_finite (N : ℤ)), Int.cast_sum]
  have h0 : ∑ v ∈ (heckeFibre_finite (N : ℤ)).toFinset, ((tr j v.1 (N : ℤ) : ℤ) : Zω) =
      ∑ z ∈ ladderRho.fib (N : ℤ), ((tr j (2 * z.re - z.im) (N : ℤ) : ℤ) : Zω) := by
    refine sum_nbij' toE ofE ?_ ?_ ?_ ?_ ?_
    · intro v hv
      exact (toE_mem ((Set.Finite.mem_toFinset _).mp hv)).1
    · intro z hz
      exact (Set.Finite.mem_toFinset _).mpr (ofE_mem hz).1
    · intro v hv
      exact (toE_mem ((Set.Finite.mem_toFinset _).mp hv)).2
    · intro z hz
      exact (ofE_mem hz).2
    · intro v hv
      have := (toE_mem ((Set.Finite.mem_toFinset _).mp hv)).2
      have h1 : 2 * (toE v).re - (toE v).im = v.1 := congrArg Prod.fst this
      rw [h1]
  rw [h0]
  have h1 : ∀ z ∈ ladderRho.fib (N : ℤ),
      ((tr j (2 * z.re - z.im) (N : ℤ) : ℤ) : Zω) = z ^ j + star z ^ j := by
    intro z hz
    obtain ⟨hn, -⟩ := ladderRho.mem_fib.mp hz
    refine tr_eq_pow z (star z) _ _ ?_ hn.symm j
    ext
    · qs
      ring
    · qs
      ring
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : ∑ z ∈ ladderRho.fib (N : ℤ), star z ^ j = ∑ z ∈ ladderRho.fib (N : ℤ), z ^ j := by
    have hm : ∀ z ∈ ladderRho.fib (N : ℤ), star z ∈ ladderRho.fib (N : ℤ) := by
      intro z hz
      obtain ⟨hn, hp⟩ := ladderRho.mem_fib.mp hz
      rw [ladderRho.mem_fib, star_star]
      exact ⟨by rw [mul_comm]; exact hn, ladderRho.primary_star hp⟩
    refine sum_nbij' star star hm hm ?_ ?_ ?_
    · intro z _
      exact star_star z
    · intro z _
      exact star_star z
    · intro z _
      rfl
  rw [h2, LadderRing.cS]
  ring

theorem intCast_inj_rho {a b : ℤ} (h : (a : Zω) = b) : a = b := intCast_injE h

/-! ### The theorems for `rung` -/

/-- **Every rung at `ρ` is multiplicative on coprime norms**:
`2·rung j (M·N) = rung j M · rung j N`. -/
theorem rung_mul_coprime (j : ℕ) {M N : ℕ} (h : Nat.Coprime M N) :
    2 * rung j (M * N) = rung j M * rung j N := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [zero_mul, rung_of_mod_three j (N := 0) (by norm_num)]
    ring
  apply intCast_inj_rho
  rw [Int.cast_mul, Int.cast_mul, rung_cast, rung_cast, rung_cast, Nat.cast_mul,
    ladderRho.cS_mul (by exact_mod_cast hM) (Nat.isCoprime_iff_coprime.mpr h)]
  push_cast
  ring

theorem rung_at_one (j : ℕ) : rung j 1 = 2 := by
  apply intCast_inj_rho
  rw [rung_cast, Nat.cast_one, ladderRho.cS_one]
  norm_num

/-- `rung j 3^{e+1} = 0`: no lattice point has norm divisible by 3. -/
theorem rung_three_pow (j e : ℕ) : rung j (3 ^ (e + 1)) = 0 := by
  refine rung_of_mod_three j ?_
  have : (3 : ℕ) ^ (e + 1) = 3 * 3 ^ e := by ring
  omega

theorem pow_odd_mod_three {p : ℕ} (h3 : p % 3 = 2) (e : ℕ) : p ^ (2 * e + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, h3]
  norm_num

/-- **Inert prime, odd power**: the fibre is empty. -/
theorem rung_inert_odd {p : ℕ} (h3 : p % 3 = 2) (j e : ℕ) : rung j (p ^ (2 * e + 1)) = 0 :=
  rung_of_mod_three j (by rw [pow_odd_mod_three h3]; norm_num)

/-- A rational prime `p ≡ 2 (mod 3)` is prime in `ℤ[ω]`. -/
theorem prime_natCast_of_mod_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    Prime (p : Zω) := by
  refine ladderRho.prime_of_irreducible ?_
  have hnp : ladderRho.nrm (p : Zω) = (p : ℤ) ^ 2 := by
    have := ladderRho.nrm_intCast (p : ℤ)
    rwa [Int.cast_natCast] at this
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 := ladderRho.nrm_of_mul_eq_one hv
    rw [hnp] at h1
    have h2 : (p : ℤ) ^ 2 = (p : ℤ) * p := by ring
    rw [h2] at h1
    have hp2 := hp.out.two_le
    have : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.eq_one_or_neg_one_of_mul_eq_one h1
    omega
  · have hmul : ladderRho.nrm a * ladderRho.nrm b = (p : ℤ) ^ 2 := by
      rw [← ladderRho.nrm_mul, ← hab, hnp]
    have ha0 := ladderRho.nrm_nonneg a
    have hb0 := ladderRho.nrm_nonneg b
    have hnat : (ladderRho.nrm a).natAbs * (ladderRho.nrm b).natAbs = p ^ 2 := by
      zify
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0, hmul]
    obtain ⟨k, hk, hak⟩ := (Nat.dvd_prime_pow hp.out).mp ⟨_, hnat.symm⟩
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · rw [pow_zero] at hak
      exact Or.inl (ladderRho.isUnit_of_nrm_eq_one (by omega))
    · rw [pow_one] at hak
      exfalso
      have hna : nrmE a = p := by
        show ladderRho.nrm a = p
        omega
      have := nrmE_mod_three a
      omega
    · right
      rw [hak] at hnat
      have : (ladderRho.nrm b).natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (by rw [hnat, mul_one])
      exact ladderRho.isUnit_of_nrm_eq_one (by omega)

/-- **Inert prime, even power**: `rung j p^{2e} = 2·(−p)^{ej}`. -/
theorem rung_inert_even (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) (j e : ℕ) :
    rung j (p ^ (2 * e)) = 2 * (-(p : ℤ)) ^ (e * j) := by
  apply intCast_inj_rho
  have hq : ladderRho.Primary (-(p : Zω)) := by
    show (3 : Zω) ∣ -(p : Zω) - 1
    refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
    · qs
      omega
    · qs
      norm_num
  have hε : (-1 : Zω) * star (-1 : Zω) = 1 := by
    rw [star_neg, star_one]
    ring
  have h := ladderRho.cS_inert_even (prime_natCast_of_mod_three p h3) hq
    (by ring : -(p : Zω) = -1 * (p : Zω)) hε j e
  rw [rung_cast, Nat.cast_pow, h]
  push_cast
  rw [← pow_mul]

/-- **Split prime**: `2·rung j p^{e+2} = rung j p · rung j p^{e+1} − 2pʲ·rung j pᵉ` for
`p ≡ 1 (mod 3)`. -/
theorem rung_split_pow (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 1) (j e : ℕ) :
    2 * rung j (p ^ (e + 2)) =
      rung j p * rung j (p ^ (e + 1)) - 2 * (p : ℤ) ^ j * rung j (p ^ e) := by
  obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hd
  set a := (curve27 (ZMod p)).frobeniusTrace with ha_def
  have hmem : ((a, d) : ℤ × ℤ) ∈ heckeFibre (p : ℤ) :=
    ⟨hd.symm, by
      show a % 3 = 2
      omega⟩
  obtain ⟨hfib, -⟩ := toE_mem hmem
  obtain ⟨hπ, hprim⟩ := ladderRho.mem_fib.mp hfib
  rw [Int.cast_natCast] at hπ
  have hd0 := (heckeFibre_prime hp.out hd ha).2
  have hnrm : ladderRho.nrm (toE (a, d)) = p :=
    ladderRho.nrm_eq (by rw [hπ]; norm_cast)
  have hprime : Prime (toE (a, d)) :=
    ladderRho.prime_of_irreducible (ladderRho.irreducible_of_nrm_prime hp.out hnrm)
  have hne : star (toE (a, d)) ≠ toE (a, d) := by
    intro h
    have := congrArg QuadraticAlgebra.im h
    qs at this
    change -(3 * d) = 3 * d at this
    exact hd0 (by omega)
  have hnd := ladderRho.not_dvd_star (p := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
    (by rw [hπ]; norm_cast) hprim hne
  have h := ladderRho.cS_split_rec hπ hprim hprime hnd j e
  apply intCast_inj_rho
  have c2 := rung_cast j (p ^ (e + 2))
  have c1 := rung_cast j (p ^ (e + 1))
  have c0 := rung_cast j (p ^ e)
  have cp := rung_cast j p
  rw [Nat.cast_pow] at c2 c1 c0
  push_cast
  rw [c2, c1, c0, cp, h]
  ring

end TauTrack.LatticeLadder
