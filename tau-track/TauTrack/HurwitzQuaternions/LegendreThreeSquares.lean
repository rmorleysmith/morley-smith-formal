module

public import TauTrack.HurwitzQuaternions.HurwitzGauss
public import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Tactic

/-!
# Legendre's existence statement, and Gauss's formula for every `n` (S73 route B, B0)

* `exists_int_of_scaled`, **`exists_int_of_rat`** (Davenport–Cassels for `x² + y² + z²`): a rational
  point on `x² + y² + z² = n` gives an integral one. Round `z/d` to `q`, and take the second
  intersection of the line through `q` and `z/d` with the sphere; its denominator
  `e = Q(z − dq)/d` is smaller than `d`.
* `exists_sq_add_eq_zero` (Hensel's lemma for `X² + c`), `exists_sq_add_sq_eq_neg_one` (odd `p`),
  `exists_sq_of_mod_eight` (`p = 2`), **`exists_padic`**: `n` is a sum of three squares in every
  `ℚ_p` when `n ≡ 1, 2, 3, 5, 6 (mod 8)`.
* `represents_atFinitePlace`, `represents_atRealPlace`, **`exists_rat`**: Tau Ceti's
  Hasse–Minkowski theorem (`represents_iff_locallyRepresentsScalar`) gives a rational point.
* **`legendre_squarefree`**: every squarefree `n ≢ 7 (mod 8)` is a sum of three squares.
* **`gauss`**: `r₃(n) = 12(H(4n) − 2H(n))` for every `n`, with no named inputs.

Classical: Legendre (1798); Gauss (1801, *Disquisitiones* art. 291–292); Hasse (1923); the
Davenport–Cassels lemma (Cassels, *Rational Quadratic Forms*, ch. 6; Aubry 1912 for three squares).
No novelty is claimed.
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace TauTrack.HurwitzQuaternions.LegendreThreeSquares

open TauTrack.HurwitzQuaternions.HurwitzGauss TauTrack.HurwitzQuaternions.GaussSquareClass LatticeShells

/-! ## Davenport–Cassels -/

/-- **Rounding**: `a = dq + r` with `2|r| ≤ d`. -/
theorem exists_round (a d : ℤ) (hd : 0 < d) : ∃ q r : ℤ, a = d * q + r ∧ 2 * |r| ≤ d := by
  have h1 := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
  have h2 := Int.emod_nonneg (2 * a + d) (by omega : 2 * d ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * a + d) (by omega : 0 < 2 * d)
  refine ⟨(2 * a + d) / (2 * d), a - d * ((2 * a + d) / (2 * d)), by ring, ?_⟩
  rcases abs_cases (a - d * ((2 * a + d) / (2 * d))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The descent on the denominator.** -/
theorem exists_int_of_scaled (n : ℤ) :
    ∀ d : ℕ, 0 < d → ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n * (d : ℤ) ^ 2 →
      ∃ a' b' c' : ℤ, a' ^ 2 + b' ^ 2 + c' ^ 2 = n := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd a b c h
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    obtain ⟨q₁, r₁, ha, h₁⟩ := exists_round a d hd'
    obtain ⟨q₂, r₂, hb, h₂⟩ := exists_round b d hd'
    obtain ⟨q₃, r₃, hc, h₃⟩ := exists_round c d hd'
    subst ha hb hc
    by_cases hr : r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hr
      refine ⟨q₁, q₂, q₃, ?_⟩
      have h0 : (d : ℤ) ^ 2 * (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
    · obtain ⟨e, he⟩ : ∃ e : ℤ, e = n * d - d * (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) -
          2 * (q₁ * r₁ + q₂ * r₂ + q₃ * r₃) := ⟨_, rfl⟩
      have hde : (d : ℤ) * e = r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by
        linear_combination (-1 : ℤ) * h + (d : ℤ) * he
      have hRpos : 0 < r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by
        by_contra hle
        have s₁ := sq_nonneg r₁
        have s₂ := sq_nonneg r₂
        have s₃ := sq_nonneg r₃
        exact hr ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith),
          (pow_eq_zero_iff two_ne_zero).mp (by linarith),
          (pow_eq_zero_iff two_ne_zero).mp (by linarith)⟩
      have e₁ : 4 * r₁ ^ 2 ≤ (d : ℤ) ^ 2 := by nlinarith [abs_nonneg r₁, sq_abs r₁]
      have e₂ : 4 * r₂ ^ 2 ≤ (d : ℤ) ^ 2 := by nlinarith [abs_nonneg r₂, sq_abs r₂]
      have e₃ : 4 * r₃ ^ 2 ≤ (d : ℤ) ^ 2 := by nlinarith [abs_nonneg r₃, sq_abs r₃]
      have he0 : 0 < e := by nlinarith
      have hed : e < d := by nlinarith
      obtain ⟨a', b', c', h'⟩ := ih e.toNat (by omega) (by omega)
        (e * q₁ + (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) * r₁)
        (e * q₂ + (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) * r₂)
        (e * q₃ + (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) * r₃) (by
          rw [Int.toNat_of_nonneg he0.le]
          linear_combination ((q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) * e) * he -
            (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 - n) ^ 2 * hde)
      exact ⟨a', b', c', h'⟩

/-- **Davenport–Cassels for `x² + y² + z²`**: a rational representation gives an integral one. -/
theorem exists_int_of_rat {n : ℤ} {x y z : ℚ} (h : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  have hd : 0 < x.den * y.den * z.den := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  refine exists_int_of_scaled n _ hd (x.num * (y.den * z.den)) (y.num * (x.den * z.den))
    (z.num * (x.den * y.den)) ?_
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have hz : (z.num : ℚ) = z * z.den := (Rat.mul_den_eq_num z).symm
  have key : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 2 + ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 2 +
      ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 2 =
        (n : ℚ) * (((x.den * y.den * z.den : ℕ) : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [hx, hy, hz]
    linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * h
  exact_mod_cast key

/-! ## Local points -/

section Local

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Hensel's lemma for `X² + c`.** -/
theorem exists_sq_add_eq_zero (a₀ c : ℤ_[p]) (h : ‖a₀ ^ 2 + c‖ < ‖2 * a₀‖ ^ 2) :
    ∃ z : ℤ_[p], z ^ 2 + c = 0 := by
  have hF : Polynomial.aeval a₀ (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[p]) =
      a₀ ^ 2 + c := by simp
  have hF' : Polynomial.aeval a₀
      (Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[p])) = 2 * a₀ := by
    simp [one_add_one_eq_two]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[p]))
    (a := a₀) (by rw [hF, hF']; exact h)
  exact ⟨z, by simpa using hz⟩

theorem norm_intCast_eq_one {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) : ‖(k : ℤ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun h => hk ((PadicInt.norm_int_lt_one_iff_dvd k).mp h))

/-- **`−1` is a sum of two squares in `ℤ_p`**, `p` odd. -/
theorem exists_sq_add_sq_eq_neg_one (hp2 : p ≠ 2) : ∃ α β : ℤ_[p], α ^ 2 + β ^ 2 = -1 := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hdvd : (p : ℤ) ∣ (a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hab]
    ring
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have := hp.out.two_le
    omega
  have hlift : ∀ s t : ℤ, (p : ℤ) ∣ s ^ 2 + t ^ 2 + 1 → ¬ (p : ℤ) ∣ s →
      ∃ z : ℤ_[p], z ^ 2 + ((t : ℤ_[p]) ^ 2 + 1) = 0 := by
    intro s t hst hs
    refine exists_sq_add_eq_zero (s : ℤ_[p]) _ ?_
    have e1 : (s : ℤ_[p]) ^ 2 + ((t : ℤ_[p]) ^ 2 + 1) = ((s ^ 2 + t ^ 2 + 1 : ℤ) : ℤ_[p]) := by
      push_cast
      ring
    have e2 : (2 * (s : ℤ_[p])) = ((2 * s : ℤ) : ℤ_[p]) := by push_cast; ring
    rw [e1, e2, norm_intCast_eq_one fun h => (hpZ.dvd_or_dvd h).elim h2 hs, one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hst
  by_cases ha : (p : ℤ) ∣ a.val
  · have hb : ¬ (p : ℤ) ∣ b.val := fun hb => by
      have h1 : (p : ℤ) ∣ 1 := by
        have := dvd_sub hdvd (dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero))
        simpa using this
      exact hpZ.not_dvd_one h1
    obtain ⟨z, hz⟩ := hlift b.val a.val (by convert hdvd using 1; ring) hb
    exact ⟨((a.val : ℤ) : ℤ_[p]), z, by linear_combination hz⟩
  · obtain ⟨z, hz⟩ := hlift a.val b.val hdvd ha
    exact ⟨z, ((b.val : ℤ) : ℤ_[p]), by linear_combination hz⟩

end Local

/-- **`u ≡ 1 (mod 8)` is a square in `ℤ₂`.** -/
theorem exists_sq_of_mod_eight {u : ℤ} (hu : u % 8 = 1) : ∃ z : ℤ_[2], z ^ 2 = u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm : ‖(1 : ℤ_[2]) ^ 2 + -(u : ℤ_[2])‖ < ‖2 * (1 : ℤ_[2])‖ ^ 2 := by
    have h1 : ‖((1 - u : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by norm_num; omega)
    have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    have e : (1 : ℤ_[2]) ^ 2 + -(u : ℤ_[2]) = ((1 - u : ℤ) : ℤ_[2]) := by push_cast; ring
    rw [e, mul_one, h2]
    refine lt_of_le_of_lt h1 ?_
    norm_num
  obtain ⟨z, hz⟩ := exists_sq_add_eq_zero (p := 2) 1 (-(u : ℤ_[2])) hnorm
  exact ⟨z, by linear_combination hz⟩

/-- **`n` is a sum of three squares in every `ℚ_p`** when `n ≡ 1, 2, 3, 5, 6 (mod 8)`. -/
theorem exists_padic {p : ℕ} [Fact p.Prime] (n : ℕ)
    (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    ∃ x y z : ℚ_[p], x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases eq_or_ne p 2 with rfl | hp2
  · obtain ⟨b, c, hbc⟩ : ∃ b c : ℤ, ((n : ℤ) - b ^ 2 - c ^ 2) % 8 = 1 := by
      rcases h8 with h | h | h | h | h
      · exact ⟨0, 0, by norm_num; omega⟩
      · exact ⟨1, 0, by norm_num; omega⟩
      · exact ⟨1, 1, by norm_num; omega⟩
      · exact ⟨2, 0, by norm_num; omega⟩
      · exact ⟨1, 2, by norm_num; omega⟩
    obtain ⟨a, ha⟩ := exists_sq_of_mod_eight hbc
    refine ⟨(a : ℚ_[2]), (b : ℚ_[2]), (c : ℚ_[2]), ?_⟩
    have ha' : ((a : ℚ_[2])) ^ 2 = (((n : ℤ) - b ^ 2 - c ^ 2 : ℤ) : ℚ_[2]) := by
      exact_mod_cast congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) ha
    push_cast at ha'
    linear_combination ha'
  · obtain ⟨α, β, h⟩ := exists_sq_add_sq_eq_neg_one hp2
    have h' : (α : ℚ_[p]) ^ 2 + (β : ℚ_[p]) ^ 2 = -1 := by
      have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) h
      push_cast at this
      exact this
    refine ⟨((n : ℚ_[p]) - 1) / 2 * α, ((n : ℚ_[p]) - 1) / 2 * β, ((n : ℚ_[p]) + 1) / 2, ?_⟩
    linear_combination (((n : ℚ_[p]) - 1) / 2) ^ 2 * h'

/-! ## Hasse–Minkowski -/

section Generic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- A diagonal form represents `c` at a finite place if its coefficients do in the completion
(stated over a general number field, where Tau Ceti's instances on `K_v ⊗[K] V` resolve). -/
theorem represents_atFinitePlace_of [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ι → K)
    (c : K) (h : ∃ x : ι → v.adicCompletion K,
      ∑ i, algebraMap K _ (a i) * (x i * x i) = algebraMap K (v.adicCompletion K) c) :
    QuadraticMap.Represents (QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares K a) v)
      (algebraMap K (v.adicCompletion K) c) := by
  rw [(QuadraticForm.atFinitePlaceWeightedSumSquares v a).represents_iff,
    QuadraticMap.represents_iff]
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simpa [QuadraticMap.weightedSumSquares_apply, smul_eq_mul] using hx⟩

/-- A diagonal form represents `c` at a real place if its coefficients do in `ℝ`. -/
theorem represents_atRealPlace_of (w : {w : InfinitePlace K // w.IsReal}) (a : ι → K) (c : K)
    (h : ∃ x : ι → ℝ, ∑ i, InfinitePlace.embedding_of_isReal w.property (a i) * (x i * x i) =
      InfinitePlace.embedding_of_isReal w.property c) :
    QuadraticMap.Represents (QuadraticForm.atRealPlace (QuadraticMap.weightedSumSquares K a) w)
      (InfinitePlace.embedding_of_isReal w.property c) := by
  rw [(QuadraticForm.atRealPlaceWeightedSumSquares w a).represents_iff,
    QuadraticMap.represents_iff]
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simpa [QuadraticMap.weightedSumSquares_apply, smul_eq_mul] using hx⟩

end Generic

/-- The sum of three squares over `ℚ`. -/
noncomputable abbrev sumSq : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ fun _ : Fin 3 => (1 : ℚ)

/-- **`x² + y² + z²` represents `n` at every place of `ℚ`**: at a finite place through `ℚ_p` and
Mathlib's `padicEquiv`, at the real place by `(√n, 0, 0)`. -/
theorem locallyRepresents (n : ℕ)
    (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    sumSq.LocallyRepresentsScalar (n : ℚ) := by
  refine (QuadraticForm.locallyRepresentsScalar_iff _ _).mpr ⟨fun v => ?_, fun w => ?_⟩
  · refine represents_atFinitePlace_of v _ _ ?_
    have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    obtain ⟨x, y, z, h⟩ := exists_padic (p := Rat.HeightOneSpectrum.primesEquiv v) n h8
    -- the forward map only: `symm` would re-synthesise the `ℚ`-algebra on the completion
    let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
    obtain ⟨x', rfl⟩ := EquivLike.surjective e x
    obtain ⟨y', rfl⟩ := EquivLike.surjective e y
    obtain ⟨z', rfl⟩ := EquivLike.surjective e z
    have h' : e (x' ^ 2 + y' ^ 2 + z' ^ 2) = e (n : v.adicCompletion ℚ) := by
      rw [map_add, map_add, map_pow, map_pow, map_pow, map_natCast]
      exact h
    have h'' := EquivLike.injective e h'
    refine ⟨![x', y', z'], ?_⟩
    simp [Fin.sum_univ_three]
    linear_combination h''
  · refine represents_atRealPlace_of w _ _ ⟨![Real.sqrt n, 0, 0], ?_⟩
    simp [Fin.sum_univ_three]

/-- **A rational point** on `x² + y² + z² = n`, by Tau Ceti's Hasse–Minkowski theorem. -/
theorem exists_rat (n : ℕ) (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    ∃ x y z : ℚ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨x, hx⟩ := (QuadraticMap.represents_iff sumSq (n : ℚ)).mp
    ((QuadraticForm.represents_iff_locallyRepresentsScalar sumSq (n : ℚ)).mpr
      (locallyRepresents n h8))
  refine ⟨x 0, x 1, x 2, ?_⟩
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at hx
  linear_combination hx

/-! ## Legendre and Gauss -/

theorem mod_eight_of_squarefree {n : ℕ} (hsq : Squarefree n) (h7 : n % 8 ≠ 7) :
    n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
  have h4 : ¬ 4 ∣ n := fun h => by
    have := hsq 2 (by simpa using h)
    simp at this
  omega

/-- **Every `n ≡ 1, 2, 3, 5, 6 (mod 8)` is a sum of three squares**: a rational point by
`exists_rat`, made integral by `exists_int_of_rat`. -/
theorem r3_ne_zero_of_mod_eight {n : ℕ}
    (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) : r3 n ≠ 0 := by
  obtain ⟨x, y, z, h⟩ := exists_rat n h8
  obtain ⟨a, b, c, habc⟩ := exists_int_of_rat (n := n) (x := x) (y := y) (z := z)
    (by exact_mod_cast h)
  have hmem : ![a, b, c] ∈ shell n := by
    rw [mem_shell_iff, normSq, Fin.sum_univ_three]
    have key : ((a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      simpa [sq_abs] using habc
    simpa using Int.ofNat_inj.mp key
  exact Finset.card_ne_zero_of_mem hmem

/-- **Legendre's existence statement for squarefree `n` (B0)**: every squarefree `n ≢ 7 (mod 8)`
is a sum of three squares. -/
theorem legendre_squarefree {n : ℕ} (hsq : Squarefree n) (h7 : n % 8 ≠ 7) : r3 n ≠ 0 :=
  r3_ne_zero_of_mod_eight (mod_eight_of_squarefree hsq h7)

/-- **Gauss's three-squares formula** (1801): `r₃(n) = 12(H(4n) − 2H(n))` for every `n`, with no
named inputs. -/
theorem gauss (n : ℕ) : (r3 n : ℚ) = gaussRHS n :=
  gauss_of_legendre (fun _ hsq h7 => legendre_squarefree hsq h7) n

/-- `gauss` with the right side written out. -/
theorem gauss' (n : ℕ) :
    (r3 n : ℚ) = 12 * (TauCeti.hurwitzClassNumber (4 * n) - 2 * TauCeti.hurwitzClassNumber n) :=
  gauss n

end TauTrack.HurwitzQuaternions.LegendreThreeSquares
