module

public import TauTrack.HurwitzQuaternions.LatticeHeat
public import TauCeti.NumberTheory.HurwitzClassNumber
public import Mathlib.Tactic

/-!
# Shells of `ℤ³`: `θ³ = ∑ r₃(n) qⁿ` and the Hurwitz class numbers (S73 §10, L2)

The modes of `T³` with `|k|² = n` form the shell `S(n) ⊂ ℤ³`, with `r₃(n)` points. Every quantity
of the linear flow that depends on `|k|` alone is a sum over shells weighted by `r₃(n)`.

* `normSq k = ∑ |kᵢ|²` in `ℕ`; `shell n`, `r3 n = #shell n` (inside the box `[−⌊√n⌋, ⌊√n⌋]³`,
  decidable).
* `hasSum_shells`: a sum over `ℤ³` of `φ(|k|²)` is `∑ r₃(n) φ(n)` (the fibres of `normSq`).
* `hasSum_r3`: **`∑_{n ≥ 0} r₃(n) e^{−πtn} = θ(it)³`**, by grouping the sum of `LatticeHeat`.
  So `θ³ = ∑ r₃(n) qⁿ` (`q = e^{−πt}`).
* `normSq_ne_eight_mul_add_seven`, `r3_eight_mul_add_seven`: **`r₃(8m + 7) = 0`**: a square is
  `0, 1` or `4` mod `8` (Legendre's easy half).
* `r3_four_mul`: **`r₃(4n) = r₃(n)`**: if `|k|² ≡ 0 mod 4` then every `kᵢ` is even, and
  `k ↦ 2k` is a bijection `S(n) → S(4n)`.
* `r3_eq_hurwitz`: **`r₃(n) = 12(H(4n) − 2H(n))` for `n < 32`**, with TauCeti's Hurwitz class
  number `H` (`H(0) = −1/12`, so `n = 0` is the constant term `1`). Checked by `decide +kernel`
  in four blocks (`gaussHurwitz_0_8`, …).
  For all `n` this is Gauss's theorem (1801) in the form `θ³ = 12(𝓗|U₄ − 2𝓗)`, with Zagier's
  weight-`3/2` Eisenstein series `𝓗 = ∑ H(n) qⁿ` (1975). Not proved here for all `n`.

So the linear flow on `T³` is governed by the lattice: shells, their sizes `r₃(n)`, and through
Gauss the class numbers of imaginary quadratic orders. A modular form sees only these shell
totals. It does not see which modes interact: the nonlinear triads `k = p + q` cut across
shells, and that additive structure is where a blow-up would live.
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace TauTrack.HurwitzQuaternions.LatticeShells

open GalerkinEnergy LatticeHeat

/-- `|k|² = ∑ |kᵢ|²` as a natural number. -/
def normSq (k : Wave) : ℕ := ∑ i, (k i).natAbs ^ 2

theorem ksq_eq_normSq (k : Wave) : ksq k = normSq k := by
  simp [ksq, normSq, Nat.cast_natAbs, sq_abs]

/-- The box `[−n, n]³`. -/
def box (n : ℕ) : Finset Wave := Fintype.piFinset fun _ => Icc (-(n : ℤ)) n

/-- **The shell `|k|² = n`**, inside the box `[−⌊√n⌋, ⌊√n⌋]³`. -/
def shell (n : ℕ) : Finset Wave := (box (Nat.sqrt n)).filter fun k => normSq k = n

/-- **`r₃(n)`**, the number of `k ∈ ℤ³` with `|k|² = n`. -/
def r3 (n : ℕ) : ℕ := #(shell n)

theorem natAbs_sq_le_normSq (k : Wave) (i : Fin 3) : (k i).natAbs ^ 2 ≤ normSq k :=
  single_le_sum (f := fun j => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem mem_box_of_normSq_le {k : Wave} {n : ℕ} (h : normSq k ≤ n) : k ∈ box (Nat.sqrt n) := by
  rw [box, Fintype.mem_piFinset]
  intro i
  have := Nat.le_sqrt'.mpr ((natAbs_sq_le_normSq k i).trans h)
  rw [mem_Icc]
  omega

theorem mem_shell_iff {k : Wave} {n : ℕ} : k ∈ shell n ↔ normSq k = n := by
  rw [shell, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_normSq_le h.le, h⟩⟩

/-! ### `θ³ = ∑ r₃(n) qⁿ` -/

theorem hasSum_fiber (φ : ℕ → ℂ) (n : ℕ) :
    HasSum (fun c : {k : Wave // normSq k = n} => φ (normSq c.1)) ((r3 n : ℂ) * φ n) := by
  let _ : Fintype {k : Wave // normSq k = n} := Fintype.subtype (shell n) fun _ => mem_shell_iff
  have e : (fun c : {k : Wave // normSq k = n} => φ (normSq c.1)) = fun _ => φ n := by
    funext c
    rw [c.2]
  rw [e]
  convert hasSum_fintype (fun _ : {k : Wave // normSq k = n} => φ n)
  rw [sum_const, card_univ, Fintype.card_of_subtype (shell n) fun _ => mem_shell_iff, nsmul_eq_mul,
    r3]

/-- **Summing by shells**: a sum over `ℤ³` of a function of `|k|²` is `∑ r₃(n) φ(n)`. -/
theorem hasSum_shells {φ : ℕ → ℂ} {a : ℂ} (h : HasSum (fun k : Wave => φ (normSq k)) a) :
    HasSum (fun n : ℕ => (r3 n : ℂ) * φ n) a :=
  ((Equiv.sigmaFiberEquiv normSq).hasSum_iff.mpr h).sigma fun n => hasSum_fiber φ n

/-- **`∑_{n ≥ 0} r₃(n) e^{−πtn} = θ(it)³`.** -/
theorem hasSum_r3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (r3 n : ℂ) * ((Real.exp (-π * t * n) : ℝ) : ℂ)) (theta3 t) := by
  refine hasSum_shells (φ := fun n => ((Real.exp (-π * t * n) : ℝ) : ℂ)) ?_
  convert hasSum_theta3 ht using 3 with k
  rw [ksq_eq_normSq]

/-! ### Two elementary laws -/

theorem cast_normSq {m : ℕ} (k : Wave) :
    ((normSq k : ℕ) : ZMod m) =
      ((k 0).natAbs : ZMod m) ^ 2 + ((k 1).natAbs : ZMod m) ^ 2 + ((k 2).natAbs : ZMod m) ^ 2 := by
  simp [normSq, Fin.sum_univ_three]

/-- **`|k|² ≠ 8m + 7`**: squares are `0, 1, 4` mod `8`. -/
theorem normSq_ne_eight_mul_add_seven (k : Wave) (m : ℕ) : normSq k ≠ 8 * m + 7 := by
  intro h
  have h8 := congrArg (Nat.cast : ℕ → ZMod 8) h
  have h7 : ((8 * m + 7 : ℕ) : ZMod 8) = 7 := by
    push_cast
    rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_add]
  rw [cast_normSq, h7] at h8
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  exact key _ _ _ h8

/-- **`r₃(8m + 7) = 0`.** -/
theorem r3_eight_mul_add_seven (m : ℕ) : r3 (8 * m + 7) = 0 := by
  rw [r3, card_eq_zero, eq_empty_iff_forall_notMem]
  intro k hk
  exact normSq_ne_eight_mul_add_seven k m (mem_shell_iff.mp hk)

theorem normSq_two_mul (j : Wave) : normSq (fun i => 2 * j i) = 4 * normSq j := by
  simp [normSq, Int.natAbs_mul, mul_pow, mul_sum]

/-- If `|k|² ≡ 0 mod 4`, every coordinate of `k` is even. -/
theorem even_of_normSq {k : Wave} {n : ℕ} (h : normSq k = 4 * n) (i : Fin 3) : 2 ∣ k i := by
  have h4 := congrArg (Nat.cast : ℕ → ZMod 4) h
  have h0 : ((4 * n : ℕ) : ZMod 4) = 0 := by
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  rw [cast_normSq, h0] at h4
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 → 2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by
    decide
  have hk := key _ _ _ h4
  have hi : ((2 * (k i).natAbs : ℕ) : ZMod 4) = 0 := by
    push_cast
    fin_cases i
    exacts [hk.1, hk.2.1, hk.2.2]
  rw [ZMod.natCast_eq_zero_iff] at hi
  omega

/-- **`r₃(4n) = r₃(n)`.** -/
theorem r3_four_mul (n : ℕ) : r3 (4 * n) = r3 n := by
  symm
  refine card_nbij' (fun j => fun i => 2 * j i) (fun k => fun i => k i / 2) (fun j hj => ?_)
    (fun k hk => ?_) (fun j _ => ?_) (fun k hk => ?_)
  · rw [mem_coe, mem_shell_iff, normSq_two_mul, mem_shell_iff.mp hj]
  · have hk' := mem_shell_iff.mp hk
    have e : (fun i => 2 * (k i / 2)) = k := by
      funext i
      exact Int.mul_ediv_cancel' (even_of_normSq hk' i)
    rw [mem_coe, mem_shell_iff]
    show normSq (fun i => k i / 2) = n
    have := normSq_two_mul (fun i => k i / 2)
    rw [e, hk'] at this
    omega
  · funext i
    simp
  · have hk' := mem_shell_iff.mp hk
    funext i
    exact Int.mul_ediv_cancel' (even_of_normSq hk' i)

/-! ### Gauss and the Hurwitz class numbers -/

theorem r3_zero : r3 0 = 1 := by decide +kernel
theorem r3_one : r3 1 = 6 := by decide +kernel
theorem r3_two : r3 2 = 12 := by decide +kernel
theorem r3_three : r3 3 = 8 := by decide +kernel

/-- `r₃(n) = 12(H(4n) − 2H(n))` for `n ∈ [a, b)`, checked by `decide +kernel`. Kernel memory is
per declaration, so the range is split into blocks. -/
def GaussHurwitz (a b : ℕ) : Prop := ∀ n ∈ Ico a b,
    (r3 n : ℚ) = 12 * (TauCeti.hurwitzClassNumber (4 * n) - 2 * TauCeti.hurwitzClassNumber n)

theorem gaussHurwitz_0_8 : GaussHurwitz 0 8 := by
  unfold GaussHurwitz
  decide +kernel

theorem gaussHurwitz_8_16 : GaussHurwitz 8 16 := by
  unfold GaussHurwitz
  decide +kernel

theorem gaussHurwitz_16_24 : GaussHurwitz 16 24 := by
  unfold GaussHurwitz
  decide +kernel

theorem gaussHurwitz_24_32 : GaussHurwitz 24 32 := by
  unfold GaussHurwitz
  decide +kernel

/-- **`r₃(n) = 12(H(4n) − 2H(n))` for `n < 32`** (Gauss; Zagier's `𝓗`). -/
theorem r3_eq_hurwitz {n : ℕ} (hn : n < 32) :
    (r3 n : ℚ) = 12 * (TauCeti.hurwitzClassNumber (4 * n) - 2 * TauCeti.hurwitzClassNumber n) := by
  rcases lt_or_ge n 8 with h1 | h1
  · exact gaussHurwitz_0_8 n (mem_Ico.mpr ⟨Nat.zero_le _, h1⟩)
  rcases lt_or_ge n 16 with h2 | h2
  · exact gaussHurwitz_8_16 n (mem_Ico.mpr ⟨h1, h2⟩)
  rcases lt_or_ge n 24 with h3 | h3
  · exact gaussHurwitz_16_24 n (mem_Ico.mpr ⟨h2, h3⟩)
  · exact gaussHurwitz_24_32 n (mem_Ico.mpr ⟨h3, hn⟩)

end TauTrack.HurwitzQuaternions.LatticeShells
