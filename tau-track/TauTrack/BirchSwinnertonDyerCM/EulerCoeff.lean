module

public import TauTrack.CMCurves.Modularity32
public import TauTrack.BirchSwinnertonDyerCM.Curve27
public import TauTrack.BirchSwinnertonDyerCM.EulerCoeffCurve

/-!
# The Euler factors of `L(E, s)` for `y² + y = x³`, `y² = x³ − x` and 11a2; BSD for 27a3 from four inputs

Input A of `BirchSwinnertonDyerCM/Curve27.lean` (`EulerFactors27`: the coefficients of Mathlib's Euler product
`E.LFunction` at prime powers) is discharged here, from the general evaluation of
`ArithmeticFunction.eulerProduct` (`BirchSwinnertonDyerCM/EulerCoeffLocal.lean`) and of the `L`-function of an equation
over `ℤ` at a prime (`BirchSwinnertonDyerCM/EulerCoeffCurve.lean`).

* `eulerFactors27 : EulerFactors27`: for `E : y² + y = x³` over `ℚ`,
  `a(p) = a_p`, `a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)` for `p ≠ 3` (`a_p` the trace of Frobenius
  of `y² + y = x³` over `𝔽_p`), and `a(3^{e+1}) = 0`.
* `LFunction_curve27_prime`: `a(p) = [q^p] η(3z)²η(9z)²` for every prime `p` (with S54's
  `frobeniusTrace_curve27_eq_coeff`; at `p = 3` both sides are 0).
* `LFunction_eq_coeff_of_hecke`: under `Hecke27` alone, `E.LFunction n = [qⁿ] η(3z)²η(9z)²` for
  every `n`.
* `BSDInputs27Four`, `birchSwinnertonDyer_27a3_of_four`: **BSD for 27a3 from four inputs**
  (`hecke`, `realPeriod`, `centralValue`, `sha`).
* The same Euler factors for `y² = x³ − x` (`E32Q`, additive at 2): `LFunction_E32Q_prime`,
  `LFunction_E32Q_prime_pow_add_two`, `LFunction_E32Q_two_pow`, `LFunction_E32Q_prime_eq_coeff`.
* For 11a2 (`E11Q` of S48) at the primes of good reduction: `LFunction_E11Q_prime`,
  `LFunction_E11Q_prime_pow_add_two`. The factor at 11 (split multiplicative reduction) is not
  treated: `BirchSwinnertonDyerCM/EulerCoeffCurve.lean` covers good and additive reduction only.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.WorkedExamples PowerSeries

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.BirchSwinnertonDyer TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.CMCurves

/-- A prime does not divide (a sign times) a power of a different prime. -/
theorem not_natCast_dvd_of_natAbs_eq_pow {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q)
    {k : ℤ} (hk : k.natAbs = q ^ n) : ¬ (p : ℤ) ∣ k := by
  intro hd
  have h1 : p ∣ q ^ n := hk ▸ Int.natCast_dvd.mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))

/-! ### `y² + y = x³` -/

theorem map_curve27a3_zmod (p : ℕ) [Fact p.Prime] :
    curve27a3.map (Int.castRingHom (ZMod p)) = curve27 (ZMod p) := by
  ext <;> simp [curve27]

theorem not_dvd_Δ_curve27a3 {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : ¬ (p : ℤ) ∣ curve27a3.Δ := by
  rw [Δ_curve27a3]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 3) hp Nat.prime_three h3 (by norm_num)

/-- **`a(p) = a_p`** for `p ≠ 3`. -/
theorem LFunction_E27Q_prime (p : ℕ) [hp : Fact p.Prime] (h3 : p ≠ 3) :
    E27Q.LFunction p = (curve27 (ZMod p)).frobeniusTrace := by
  rw [← map_curve27a3_zmod]
  exact LFunction_baseChange_prime curve27a3 p (not_dvd_Δ_curve27a3 hp.out h3)

/-- **`a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`** for `p ≠ 3`. -/
theorem LFunction_E27Q_prime_pow_add_two (p : ℕ) [hp : Fact p.Prime] (h3 : p ≠ 3) (e : ℕ) :
    E27Q.LFunction (p ^ (e + 2)) =
      (curve27 (ZMod p)).frobeniusTrace * E27Q.LFunction (p ^ (e + 1)) -
        p * E27Q.LFunction (p ^ e) := by
  rw [← map_curve27a3_zmod]
  exact LFunction_baseChange_prime_pow_add_two curve27a3 p (not_dvd_Δ_curve27a3 hp.out h3) e

/-- **`a(3^{e+1}) = 0`**: additive reduction at 3 (`Δ = −27`, `c₄ = 0`). -/
theorem LFunction_E27Q_three_pow (e : ℕ) : E27Q.LFunction (3 ^ (e + 1)) = 0 := by
  have h := LFunction_baseChange_prime_pow_succ_of_additive curve27a3 3 Nat.prime_three
    (by rw [Δ_curve27a3]; norm_num) (by simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]) (by rw [Δ_curve27a3]; norm_num) e
  exact_mod_cast h

/-- **Input A of `BirchSwinnertonDyerCM/Curve27.lean`, proved.** -/
theorem eulerFactors27 : EulerFactors27 where
  good_one p _ h3 := LFunction_E27Q_prime p h3
  good p _ h3 e := LFunction_E27Q_prime_pow_add_two p h3 e
  bad e := LFunction_E27Q_three_pow e

/-- For every prime `p`, the `p`-th coefficient of `L(E, s)` is that of `η(3z)²η(9z)²`. -/
theorem LFunction_curve27_prime (p : ℕ) [hp : Fact p.Prime] :
    E27Q.LFunction p = coeff p eta27Series := by
  rcases eq_or_ne p 3 with rfl | h3
  · have h := LFunction_E27Q_three_pow 0
    rw [zero_add, pow_one] at h
    have h' := coeff_eta27Series_three_pow 0
    rw [zero_add, pow_one] at h'
    rw [h, h']
  · rw [LFunction_E27Q_prime p h3, frobeniusTrace_curve27_eq_coeff]

/-- **Modularity in the coefficient form of TauCeti's statement, from `Hecke27` alone**:
`E.LFunction n = [qⁿ] η(3z)²η(9z)²` for every `n`. -/
theorem LFunction_eq_coeff_of_hecke (hH : Hecke27) (n : ℕ) :
    E27Q.LFunction n = coeff n eta27Series :=
  LFunction_eq_coeff eulerFactors27 hH n

/-- **The inputs of BSD for 27a3 after the Euler factors are proved**: four. -/
structure BSDInputs27Four : Prop where
  /-- Form side: `η(3z)²η(9z)²` is a Hecke eigenform. -/
  hecke : Hecke27
  /-- The real period of the minimal model: `Ω = √3·Γ(1/3)³/(2π)`. -/
  realPeriod : E27Q.minimalRealPeriod = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)
  /-- The central value: `L(f, 1) = √3·Γ(1/3)³/(18π)`. -/
  centralValue : Lf27 1 = ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (18 * Real.pi) : ℝ) : ℂ)
  /-- The Shafarevich–Tate group is trivial. -/
  sha : Nat.card E27Q.sha = 1

/-- **BSD for 27a3 (`y² + y = x³`) from four inputs.** -/
theorem birchSwinnertonDyer_27a3_of_four (h : BSDInputs27Four) : E27Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_27a3 ⟨eulerFactors27, h.hecke, h.realPeriod, h.centralValue, h.sha⟩

/-! ### `y² = x³ − x` -/

/-- `y² = x³ − x` over `ℤ` (Cremona 32a2). -/
abbrev curve32Int : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

/-- `y² = x³ − x` over `ℚ`. -/
noncomputable abbrev E32Q : WeierstrassCurve ℚ := curve32Int.baseChange ℚ

theorem Δ_curve32Int : curve32Int.Δ = 64 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem c₄_curve32Int : curve32Int.c₄ = 48 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem map_curve32Int_zmod (p : ℕ) [Fact p.Prime] :
    curve32Int.map (Int.castRingHom (ZMod p)) = curve32 (ZMod p) := by
  ext <;> simp [curve32]

theorem not_dvd_Δ_curve32Int {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬ (p : ℤ) ∣ curve32Int.Δ := by
  rw [Δ_curve32Int]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 6) hp Nat.prime_two h2 (by norm_num)

/-- **`a(p) = a_p`** for `y² = x³ − x` and `p ≠ 2`. -/
theorem LFunction_E32Q_prime (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    E32Q.LFunction p = (curve32 (ZMod p)).frobeniusTrace := by
  rw [← map_curve32Int_zmod]
  exact LFunction_baseChange_prime curve32Int p (not_dvd_Δ_curve32Int hp.out h2)

/-- **`a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`** for `y² = x³ − x` and `p ≠ 2`. -/
theorem LFunction_E32Q_prime_pow_add_two (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (e : ℕ) :
    E32Q.LFunction (p ^ (e + 2)) =
      (curve32 (ZMod p)).frobeniusTrace * E32Q.LFunction (p ^ (e + 1)) -
        p * E32Q.LFunction (p ^ e) := by
  rw [← map_curve32Int_zmod]
  exact LFunction_baseChange_prime_pow_add_two curve32Int p (not_dvd_Δ_curve32Int hp.out h2) e

/-- **`a(2^{e+1}) = 0`** for `y² = x³ − x`: additive reduction at 2 (`Δ = 64`, `c₄ = 48`). -/
theorem LFunction_E32Q_two_pow (e : ℕ) : E32Q.LFunction (2 ^ (e + 1)) = 0 := by
  have h := LFunction_baseChange_prime_pow_succ_of_additive curve32Int 2 Nat.prime_two
    (by rw [Δ_curve32Int]; norm_num) (by rw [c₄_curve32Int]; norm_num)
    (by rw [Δ_curve32Int]; norm_num) e
  exact_mod_cast h

/-- For every odd prime `p`, the `p`-th coefficient of `L(y² = x³ − x, s)` is that of
`η(4z)²η(8z)²`. -/
theorem LFunction_E32Q_prime_eq_coeff (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    E32Q.LFunction p = coeff p eta32Series := by
  rw [LFunction_E32Q_prime p h2, frobeniusTrace_curve32_eq_coeff]

/-! ### 11a2, at the primes of good reduction -/

theorem not_dvd_Δ_curve11a2 {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    ¬ (p : ℤ) ∣ curve11a2.Δ := by
  rw [Δ_curve11a2]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 5) hp (by norm_num) h11 (by norm_num)

/-- **`a(p) = a_p`** for 11a2 and `p ≠ 11`. -/
theorem LFunction_E11Q_prime (p : ℕ) [hp : Fact p.Prime] (h11 : p ≠ 11) :
    E11Q.LFunction p = (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace :=
  LFunction_baseChange_prime curve11a2 p (not_dvd_Δ_curve11a2 hp.out h11)

/-- **`a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`** for 11a2 and `p ≠ 11`. -/
theorem LFunction_E11Q_prime_pow_add_two (p : ℕ) [hp : Fact p.Prime] (h11 : p ≠ 11) (e : ℕ) :
    E11Q.LFunction (p ^ (e + 2)) =
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace * E11Q.LFunction (p ^ (e + 1)) -
        p * E11Q.LFunction (p ^ e) :=
  LFunction_baseChange_prime_pow_add_two curve11a2 p (not_dvd_Δ_curve11a2 hp.out h11) e

end TauTrack.BirchSwinnertonDyerCM
