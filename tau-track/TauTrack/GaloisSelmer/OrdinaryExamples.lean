module

public import TauTrack.GaloisSelmer.RibetOrdinary
public import TauTrack.EisensteinCongruences.FiveFourCongruence
public import TauTrack.EisensteinCongruences.ElevenFourEigen
import Mathlib.Tactic.NormNum.Prime

/-!
# Both examples are ordinary at `ℓ`

Step 3 (c) of S74 for `5.4.a.a` mod 13 and `11.4.a.a` mod 61. The congruences of `EisensteinCongruences/`
(`FiveFour.congruence13`, `ElevenFour.congruence61`) hold at every `n ≥ 1`, in particular at
`n = ℓ`. So `a_ℓ ≡ σ₃(ℓ) = 1 + ℓ³ ≡ 1`, a unit at the congruence prime: both forms are ordinary at
`ℓ`.

* **`five_four_ordinary`**: `a₁₃(5.4.a.a) ≡ 1 (mod 13)` (the value is `−38`).
* **`eleven_four_ordinary`**: `h(61) + 8·G₂(61) ≡ 1 (mod 61)`, i.e. `a₆₁(11.4.a.a) ≡ 1` under
  `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8` (the value is `420 + 184√3`).

With Wiles's ordinary shape (cited), `ρ_f|_{D_ℓ}` has a stable line with inertia acting by `χ³`,
whose reduction `ω³` is not `1` on inertia. That is the hypothesis of
`ribet_class_res_eq_zero_of_eigenline` for the `χ̄⁻³` class (sub character `1`).
-/

@[expose] public section

namespace TauTrack.GaloisSelmer

theorem sigma_three_prime {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.sigma 3 p : ℤ) = 1 + (p : ℤ) ^ 3 := by
  rw [ArithmeticFunction.sigma_apply, hp.sum_divisors]
  push_cast
  ring

/-- **`5.4.a.a` is ordinary at `13`**: `a₁₃ ≡ 1 (mod 13)`. -/
theorem five_four_ordinary : TauTrack.EisensteinCongruences.FiveFour.newform5 13 ≡ 1 [ZMOD 13] := by
  refine (TauTrack.EisensteinCongruences.FiveFour.congruence13 (by norm_num)).trans ?_
  rw [sigma_three_prime (by norm_num), show TauTrack.EisensteinCongruences.FiveFour.s3b 13 = 0 by
    simp [TauTrack.EisensteinCongruences.FiveFour.s3b]]
  decide

/-- **`11.4.a.a` is ordinary at `61`**: `a₆₁ ≡ 1` at the prime `(61, √3 − 8)`. -/
theorem eleven_four_ordinary :
    TauTrack.EisensteinCongruences.ElevenFour.hI 61 + 8 * TauTrack.EisensteinCongruences.ElevenFour.G2 61 ≡ 1 [ZMOD 61] := by
  refine (TauTrack.EisensteinCongruences.ElevenFour.congruence61 (by norm_num)).trans ?_
  rw [sigma_three_prime (by norm_num), show TauTrack.EisensteinCongruences.ElevenFour.s3b 61 = 0 by
    simp [TauTrack.EisensteinCongruences.ElevenFour.s3b]]
  decide

end TauTrack.GaloisSelmer
