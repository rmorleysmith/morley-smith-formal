module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# The zeros of `E_{p−1}` modulo `p` for `p = 13, 17, 19, 23`: curves with `p + 1` points

`EisensteinLine/Table.lean` puts the zeros of `E_k` on the `j`-line: at a zero of `E₁₂`,
`691·j = 432000`; at a zero of `E₁₆`, `j = 0` or `3617·j = 3456000`; at a zero of `E₁₈`,
`j = 1728` or `43867·j = 9504000`; at a zero of `E₂₂`, `j = 0`, `j = 1728` or `77683·j = 35424000`.
Reduce at `p = k + 1`:

| `p` | `j` at the zeros of `E_{p−1}`, mod `p` | a curve `y² = x³ + ax + b` with that `j` and `p + 1` points |
|---|---|---|
| 13 | `5` | `y² = x³ + x + 4` |
| 17 | `0`, `8` | `y² = x³ + 1`, `y² = x³ + x + 1` |
| 19 | `18`, `7` | `y² = x³ + x`, `y² = x³ + 2x + 3` |
| 23 | `0`, `3`, `19` | `y² = x³ + 1`, `y² = x³ + x`, `y² = x³ + x + 2` |

Each curve has `p + 1` points over `𝔽_p` (`p` affine points and the point at infinity), so its trace
of Frobenius is `0`: it is supersingular. The `j`-invariant of `y² = x³ + ax + b` is
`1728·4a³/(4a³ + 27b²)`. So the denominators `691, 3617, 43867, 77683` of the `j`-values are the
numerators of `B_k/(2k)`, and modulo `p = k + 1` the zeros of `E_k` are supersingular
`j`-invariants. This is Deligne's theorem that `E_{p−1}` reduces to the Hasse invariant
(Serre, *Congruences et formes modulaires*, Sém. Bourbaki 416, 1972; Kaneko–Zagier,
*Supersingular j-invariants, hypergeometric series, and Atkin's orthogonal polynomials*, 1998),
checked here at `p = 13, 17, 19, 23`. A script (`scripts/numerics/s55_supersingular.py`) checks that these
are all the supersingular `j`-invariants for those `p`.

S55 step 7, continued (`docs/batches/S55-progress.md`).
-/

@[expose] public section

namespace TauTrack.EisensteinLine

/-- The affine points of `y² = x³ + ax + b` over `ZMod p`. -/
def affineCount (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  (Finset.univ.filter fun q : ZMod p × ZMod p ↦ q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b).card

/-- `p = 13`: the zero of `E₁₂` (`691·j = 432000`) reduces to `j = 5`, the `j`-invariant of the
supersingular curve `y² = x³ + x + 4`. -/
theorem jZero_pointCount_thirteen :
    (691 : ZMod 13) * 5 = 432000 ∧ (1728 * 4 * 1 ^ 3 : ZMod 13) = 5 * (4 * 1 ^ 3 + 27 * 4 ^ 2) ∧
      affineCount 13 1 4 = 13 := by
  decide

/-- `p = 17`: the zeros of `E₁₆` reduce to `j = 0` and `j = 8`. -/
theorem jZero_pointCount_seventeen :
    (3617 : ZMod 17) * 8 = 3456000 ∧ affineCount 17 0 1 = 17 ∧
      (1728 * 4 * 1 ^ 3 : ZMod 17) = 8 * (4 * 1 ^ 3 + 27 * 1 ^ 2) ∧ affineCount 17 1 1 = 17 := by
  decide

/-- `p = 19`: the zeros of `E₁₈` reduce to `j = 1728 = 18` and `j = 7`. -/
theorem jZero_pointCount_nineteen :
    (1728 : ZMod 19) = 18 ∧ affineCount 19 1 0 = 19 ∧
      (43867 : ZMod 19) * 7 = 9504000 ∧
      (1728 * 4 * 2 ^ 3 : ZMod 19) = 7 * (4 * 2 ^ 3 + 27 * 3 ^ 2) ∧ affineCount 19 2 3 = 19 := by
  decide

/-- `p = 23`: the zeros of `E₂₂` reduce to `j = 0`, `j = 1728 = 3` and `j = 19`. -/
theorem jZero_pointCount_twentyThree :
    affineCount 23 0 1 = 23 ∧ (1728 : ZMod 23) = 3 ∧ affineCount 23 1 0 = 23 ∧
      (77683 : ZMod 23) * 19 = 35424000 ∧
      (1728 * 4 * 1 ^ 3 : ZMod 23) = 19 * (4 * 1 ^ 3 + 27 * 2 ^ 2) ∧ affineCount 23 1 2 = 23 := by
  decide

end TauTrack.EisensteinLine
