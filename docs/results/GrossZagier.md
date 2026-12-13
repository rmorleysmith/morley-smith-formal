### `GrossZagier`: definite-quaternion heights, composite-level Tunnell–Waldspurger, and quaternary genus-2 identities

Extends Gross's (1987) definite-quaternion height-pairing and Rankin–Selberg trace factorization to composite level `N = 32` using the Pizer orders `R₁, R₂` of reduced discriminant `32` (index `16` in the Hurwitz maximal order), proving the unconditional Tunnell–Waldspurger central `L`-value ratio for squarefree `n ≡ 3 (mod 8)`, explicit quaternary genus-2 Gram-count identities, and Klein-quadric all-`D` weighted cancellation at level `37`.

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| Gross (1987) Proposition 6.4 at level `32` and unconditional Tunnell–Waldspurger central `L`-value formula for squarefree `n ≡ 3 (mod 8)`. | `TauTrack.GrossZagier.GrossHeightTunnell.coeff32_grossTheta32_eq_grossTraceRHS`, `TauTrack.GrossZagier.TunnellWaldspurger.tunnell_waldspurger_mod8_eq_3` | `GrossZagier/TunnellWaldspurger.lean` | Lean | S85 |
| Genus-2 quaternary Gram-count identities and Klein-quadric (`Λ² ℤ⁴`) signed-permutation cancellation at level `37`. | `TauTrack.GrossZagier.BochererBridge.yoshidaCoeff37b_principalMat`, `TauTrack.GrossZagier.OrbitalBocherer37.yoshidaDiag37aCoeff_eq_yoshidaCoeff37a`, `TauTrack.GrossZagier.TunnellCongruentNumber.yoshidaCusp32Coeff_principalMat` | `GrossZagier/OrbitalBocherer37.lean` | Lean | S89 |
