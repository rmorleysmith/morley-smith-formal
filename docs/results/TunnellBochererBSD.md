### `TunnellBochererBSD`: Tunnell's congruent-number criterion (`n ≡ 3 mod 8`) and explicit quaternary theta/Gram-count identities

Packaged Comparator entry (`Challenge.lean` imports only Mathlib; `Solution.lean` proves all nine statements). Registered on the Palomar Registry. Tunnell (1983), Waldspurger (1981), and Gross (1987) are the substantive classical sources; Yoshida (1980) and Böcherer (1986) are cited as background for the explicit level-32 and level-37 quaternary theta and Gram-count identities (built at level `32` from the Pizer orders `R₁, R₂` of reduced discriminant `32` and index `16` in the Hurwitz maximal order).

| Result | Lean | File | Grade | Batch |
|---|---|---|---|---|
| Unconditional central `L`-value ratio `(√n · F_n(1)) / (√3 · F_3(1)) = (2B(n) − A(n))² / 16` for all squarefree `n ≡ 3 (mod 8)`. | `TunnellBochererBSD.tunnell_waldspurger_central_L_ratio` | `TunnellBochererBSD/Solution.lean` | Lean | S89 |
| Explicit level-32 quaternary theta combination `yoshida32` (vanishing in genera `0, 1`, boundary pinch limit, non-vanishing on `ℍ₂`) and principal Gram-count central-value identity `yoshidaCoeff32`. | `TunnellBochererBSD.yoshida_genus_two_birth_and_bocherer_32` | `TunnellBochererBSD/Solution.lean` | Lean | S89 |
