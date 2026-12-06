# The lattice blackboard: three pictures and their equations

Pictures: `docs/figures/s56_lattice_blackboard.html` (open in a browser; everything is computed on the page).
Made 27 Nov 2026 at the author's request, with the equations of the curves written out so that each picture can be
recalled exactly.

Grades: `[Lean]` proved in the corpus, `[hand]` not formalised, `[drawn]` a choice made for the picture.

## 0. The objects

| object | equation |
|---|---|
| the curve `E_ρ` | `y² + y = x³` |
| its lattice | `ℤ[ω]`, `ω = e^{2πi/3} = (−1 + √−3)/2`, `ω² + ω + 1 = 0` |
| a lattice point | `u + vω`, drawn at the point `(u − v/2, v·√3/2)` of the plane |
| its norm (squared length) | `N(u + vω) = u² − uv + v²` |
| the green points | `1 + 3ℤ[ω]`: `u ≡ 1`, `v ≡ 0 (mod 3)` |
| the form of the curve | `η(3z)²η(9z)² = q·∏(1 − q^{3n})²(1 − q^{9n})² = q − 2q⁴ − q⁷ + 5q¹³ + 4q¹⁶ − 7q¹⁹ + …` |

The same green points in the coordinates used in Lean: `α = (A + B√−27)/2` with `A = 2u − v`, `B = v/3`, so
`A² + 27B² = 4N(α)` and `A ≡ 2 (mod 3)`.

## 1. The circle: the curve is a sum of two lattice points

- **The circle.** `x² + y² = p`, radius `√p`.
- **On it.** For a prime `p ≡ 1 (mod 3)`: twelve lattice points, of which two are green, `α` and `ᾱ`.
  For `p ≡ 2 (mod 3)`: none.
- **The orange bar.** `a_p = α + ᾱ = 2u − v = A`. `[Lean]` `coeff_eta27Series_prime`.
- **The count.** `#{(x, y) ∈ 𝔽_p² : y² + y = x³} = p − a_p`. `[Lean]` `frobeniusTrace_curve27_eq_coeff`,
  `modularity_curve27`.

| `p` | `α = u + vω` | `a_p` | points of the curve |
|---|---|---|---|
| 7 | `1 + 3ω` | −1 | 8 |
| 13 | `4 + 3ω` | 5 | 8 |
| 19 | `−2 + 3ω` | −7 | 26 |
| 31 | `1 + 6ω` | −4 | 35 |
| 37 | `7 + 3ω` | 11 | 26 |
| 43 | `7 + 6ω` | 8 | 35 |

(`a_7`, `a_13`, `a_19` are in Lean, `coeff_eta27Series_small`; every row was recomputed by script on 27 Nov 2026,
points counted directly, and the page computes them again.)

**The three weights on the same two points.**

| weight | sum over the circle | what it is |
|---|---|---|
| `1` | the number of lattice points of norm `N` | the theta series `Θ_hex` of the lattice |
| `α` | `α + ᾱ = a_p` | the curve |
| `α²` | `α² + ᾱ² = a_p² − 2p` | the surface `E × E`, transcendental part |

## 2. The four curves at one point

Write `α = √p·e^{iθ}`. The six eigenvalues of Frobenius on `H²(E × E)`, divided by `p`:

| class | curve on `E × E` | equation of the curve | eigenvalue / `p` |
|---|---|---|---|
| 1 | `E × 0` | `{(P, O)}` | `1` |
| 2 | `0 × E` | `{(O, P)}` | `1` |
| 3 | the diagonal `Δ` | `{(P, P)}` | `1` (`= α·ᾱ/p`) |
| 4 | the graph `Γ_ω` | `{(P, [ω]P)}`, `[ω](x, y) = (ωx, y)` | `1` if `p ≡ 1`, `−1` if `p ≡ 2 (mod 3)` |
| 5, 6 | none (transcendental) | — | `e^{2iθ}`, `e^{−2iθ}` (`= α²/p`, `ᾱ²/p`) |

- **The trace.** `2p + a_p² = 3p + (p/3)·p + (α² + ᾱ²)`. `[Lean]` `kunnethTrace_curve27`, for every prime `p ≠ 3`.
- **The transcendental part as a form.** `F = η(3z)²η(9z)²·Θ_hex(3z) = q + 4q⁴ − 13q⁷ − q¹³ + 16q¹⁶ + 11q¹⁹ + …`,
  with `c_F(p) = α² + ᾱ²`. `[Lean]` `coeff_eta27HexSeries_prime`.
- **`[ω]` is an automorphism of the curve:** `(ωx)³ = x³`. `[hand]` here.
- That class `k` in the table is the class of that curve (Künneth and the cycle class map) is `[hand]`. The values
  at `p ≡ 2 (mod 3)` for classes 5, 6 (`+1` and `−1`) are `[hand]`.

## 3. The spiral

- **The map.** Multiplication by `α`: turn by `θ`, stretch by `√p`. This is Frobenius on the lattice.
- **Ring `n`.** The `n + 1` points `αʲ·ᾱⁿ⁻ʲ = p^{n/2}·e^{i(2j − n)θ}`, `j = 0, …, n`: the eigenvalues of Frobenius on
  `H¹(E)^{⊗n}`, the point `j` with multiplicity `C(n, j)`.
- **The strands.** For `m = 0, 1, 2, …` and `t ≥ m`:

  `z_m(t) = p^{t/2}·e^{i(t − 2m)θ}` (multiply by `α`), and its mirror `z̄_m(t)` (multiply by `ᾱ`).

  In polar form each is a logarithmic spiral: `r = p^m·e^{bφ}` with `b = ln p / (2θ)`.
- **The crossings.** `z_m(t)` meets the positive real axis at `t = 2m`, at the point `p^m`. There `j = n/2`: the
  Hodge classes on ring `n = 2m`, `C(2m, m)` of them in `H¹(E)^{⊗2m}`: 2, 6, 20, …
- **The outer rung.** `α^n + ᾱ^n = c_n(p)`, with `c_0 = 2`, `c_1 = a_p`, `c_{n+1} = a_p·c_n − p·c_{n−1}`.
- `[drawn]`: the page spaces the rings evenly (`r = n·const`) so that six rings fit; the true radius is `p^{n/2}`.
- `[hand]` when written; the rungs are now in Lean (`rung_frobenius`, `rung_three`, `rung_four`; `docs/batches/S56-progress.md`).

## 4. Moments (the vector-field reading)

- **The field.** `V_k(z) = zᵏ` on the plane, sampled at the green points. It winds `k` times round the origin.
- **The moment on the circle of norm `N`.**

  `M_k(N) = Σ_{α ∈ 1 + 3ℤ[ω], N(α) = N} αᵏ = N^{k/2}·Σ e^{ik·arg α}`.

- **The forms.** `F_k(z) = Σ_N M_k(N)·q^N`: `F_0`-type is the theta series, `F_1 = η(3z)²η(9z)²` `[Lean]`,
  `F_2 = η(3z)²η(9z)²·Θ_hex(3z)` `[Lean]`, `F_3`, `F_4` `[Lean]` (`rung_three`, `rung_four`).
- **Two expansions.** In the radius: the `q`-series. In the angle: the moments `k`. Together, the lattice in polar
  coordinates.

## 5. The shear

Direction of 27 Nov 2026: read the action as a shear, or a transformation of that kind.

- **The shear.** `τ ↦ τ + b` on the upper half-plane; on the lattice `ℤ + ℤτ` it is the shear
  `(x, y) ↦ (x + b·y, y)`. In the corpus: "monodromy = shear" (S48 stage 9).
- **What it does to a lattice series.** With `q = e^{2πiτ}`, the term of a point of norm `N` is multiplied by
  `e^{2πi·bN}`. For `b = 1` nothing changes. For `b = 1/3` each term is multiplied by a cube root of unity that
  depends only on `N (mod 3)`.
- **So.** Averaging over the shears `b = 0, 1/3, 2/3` picks out the points with `N ≡ 1 (mod 3)`, and `η(3z)²η(9z)²`
  has only those terms (`coeff_eta27Series_of_mod_three` `[Lean]`). A fractional shear is a twist by a character.
  `[hand]` as a statement about the transformation; proposed as a rung for S56.
