module

public import TauTrack.BSDLadder.Newform37Shells
public import Mathlib.Tactic

/-!
# The shells of the four lattices of level 37 up to `Q = 100`, and product tables to `q⁵⁰`

The theta series `θ_A, θ_B, θ_C, θ_D` of the four lattices of the genus of level 37
(`LevelThirtySeven/Theta.lean`) are modular forms of weight 2 on `Γ₀(37)`. A weight-16 identity on
`Γ₀(37)` is decided by the Sturm bound from the coefficients `q⁰, …, q⁵⁰`
(`16·[SL₂(ℤ) : Γ₀(37)]/12 = 16·38/12`, rounded down to 50). This file gives the integer data for
it; the identity itself is `X0ThirtySevenCurve.lean`.

* `shells_gramA_50`, `shells_gramB_50`, `shells_gramC_50`, `shells_gramD_50`: **`r_L(2m)` for
  `m ≤ 50`** and the four lattices, counted by the kernel over boxes `|xᵢ| ≤ bᵢ` large enough by
  `Gram37.coord_sq_le` (`n·Aᵢᵢ < 37(bᵢ + 1)²`), in blocks of shells; below `m = 13` (for `A`,
  `B`) and `m = 41` (for `C`, `D`) the earlier counts of `LevelThirtySeven/Shells.lean` and
  `Newform37Shells.lean` are reused.
* `cv`, `th`: the Cauchy product and `θ = q d/dq` on coefficient sequences.
* `tAA_spec`, …, `tR_spec`: **each product table is the Cauchy product of its two factor tables**
  up to `q⁵⁰`, one kernel check per product (no nested products are evaluated), for
  `g₄ = −9θ_A² + 11θ_Aθ_B + 3θ_Aθ_C − θ_B² + 3θ_Bθ_C − 3θ_C²`, `φ₂ = θ_C − θ_D`,
  `h = φ₂·θg₄ − 2g₄·θφ₂` and the two sides of `4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)`.
* `table50`: **`4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` up to `q⁵⁰`**, an identity of integer tables (the
  largest entries are about `5·10¹³`, in `4g₄³ − 4g₄φ₂⁴ + φ₂⁶`).

The tables were computed in exact integer arithmetic (Python, to `q⁶⁰`); every entry is checked
here by the kernel. Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols TauCeti.IntegralLattice

namespace TauTrack.BSDLadder.X0ThirtySeven

open TauTrack.BSDLadder.Newform37

/-! ## Shells -/

/-- `r_A(2m)` for `m = 0, …, 50`. -/
def shellsA50 : List ℕ := [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16, 28,
  20, 24, 24, 40, 14, 28, 20, 40, 12, 48, 16, 42, 36, 36, 32, 66, 2, 40, 32, 60, 16, 64, 40, 48, 52,
  48, 36, 88, 30, 62]

/-- `r_B(2m)` for `m = 0, …, 50`. -/
def shellsB50 : List ℕ := [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12, 28,
  22, 24, 12, 40, 24, 28, 30, 36, 24, 48, 24, 42, 30, 36, 32, 58, 0, 40, 40, 60, 34, 64, 24, 60, 52,
  48, 30, 80, 42, 62]

/-- `r_C(2m)` for `m = 0, …, 50`. -/
def shellsC50 : List ℕ := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14,
  24, 24, 34, 20, 40, 18, 32, 16, 36, 24, 36, 16, 50, 48, 36, 34, 74, 0, 40, 42, 60, 16, 58, 34, 44,
  40, 44, 24, 96, 30, 64]

/-- `r_D(2m)` for `m = 0, …, 50`. -/
def shellsD50 : List ℕ := [1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24, 10, 14, 10, 26, 14, 38, 14, 32,
  18, 14, 16, 40, 20, 24, 34, 40, 12, 60, 24, 34, 18, 36, 30, 50, 2, 40, 30, 60, 34, 70, 30, 64, 64,
  52, 42, 72, 42, 60]

theorem shellCount_gramA_50a : ∀ m : ℕ, 13 ≤ m → m < 26 →
    shellCount gramA.G 5 3 2 1 (2 * (m : ℤ)) = shellsA50.getD m 0 := by decide +kernel

theorem shellCount_gramA_50b : ∀ m : ℕ, 26 ≤ m → m < 38 →
    shellCount gramA.G 6 4 2 2 (2 * (m : ℤ)) = shellsA50.getD m 0 := by decide +kernel

theorem shellCount_gramA_50c : ∀ m : ℕ, 38 ≤ m → m < 51 →
    shellCount gramA.G 7 5 3 2 (2 * (m : ℤ)) = shellsA50.getD m 0 := by decide +kernel

theorem shellCount_gramB_50a : ∀ m : ℕ, 13 ≤ m → m < 26 →
    shellCount gramB.G 3 3 3 2 (2 * (m : ℤ)) = shellsB50.getD m 0 := by decide +kernel

theorem shellCount_gramB_50b : ∀ m : ℕ, 26 ≤ m → m < 38 →
    shellCount gramB.G 4 4 4 2 (2 * (m : ℤ)) = shellsB50.getD m 0 := by decide +kernel

theorem shellCount_gramB_50c : ∀ m : ℕ, 38 ≤ m → m < 45 →
    shellCount gramB.G 4 4 4 3 (2 * (m : ℤ)) = shellsB50.getD m 0 := by decide +kernel

theorem shellCount_gramB_50d : ∀ m : ℕ, 45 ≤ m → m < 51 →
    shellCount gramB.G 5 5 4 3 (2 * (m : ℤ)) = shellsB50.getD m 0 := by decide +kernel

theorem shellCount_gramC_50 : ∀ m : ℕ, 41 ≤ m → m < 51 →
    shellCount gramC.G 7 4 3 3 (2 * (m : ℤ)) = shellsC50.getD m 0 := by decide +kernel

theorem shellCount_gramD_50 : ∀ m : ℕ, 41 ≤ m → m < 51 →
    shellCount gramD.G 5 5 4 2 (2 * (m : ℤ)) = shellsD50.getD m 0 := by decide +kernel

theorem shellsA_eq : ∀ m < 13, shellsA.getD m 0 = shellsA50.getD m 0 := by decide

theorem shellsB_eq : ∀ m < 13, shellsB.getD m 0 = shellsB50.getD m 0 := by decide

theorem shellsC40_eq : ∀ m < 41, shellsC40.getD m 0 = shellsC50.getD m 0 := by decide

theorem shellsD40_eq : ∀ m < 41, shellsD40.getD m 0 = shellsD50.getD m 0 := by decide

/-- A shell is the count over a box, when the box is large enough. -/
theorem rep_of_count (c : Gram37) {L : List ℕ} {m : ℕ} (b0 b1 b2 b3 : ℕ)
    (h0 : ((2 * m : ℕ) : ℤ) * c.A 0 0 < 37 * ((b0 : ℤ) + 1) ^ 2)
    (h1 : ((2 * m : ℕ) : ℤ) * c.A 1 1 < 37 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : ((2 * m : ℕ) : ℤ) * c.A 2 2 < 37 * ((b2 : ℤ) + 1) ^ 2)
    (h3 : ((2 * m : ℕ) : ℤ) * c.A 3 3 < 37 * ((b3 : ℤ) + 1) ^ 2)
    (hc : shellCount c.G b0 b1 b2 b3 (2 * (m : ℤ)) = L.getD m 0) :
    c.lattice.representationNumber (2 * m) = L.getD m 0 := by
  have h := c.representationNumber_eq_shellCount (2 * m) b0 b1 b2 b3 h0 h1 h2 h3
  push_cast at h
  rw [h, hc]

/-- **The shells of `A`**: `r_A(2m)` for `m ≤ 50`. -/
theorem shells_gramA_50 (m : ℕ) (hm : m < 51) :
    gramA.lattice.representationNumber (2 * m) = shellsA50.getD m 0 := by
  rcases lt_or_ge m 13 with h1 | h1
  · rw [shells_gramA m h1, shellsA_eq m h1]
  rcases lt_or_ge m 26 with h2 | h2
  · exact rep_of_count gramA 5 3 2 1 (by simp [gramA]; omega) (by simp [gramA]; omega)
      (by simp [gramA]; omega) (by simp [gramA]; omega) (shellCount_gramA_50a m h1 h2)
  rcases lt_or_ge m 38 with h3 | h3
  · exact rep_of_count gramA 6 4 2 2 (by simp [gramA]; omega) (by simp [gramA]; omega)
      (by simp [gramA]; omega) (by simp [gramA]; omega) (shellCount_gramA_50b m h2 h3)
  · exact rep_of_count gramA 7 5 3 2 (by simp [gramA]; omega) (by simp [gramA]; omega)
      (by simp [gramA]; omega) (by simp [gramA]; omega) (shellCount_gramA_50c m h3 hm)

/-- **The shells of `B`**: `r_B(2m)` for `m ≤ 50`. -/
theorem shells_gramB_50 (m : ℕ) (hm : m < 51) :
    gramB.lattice.representationNumber (2 * m) = shellsB50.getD m 0 := by
  rcases lt_or_ge m 13 with h1 | h1
  · rw [shells_gramB m h1, shellsB_eq m h1]
  rcases lt_or_ge m 26 with h2 | h2
  · exact rep_of_count gramB 3 3 3 2 (by simp [gramB]; omega) (by simp [gramB]; omega)
      (by simp [gramB]; omega) (by simp [gramB]; omega) (shellCount_gramB_50a m h1 h2)
  rcases lt_or_ge m 38 with h3 | h3
  · exact rep_of_count gramB 4 4 4 2 (by simp [gramB]; omega) (by simp [gramB]; omega)
      (by simp [gramB]; omega) (by simp [gramB]; omega) (shellCount_gramB_50b m h2 h3)
  rcases lt_or_ge m 45 with h4 | h4
  · exact rep_of_count gramB 4 4 4 3 (by simp [gramB]; omega) (by simp [gramB]; omega)
      (by simp [gramB]; omega) (by simp [gramB]; omega) (shellCount_gramB_50c m h3 h4)
  · exact rep_of_count gramB 5 5 4 3 (by simp [gramB]; omega) (by simp [gramB]; omega)
      (by simp [gramB]; omega) (by simp [gramB]; omega) (shellCount_gramB_50d m h4 hm)

/-- **The shells of `C`**: `r_C(2m)` for `m ≤ 50`. -/
theorem shells_gramC_50 (m : ℕ) (hm : m < 51) :
    gramC.lattice.representationNumber (2 * m) = shellsC50.getD m 0 := by
  rcases lt_or_ge m 41 with h1 | h1
  · rw [shells_gramC_40 m h1, shellsC40_eq m h1]
  · exact rep_of_count gramC 7 4 3 3 (by simp [gramC]; omega) (by simp [gramC]; omega)
      (by simp [gramC]; omega) (by simp [gramC]; omega) (shellCount_gramC_50 m h1 hm)

/-- **The shells of `D`**: `r_D(2m)` for `m ≤ 50`. -/
theorem shells_gramD_50 (m : ℕ) (hm : m < 51) :
    gramD.lattice.representationNumber (2 * m) = shellsD50.getD m 0 := by
  rcases lt_or_ge m 41 with h1 | h1
  · rw [shells_gramD_40 m h1, shellsD40_eq m h1]
  · exact rep_of_count gramD 5 5 4 2 (by simp [gramD]; omega) (by simp [gramD]; omega)
      (by simp [gramD]; omega) (by simp [gramD]; omega) (shellCount_gramD_50 m h1 hm)

/-! ## Product tables -/

/-- The Cauchy product of two coefficient sequences. -/
def cv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- `θ = q d/dq` on coefficient sequences. -/
def th (a : ℕ → ℤ) (n : ℕ) : ℤ := n * a n

/-- A table of natural numbers as a sequence of integers. -/
def zN (L : List ℕ) (n : ℕ) : ℤ := L.getD n 0

/-- A table of integers as a sequence. -/
def zT (L : List ℤ) (n : ℕ) : ℤ := L.getD n 0

/-- The coefficients of `θ_A²` up to `q⁵⁰`. -/
def tAA : List ℤ := [1, 4, 8, 16, 24, 32, 56, 72, 104, 148, 168, 256, 312, 384, 480, 560, 712, 888,
  1088, 1192, 1512, 1656, 2072, 2240, 2696, 2852, 3592, 3736, 4352, 4544, 5376, 5552, 6632, 6760,
  7952, 8048, 9552, 8972, 11200, 10968, 12776, 12520, 14880, 13864, 17176, 16040, 19208, 18312,
  22216, 19836, 25184]

/-- The coefficients of `θ_Aθ_B` up to `q⁵⁰`. -/
def tAB : List ℤ := [1, 2, 4, 10, 16, 32, 48, 70, 100, 136, 196, 234, 332, 380, 520, 616, 772, 840,
  1128, 1192, 1564, 1694, 2052, 2220, 2800, 2798, 3520, 3634, 4380, 4452, 5556, 5372, 6652, 6554,
  7736, 7796, 9632, 9046, 10984, 10792, 12756, 12334, 15104, 13964, 17112, 16420, 19280, 18286,
  22688, 20260, 24988]

/-- The coefficients of `θ_Aθ_C` up to `q⁵⁰`. -/
def tAC : List ℤ := [1, 4, 6, 8, 16, 22, 46, 80, 84, 152, 188, 244, 364, 350, 502, 610, 816, 866,
  1144, 1094, 1580, 1676, 2070, 2160, 2796, 2940, 3564, 3668, 4248, 4440, 5472, 5448, 6628, 6604,
  7860, 7490, 9468, 9046, 11060, 11042, 12900, 12388, 15086, 13994, 17188, 16496, 19144, 18084,
  22308, 20700, 25102]

/-- The coefficients of `θ_B²` up to `q⁵⁰`. -/
def tBB : List ℤ := [1, 0, 4, 4, 16, 16, 44, 52, 104, 124, 200, 228, 360, 392, 556, 608, 848, 888,
  1208, 1240, 1600, 1668, 2140, 2088, 2816, 2760, 3408, 3532, 4384, 4232, 5472, 5256, 6480, 6652,
  7952, 7560, 9648, 9120, 10912, 10968, 12944, 12004, 15132, 14000, 16928, 16688, 19152, 18084,
  22888, 20652, 24708]

/-- The coefficients of `θ_Bθ_C` up to `q⁵⁰`. -/
def tBC : List ℤ := [1, 2, 2, 6, 16, 18, 42, 42, 100, 116, 216, 214, 364, 418, 578, 606, 856, 834,
  1232, 1270, 1556, 1694, 2138, 2044, 2804, 2734, 3408, 3534, 4408, 4316, 5532, 5288, 6332, 6566,
  7920, 7694, 9580, 9120, 10808, 10926, 12940, 12286, 15186, 13798, 17108, 16752, 19336, 18078,
  22844, 20816, 24954]

/-- The coefficients of `θ_C²` up to `q⁵⁰`. -/
def tCC : List ℤ := [1, 4, 4, 0, 12, 28, 36, 64, 72, 92, 260, 176, 372, 380, 604, 700, 944, 740,
  1208, 1212, 1568, 1728, 1996, 2168, 2752, 2860, 3316, 3408, 4292, 4456, 5772, 5432, 6528, 6312,
  7796, 7324, 9416, 9120, 10972, 11116, 12696, 12392, 15492, 14132, 17124, 16904, 19352, 17912,
  22872, 21148, 24764]

/-- The coefficients of `g₄ = −9θ_A² + 11θ_Aθ_B + 3θ_Aθ_C − θ_B² + 3θ_Bθ_C − 3θ_C²` up to `q⁵⁰`. -/
def tG4 : List ℤ := [4, -8, -20, 4, 4, 84, 136, 244, 396, 568, 876, 888, 1552, 1496, 2272, 2676,
  3420, 3240, 4912, 4600, 6700, 6988, 8420, 8280, 12264, 10792, 13952, 14200, 17720, 16744, 22956,
  19780, 26300, 25176, 29528, 29344, 39232, 36776, 41800, 41588, 51820, 47836, 61432, 55808, 68236,
  68604, 77440, 73004, 93576, 84788, 99380]

/-- The coefficients of `φ₂ = θ_C − θ_D` up to `q⁵⁰`. -/
def tPhi : List ℤ := [0, 2, -4, -6, 4, -4, 12, -2, 0, 12, 8, -10, -12, -4, 4, 12, -8, 0, -24, 0, -8,
  6, 20, 4, 0, -2, 8, -18, -4, 12, -24, -8, 16, 30, 0, 4, 24, -2, 0, 12, 0, -18, -12, 4, -20, -24,
  -8, -18, 24, -12, 4]

/-- The coefficients of `φ₂·θg₄` up to `q⁵⁰`. -/
def tX1 : List ℤ := [0, 0, -16, -48, 232, 192, 576, -32, -2816, -3552, -11040, -13904, -31480,
  -26960, -39456, -53904, -10992, -100928, -37504, -49808, -7760, -39536, 128448, -240048, 226336,
  49360, 86592, -160256, 434168, -189344, 915776, 23536, 80160, 21744, 1316448, -825360, 1540112, 0,
  543616, -781424, 226144, -896896, 621904, -549568, -1089480, -568960, 3753856, -3291680, -2546256,
  -229072, 294800]

/-- The coefficients of `g₄·θφ₂` up to `q⁵⁰`. -/
def tX2 : List ℤ := [0, 8, -48, -48, 376, 128, 192, -640, -3456, -1344, -6240, -5984, -6248, 960,
  14816, 18384, 46576, 21776, 80704, 68352, 119440, 99848, 183424, 51264, 215648, 100440, 67328,
  21152, 16744, 58496, 150784, 29040, -262432, -114936, -132704, -318720, -452048, -405224, -803840,
  -729280, -1343584, -803784, -1541200, -527152, -1492440, -219440, -372672, 271648, -1998000,
  886064, -144400]

/-- The coefficients of `h = φ₂·θg₄ − 2g₄·θφ₂` up to `q⁵⁰`. -/
def tH : List ℤ := [0, -16, 80, 48, -520, -64, 192, 1248, 4096, -864, 1440, -1936, -18984, -28880,
  -69088, -90672, -104144, -144480, -198912, -186512, -246640, -239232, -238400, -342576, -204960,
  -151520, -48064, -202560, 400680, -306336, 614208, -34544, 605024, 251616, 1581856, -187920,
  2444208, 810448, 2151296, 677136, 2913312, 710672, 3704304, 504736, 1895400, -130080, 4499200,
  -3834976, 1449744, -2001200, 583600]

/-- The coefficients of `h²` up to `q⁵⁰`. -/
def tHH : List ℤ := [0, 0, 256, -2560, 4864, 24320, -78848, -66304, 255040, 153600, 607232,
  -1113600, -4173312, 1289472, -555776, 7488512, 24239744, 10430720, 55224832, -429312, -168524032,
  -294073344, -657648896, -783385600, -629997248, -259603712, 1785990912, 5873048576, 11805468928,
  22136481024, 36171412480, 54908624896, 83103972736, 114418529792, 152816023040, 200553940992,
  251936559616, 301081893376, 359026799872, 394106250240, 424287646080, 460680137216, 426730582528,
  411182999808, 346577509632, 232219365376, 59317927168, -89748131584, -496510429312, -720917202688,
  -1196006353920]

/-- The coefficients of `φ₂²` up to `q⁵⁰`. -/
def tP2 : List ℤ := [0, 0, 4, -16, -8, 64, -12, 32, -40, -160, 184, -176, -88, -16, 172, 336, 192,
  -384, -120, 208, -32, 144, -532, 624, -280, -48, -584, -640, 40, 480, 1032, 336, 688, -912, -560,
  -240, -64, 0, 496, 112, -1344, 64, 1100, 1152, -360, 192, 408, -32, 1360, -464, -1300]

/-- The coefficients of `φ₂⁴` up to `q⁵⁰`. -/
def tP4 : List ℤ := [0, 0, 0, 0, 16, -128, 192, 768, -2080, -384, 2944, -2048, 11472, -10624,
  -16512, 30336, -32288, 14976, -12288, -42624, 143328, 3840, -47296, -51840, -49632, 38144, 73664,
  -326784, 115248, 224000, 194496, 70016, -765952, 274560, 56320, 514688, -148320, 0, 71616, 332544,
  -640256, -1322112, 16320, -273792, 1881008, 229632, 1064384, -1076224, 6816, -755072, -780480]

/-- The coefficients of `φ₂⁶` up to `q⁵⁰`. -/
def tP6 : List ℤ := [0, 0, 0, 0, 0, 0, 64, -768, 2688, 2048, -30528, 39936, 76672, -185856, 95808,
  -171008, -149760, 1790208, -1951872, -409344, 2411136, -5125120, 8233344, -7021056, -9572992,
  24932352, -11016576, 12776960, -7863168, -42884352, 47596864, 193536, -52445184, 12896512,
  -4298880, 96884736, 116040704, -254375424, 21842304, -20612608, 125107200, 77147904, -395528000,
  209280768, 236338176, 202471680, -494890368, -422393088, -214308096, 1124186880, 103418112]

/-- The coefficients of `g₄²` up to `q⁵⁰`. -/
def tG2 : List ℤ := [16, -64, -96, 352, 368, 448, -400, -3552, -5488, -9792, -7824, -1664, 30368,
  96064, 208944, 439648, 739504, 1273920, 2013472, 3121792, 4639728, 6744768, 9550624, 13195584,
  18223040, 24274240, 32428832, 42285696, 55308672, 70279808, 90779056, 112907296, 142897136,
  175984768, 219390688, 265765952, 328854336, 392264512, 478645152, 567918304, 685272240, 802662912,
  964235792, 1118089408, 1330418000, 1538301696, 1811351968, 2077001696, 2439941664, 2775857344,
  3236286432]

/-- The coefficients of `g₄³` up to `q⁵⁰`. -/
def tG3 : List ℤ := [64, -384, -192, 3520, 384, -7488, -14720, -29952, 24960, 115072, 254208,
  375744, 216256, -403392, -2491008, -5661888, -11205696, -16817664, -17791232, -8367168, 33885888,
  131499904, 343066752, 739761600, 1453919808, 2659732032, 4616035200, 7726944640, 12460253376,
  19603556352, 30046165632, 45156550080, 66533311296, 96584504640, 137953511040, 194567974848,
  270987919744, 373145811840, 508574622336, 686450090432, 918432407616, 1217825161536,
  1603646163136, 2093834517120, 2717742929280, 3500949306048, 4486222654080, 5707843607040,
  7232362366848, 9100358862336, 11410862673984]

/-- The coefficients of `g₄φ₂⁴` up to `q⁵⁰`. -/
def tGP4 : List ℤ := [0, 0, 0, 0, 64, -640, 1472, 4160, -18752, 1344, 51712, -26688, 59264, -148096,
  -317312, 506432, -211648, 341440, 650624, -503296, 2487936, -1589120, -1735104, -5381248,
  -3062336, 3915712, -5974464, 14607808, -6408320, 12424320, 24905024, -13839168, -4594944, 931328,
  -27910912, 29903616, 47632640, -152604672, 66026304, -120722816, 52757120, 11754880, -42690112,
  -52089408, 296301696, 222507200, -109878336, -53068224, -330789312, 323428288, 88541632]

/-- The coefficients of `4g₄³ − 4g₄φ₂⁴ + φ₂⁶` up to `q⁵⁰`. -/
def tIn : List ℤ := [256, -1536, -768, 14080, 1280, -27392, -64704, -137216, 177536, 456960, 779456,
  1649664, 704640, -1207040, -8598976, -24844288, -44125952, -66846208, -75719296, -31864832,
  128002944, 527230976, 1387440768, 2973550336, 5818355584, 10648197632, 18477022080, 30862124288,
  49858783616, 78321643776, 120132639296, 180681750528, 266099179776, 386347189760, 551921388928,
  778249169664, 1083877189120, 1492939290624, 2034056226432, 2746262640384, 3673643709184,
  4871330774528, 6414359884992, 8375755706880, 10870022848512, 14003109667072, 17944835239296,
  22831164307968, 28930558316544, 36401265923072, 45643199947520]

/-- The coefficients of `φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` up to `q⁵⁰`. -/
def tR : List ℤ := [0, 0, 1024, -10240, 19456, 97280, -315392, -265216, 1020160, 614400, 2428928,
  -4454400, -16693248, 5157888, -2223104, 29954048, 96958976, 41722880, 220899328, -1717248,
  -674096128, -1176293376, -2630595584, -3133542400, -2519988992, -1038414848, 7143963648,
  23492194304, 47221875712, 88545924096, 144685649920, 219634499584, 332415890944, 457674119168,
  611264092160, 802215763968, 1007746238464, 1204327573504, 1436107199488, 1576425000960,
  1697150584320, 1842720548864, 1706922330112, 1644731999232, 1386310038528, 928877461504,
  237271708672, -358992526336, -1986041717248, -2883668810752, -4784025415680]


theorem tAA_spec : ∀ n ≤ 50, cv (zN shellsA50) (zN shellsA50) n = zT tAA n := by decide +kernel

theorem tAB_spec : ∀ n ≤ 50, cv (zN shellsA50) (zN shellsB50) n = zT tAB n := by decide +kernel

theorem tAC_spec : ∀ n ≤ 50, cv (zN shellsA50) (zN shellsC50) n = zT tAC n := by decide +kernel

theorem tBB_spec : ∀ n ≤ 50, cv (zN shellsB50) (zN shellsB50) n = zT tBB n := by decide +kernel

theorem tBC_spec : ∀ n ≤ 50, cv (zN shellsB50) (zN shellsC50) n = zT tBC n := by decide +kernel

theorem tCC_spec : ∀ n ≤ 50, cv (zN shellsC50) (zN shellsC50) n = zT tCC n := by decide +kernel

theorem tG4_spec : ∀ n ≤ 50, -9 * zT tAA n + 11 * zT tAB n + 3 * zT tAC n - zT tBB n +
    3 * zT tBC n - 3 * zT tCC n = zT tG4 n := by decide +kernel

theorem tPhi_spec : ∀ n ≤ 50, zN shellsC50 n - zN shellsD50 n = zT tPhi n := by decide +kernel

theorem tX1_spec : ∀ n ≤ 50, cv (zT tPhi) (th (zT tG4)) n = zT tX1 n := by decide +kernel

theorem tX2_spec : ∀ n ≤ 50, cv (zT tG4) (th (zT tPhi)) n = zT tX2 n := by decide +kernel

theorem tH_spec : ∀ n ≤ 50, zT tX1 n - 2 * zT tX2 n = zT tH n := by decide +kernel

theorem tHH_spec : ∀ n ≤ 50, cv (zT tH) (zT tH) n = zT tHH n := by decide +kernel

theorem tP2_spec : ∀ n ≤ 50, cv (zT tPhi) (zT tPhi) n = zT tP2 n := by decide +kernel

theorem tP4_spec : ∀ n ≤ 50, cv (zT tP2) (zT tP2) n = zT tP4 n := by decide +kernel

theorem tP6_spec : ∀ n ≤ 50, cv (zT tP4) (zT tP2) n = zT tP6 n := by decide +kernel

theorem tG2_spec : ∀ n ≤ 50, cv (zT tG4) (zT tG4) n = zT tG2 n := by decide +kernel

theorem tG3_spec : ∀ n ≤ 50, cv (zT tG2) (zT tG4) n = zT tG3 n := by decide +kernel

theorem tGP4_spec : ∀ n ≤ 50, cv (zT tG4) (zT tP4) n = zT tGP4 n := by decide +kernel

theorem tIn_spec : ∀ n ≤ 50, 4 * zT tG3 n - 4 * zT tGP4 n + zT tP6 n = zT tIn n := by
  decide +kernel

theorem tR_spec : ∀ n ≤ 50, cv (zT tP2) (zT tIn) n = zT tR n := by decide +kernel

/-- **The weight-16 identity on the tables**: `4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` up to `q⁵⁰`. -/
theorem table50 : ∀ n ≤ 50, 4 * zT tHH n = zT tR n := by decide +kernel

end TauTrack.BSDLadder.X0ThirtySeven
