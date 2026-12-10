module

public import TauTrack.GaloisSelmer.KummerLine

/-!
# The Selmer line: data and the two examples (S74 §3j)

For `5.4.a.a` mod 13 (`ψ = ω⁹`) and `11.4.a.a` mod 61 (`ψ = ω⁵⁷`) the `ω⁻³` plane
`H¹(G_{ℚ,S}, κ(ψ))` is spanned by the Kummer classes `c₁`, `c₂` of
`W₁ = kummerW ℓ 4 P₁ ζ` and `W₂ = kummerW ℓ 4 P₂ ζ` (`KummerPlane.lean`). Here the Selmer group
strict at `ℓ` is located inside that plane: it is the line `⟨[x c₁ + c₂]⟩`, with `x = 3` for
`ℓ = 13` and `x = 31` for `ℓ = 61`.

The arithmetic input is one congruence each: `W₂ W₁ˣ gˡ ≡ 1` modulo `ℓ λ²`, `λ = 1 − ζ`, with
`g = 3` (`ℓ = 13`) and `g = 25` (`ℓ = 61`), written as `1 + ℓ (1 − ζ)² β(ζ)` modulo `ℓ²`. It is
checked by the kernel on lists of residues modulo `ℓ²` (`thirteen_line_lists`,
`sixtyOne_line_lists`). For `ℓ = 61` the two Kummer products are checked first, in twelve blocks
of five factors each (`lKummerFrom_of_blocks`), so that no single kernel check needs more than
about 5 GB.

## Main results

* `selmerH1_strict_five_four_nine`: `Sel_strict = ⟨[3 c₁ + c₂]⟩`, of order `13`.
* `selmerH1_strict_eleven_four_fiftySeven`: `Sel_strict = ⟨[31 c₁ + c₂]⟩`, of order `61`.
* `natCard_selmerH1_strict_five_four_nine`, `natCard_selmerH1_strict_eleven_four_fiftySeven`: the
  orders, with no hypothesis on a nonzero class.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain

open scoped Pointwise IntermediateField

namespace TauTrack.GaloisSelmer

section Data

/-- `β` for `ℓ = 13`: `W₂ W₁³ 3¹³ = 1 + 13 (1 − ζ)² β(ζ)` modulo `169`. -/
def thirteenLineβ : List ℕ := [8, 10, 2, 10, 6, 9, 0, 5, 4, 4, 7, 0, 0]

/-- **The congruence for `ℓ = 13`**, on lists of residues modulo `169` and `ζ¹³ − 1`. -/
theorem thirteen_line_lists :
    lMulMod 13 169 (lMulMod 13 169 (lKummer 13 169 4 thirteenP₂)
      (lPow 13 169 6 (lKummer 13 169 4 thirteenP₁) 3)) (lPow 13 169 6 [3] 13) =
    lMod 169 (lAdd [1] (lMulMod 13 169 [13, 143, 13] thirteenLineβ)) := by
  decide +kernel

/-- `W₁ = kummerW 61 4 (1 + ζ)` modulo `61²` and `ζ⁶¹ − 1`. -/
def sixtyOneW₁ : List ℕ :=
  [2520, 1706, 1440, 3054, 2188, 654, 654, 1954, 494, 999, 3217, 1706, 3217, 3404, 135, 860,
    1954, 2188, 860, 2063, 419, 3404, 1440, 999, 419, 3337, 2063, 494, 3054, 135, 3337, 3337,
    135, 3054, 494, 2063, 3337, 419, 999, 1440, 3404, 419, 2063, 860, 2188, 1954, 860, 135,
    3404, 3217, 1706, 3217, 999, 494, 1954, 654, 654, 2188, 3054, 1440, 1706]

/-- `W₂ = kummerW 61 4 (η₀ − 1)` modulo `61²` and `ζ⁶¹ − 1`. -/
def sixtyOneW₂ : List ℕ :=
  [2468, 1346, 3352, 2614, 1895, 703, 703, 3571, 2993, 1239, 648, 1346, 648, 804, 3185, 878,
    3571, 1895, 878, 386, 449, 804, 3352, 1239, 449, 186, 386, 2993, 2614, 3185, 186, 186, 3185,
    2614, 2993, 386, 186, 449, 1239, 3352, 804, 449, 386, 878, 1895, 3571, 878, 3185, 804, 648,
    1346, 648, 1239, 2993, 3571, 703, 703, 1895, 2614, 3352, 1346]


/-- `β` for `ℓ = 61`: `W₂ W₁³¹ 25⁶¹ = 1 + 61 (1 − ζ)² β(ζ)` modulo `3721`. -/
def sixtyOneLineβ : List ℕ :=
  [6, 19, 45, 28, 12, 10, 22, 25, 35, 58, 31, 11, 2, 13, 54, 40, 17, 56, 40, 58, 56, 13, 44, 27,
    51, 20, 23, 33, 0, 58, 0, 9, 48, 44, 47, 23, 5, 28, 3, 52, 60, 48, 9, 37, 5, 25, 51, 46, 0,
    26, 59, 42, 38, 41, 35, 43, 4, 27, 7, 0, 0]

/-! ### The two Kummer products for `ℓ = 61`, in blocks

Each product has sixty factors. Checked at once, one product needs about 30 GB of kernel memory
(about half a gigabyte per factor). Here it is cut into twelve blocks of five factors, each block
its own declaration, so the memory is freed between blocks: about 5 GB each. The lists
`sixtyOneBlocks₁`, `sixtyOneBlocks₂` hold the partial products `D_k` over `c ∈ [5k + 1, 60]`,
from `D_0 = W` to `D_12 = 1`; they were computed by a replica of the list functions in Python and
are checked here by the kernel. -/

/-- The Kummer product over `c ∈ [s, s + n)`, starting from `init`. -/
def lKummerFrom (ℓ m a : ℕ) (P : List (ℤ × ℕ)) (s n : ℕ) (init : List ℕ) : List ℕ :=
  (List.range' s n).foldr
    (fun c acc ↦ lMulMod ℓ m (lPow ℓ m 8 (lSparse ℓ m P c) (lExpo ℓ a c)) acc) init

theorem lKummer_eq_lKummerFrom (ℓ m a : ℕ) (P : List (ℤ × ℕ)) :
    lKummer ℓ m a P = lKummerFrom ℓ m a P 1 (ℓ - 1) [1] := rfl

theorem lKummerFrom_add (ℓ m a : ℕ) (P : List (ℤ × ℕ)) (s n₁ n₂ : ℕ) (init : List ℕ) :
    lKummerFrom ℓ m a P s (n₁ + n₂) init =
      lKummerFrom ℓ m a P s n₁ (lKummerFrom ℓ m a P (s + n₁) n₂ init) := by
  simp only [lKummerFrom, ← List.range'_append_1, List.foldr_append]

/-- **Blocks of five.** If `B` lists partial products, each obtained from the next by five
factors, and ends in `[1]`, then the whole product is `B₀`. -/
theorem lKummerFrom_of_blocks {ℓ m a : ℕ} {P : List (ℤ × ℕ)} (B : List (List ℕ)) (N : ℕ)
    (hN : B.getD N [] = [1])
    (h : ∀ k < N, lKummerFrom ℓ m a P (5 * k + 1) 5 (B.getD (k + 1) []) = B.getD k []) :
    lKummerFrom ℓ m a P 1 (5 * N) [1] = B.getD 0 [] := by
  have key : ∀ j ≤ N, lKummerFrom ℓ m a P (5 * (N - j) + 1) (5 * j) [1] = B.getD (N - j) [] := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, hN]; rfl
    | succ j ih =>
      intro hj
      have hk : N - j = N - (j + 1) + 1 := by omega
      rw [show 5 * (j + 1) = 5 + 5 * j by ring, lKummerFrom_add,
        show 5 * (N - (j + 1)) + 1 + 5 = 5 * (N - j) + 1 by omega, ih (by omega), hk]
      exact h _ (by omega)
  simpa using key N le_rfl

/-- The partial products `D_0 = W₁, D_1, …, D_11, D_12 = 1` for `P₁`. -/
def sixtyOneBlocks₁ : List (List ℕ) :=
  [sixtyOneW₁,
    [1495, 920, 2769, 3282, 219, 2350, 322, 3434, 2390, 723, 3190, 2126, 599, 599, 2126, 3190,
     723, 2390, 3434, 322, 2350, 219, 3282, 2769, 920, 1495, 580, 738, 1067, 1078, 2618, 476,
     3275, 558, 1288, 3426, 217, 782, 465, 229, 3698, 2645, 1009, 912, 1009, 2645, 3698, 229, 465,
     782, 217, 3426, 1288, 558, 3275, 476, 2618, 1078, 1067, 738, 580],
    [2363, 746, 3481, 1343, 3519, 3137, 3611, 323, 155, 754, 2352, 1274, 576, 2102, 506, 1936,
     1884, 1151, 3499, 1975, 3368, 2210, 3368, 1975, 3499, 1151, 1884, 1936, 506, 2102, 576, 1274,
     2352, 754, 155, 323, 3611, 3137, 3519, 1343, 3481, 746, 2363, 2272, 2669, 2563, 2434, 889,
     241, 1331, 3019, 2096, 2096, 3019, 1331, 241, 889, 2434, 2563, 2669, 2272],
    [2592, 1841, 1254, 2992, 2571, 1195, 882, 325, 3050, 107, 2096, 1108, 685, 120, 1646, 1946,
     3128, 1202, 654, 654, 1202, 3128, 1946, 1646, 120, 685, 1108, 2096, 107, 3050, 325, 882,
     1195, 2571, 2992, 1254, 1841, 2592, 2839, 2839, 3190, 3038, 489, 3605, 2365, 1453, 1006,
     1407, 2796, 3523, 2796, 1407, 1006, 1453, 2365, 3605, 489, 3038, 3190, 2839, 2839],
    [880, 1126, 775, 667, 3353, 1407, 689, 1598, 3682, 214, 2464, 2737, 2314, 807, 1322, 3084,
     1322, 807, 2314, 2737, 2464, 214, 3682, 1598, 689, 1407, 3353, 667, 775, 1126, 880, 1631, 11,
     2498, 1007, 2091, 3499, 2823, 284, 3096, 1436, 1307, 113, 549, 3143, 3226, 3226, 3143, 549,
     113, 1307, 1436, 3096, 284, 2823, 3499, 2091, 1007, 2498, 11, 1631],
    [1958, 2904, 2274, 335, 300, 2762, 592, 2757, 71, 3575, 2097, 2097, 3575, 71, 2757, 592, 2762,
     300, 335, 2274, 2904, 1958, 3084, 2598, 1945, 1663, 45, 172, 992, 815, 248, 2438, 213, 1311,
     433, 3389, 2639, 2743, 2000, 3085, 595, 2408, 595, 3085, 2000, 2743, 2639, 3389, 433, 1311,
     213, 2438, 248, 815, 992, 172, 45, 1663, 1945, 2598, 3084],
    [756, 2541, 2675, 863, 3362, 1344, 3215, 2675, 2675, 3215, 1344, 3362, 863, 2675, 2541, 756,
     1803, 74, 2541, 863, 21, 88, 2563, 21, 3215, 74, 1245, 2831, 1245, 756, 3362, 2563, 2058,
     2058, 88, 1344, 1803, 2831, 1858, 2831, 1803, 1344, 88, 2058, 2058, 2563, 3362, 756, 1245,
     2831, 1245, 74, 3215, 21, 2563, 88, 21, 863, 2541, 74, 1803],
    [2797, 1925, 3043, 2324, 1743, 18, 2997, 984, 2618, 3628, 718, 718, 3628, 2618, 984, 2997, 18,
     1743, 2324, 3043, 1925, 2797, 3401, 751, 1744, 878, 903, 617, 418, 2943, 1262, 653, 372, 283,
     2276, 1571, 2886, 2969, 1463, 1535, 1691, 2980, 1691, 1535, 1463, 2969, 2886, 1571, 2276,
     283, 372, 653, 1262, 2943, 418, 617, 903, 878, 1744, 751, 3401],
    [2827, 1269, 1220, 46, 40, 1377, 3030, 2990, 3254, 2943, 1436, 1335, 3024, 1394, 3621, 152,
     3621, 1394, 3024, 1335, 1436, 2943, 3254, 2990, 3030, 1377, 40, 46, 1220, 1269, 2827, 3494,
     3292, 821, 761, 3237, 1772, 1160, 172, 3409, 3709, 3126, 2230, 3380, 671, 2748, 2748, 671,
     3380, 2230, 3126, 3709, 3409, 172, 1160, 1772, 3237, 761, 821, 3292, 3494],
    [2875, 2581, 2202, 3103, 2272, 534, 1479, 2259, 434, 1026, 3604, 1767, 1934, 924, 842, 51,
     2931, 1201, 2079, 2079, 1201, 2931, 51, 842, 924, 1934, 1767, 3604, 1026, 434, 2259, 1479,
     534, 2272, 3103, 2202, 2581, 2875, 1746, 2156, 2920, 2136, 2787, 365, 1212, 1022, 1217, 1596,
     3687, 1202, 3687, 1596, 1217, 1022, 1212, 365, 2787, 2136, 2920, 2156, 1746],
    [814, 3192, 1291, 541, 1005, 479, 3355, 3688, 2786, 446, 3507, 3595, 3343, 3055, 2596, 3550,
     3032, 1384, 2351, 1362, 2430, 3664, 2430, 1362, 2351, 1384, 3032, 3550, 2596, 3055, 3343,
     3595, 3507, 446, 2786, 3688, 3355, 479, 1005, 541, 1291, 3192, 814, 2474, 1511, 1931, 150,
     775, 1730, 2804, 3305, 3203, 3203, 3305, 2804, 1730, 775, 150, 1931, 1511, 2474],
    [1818, 3324, 3198, 3279, 1115, 297, 3091, 3347, 2107, 1177, 1123, 2930, 2312, 2312, 2930,
     1123, 1177, 2107, 3347, 3091, 297, 1115, 3279, 3198, 3324, 1818, 3267, 2611, 1507, 725, 3281,
     2631, 2116, 1220, 3538, 725, 2683, 2673, 1529, 1093, 3499, 127, 2455, 440, 2455, 127, 3499,
     1093, 1529, 2673, 2683, 725, 3538, 1220, 2116, 2631, 3281, 725, 1507, 2611, 3267],
    [1]]

theorem sixtyOne_block₁_0 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 0 + 1) 5
    (sixtyOneBlocks₁.getD (0 + 1) []) = sixtyOneBlocks₁.getD 0 [] := by
  decide +kernel

theorem sixtyOne_block₁_1 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 1 + 1) 5
    (sixtyOneBlocks₁.getD (1 + 1) []) = sixtyOneBlocks₁.getD 1 [] := by
  decide +kernel

theorem sixtyOne_block₁_2 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 2 + 1) 5
    (sixtyOneBlocks₁.getD (2 + 1) []) = sixtyOneBlocks₁.getD 2 [] := by
  decide +kernel

theorem sixtyOne_block₁_3 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 3 + 1) 5
    (sixtyOneBlocks₁.getD (3 + 1) []) = sixtyOneBlocks₁.getD 3 [] := by
  decide +kernel

theorem sixtyOne_block₁_4 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 4 + 1) 5
    (sixtyOneBlocks₁.getD (4 + 1) []) = sixtyOneBlocks₁.getD 4 [] := by
  decide +kernel

theorem sixtyOne_block₁_5 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 5 + 1) 5
    (sixtyOneBlocks₁.getD (5 + 1) []) = sixtyOneBlocks₁.getD 5 [] := by
  decide +kernel

theorem sixtyOne_block₁_6 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 6 + 1) 5
    (sixtyOneBlocks₁.getD (6 + 1) []) = sixtyOneBlocks₁.getD 6 [] := by
  decide +kernel

theorem sixtyOne_block₁_7 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 7 + 1) 5
    (sixtyOneBlocks₁.getD (7 + 1) []) = sixtyOneBlocks₁.getD 7 [] := by
  decide +kernel

theorem sixtyOne_block₁_8 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 8 + 1) 5
    (sixtyOneBlocks₁.getD (8 + 1) []) = sixtyOneBlocks₁.getD 8 [] := by
  decide +kernel

theorem sixtyOne_block₁_9 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 9 + 1) 5
    (sixtyOneBlocks₁.getD (9 + 1) []) = sixtyOneBlocks₁.getD 9 [] := by
  decide +kernel

theorem sixtyOne_block₁_10 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 10 + 1) 5
    (sixtyOneBlocks₁.getD (10 + 1) []) = sixtyOneBlocks₁.getD 10 [] := by
  decide +kernel

theorem sixtyOne_block₁_11 : lKummerFrom 61 3721 4 sixtyOneP₁ (5 * 11 + 1) 5
    (sixtyOneBlocks₁.getD (11 + 1) []) = sixtyOneBlocks₁.getD 11 [] := by
  decide +kernel

theorem sixtyOne_lKummer₁ : lKummer 61 3721 4 sixtyOneP₁ = sixtyOneW₁ := by
  rw [lKummer_eq_lKummerFrom, show 61 - 1 = 5 * 12 from rfl]
  refine lKummerFrom_of_blocks sixtyOneBlocks₁ 12 rfl fun k hk ↦ ?_
  exact match k, hk with
    | 0, _ => sixtyOne_block₁_0
    | 1, _ => sixtyOne_block₁_1
    | 2, _ => sixtyOne_block₁_2
    | 3, _ => sixtyOne_block₁_3
    | 4, _ => sixtyOne_block₁_4
    | 5, _ => sixtyOne_block₁_5
    | 6, _ => sixtyOne_block₁_6
    | 7, _ => sixtyOne_block₁_7
    | 8, _ => sixtyOne_block₁_8
    | 9, _ => sixtyOne_block₁_9
    | 10, _ => sixtyOne_block₁_10
    | 11, _ => sixtyOne_block₁_11
    | _ + 12, hk => absurd hk (by omega)

/-- The partial products `D_0 = W₂, D_1, …, D_11, D_12 = 1` for `P₂`. -/
def sixtyOneBlocks₂ : List (List ℕ) :=
  [sixtyOneW₂,
    [2014, 1846, 2493, 1100, 3565, 3207, 3207, 242, 354, 351, 3689, 1846, 3689, 1846, 2596, 2202,
     242, 3565, 2202, 1731, 1933, 1846, 2493, 351, 1933, 437, 1731, 354, 1100, 2596, 437, 437,
     2596, 1100, 354, 1731, 437, 1933, 351, 2493, 1846, 1933, 1731, 2202, 3565, 242, 2202, 2596,
     1846, 3689, 1846, 3689, 351, 354, 242, 3207, 3207, 3565, 1100, 2493, 1846],
    [755, 3291, 1477, 3183, 1577, 342, 342, 1984, 2990, 365, 56, 3291, 56, 3584, 1654, 1064, 1984,
     1577, 1064, 3270, 3020, 3584, 1477, 365, 3020, 1651, 3270, 2990, 3183, 1654, 1651, 1651,
     1654, 3183, 2990, 3270, 1651, 3020, 365, 1477, 3584, 3020, 3270, 1064, 1577, 1984, 1064,
     1654, 3584, 56, 3291, 56, 365, 2990, 1984, 342, 342, 1577, 3183, 1477, 3291],
    [972, 3061, 1738, 1410, 2552, 1735, 1735, 1055, 1685, 2576, 1944, 3061, 1944, 1173, 1283,
     1566, 1055, 2552, 1566, 2598, 2904, 1173, 1738, 2576, 2904, 2961, 2598, 1685, 1410, 1283,
     2961, 2961, 1283, 1410, 1685, 2598, 2961, 2904, 2576, 1738, 1173, 2904, 2598, 1566, 2552,
     1055, 1566, 1283, 1173, 1944, 3061, 1944, 2576, 1685, 1055, 1735, 1735, 2552, 1410, 1738,
     3061],
    [2359, 3573, 3512, 1819, 317, 3021, 3021, 3642, 1322, 962, 322, 3573, 322, 1908, 2030, 3325,
     3642, 317, 3325, 2851, 2124, 1908, 3512, 962, 2124, 1745, 2851, 1322, 1819, 2030, 1745, 1745,
     2030, 1819, 1322, 2851, 1745, 2124, 962, 3512, 1908, 2124, 2851, 3325, 317, 3642, 3325, 2030,
     1908, 322, 3573, 322, 962, 1322, 3642, 3021, 3021, 317, 1819, 3512, 3573],
    [2378, 510, 279, 110, 2034, 3285, 3285, 2953, 3607, 668, 2287, 510, 2287, 2195, 2542, 933,
     2953, 2034, 933, 2956, 3210, 2195, 279, 668, 3210, 2014, 2956, 3607, 110, 2542, 2014, 2014,
     2542, 110, 3607, 2956, 2014, 3210, 668, 279, 2195, 3210, 2956, 933, 2034, 2953, 933, 2542,
     2195, 2287, 510, 2287, 668, 3607, 2953, 3285, 3285, 2034, 110, 279, 510],
    [1469, 2012, 2470, 586, 167, 1624, 1624, 2186, 1734, 180, 2530, 2012, 2530, 2692, 374, 3340,
     2186, 167, 3340, 1853, 2775, 2692, 2470, 180, 2775, 2153, 1853, 1734, 586, 374, 2153, 2153,
     374, 586, 1734, 1853, 2153, 2775, 180, 2470, 2692, 2775, 1853, 3340, 167, 2186, 3340, 374,
     2692, 2530, 2012, 2530, 180, 1734, 2186, 1624, 1624, 167, 586, 2470, 2012],
    [818, 3524, 818, 1522, 250, 3275, 3275, 2255, 3434, 2240, 511, 3524, 511, 330, 929, 1743,
     2255, 250, 1743, 2236, 1216, 330, 818, 2240, 1216, 691, 2236, 3434, 1522, 929, 691, 691, 929,
     1522, 3434, 2236, 691, 1216, 2240, 818, 330, 1216, 2236, 1743, 250, 2255, 1743, 929, 330,
     511, 3524, 511, 2240, 3434, 2255, 3275, 3275, 250, 1522, 818, 3524],
    [1216, 1189, 426, 431, 2102, 1276, 1276, 2435, 2490, 1566, 1411, 1189, 1411, 1915, 2629, 3069,
     2435, 2102, 3069, 3344, 2922, 1915, 426, 1566, 2922, 3065, 3344, 2490, 431, 2629, 3065, 3065,
     2629, 431, 2490, 3344, 3065, 2922, 1566, 426, 1915, 2922, 3344, 3069, 2102, 2435, 3069, 2629,
     1915, 1411, 1189, 1411, 1566, 2490, 2435, 1276, 1276, 2102, 431, 426, 1189],
    [2086, 2987, 3343, 1610, 2275, 2621, 2621, 3617, 2093, 1892, 2152, 2987, 2152, 827, 195, 1994,
     3617, 2275, 1994, 2539, 1926, 827, 3343, 1892, 1926, 169, 2539, 2093, 1610, 195, 169, 169,
     195, 1610, 2093, 2539, 169, 1926, 1892, 3343, 827, 1926, 2539, 1994, 2275, 3617, 1994, 195,
     827, 2152, 2987, 2152, 1892, 2093, 3617, 2621, 2621, 2275, 1610, 3343, 2987],
    [210, 629, 1610, 2253, 2144, 1039, 1039, 35, 3294, 2179, 2763, 629, 2763, 2667, 2334, 823, 35,
     2144, 823, 3378, 3046, 2667, 1610, 2179, 3046, 2655, 3378, 3294, 2253, 2334, 2655, 2655,
     2334, 2253, 3294, 3378, 2655, 3046, 2179, 1610, 2667, 3046, 3378, 823, 2144, 35, 823, 2334,
     2667, 2763, 629, 2763, 2179, 3294, 35, 1039, 1039, 2144, 2253, 1610, 629],
    [19, 728, 2412, 306, 577, 2463, 2463, 153, 192, 2621, 3697, 728, 3697, 1938, 354, 1969, 153,
     577, 1969, 2615, 130, 1938, 2412, 2621, 130, 1180, 2615, 192, 306, 354, 1180, 1180, 354, 306,
     192, 2615, 1180, 130, 2621, 2412, 1938, 130, 2615, 1969, 577, 153, 1969, 354, 1938, 3697,
     728, 3697, 2621, 192, 153, 2463, 2463, 577, 306, 2412, 728],
    [1]]

theorem sixtyOne_block₂_0 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 0 + 1) 5
    (sixtyOneBlocks₂.getD (0 + 1) []) = sixtyOneBlocks₂.getD 0 [] := by
  decide +kernel

theorem sixtyOne_block₂_1 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 1 + 1) 5
    (sixtyOneBlocks₂.getD (1 + 1) []) = sixtyOneBlocks₂.getD 1 [] := by
  decide +kernel

theorem sixtyOne_block₂_2 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 2 + 1) 5
    (sixtyOneBlocks₂.getD (2 + 1) []) = sixtyOneBlocks₂.getD 2 [] := by
  decide +kernel

theorem sixtyOne_block₂_3 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 3 + 1) 5
    (sixtyOneBlocks₂.getD (3 + 1) []) = sixtyOneBlocks₂.getD 3 [] := by
  decide +kernel

theorem sixtyOne_block₂_4 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 4 + 1) 5
    (sixtyOneBlocks₂.getD (4 + 1) []) = sixtyOneBlocks₂.getD 4 [] := by
  decide +kernel

theorem sixtyOne_block₂_5 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 5 + 1) 5
    (sixtyOneBlocks₂.getD (5 + 1) []) = sixtyOneBlocks₂.getD 5 [] := by
  decide +kernel

theorem sixtyOne_block₂_6 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 6 + 1) 5
    (sixtyOneBlocks₂.getD (6 + 1) []) = sixtyOneBlocks₂.getD 6 [] := by
  decide +kernel

theorem sixtyOne_block₂_7 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 7 + 1) 5
    (sixtyOneBlocks₂.getD (7 + 1) []) = sixtyOneBlocks₂.getD 7 [] := by
  decide +kernel

theorem sixtyOne_block₂_8 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 8 + 1) 5
    (sixtyOneBlocks₂.getD (8 + 1) []) = sixtyOneBlocks₂.getD 8 [] := by
  decide +kernel

theorem sixtyOne_block₂_9 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 9 + 1) 5
    (sixtyOneBlocks₂.getD (9 + 1) []) = sixtyOneBlocks₂.getD 9 [] := by
  decide +kernel

theorem sixtyOne_block₂_10 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 10 + 1) 5
    (sixtyOneBlocks₂.getD (10 + 1) []) = sixtyOneBlocks₂.getD 10 [] := by
  decide +kernel

theorem sixtyOne_block₂_11 : lKummerFrom 61 3721 4 sixtyOneP₂ (5 * 11 + 1) 5
    (sixtyOneBlocks₂.getD (11 + 1) []) = sixtyOneBlocks₂.getD 11 [] := by
  decide +kernel

theorem sixtyOne_lKummer₂ : lKummer 61 3721 4 sixtyOneP₂ = sixtyOneW₂ := by
  rw [lKummer_eq_lKummerFrom, show 61 - 1 = 5 * 12 from rfl]
  refine lKummerFrom_of_blocks sixtyOneBlocks₂ 12 rfl fun k hk ↦ ?_
  exact match k, hk with
    | 0, _ => sixtyOne_block₂_0
    | 1, _ => sixtyOne_block₂_1
    | 2, _ => sixtyOne_block₂_2
    | 3, _ => sixtyOne_block₂_3
    | 4, _ => sixtyOne_block₂_4
    | 5, _ => sixtyOne_block₂_5
    | 6, _ => sixtyOne_block₂_6
    | 7, _ => sixtyOne_block₂_7
    | 8, _ => sixtyOne_block₂_8
    | 9, _ => sixtyOne_block₂_9
    | 10, _ => sixtyOne_block₂_10
    | 11, _ => sixtyOne_block₂_11
    | _ + 12, hk => absurd hk (by omega)

/-- **The congruence for `ℓ = 61`**, on lists of residues modulo `3721` and `ζ⁶¹ − 1`. -/
theorem sixtyOne_line_lists :
    lMulMod 61 3721 (lMulMod 61 3721 (lKummer 61 3721 4 sixtyOneP₂)
      (lPow 61 3721 6 (lKummer 61 3721 4 sixtyOneP₁) 31)) (lPow 61 3721 6 [25] 61) =
    lMod 3721 (lAdd [1] (lMulMod 61 3721 [61, 3599, 61] sixtyOneLineβ)) := by
  rw [sixtyOne_lKummer₁, sixtyOne_lKummer₂]
  decide +kernel

end Data

section Examples

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenLine : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneLine : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **`5.4.a.a` mod 13: the Selmer line.** With `S = {5, 13}`, `κ ≅ 𝔽₁₃` and `ψ = ω⁹`, let `c₁`,
`c₂` be Kummer cocycles of the `ω⁴`-projections `W₁`, `W₂` of `1 + ζ` and
`π = 2 + ζ² + ζ³ + ζ¹⁰ + ζ¹¹`. The Selmer group strict at `13` is the line `⟨[3 c₁ + c₂]⟩`, and it
has `13` elements: `W₂ W₁³ 3¹³ ≡ 1` modulo `13 λ²`. -/
theorem selmerH1_strict_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {13} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 13) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) κ (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) κ (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) =
      AddSubgroup.zmultiples ((3 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  have ht := hζ.toInteger_isPrimitiveRoot
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 13) (m := 169) (by norm_num) (by norm_num)
    (x := 3) (g := 3) (d := 143) (by norm_num) (by norm_num) thirteenLineβ thirteen_line_lists
  refine selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_five_four_nine S hκ hS hψ τ (strictAtCond S 13 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (thirteen_indep hζ) hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) thirteenLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 13)).1 hn]
  simp

/-- **The strict Selmer group of `5.4.a.a` mod 13 has `13` elements**, with no hypothesis on a
nonzero class: the Kummer cocycles exist (`exists_kummerClass`) and span the line. -/
theorem natCard_selmerH1_strict_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ]
    (hκ : Nat.card κ = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ)) =
      13 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 13
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {13} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {13} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {13} ℚ F₀
  have hℓS : ∀ v ∉ S, ((13 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 13 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 13 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  obtain ⟨X₁, hX₁0, hX₁, c₁, hc₁⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 9)
    (by norm_num) hψ thirteenP₁ thirteenB₁ 1 one_ne_zero
    (evalSparse_mul_of_forall ht thirteen_cofactor₁)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
  obtain ⟨X₂, hX₂0, hX₂, c₂, hc₂⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 9)
    (by norm_num) hψ thirteenP₂ thirteenB₂ 5 (by norm_num)
    (evalSparse_mul_of_forall ht thirteen_cofactor₂)
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 5) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
  exact (selmerH1_strict_five_four_nine S hκ hS hψ τ hζ' hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁
    hc₂).2

/-- **`11.4.a.a` mod 61: the Selmer line.** With `S = {11, 61}`, `κ ≅ 𝔽₆₁` and `ψ = ω⁵⁷`, let `c₁`,
`c₂` be Kummer cocycles of the `ω⁴`-projections `W₁`, `W₂` of `1 + ζ` and
`η₀ − 1 = ζ + ζ¹¹ + ζ⁵⁰ + ζ⁶⁰ − 1`. The Selmer group strict at `61` is the line
`⟨[31 c₁ + c₂]⟩`, and it has `61` elements: `W₂ W₁³¹ 25⁶¹ ≡ 1` modulo `61 λ²`. -/
theorem selmerH1_strict_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61] [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {61} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 61) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) κ (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) κ (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) =
      AddSubgroup.zmultiples ((31 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 := by
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  have ht := hζ.toInteger_isPrimitiveRoot
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 61) (m := 3721) (by norm_num) (by norm_num)
    (x := 31) (g := 25) (d := 3599) (by norm_num) (by norm_num) sixtyOneLineβ sixtyOne_line_lists
  refine selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_eleven_four_fiftySeven S hκ hS hψ τ (strictAtCond S 61 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (sixtyOne_indep hζ) hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) sixtyOneLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 61)).1 hn]
  simp

/-- **The strict Selmer group of `11.4.a.a` mod 61 has `61` elements**, with no hypothesis on a
nonzero class: the Kummer cocycles exist (`exists_kummerClass`) and span the line. -/
theorem natCard_selmerH1_strict_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61]
    [Finite κ]
    (hκ : Nat.card κ = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ)) =
      61 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 61
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {61} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {61} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {61} ℚ F₀
  have hℓS : ∀ v ∉ S, ((61 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun v hv ↦
    natCast_notMem_asIdeal_rat (by norm_num) fun h ↦ hv ((hS v).2 (Or.inr h))
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ 61 (hℓS v hv) Q
  have hζ' := IsCyclotomicExtension.zeta_spec 61 ℚ F₀
  have ht := hζ'.toInteger_isPrimitiveRoot
  obtain ⟨X₁, hX₁0, hX₁, c₁, hc₁⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 57)
    (by norm_num) hψ sixtyOneP₁ sixtyOneB₁ 1 one_ne_zero
    (evalSparse_mul_of_forall ht sixtyOne_cofactor₁)
    (fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
  obtain ⟨X₂, hX₂0, hX₂, c₂, hc₂⟩ := exists_kummerClass hF₀S ht hℓS (a := 4) (j := 57)
    (by norm_num) hψ sixtyOneP₂ sixtyOneB₂ 11 (by norm_num)
    (evalSparse_mul_of_forall ht sixtyOne_cofactor₂)
    (fun v hv ↦ by
      simpa using natCast_notMem_asIdeal_rat (v := v) (ℓ := 11) (by norm_num)
        fun h ↦ hv ((hS v).2 (Or.inl h)))
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS) ψ
  obtain ⟨r, hr⟩ := exists_kummerW_mul_pow_eq (ℓ := 61) (m := 3721) (by norm_num) (by norm_num)
    (x := 31) (g := 25) (d := 3599) (by norm_num) (by norm_num) sixtyOneLineβ sixtyOne_line_lists
  refine (selmerH1_strictAtCond_eq_zmultiples (by norm_num) ht (fun n hn ↦ ?_) τ
    (natCard_selmerH1_eleven_four_fiftySeven S hκ hS hψ τ (strictAtCond S 61 τ)
      fun _ hv ↦ ite_eq_left hv).1
    (sixtyOne_indep hζ') hX₁0 hX₂0 hX₁ hX₂ c₁ c₂ hc₁ hc₂ (by norm_num) sixtyOneLineβ r
    ((hr _ ht.pow_eq_one).trans (by push_cast; ring))).2
  rw [hψ, cycloPow_apply, cycloCharIn_apply,
    (mem_fixingSubgroup_iff_cycloCharMod (ℓ := 61)).1 hn]
  simp

end Examples

end TauTrack.GaloisSelmer
