module

public import TauTrack.Hub.LeechFrame

/-!
# The Golay enumeration for the Gaussian Leech theta constants

After the involution and Poisson steps (drafted, not built, in `tau-track/parked/LeechTheta.lean`),
the signed theta sum of the Gaussian Leech frame at a characteristic `m` becomes a sum over the
`4096` words `c` of the extended Golay code:
`c` contributes `(−1)^{e(c)/16} ∏_j τ(c_j, k_j)` with `k = shift(c) + u + ε` (`golayK`), where
`τ(0,0) = θ₃(i)`, `τ(0,1) = τ(1,0) = θ₄(i)`, `τ(1,1) = 0` and `θ₃(i)⁴ = 2θ₄(i)⁴`. So a word contributes
`0` unless `c_j k_j = 0` for all `j` (`golayAlive`), and then `±2^{n/4} θ₄(i)²⁴` with
`n = #{j : c_j = k_j = 0}` (`golayNA`), provided `4 ∣ n`.

`golayOut c` collects, for the four characteristics of `TauTrack.Hub.LeechFrame`, the contributions summed
over `ε ∈ {0, 1}`, and counts the words with `c_j k_j = 0` for all `j` but `4 ∤ n` (there are none).
The sum over the code is `(128, 64, 32, 0; 0)` (`golayOut_sum`), checked by `decide +kernel` in sixteen
chunks of `256` messages, as in Tau Ceti's weight table for the Golay code.
-/

@[expose] public section

namespace TauTrack.Hub.LeechGolay

open Matrix TauCeti.BinaryGolay TauTrack.Hub.LeechFrame

/-- Messages `Fin 12 → ZMod 2` in `16 × 256` chunks (bits `0–3` and `4–11`). -/
def leechMsgEquiv : Fin 16 × Fin 256 ≃ (Fin 12 → ZMod 2) :=
  (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
    ((Fin.appendEquiv 4 8).trans (Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv 2).toEquiv))

/-- The `0/1` lift of a binary word. -/
def golayLift (c : Fin 24 → ZMod 2) : Fin 24 → ℤ := fun j => ((c j).val : ℤ)

/-- `k = shift(c) + u + ε`. -/
def golayK (u : Fin 24 → ZMod 2) (ε : ZMod 2) (c : Fin 24 → ZMod 2) (j : Fin 24) : ZMod 2 :=
  c (j + 12) + u j + ε

/-- No coordinate has `c_j = k_j = 1`. -/
def golayAlive (u : Fin 24 → ZMod 2) (ε : ZMod 2) (c : Fin 24 → ZMod 2) : Bool :=
  decide (∀ j, c j = 0 ∨ golayK u ε c j = 0)

/-- The number of coordinates with `c_j = k_j = 0`. -/
def golayNA (u : Fin 24 → ZMod 2) (ε : ZMod 2) (c : Fin 24 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => c j = 0 ∧ golayK u ε c j = 0).card

/-- `e(c) = ĉᵀ N ĉ + 8 h·ĉ`. -/
def golayE (h : Fin 24 → ℤ) (c : Fin 24 → ZMod 2) : ℤ :=
  golayLift c ⬝ᵥ (leechN *ᵥ golayLift c) + 8 * (h ⬝ᵥ golayLift c)

/-- The sign `(−1)^{e(c)/16}`. -/
def golaySign (h : Fin 24 → ℤ) (c : Fin 24 → ZMod 2) : ℤ :=
  if (golayE h c / 16) % 2 = 0 then 1 else -1

/-- The contribution `±2^{n/4}` of a word (`0` if it dies or `4 ∤ n`). -/
def golayContrib (u : Fin 24 → ZMod 2) (h : Fin 24 → ℤ) (ε : ZMod 2) (c : Fin 24 → ZMod 2) : ℤ :=
  if golayAlive u ε c = true ∧ golayNA u ε c % 4 = 0 then golaySign h c * 2 ^ (golayNA u ε c / 4)
  else 0

/-- `1` if a word survives with `4 ∤ n`. -/
def golayBad (u : Fin 24 → ZMod 2) (ε : ZMod 2) (c : Fin 24 → ZMod 2) : ℕ :=
  if golayAlive u ε c = true ∧ golayNA u ε c % 4 ≠ 0 then 1 else 0

/-- The contributions at the four characteristics, summed over `ε`, and the count of bad cases. -/
def golayOut (c : Fin 24 → ZMod 2) : ℤ × ℤ × ℤ × ℤ × ℕ :=
  (golayContrib leechUbFour leechHhFour 0 c + golayContrib leechUbFour leechHhFour 1 c,
    golayContrib leechUbTwo leechHhTwo 0 c + golayContrib leechUbTwo leechHhTwo 1 c,
    golayContrib leechUbOne leechHhOne 0 c + golayContrib leechUbOne leechHhOne 1 c,
    golayContrib leechUbZero leechHhZero 0 c + golayContrib leechUbZero leechHhZero 1 c,
    golayBad leechUbFour 0 c + golayBad leechUbFour 1 c + golayBad leechUbTwo 0 c +
      golayBad leechUbTwo 1 c + golayBad leechUbOne 0 c + golayBad leechUbOne 1 c +
      golayBad leechUbZero 0 c + golayBad leechUbZero 1 c)

/-- The chunk sums. -/
def golayChunk : Fin 16 → ℤ × ℤ × ℤ × ℤ × ℕ :=
  ![(104, 80, 20, 64, 0),
    (4, -28, 8, -20, 0),
    (-4, -4, 8, -12, 0),
    (0, -16, -4, 0, 0),
    (8, 16, 0, 0, 0),
    (4, -20, 0, -12, 0),
    (-4, 4, 0, -4, 0),
    (-16, 16, 0, 0, 0),
    (40, 8, 0, -24, 0),
    (-4, 4, 0, 12, 0),
    (4, 12, 0, 4, 0),
    (0, -8, 0, -8, 0),
    (-8, -8, -4, -8, 0),
    (-4, -4, 0, 4, 0),
    (4, 4, 0, -4, 0),
    (0, 8, 4, 8, 0)]

set_option maxRecDepth 100000 in
theorem golayOut_chunk_0 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (0, j) ᵥ* generator) = golayChunk 0 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_1 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (1, j) ᵥ* generator) = golayChunk 1 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_2 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (2, j) ᵥ* generator) = golayChunk 2 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_3 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (3, j) ᵥ* generator) = golayChunk 3 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_4 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (4, j) ᵥ* generator) = golayChunk 4 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_5 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (5, j) ᵥ* generator) = golayChunk 5 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_6 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (6, j) ᵥ* generator) = golayChunk 6 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_7 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (7, j) ᵥ* generator) = golayChunk 7 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_8 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (8, j) ᵥ* generator) = golayChunk 8 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_9 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (9, j) ᵥ* generator) = golayChunk 9 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_10 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (10, j) ᵥ* generator) = golayChunk 10 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_11 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (11, j) ᵥ* generator) = golayChunk 11 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_12 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (12, j) ᵥ* generator) = golayChunk 12 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_13 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (13, j) ᵥ* generator) = golayChunk 13 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_14 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (14, j) ᵥ* generator) = golayChunk 14 := by
  rw [← golayGen_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem golayOut_chunk_15 :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (15, j) ᵥ* generator) = golayChunk 15 := by
  rw [← golayGen_eq]; decide +kernel

theorem golayOut_chunk (i : Fin 16) :
    ∑ j : Fin 256, golayOut (leechMsgEquiv (i, j) ᵥ* generator) = golayChunk i := by
  fin_cases i
  · exact golayOut_chunk_0
  · exact golayOut_chunk_1
  · exact golayOut_chunk_2
  · exact golayOut_chunk_3
  · exact golayOut_chunk_4
  · exact golayOut_chunk_5
  · exact golayOut_chunk_6
  · exact golayOut_chunk_7
  · exact golayOut_chunk_8
  · exact golayOut_chunk_9
  · exact golayOut_chunk_10
  · exact golayOut_chunk_11
  · exact golayOut_chunk_12
  · exact golayOut_chunk_13
  · exact golayOut_chunk_14
  · exact golayOut_chunk_15

/-- **The Golay enumeration**: summed over the code, the contributions at the four characteristics are
`128, 64, 32, 0`, and no surviving word has `4 ∤ n`. -/
theorem golayOut_sum : ∑ a : Fin 12 → ZMod 2, golayOut (a ᵥ* generator) = (128, 64, 32, 0, 0) := by
  rw [← leechMsgEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [golayOut_chunk]
  decide

end TauTrack.Hub.LeechGolay
