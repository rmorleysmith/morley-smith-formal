module

public import TauTrack.GrossZagier.GrossHeightTunnellClK

/-!
# Atkin–Lehner `W₃₂` involution, fiber rewrite over `X(n) × X(n)`, and boundary sums

Part 3 of the level-32 Gross Proposition 6.4 proof (`GrossHeightTunnell`):
establishes the Atkin–Lehner involution `τ` on `X(n)` (`τ(g · x) = ḡ · τ(x)`), rewrites the
bimodule representation count over `X(n) × X(n)` fibers, computes the intertwining count, and
evaluates the `n₁ = 0` and `n₂ = 0` boundary sums.
-/

@[expose] public section

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries NumberField
open scoped MatrixGroups BigOperators NumberField

namespace TauTrack.GrossZagier.GrossHeightTunnell

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.GrossZagier.GrossGenus TauTrack.GrossZagier.GrossTraceLocal
  TauTrack.HurwitzQuaternions.HurwitzGauss TauTrack.HurwitzQuaternions.HurwitzEichler TauTrack.HurwitzQuaternions.ThreeSquaresMod8
  TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.GrossZagier.QuadraticTwistChar

/-! ## Section 5: Gross Proposition 6.4 at level 32 -/

section GrossProp64

lemma grossTheta32_scale (n : ℕ) :
    ((if n = 3 then (3 : ℂ) else 1) ^ 2)⁻¹ •
      grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1) / 6)
        ((e2 n : ℚ) * (if n = 3 then 3 else 1) / 2) =
      grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) := by
  ext τ
  simp only [grossTheta32, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  split_ifs <;> ring

def w0AL : B2 := ⟨0, 1, -1, 0⟩
def WAL : B2 := ⟨0, 4, -4, 0⟩
def WinvAL : B2 := ⟨0, -1 / 8, 1 / 8, 0⟩

lemma WAL_mul_WinvAL : WAL * WinvAL = 1 := by
  ext <;> simp [WAL, WinvAL] <;> norm_num

lemma WinvAL_mul_WAL : WinvAL * WAL = 1 := by
  ext <;> simp [WAL, WinvAL] <;> norm_num

lemma nrd_w0AL : nrd w0AL = 2 := by
  simp [nrd, w0AL]; norm_num

lemma nrd_WAL : nrd WAL = 32 := by
  simp [nrd, WAL]; norm_num

lemma nrd_WinvAL : nrd WinvAL = 1 / 32 := by
  simp [nrd, WinvAL]; norm_num

lemma WAL_mem_ord (i : Fin 2) : WAL ∈ ord i := by
  fin_cases i
  · refine ⟨![0, 0, 1, -1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [WAL]
  · refine ⟨![0, 0, 1, -1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [WAL]

def conjW0 (q : B2) : B2 := (1 / 2 : ℚ) • (star w0AL * q * w0AL)

lemma conjW0_eq (q : B2) : conjW0 q = ⟨q.re, -q.imJ, -q.imI, -q.imK⟩ := by
  ext <;> simp [conjW0, w0AL] <;> ring

lemma conjW0_invol (q : B2) : conjW0 (conjW0 q) = q := by
  ext <;> simp [conjW0_eq]

lemma conjW0_mul (a b : B2) : conjW0 (a * b) = conjW0 a * conjW0 b := by
  ext <;> simp [conjW0_eq] <;> ring

lemma conjW0_add (a b : B2) : conjW0 (a + b) = conjW0 a + conjW0 b := by
  ext <;> simp [conjW0_eq] <;> ring

lemma conjW0_star (a : B2) : conjW0 (star a) = star (conjW0 a) := by
  ext <;> simp [conjW0_eq]

lemma nrd_conjW0 (a : B2) : nrd (conjW0 a) = nrd a := by
  simp [nrd, conjW0_eq]; ring

lemma conjW0_mem_hurwitz {q : B2} (hq : q ∈ hurwitz) : conjW0 q ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 + c 3, -c 2, -c 1, -c 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_hurB, conjW0_eq]
  ext <;> simp <;> ring

lemma conjW0_mem_R1 {q : B2} (hq : q ∈ R1) : conjW0 q ∈ R1 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 - c 1, -c 1, -c 3, -c 2], ?_⟩
  rw [ofCoord_R1, ofCoord_R1, conjW0_eq]
  ext <;> simp <;> ring

lemma conjW0_mem_R2 {q : B2} (hq : q ∈ R2) : conjW0 q ∈ R2 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 - c 1, -c 1, -c 3, -c 2], ?_⟩
  rw [ofCoord_R2, ofCoord_R2, conjW0_eq]
  ext <;> simp <;> ring

lemma conjW0_mem_I12 {q : B2} (hq : q ∈ I12) : conjW0 q ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at hq ⊢
  refine ⟨conjW0_mem_hurwitz hq.1, ?_⟩
  have h5 : (5 : ℤ) • (star gConj * conjW0 q) ∈ R1 := by
    have hsg2 : star gConj * star gConj ∈ R1 := by
      refine ⟨![-7, -8, 1, 1], ?_⟩
      rw [ofCoord_R1]; ext <;> simp [gConj] <;> norm_num
    have hprod : (star gConj * star gConj) * conjW0 (star gConj * q) ∈ R1 :=
      R1.mul_mem hsg2 (conjW0_mem_R1 hq.2)
    have heq : (star gConj * star gConj) * conjW0 (star gConj * q) =
        (5 : ℤ) • (star gConj * conjW0 q) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [conjW0_eq, gConj] <;> ring
    rwa [← heq]
  exact mem_ord_of_odd_zsmul (i := 0) ⟨2, by ring⟩
    (hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) (conjW0_mem_hurwitz hq.1)) h5

lemma conjW0_mem_bimod {i j : Fin 2} {q : B2} (hq : q ∈ bimod i j) :
    conjW0 q ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact conjW0_mem_R1 hq
  · rcases hq with ⟨x, hx, rfl⟩
    exact ⟨conjW0 x, conjW0_mem_I12 hx, (conjW0_star x).symm⟩
  · exact conjW0_mem_I12 hq
  · exact conjW0_mem_R2 hq

lemma conjW0_mem_ord {i : Fin 2} {q : B2} (hq : q ∈ ord i) : conjW0 q ∈ ord i := by
  fin_cases i
  · exact conjW0_mem_R1 hq
  · exact conjW0_mem_R2 hq

def tauEmb (q : B2) : B2 := conjW0 (star q)

lemma tauEmb_eq (q : B2) : tauEmb q = ⟨q.re, q.imJ, q.imI, q.imK⟩ := by
  ext <;> simp [tauEmb, conjW0_eq]

lemma tauEmb_invol (q : B2) : tauEmb (tauEmb q) = q := by
  ext <;> simp [tauEmb_eq]

lemma sqD_tauEmb {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    sqD D (tauEmb q) = -conjW0 (sqD D q) := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [sqD, tauEmb_eq, conjW0_eq]; linarith

lemma tauEmb_mem_EmbPos {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i) :
    tauEmb q ∈ EmbPos n i := by
  have hord : tauEmb q ∈ ord i := conjW0_mem_ord (star_mem_ord hq.1.1)
  have hsq : tauEmb q * tauEmb q - ((-(n : ℤ) : ℤ) : ℚ) • tauEmb q +
      ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ) = 0 := by
    have h1 := congrArg (fun x ↦ conjW0 (star x)) hq.1.2
    have h2 : conjW0 (star (q * q - ((-(n : ℤ) : ℤ) : ℚ) • q +
        ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ))) =
        tauEmb q * tauEmb q - ((-(n : ℤ) : ℤ) : ℚ) • tauEmb q +
        ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ) := by
      ext <;> simp [tauEmb_eq, conjW0_eq] <;> ring
    rw [h2] at h1
    simpa [conjW0_eq] using h1
  refine ⟨⟨hord, hsq⟩, ?_⟩
  obtain ⟨z, hz, hz4⟩ := hq.2
  have him_eq : (sqD (-(n : ℤ)) (tauEmb q)).imI = (sqD (-(n : ℤ)) q).imJ := by
    simp [sqD, tauEmb_eq]
  have hdiff4 : ∃ k : ℤ, (sqD (-(n : ℤ)) q).imJ - (sqD (-(n : ℤ)) q).imI = 4 * k := by
    have hq_ord := hq.1.1
    fin_cases i
    · obtain ⟨c, rfl⟩ := hq_ord
      exact ⟨2 * (c 3 - c 2), by rw [ofCoord_R1]; simp [sqD]; ring⟩
    · obtain ⟨c, rfl⟩ := hq_ord
      exact ⟨2 * (c 3 - c 2), by rw [ofCoord_R2]; simp [sqD]; ring⟩
  obtain ⟨k, hk⟩ := hdiff4
  refine ⟨z + 4 * k, ?_, by omega⟩
  rw [him_eq]; push_cast; linarith

lemma WAL_mul_sqD_tauEmb {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    WAL * sqD D (tauEmb q) = -sqD D q * WAL := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WAL, sqD, tauEmb_eq] <;> linarith

lemma sqD_mul_WinvAL {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    -sqD D q * WinvAL = WinvAL * sqD D (tauEmb q) := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WinvAL, sqD, tauEmb_eq] <;> linarith

lemma embNeg_tauEmb {n : ℕ} (hn : 0 < n) {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embNeg n (tauEmb q) (sqD_sq (tauEmb_mem_EmbPos hq).1) α =
      conjW0 (embNeg n q (sqD_sq hq.1) (star α)) := by
  change ((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) (tauEmb q) =
    conjW0 (((((star α).re : ℚ) : B2) + (star α).im • sqD (-(n : ℤ)) q))
  rw [sqD_tauEmb (sqD_re (by omega : -(n : ℤ) < 0) hq.1)]
  ext <;> simp [conjW0_eq]

set_option maxHeartbeats 800000 in
lemma bMinus_mul_Winv_mem_R1_basis (t u1 u2 u3 v1 v2 k : ℤ) (idx : Fin 4) :
    let a : ℤ := 4 * t + 1
    let v3 : ℤ := u1 + u2 + u3 - v1 - v2 + 4 * k
    let sq1 : B2 := ⟨0, ((a + 8 * u1 : ℤ) : ℚ), ((a + 8 * u2 : ℤ) : ℚ), ((a + 8 * u3 : ℤ) : ℚ)⟩
    let sq2 : B2 := ⟨0, ((a + 8 * v1 : ℤ) : ℚ), ((a + 8 * v2 : ℤ) : ℚ), ((a + 8 * v3 : ℤ) : ℚ)⟩
    let m0 : ℚ := (((a + 8 * u1) ^ 2 + (a + 8 * u2) ^ 2 + (a + 8 * u3) ^ 2 +
      ((a + 8 * v1) ^ 2 + (a + 8 * v2) ^ 2 + (a + 8 * v3) ^ 2) : ℤ) : ℚ) / 2
    (1 / 16 : ℚ) • ((m0 • basisR1 idx + sq1 * basisR1 idx * sq2) * w0AL) ∈ R1 := by
  intro a v3 sq1 sq2 m0
  fin_cases idx
  · refine ⟨![-4 * k + 2 * v2 + v1 + 8 * u3 * v2 + -2 * u2 + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + -(u1) + -8 * u1 * u2 + -16 * t * k + 8 * t * v2 + 4 * t * v1 + -8 * t * u2 + -4 * t * u1,
      v2 + -(v1) + 8 * u3 * v2 + -8 * u3 * v1 + -(u2) + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + u1 + 32 * u1 * k + -8 * u1 * v2 + -8 * u1 * v1 + 8 * u1 * u3 + 8 * u1 ^ 2 + 4 * t * v2 + -4 * t * v1 + -4 * t * u2 + 4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + -(u3 * v2) + u3 * v1 + 8 * u2 * k + -3 * u2 * v2 + -3 * u2 * v1 + u2 * u3 + 2 * u2 ^ 2 + u1 * v2 + -(u1 * v1) + -(u1 * u3) + u1 * u2,
      -8 * k ^ 2 + 4 * v2 * k + -(v2 ^ 2) + 4 * v1 * k + -(v1 * v2) + -(v1 ^ 2) + -(u3 * v2) + u3 * v1 + u2 * v2 + -(u2 * v1) + u2 * u3 + -8 * u1 * k + 3 * u1 * v2 + 3 * u1 * v1 + -(u1 * u3) + -(u1 * u2) + -2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-32 * k ^ 2 + -(v2) + 16 * v2 * k + -4 * v2 ^ 2 + v1 + 16 * v1 * k + -4 * v1 * v2 + -4 * v1 ^ 2 + -(u3) + -32 * u3 * k + 4 * u3 * v2 + 12 * u3 * v1 + -8 * u3 ^ 2 + -4 * u2 * v2 + 4 * u2 * v1 + -4 * u2 * u3 + u1 + 4 * u1 * v2 + 4 * u1 * v1 + -4 * u1 * u3 + 4 * u1 * u2 + -4 * t * v2 + 4 * t * v1 + -4 * t * u3 + 4 * t * u1,
      -4 * k + -64 * k ^ 2 + v2 + 32 * v2 * k + -8 * v2 ^ 2 + 2 * v1 + 32 * v1 * k + -8 * v1 * v2 + -8 * v1 ^ 2 + -2 * u3 + -64 * u3 * k + 16 * u3 * v2 + 24 * u3 * v1 + -16 * u3 ^ 2 + 8 * u2 * v1 + -8 * u2 * u3 + -(u1) + -32 * u1 * k + 16 * u1 * v2 + 8 * u1 * v1 + -16 * u1 * u3 + -8 * u1 ^ 2 + -16 * t * k + 4 * t * v2 + 8 * t * v1 + -8 * t * u3 + -4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + 8 * u3 * k + -3 * u3 * v2 + -3 * u3 * v1 + 2 * u3 ^ 2 + u2 * v2 + -(u2 * v1) + u2 * u3 + -(u1 * v2) + u1 * v1 + u1 * u3 + -(u1 * u2),
      16 * k ^ 2 + -8 * v2 * k + 2 * v2 ^ 2 + -8 * v1 * k + 2 * v1 * v2 + 2 * v1 ^ 2 + 8 * u3 * k + -2 * u3 * v2 + -4 * u3 * v1 + 2 * u3 ^ 2 + 8 * u1 * k + -4 * u1 * v2 + -2 * u1 * v1 + 2 * u1 * u3 + 2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-2 + -32 * k + -256 * k ^ 2 + 128 * v2 * k + -32 * v2 ^ 2 + 8 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -16 * u2 + -128 * u2 * k + 32 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -8 * u1 + -128 * u1 * k + 32 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -16 * t + -128 * t * k + 32 * t * v1 + -64 * t * u3 + -64 * t * u2 + -32 * t * u1 + -32 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 4 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 12 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -12 * u2 + -128 * u2 * k + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -4 * u1 + -128 * u1 * k + 64 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 16 * t * v2 + 48 * t * v1 + -64 * t * u3 + -48 * t * u2 + -16 * t * u1 + -16 * t ^ 2,
      4 * k + 32 * k ^ 2 + -(v2) + -16 * v2 * k + 4 * v2 ^ 2 + -2 * v1 + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + 2 * u2 + 32 * u2 * k + -4 * u2 * v2 + -12 * u2 * v1 + 12 * u2 * u3 + 8 * u2 ^ 2 + -4 * u1 * v2 + -4 * u1 * v1 + 4 * u1 * u3 + 4 * u1 * u2 + 16 * t * k + -4 * t * v2 + -8 * t * v1 + 4 * t * u3 + 8 * t * u2,
      32 * k ^ 2 + v2 + -16 * v2 * k + 4 * v2 ^ 2 + -(v1) + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -4 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + 4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + -(u1) + -4 * u1 * v2 + -4 * u1 * v1 + 4 * u1 * u3 + -4 * u1 * u2 + 4 * t * v2 + -4 * t * v1 + 4 * t * u3 + -4 * t * u1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![1 + 4 * v2 + 4 * v1 + 4 * u2 + 32 * u2 * v1 + 4 * u1 + 32 * u1 * v2 + 8 * t + 16 * t * v2 + 16 * t * v1 + 16 * t * u2 + 16 * t * u1 + 16 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 12 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 4 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -4 * u2 + -128 * u2 * k + 64 * u2 * v2 + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -12 * u1 + -128 * u1 * k + 64 * u1 * v2 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 48 * t * v2 + 16 * t * v1 + -64 * t * u3 + -16 * t * u2 + -48 * t * u1 + -16 * t ^ 2,
      32 * k ^ 2 + -(v2) + -16 * v2 * k + 4 * v2 ^ 2 + v1 + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -4 * u3 * v1 + 8 * u3 ^ 2 + -(u2) + -4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + -4 * u1 * v2 + 4 * u1 * v1 + 4 * u1 * u3 + -4 * u1 * u2 + -4 * t * v2 + 4 * t * v1 + 4 * t * u3 + -4 * t * u2,
      4 * k + 32 * k ^ 2 + -2 * v2 + -16 * v2 * k + 4 * v2 ^ 2 + -(v1) + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + -4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + 2 * u1 + 32 * u1 * k + -12 * u1 * v2 + -4 * u1 * v1 + 12 * u1 * u3 + 4 * u1 * u2 + 8 * u1 ^ 2 + 16 * t * k + -8 * t * v2 + -4 * t * v1 + 4 * t * u3 + 8 * t * u1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring

set_option maxHeartbeats 800000 in
lemma bMinus_mul_Winv_mem_R2_basis (t u1 u2 u3 v1 v2 k : ℤ) (idx : Fin 4) :
    let a : ℤ := 4 * t + 1
    let v3 : ℤ := u1 + u2 + u3 - v1 - v2 + 4 * k
    let sq1 : B2 := ⟨0, ((-3 * a + 8 * u1 : ℤ) : ℚ), ((-3 * a + 8 * u2 : ℤ) : ℚ), ((a + 8 * u3 : ℤ) : ℚ)⟩
    let sq2 : B2 := ⟨0, ((-3 * a + 8 * v1 : ℤ) : ℚ), ((-3 * a + 8 * v2 : ℤ) : ℚ), ((a + 8 * v3 : ℤ) : ℚ)⟩
    let m0 : ℚ := (((-3 * a + 8 * u1) ^ 2 + (-3 * a + 8 * u2) ^ 2 + (a + 8 * u3) ^ 2 +
      ((-3 * a + 8 * v1) ^ 2 + (-3 * a + 8 * v2) ^ 2 + (a + 8 * v3) ^ 2) : ℤ) : ℚ) / 2
    (1 / 16 : ℚ) • ((m0 • basisR2 idx + sq1 * basisR2 idx * sq2) * w0AL) ∈ R2 := by
  intro a v3 sq1 sq2 m0
  fin_cases idx
  · refine ⟨![12 * k + -2 * v2 + -3 * v1 + 8 * u3 * v2 + 2 * u2 + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + 3 * u1 + -8 * u1 * u2 + 48 * t * k + -8 * t * v2 + -12 * t * v1 + 8 * t * u2 + 12 * t * u1,
      v2 + -(v1) + 8 * u3 * v2 + -8 * u3 * v1 + -(u2) + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + u1 + 32 * u1 * k + -8 * u1 * v2 + -8 * u1 * v1 + 8 * u1 * u3 + 8 * u1 ^ 2 + 4 * t * v2 + -4 * t * v1 + -4 * t * u2 + 4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + 3 * u3 * v2 + -3 * u3 * v1 + -8 * u2 * k + u2 * v2 + u2 * v1 + -3 * u2 * u3 + -2 * u2 ^ 2 + 16 * u1 * k + -3 * u1 * v2 + -5 * u1 * v1 + 3 * u1 * u3 + u1 * u2 + 4 * u1 ^ 2,
      -8 * k ^ 2 + 4 * v2 * k + -(v2 ^ 2) + 4 * v1 * k + -(v1 * v2) + -(v1 ^ 2) + 3 * u3 * v2 + -3 * u3 * v1 + -16 * u2 * k + 5 * u2 * v2 + 3 * u2 * v1 + -3 * u2 * u3 + -4 * u2 ^ 2 + 8 * u1 * k + -(u1 * v2) + -(u1 * v1) + 3 * u1 * u3 + -(u1 * u2) + 2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![96 * k ^ 2 + -5 * v2 + -48 * v2 * k + 12 * v2 ^ 2 + 5 * v1 + -48 * v1 * k + 12 * v1 * v2 + 12 * v1 ^ 2 + 3 * u3 + 96 * u3 * k + -28 * u3 * v2 + -20 * u3 * v1 + 24 * u3 ^ 2 + -4 * u2 + 64 * u2 * k + -4 * u2 * v2 + -28 * u2 * v1 + 28 * u2 * u3 + 16 * u2 ^ 2 + 5 * u1 + 64 * u1 * k + -28 * u1 * v2 + -28 * u1 * v1 + 28 * u1 * u3 + 20 * u1 * u2 + 16 * u1 ^ 2 + -20 * t * v2 + 20 * t * v1 + 12 * t * u3 + -16 * t * u2 + 20 * t * u1,
      12 * k + 192 * k ^ 2 + -3 * v2 + -96 * v2 * k + 24 * v2 ^ 2 + -2 * v1 + -96 * v1 * k + 24 * v1 * v2 + 24 * v1 ^ 2 + 6 * u3 + 192 * u3 * k + -48 * u3 * v2 + -40 * u3 * v1 + 48 * u3 ^ 2 + 4 * u2 + 128 * u2 * k + -32 * u2 * v2 + -56 * u2 * v1 + 56 * u2 * u3 + 32 * u2 ^ 2 + 3 * u1 + 96 * u1 * k + -48 * u1 * v2 + -24 * u1 * v1 + 48 * u1 * u3 + 32 * u1 * u2 + 24 * u1 ^ 2 + 48 * t * k + -12 * t * v2 + -8 * t * v1 + 24 * t * u3 + 16 * t * u2 + 12 * t * u1,
      72 * k ^ 2 + -36 * v2 * k + 9 * v2 ^ 2 + -36 * v1 * k + 9 * v1 * v2 + 9 * v1 ^ 2 + 72 * u3 * k + -15 * u3 * v2 + -15 * u3 * v1 + 18 * u3 ^ 2 + 48 * u2 * k + -11 * u2 * v2 + -21 * u2 * v1 + 21 * u2 * u3 + 12 * u2 ^ 2 + 48 * u1 * k + -21 * u1 * v2 + -11 * u1 * v1 + 21 * u1 * u3 + 15 * u1 * u2 + 12 * u1 ^ 2,
      80 * k ^ 2 + -40 * v2 * k + 10 * v2 ^ 2 + -40 * v1 * k + 10 * v1 * v2 + 10 * v1 ^ 2 + 72 * u3 * k + -18 * u3 * v2 + -12 * u3 * v1 + 18 * u3 ^ 2 + 64 * u2 * k + -16 * u2 * v2 + -24 * u2 * v1 + 24 * u2 * u3 + 16 * u2 ^ 2 + 40 * u1 * k + -20 * u1 * v2 + -10 * u1 * v1 + 18 * u1 * u3 + 16 * u1 * u2 + 10 * u1 ^ 2], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-10 + -32 * k + -256 * k ^ 2 + 32 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 8 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + 16 * u2 + -128 * u2 * k + 32 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -8 * u1 + -128 * u1 * k + 32 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -80 * t + -128 * t * k + 128 * t * v2 + 32 * t * v1 + -64 * t * u3 + 64 * t * u2 + -32 * t * u1 + -160 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 20 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + -4 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + 4 * u2 + -128 * u2 * k + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -20 * u1 + -128 * u1 * k + 64 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 80 * t * v2 + -16 * t * v1 + -64 * t * u3 + 16 * t * u2 + -80 * t * u1 + -16 * t ^ 2,
      -12 * k + -96 * k ^ 2 + 7 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + -2 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + 2 * u2 + -32 * u2 * k + -4 * u2 * v2 + 20 * u2 * v1 + -20 * u2 * u3 + -8 * u2 ^ 2 + -8 * u1 + -64 * u1 * k + 28 * u1 * v2 + 28 * u1 * v1 + -28 * u1 * u3 + -12 * u1 * u2 + -16 * u1 ^ 2 + -48 * t * k + 28 * t * v2 + -8 * t * v1 + -12 * t * u3 + 8 * t * u2 + -32 * t * u1,
      -96 * k ^ 2 + 5 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + -5 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 28 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + 4 * u2 + -64 * u2 * k + 4 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + -5 * u1 + -64 * u1 * k + 28 * u1 * v2 + 28 * u1 * v1 + -28 * u1 * u3 + -20 * u1 * u2 + -16 * u1 ^ 2 + 20 * t * v2 + -20 * t * v1 + -12 * t * u3 + 16 * t * u2 + -20 * t * u1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![9 + -12 * v2 + -12 * v1 + -12 * u2 + 32 * u2 * v1 + -12 * u1 + 32 * u1 * v2 + 72 * t + -48 * t * v2 + -48 * t * v1 + -48 * t * u2 + -48 * t * u1 + 144 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + -4 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 20 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -20 * u2 + -128 * u2 * k + 64 * u2 * v2 + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + 4 * u1 + -128 * u1 * k + 64 * u1 * v2 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + -16 * t * v2 + 80 * t * v1 + -64 * t * u3 + -80 * t * u2 + 16 * t * u1 + -16 * t ^ 2,
      -96 * k ^ 2 + -5 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + 5 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 28 * u3 * v1 + -24 * u3 ^ 2 + -5 * u2 + -64 * u2 * k + 28 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + 4 * u1 + -64 * u1 * k + 28 * u1 * v2 + 4 * u1 * v1 + -28 * u1 * u3 + -20 * u1 * u2 + -16 * u1 ^ 2 + -20 * t * v2 + 20 * t * v1 + -12 * t * u3 + -20 * t * u2 + 16 * t * u1,
      -12 * k + -96 * k ^ 2 + -2 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + 7 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + -8 * u2 + -64 * u2 * k + 28 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + 2 * u1 + -32 * u1 * k + 20 * u1 * v2 + -4 * u1 * v1 + -20 * u1 * u3 + -12 * u1 * u2 + -8 * u1 ^ 2 + -48 * t * k + -8 * t * v2 + 28 * t * v1 + -12 * t * u3 + -32 * t * u2 + 8 * t * u1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring

lemma bMinus_mul_Winv_mem_R1_gen {m0 : ℤ} {a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ : ℤ} {sq₁ sq₂ b : B2}
    (hb : b ∈ R1) (ha₁ : a₁ % 4 = 1) (ha₂ : a₂ % 4 = 1)
    (hsq₁ : sq₁ = ⟨0, ((a₁ + 8 * u₁ : ℤ) : ℚ), ((a₁ + 8 * u₂ : ℤ) : ℚ), ((a₁ + 8 * u₃ : ℤ) : ℚ)⟩)
    (hsq₂ : sq₂ = ⟨0, ((a₂ + 8 * v₁ : ℤ) : ℚ), ((a₂ + 8 * v₂ : ℤ) : ℚ), ((a₂ + 8 * v₃ : ℤ) : ℚ)⟩)
    (hm₁ : m0 = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2)
    (hm₂ : m0 = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2) :
    (1 / 16 : ℚ) • (((m0 : ℚ) • b + sq₁ * b * sq₂) * w0AL) ∈ R1 := by
  have hd8 : (8 : ℤ) ∣ a₂ - a₁ := by
    have h16 : (16 : ℤ) ∣ 3 * (a₂ ^ 2 - a₁ ^ 2) := by
      refine ⟨(a₁ * (u₁ + u₂ + u₃) - a₂ * (v₁ + v₂ + v₃)) +
        4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2), ?_⟩
      linarith
    rcases (by omega : a₁ % 8 = 1 ∨ a₁ % 8 = 5) with h1 | h1 <;>
    rcases (by omega : a₂ % 8 = 1 ∨ a₂ % 8 = 5) with h2 | h2
    · exact ⟨(a₂ - a₁) / 8, by omega⟩
    · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 1 := ⟨a₁ / 8, by omega⟩
      obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 5 := ⟨a₂ / 8, by omega⟩
      obtain ⟨r, hr⟩ := h16
      have : 3 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (12 * q2 ^ 2 + 15 * q2 - 12 * q1 ^ 2 - 3 * q1 + 4) + 8 := by
        rw [hq1, hq2]; ring
      omega
    · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 5 := ⟨a₁ / 8, by omega⟩
      obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 1 := ⟨a₂ / 8, by omega⟩
      obtain ⟨r, hr⟩ := h16
      have : 3 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (12 * q2 ^ 2 + 3 * q2 - 12 * q1 ^ 2 - 15 * q1 - 5) + 8 := by
        rw [hq1, hq2]; ring
      omega
    · exact ⟨(a₂ - a₁) / 8, by omega⟩
  obtain ⟨d, hd⟩ := hd8
  have ha₂_eq : a₂ = a₁ + 8 * d := by linarith
  set v₁' := v₁ + d; set v₂' := v₂ + d; set v₃' := v₃ + d
  have hsq₂' : sq₂ = ⟨0, ((a₁ + 8 * v₁' : ℤ) : ℚ), ((a₁ + 8 * v₂' : ℤ) : ℚ), ((a₁ + 8 * v₃' : ℤ) : ℚ)⟩ := by
    rw [hsq₂, ha₂_eq]; ext <;> simp [v₁', v₂', v₃'] <;> ring
  have hm₂' : m0 = (a₁ + 8 * v₁') ^ 2 + (a₁ + 8 * v₂') ^ 2 + (a₁ + 8 * v₃') ^ 2 := by
    rw [hm₂, ha₂_eq]; dsimp only [v₁', v₂', v₃']; ring
  have hmod4 : (4 : ℤ) ∣ v₃' - (u₁ + u₂ + u₃ - v₁' - v₂') := by
    have h64 : (64 : ℤ) ∣ 16 * a₁ * (v₁' + v₂' + v₃' - (u₁ + u₂ + u₃)) := by
      refine ⟨u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁' ^ 2 - v₂' ^ 2 - v₃' ^ 2, ?_⟩
      linarith
    obtain ⟨r, hr⟩ := h64
    have h4a : (4 : ℤ) ∣ a₁ * (v₁' + v₂' + v₃' - (u₁ + u₂ + u₃)) := ⟨r, by linarith⟩
    have hcop : IsCoprime (4 : ℤ) a₁ := ⟨-(a₁ / 4), 1, by omega⟩
    have h4' := hcop.dvd_of_dvd_mul_left h4a
    obtain ⟨k, hk⟩ := h4'
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hmod4
  have hv₃'_eq : v₃' = u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℤ, a₁ = 4 * t + 1 := ⟨a₁ / 4, by omega⟩
  have hm0_avg : (m0 : ℚ) = (((4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
      (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
      (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) / 2 := by
    have h2 : 2 * m0 = (4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) := by
      rw [← hv₃'_eq, ← ht]; linarith
    have h2q : (2 : ℚ) * (m0 : ℚ) = (((4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) := by exact_mod_cast h2
    linarith
  obtain ⟨cb, rfl⟩ := hb
  have hlin : (1 / 16 : ℚ) • (((m0 : ℚ) • ofCoord basisR1 cb + sq₁ * ofCoord basisR1 cb * sq₂) * w0AL) =
      ∑ idx : Fin 4, cb idx • ((1 / 16 : ℚ) • (((m0 : ℚ) • basisR1 idx + sq₁ * basisR1 idx * sq₂) * w0AL)) := by
    simp only [ofCoord, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_smul]
    rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hlin]
  refine R1.sum_mem fun idx _ ↦ R1.smul_mem ?_ (cb idx)
  rw [hm0_avg, hsq₁, hsq₂', ht, hv₃'_eq]
  exact bMinus_mul_Winv_mem_R1_basis t u₁ u₂ u₃ v₁' v₂' k idx

lemma D_bMinus_mul_Winv_mem_bimod {n : ℕ} (hn8 : n % 8 = 3) {i j : Fin 2}
    {q₁ q₂ b : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j) (hb : b ∈ bimod i j) :
    (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hD_bm : (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
      (1 / 16 : ℚ) • (((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) * w0AL) := by
    have hbm : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) q₁ q₂ b =
        (-1 / 2 : ℚ) • ((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) := by
      simp only [bMinus, Int.cast_neg, Int.cast_natCast, smul_smul, smul_add, smul_sub]
      have h1 : -(n : ℚ) * (1 / 2) = -1 / 2 * (n : ℚ) := by ring
      have h2 : -(n : ℚ) * (1 / 2 * (1 / -(n : ℚ))) = 1 / 2 := by field_simp
      rw [h1, h2]; ext <;> simp <;> ring
    rw [← Algebra.smul_mul_assoc, hbm, Algebra.smul_mul_assoc]
    have hw : (-1 / 2 : ℚ) • WinvAL = (1 / 16 : ℚ) • w0AL := by
      ext <;> simp [WinvAL, w0AL] <;> norm_num
    rw [← Algebra.mul_smul_comm, hw, Algebra.mul_smul_comm]
  have hcore10 : ∀ {p₁ p₂ b₀ : B2}, p₁ ∈ EmbPos n 1 → p₂ ∈ EmbPos n 0 → b₀ ∈ I12 →
      (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) p₁ p₂ b₀ * WinvAL) ∈ I12 := by
    intro p₁ p₂ b₀ hp₁ hp₂ hb₀
    set x := (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) p₁ p₂ b₀ * WinvAL)
    have h16x : (16 : ℤ) • x ∈ hurwitz := by
      have hbm_mem : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ ∈ bimod 1 0 := by
        have := D_smul_bMinus_mem (by omega : -(n : ℤ) % 2 = 1 ∨ -(n : ℤ) % 2 = -1) hp₁.1 hp₂.1 hb₀
        simpa [← Int.cast_smul_eq_zsmul ℚ] using this
      have hbm_hur : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ ∈ hurwitz :=
        bimod_le_hurwitz 1 0 hbm_mem
      have heq : (16 : ℤ) • x = (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ * (-(2 : ℤ) • w0AL) := by
        dsimp only [x]
        rw [← Algebra.smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
          ← Algebra.mul_smul_comm]
        congr 1; ext <;> simp [WinvAL, w0AL] <;> norm_num
      rw [heq]
      have hw0_hur : w0AL ∈ hurwitz := ⟨![0, 1, -1, 0], by rw [ofCoord_hurB]; ext <;> simp [w0AL]⟩
      exact hurwitz.mul_mem hbm_hur (hurwitz.smul_mem hw0_hur (-2))
    obtain ⟨a₁, u₁, u₂, u₃, s₁, ha₁, hsq₁, hm₁, _⟩ := sqD_coords_R2_conj hn8 hp₁
    obtain ⟨a₂, v₁, v₂, v₃, s₂, ha₂, hsq₂, hm₂, _⟩ := sqD_coords_R1 hn8 hp₂
    have hsg_b₀ : star gConj * b₀ ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hb₀).2
    have h5sq₂ : (5 : ℚ) • sqD (-(n : ℤ)) p₂ =
        ⟨0, (((5 * a₂) + 8 * (5 * v₁) : ℤ) : ℚ), (((5 * a₂) + 8 * (5 * v₂) : ℤ) : ℚ),
          (((5 * a₂) + 8 * (5 * v₃) : ℤ) : ℚ)⟩ := by
      rw [hsq₂]; ext <;> simp <;> ring
    have hn_sq₁ : 25 * (n : ℤ) = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 := by
      have h1 : nrd (star gConj * sqD (-(n : ℤ)) p₁ * gConj) = 25 * (n : ℚ) := by
        rw [nrd_mul_B2', nrd_mul_B2', nrd_sqD (by omega : -(n : ℤ) < 0) hp₁.1,
          show nrd (star gConj) = 5 by simp [nrd, gConj]; norm_num,
          show nrd gConj = 5 by simp [nrd, gConj]; norm_num]
        push_cast; ring
      rw [hsq₁, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((25 * (n : ℤ) : ℤ) : ℚ) = (((a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 : ℤ) : ℚ))
    have hn_sq₂ : 25 * (n : ℤ) =
        (5 * a₂ + 8 * (5 * v₁)) ^ 2 + (5 * a₂ + 8 * (5 * v₂)) ^ 2 + (5 * a₂ + 8 * (5 * v₃)) ^ 2 := by
      have h1 : nrd (sqD (-(n : ℤ)) p₂) = (n : ℚ) := by
        rw [nrd_sqD (by omega : -(n : ℤ) < 0) hp₂.1]; push_cast; ring
      rw [hsq₂, nrd] at h1; dsimp only at h1
      have h1' : (n : ℤ) = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 := by
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((n : ℤ) : ℚ) = (((a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 : ℤ) : ℚ))
      linear_combination 25 * h1'
    have hR1 := bMinus_mul_Winv_mem_R1_gen hsg_b₀ ha₁ (by omega : 5 * a₂ % 4 = 1)
      hsq₁ h5sq₂ hn_sq₁ hn_sq₂
    have h25_eq : (25 : ℤ) • (star gConj * x) =
        (1 / 16 : ℚ) • ((((25 * (n : ℤ) : ℤ) : ℚ) • (star gConj * b₀) +
          (star gConj * sqD (-(n : ℤ)) p₁ * gConj) * (star gConj * b₀) * ((5 : ℚ) • sqD (-(n : ℤ)) p₂)) * w0AL) := by
      have hbm_x : x = (1 / 16 : ℚ) • (((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) * w0AL) := by
        dsimp only [x]
        have hbm : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ =
            (-1 / 2 : ℚ) • ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) := by
          simp only [bMinus, Int.cast_neg, Int.cast_natCast, smul_smul, smul_add, smul_sub]
          have h1 : -(n : ℚ) * (1 / 2) = -1 / 2 * (n : ℚ) := by ring
          have h2 : -(n : ℚ) * (1 / 2 * (1 / -(n : ℚ))) = 1 / 2 := by field_simp
          rw [h1, h2]; ext <;> simp <;> ring
        rw [← Algebra.smul_mul_assoc, hbm, Algebra.smul_mul_assoc]
        have hw : (-1 / 2 : ℚ) • WinvAL = (1 / 16 : ℚ) • w0AL := by
          ext <;> simp [WinvAL, w0AL] <;> norm_num
        rw [← Algebra.mul_smul_comm, hw, Algebra.mul_smul_comm]
      have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
        rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
      rw [hbm_x, ← Int.cast_smul_eq_zsmul ℚ]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, smul_smul,
        mul_assoc, ← mul_assoc gConj (star gConj), h5g, one_mul]
      push_cast; simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have h25_R1 : (25 : ℤ) • (star gConj * x) ∈ R1 := by rw [h25_eq]; exact hR1
    have h125_hur : (125 : ℤ) • x ∈ hurwitz := by
      have heq : (125 : ℤ) • x = gConj * ((25 : ℤ) • (star gConj * x)) := by
        have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
          rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
        calc (125 : ℤ) • x = ((5 : ℚ) * (25 : ℚ)) • x := by
              rw [← Int.cast_smul_eq_zsmul ℚ]; congr 1; norm_num
          _ = (5 : ℚ) • ((25 : ℚ) • x) := by rw [mul_smul]
          _ = (gConj * star gConj) * ((25 : ℚ) • x) := by
              rw [h5g, Algebra.smul_mul_assoc, one_mul]
          _ = gConj * ((25 : ℤ) • (star gConj * x)) := by
              rw [mul_assoc, Algebra.mul_smul_comm]; congr 1
      rw [heq]; exact hurwitz.mul_mem gConj_mem_hurwitz (R1_le_hurwitz h25_R1)
    have hx_hur : x ∈ hurwitz := by
      have hlin : x = (5 : ℤ) • ((125 : ℤ) • x) + (-39 : ℤ) • ((16 : ℤ) • x) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : (5 : ℤ) * 125 + (-39 : ℤ) * 16 = 1 := by norm_num
        rw [h1, one_zsmul]
      rw [hlin]
      exact hurwitz.add_mem (hurwitz.smul_mem h125_hur 5) (hurwitz.smul_mem h16x (-39))
    rw [mem_I12_iff_star_mul_mem_R1]
    exact ⟨hx_hur, mem_ord_of_odd_zsmul (i := 0) ⟨12, by ring⟩
      (hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) hx_hur) h25_R1⟩
  fin_cases i <;> fin_cases j
  · rw [hD_bm]
    obtain ⟨a₁, u₁, u₂, u₃, _, ha₁, hsq₁, _, _⟩ := sqD_coords_R1 hn8 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, _, ha₂, hsq₂, _, _⟩ := sqD_coords_R1 hn8 hq₂
    have hm₁ : (n : ℤ) = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 := by
      have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1
      rw [hsq₁, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((n : ℤ) : ℚ) = (((a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 : ℤ) : ℚ))
    have hm₂ : (n : ℤ) = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 := by
      have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hq₂.1
      rw [hsq₂, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((n : ℤ) : ℚ) = (((a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 : ℤ) : ℚ))
    exact bMinus_mul_Winv_mem_R1_gen hb ha₁ ha₂ hsq₁ hsq₂ hm₁ hm₂
  · -- `(0, 1)`: reduce to `(1, 0)` via `star` + `conjW0`!
    rcases hb with ⟨b₀, hb₀, rfl⟩
    have hres := hcore10 hq₂ hq₁ hb₀
    have hconj := conjW0_mem_I12 hres
    refine ⟨-conjW0 ((-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₂ q₁ b₀ * WinvAL)),
      I12.neg_mem hconj, ?_⟩
    have h1 : star (-conjW0 ((-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₂ q₁ b₀ * WinvAL))) =
        (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ (star b₀) * WinvAL) := by
      have hsv₁ : star (sqD (-(n : ℤ)) q₁) = -sqD (-(n : ℤ)) q₁ := by
        ext <;> simp [sqD_re (by omega : -(n : ℤ) < 0) hq₁.1]
      have hsv₂ : star (sqD (-(n : ℤ)) q₂) = -sqD (-(n : ℤ)) q₂ := by
        ext <;> simp [sqD_re (by omega : -(n : ℤ) < 0) hq₂.1]
      have hsb : star (bMinus (-(n : ℤ)) q₂ q₁ b₀) = bMinus (-(n : ℤ)) q₁ q₂ (star b₀) := by
        simp only [bMinus, Quaternion.star_smul, star_sub, star_mul, hsv₁, hsv₂,
          neg_mul, mul_neg, neg_neg, mul_assoc]
      have hcw : ∀ x : B2, star (-conjW0 (x * WinvAL)) = star x * WinvAL := fun x ↦ by
        ext <;> simp [conjW0_eq, WinvAL] <;> ring
      rw [← Algebra.smul_mul_assoc, hcw, Quaternion.star_smul, hsb, Algebra.smul_mul_assoc]
    exact h1
  · exact hcore10 hq₁ hq₂ hb
  · -- `(1, 1)` (`R2`): use `bMinus_mul_Winv_mem_R2_basis` directly!
    rw [hD_bm]
    have hcoords_R2 : ∀ {p : B2}, p ∈ EmbPos n 1 →
        ∃ a u₁ u₂ u₃ : ℤ, a % 4 = 1 ∧
          sqD (-(n : ℤ)) p = ⟨0, ((-3 * a + 8 * u₁ : ℤ) : ℚ), ((-3 * a + 8 * u₂ : ℤ) : ℚ), ((a + 8 * u₃ : ℤ) : ℚ)⟩ ∧
          (n : ℤ) = (-3 * a + 8 * u₁) ^ 2 + (-3 * a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 := by
      intro p hp
      obtain ⟨x, hx⟩ := hp.1.1
      have hre := sqD_re (by omega : -(n : ℤ) < 0) hp.1
      have hx0 : (x 0 : ℚ) = (x 1 : ℚ) / 2 - (n : ℚ) / 2 := by
        have : (2 * ((x 0 : ℚ) - (x 1 : ℚ) / 2) - (-(n : ℤ) : ℚ)) = 0 := by
          simpa [sqD, ← hx, ofCoord_R2] using hre
        push_cast at this; linarith
      have hsq : sqD (-(n : ℤ)) p = ⟨0, ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ),
          ((-3 * x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
        ext
        · exact hre
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
      obtain ⟨z, hz, hz4⟩ := hp.2
      have hx1_mod4 : x 1 % 4 = 1 := by
        have : (-3 * x 1 + 8 * x 2 : ℤ) = z := by
          exact_mod_cast (by rw [← hz, hsq] : ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ) = (z : ℚ))
        omega
      have hn_eq : (n : ℤ) = (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1 + 8 * 0) ^ 2 := by
        have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hp.1
        rw [hsq, nrd] at h1; dsimp only at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((n : ℤ) : ℚ) = (((-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1 + 8 * 0) ^ 2 : ℤ) : ℚ))
      exact ⟨x 1, x 2, x 3, 0, hx1_mod4, by simpa using hsq, hn_eq⟩
    obtain ⟨a₁, u₁, u₂, u₃, ha₁, hsq₁, hm₁⟩ := hcoords_R2 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, ha₂, hsq₂, hm₂⟩ := hcoords_R2 hq₂
    have hd8 : (8 : ℤ) ∣ a₂ - a₁ := by
      have h16 : (16 : ℤ) ∣ 19 * (a₂ ^ 2 - a₁ ^ 2) := by
        refine ⟨(a₁ * (-3 * u₁ - 3 * u₂ + u₃) - a₂ * (-3 * v₁ - 3 * v₂ + v₃)) +
          4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2), ?_⟩
        linarith
      rcases (by omega : a₁ % 8 = 1 ∨ a₁ % 8 = 5) with h1 | h1 <;>
      rcases (by omega : a₂ % 8 = 1 ∨ a₂ % 8 = 5) with h2 | h2
      · exact ⟨(a₂ - a₁) / 8, by omega⟩
      · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 1 := ⟨a₁ / 8, by omega⟩
        obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 5 := ⟨a₂ / 8, by omega⟩
        obtain ⟨r, hr⟩ := h16
        have : 19 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (76 * q2 ^ 2 + 95 * q2 - 76 * q1 ^ 2 - 19 * q1 + 28) + 8 := by
          rw [hq1, hq2]; ring
        omega
      · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 5 := ⟨a₁ / 8, by omega⟩
        obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 1 := ⟨a₂ / 8, by omega⟩
        obtain ⟨r, hr⟩ := h16
        have : 19 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (76 * q2 ^ 2 + 19 * q2 - 76 * q1 ^ 2 - 95 * q1 - 29) + 8 := by
          rw [hq1, hq2]; ring
        omega
      · exact ⟨(a₂ - a₁) / 8, by omega⟩
    obtain ⟨d, hd⟩ := hd8
    have ha₂_eq : a₂ = a₁ + 8 * d := by linarith
    set v₁' := v₁ - 3 * d; set v₂' := v₂ - 3 * d; set v₃' := v₃ + d
    have hsq₂' : sqD (-(n : ℤ)) q₂ =
        ⟨0, ((-3 * a₁ + 8 * v₁' : ℤ) : ℚ), ((-3 * a₁ + 8 * v₂' : ℤ) : ℚ), ((a₁ + 8 * v₃' : ℤ) : ℚ)⟩ := by
      rw [hsq₂, ha₂_eq]; ext <;> simp [v₁', v₂', v₃'] <;> ring
    have hm₂' : (n : ℤ) = (-3 * a₁ + 8 * v₁') ^ 2 + (-3 * a₁ + 8 * v₂') ^ 2 + (a₁ + 8 * v₃') ^ 2 := by
      rw [hm₂, ha₂_eq]; dsimp only [v₁', v₂', v₃']; ring
    have hmod4 : (4 : ℤ) ∣ v₃' - (u₁ + u₂ + u₃ - v₁' - v₂') := by
      have h64 : (64 : ℤ) ∣ 16 * a₁ * (-3 * v₁' - 3 * v₂' + v₃' - (-3 * u₁ - 3 * u₂ + u₃)) := by
        refine ⟨u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁' ^ 2 - v₂' ^ 2 - v₃' ^ 2, ?_⟩
        linarith
      obtain ⟨r, hr⟩ := h64
      have h4a : (4 : ℤ) ∣ a₁ * (-3 * v₁' - 3 * v₂' + v₃' - (-3 * u₁ - 3 * u₂ + u₃)) := ⟨r, by linarith⟩
      have hcop : IsCoprime (4 : ℤ) a₁ := ⟨-(a₁ / 4), 1, by omega⟩
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left h4a
      exact ⟨k + (v₁' + v₂' - u₁ - u₂), by linarith⟩
    obtain ⟨k, hk⟩ := hmod4
    have hv₃'_eq : v₃' = u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℤ, a₁ = 4 * t + 1 := ⟨a₁ / 4, by omega⟩
    have hm0_avg : (n : ℚ) = (((-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) / 2 := by
      have h2 : 2 * (n : ℤ) = (-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
          (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
          (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) := by
        rw [← hv₃'_eq, ← ht]; linarith
      have h2q : (2 : ℚ) * (n : ℚ) = (((-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
          (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
          (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) := by exact_mod_cast h2
      linarith
    obtain ⟨cb, rfl⟩ := hb
    have hlin : (1 / 16 : ℚ) • (((n : ℚ) • ofCoord basisR2 cb +
        sqD (-(n : ℤ)) q₁ * ofCoord basisR2 cb * sqD (-(n : ℤ)) q₂) * w0AL) =
        ∑ idx : Fin 4, cb idx • ((1 / 16 : ℚ) • (((n : ℚ) • basisR2 idx +
          sqD (-(n : ℤ)) q₁ * basisR2 idx * sqD (-(n : ℤ)) q₂) * w0AL)) := by
      simp only [ofCoord, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_smul]
      rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rw [hlin]
    refine R2.sum_mem fun idx _ ↦ R2.smul_mem ?_ (cb idx)
    rw [hm0_avg, hsq₁, hsq₂', ht, hv₃'_eq]
    exact bMinus_mul_Winv_mem_R2_basis t u₁ u₂ u₃ v₁' v₂' k idx

def tauX (n : ℕ) : X n → X n :=
  Quotient.lift (fun a ↦ Quotient.mk (EmbPosEquiv n) ⟨a.1, tauEmb a.2.1, tauEmb_mem_EmbPos a.2.2⟩) <| by
    rintro ⟨i, q₁, hq₁⟩ ⟨j, q₂, hq₂⟩ ⟨hij, u, hu, hnu, hconj⟩
    dsimp only at hij hconj
    subst hij
    apply Quotient.sound
    refine ⟨rfl, conjW0 u, conjW0_mem_ord hu, by rwa [nrd_conjW0], ?_⟩
    change conjW0 u * tauEmb q₁ * star (conjW0 u) = tauEmb q₂
    rw [← conjW0_star, tauEmb, tauEmb, ← conjW0_mul, ← conjW0_mul]
    congr 1
    have h1 := congrArg star hconj
    simpa [star_mul, star_star, mul_assoc] using h1

lemma tauX_invol (n : ℕ) (x : X n) : tauX n (tauX n x) = x := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    apply Quotient.sound
    refine ⟨rfl, 1, (ord i).one_mem, by simp [nrd], ?_⟩
    simp [tauEmb_invol]

noncomputable def starOK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :=
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hstar_int : ∀ x : K, IsIntegral ℤ x → IsIntegral ℤ (star x) := fun x hx ↦ by
    obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 x).mp hx
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨a + b, -b, ?_⟩
    rw [hab]
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    dsimp only [K]
    ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.star_mk,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; ring
  { toFun := fun α ↦ ⟨star (α : K), hstar_int α (NumberField.RingOfIntegers.isIntegral α).algebraMap⟩
    invFun := fun α ↦ ⟨star (α : K), hstar_int α (NumberField.RingOfIntegers.isIntegral α).algebraMap⟩
    left_inv := fun α ↦ Subtype.ext (star_star (α : K))
    right_inv := fun α ↦ Subtype.ext (star_star (α : K))
    map_mul' := fun α β ↦ Subtype.ext (by
      change star ((α : K) * (β : K)) = star (α : K) * star (β : K)
      rw [star_mul, mul_comm])
    map_add' := fun α β ↦ Subtype.ext (by
      change star ((α : K) + (β : K)) = star (α : K) + star (β : K)
      rw [star_add]) }

lemma coe_starOK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    ((starOK hn_sq hn8 α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
      QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) = star (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := rfl

lemma starOK_invol {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    starOK hn_sq hn8 (starOK hn_sq hn8 α) = α :=
  Subtype.ext (star_star _)

noncomputable def starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :=
  I.map (starOK hn_sq hn8).toRingHom

lemma mem_starIdeal_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    α ∈ starIdeal hn_sq hn8 I ↔ starOK hn_sq hn8 α ∈ I := by
  unfold starIdeal
  rw [Ideal.mem_map_iff_of_surjective (starOK hn_sq hn8).toRingHom (starOK hn_sq hn8).surjective]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    change starOK hn_sq hn8 (starOK hn_sq hn8 β) ∈ I
    rwa [starOK_invol]
  · intro h
    exact ⟨starOK hn_sq hn8 α, h, (starOK hn_sq hn8).right_inv α⟩

lemma starIdeal_mul {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I J : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    starIdeal hn_sq hn8 (I * J) = starIdeal hn_sq hn8 I * starIdeal hn_sq hn8 J :=
  Ideal.map_mul _ I J

lemma starIdeal_span_int {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    starIdeal hn_sq hn8 (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}) =
      Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  simp only [starIdeal, Ideal.map_span, Set.image_singleton, map_natCast]

lemma absNorm_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    Ideal.absNorm (starIdeal hn_sq hn8 I) = Ideal.absNorm I := by
  let e := starOK hn_sq hn8
  let qEquiv : (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ⧸ I) ≃+*
      (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ⧸ starIdeal hn_sq hn8 I) :=
    Ideal.quotientEquiv I (starIdeal hn_sq hn8 I) e rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact (Nat.card_congr qEquiv.toEquiv).symm

lemma mul_starIdeal_prime {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    (h𝔭_ne : 𝔭 ≠ ⊥) (h𝔭_prime : 𝔭.IsPrime) :
    𝔭 * starIdeal hn_sq hn8 𝔭 = Ideal.span {(Ideal.absNorm 𝔭 : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have h𝔭_max : 𝔭.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
  have hN_pos : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne)
  have hN_gt1 : 1 < Ideal.absNorm 𝔭 := by
    by_contra hle
    exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
  have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔭 := ⟨Ideal.absNorm 𝔭, hN_gt1, Ideal.absNorm_mem 𝔭⟩
  classical
  let p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  have hp_gt1 : 1 < p := hp_spec.1
  have hp_mem : (p : 𝓞 K) ∈ 𝔭 := hp_spec.2
  have hp_prime : p.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_gt1, fun d hd1 hd_lt hdvd ↦ ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔭 := by
      have : (p : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
      rwa [← this]
    rcases h𝔭_prime.mem_or_mem hmul with h | h
    · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
    · have hm1 : 1 < m := by nlinarith
      have hm_lt : m < p := by nlinarith
      exact Nat.find_min hex hm_lt ⟨hm1, h⟩
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this
      exact_mod_cast this
    rw [hfin]; simp
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮
    rw [map_mul, hnorm_p] at this
    exact this.symm
  have hdvd_p2 : Ideal.absNorm 𝔭 ∣ p ^ 2 := ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩
  rcases (Nat.dvd_prime_pow hp_prime).mp hdvd_p2 with ⟨k, hk_le, hk_eq⟩
  have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
  have hisPrime_of_norm : ∀ (I : Ideal (𝓞 K)), Ideal.absNorm I = p → I.IsPrime := by
    intro I hInorm
    have hI_ne_top : I ≠ ⊤ := by
      intro ht; rw [ht, Ideal.absNorm_top] at hInorm; exact hp_prime.ne_one hInorm.symm
    refine Ideal.IsMaximal.isPrime ⟨⟨hI_ne_top, fun J hIJ ↦ ?_⟩⟩
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hIJ.le
    have hmul := congrArg Ideal.absNorm hL
    rw [map_mul, hInorm] at hmul
    rcases (Nat.dvd_prime hp_prime).mp ⟨Ideal.absNorm L, hmul⟩ with h1 | h2
    · exact Ideal.absNorm_eq_one_iff.mp h1
    · exfalso
      have hL1 : Ideal.absNorm L = 1 := by rw [h2] at hmul; nlinarith [hp_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
      exact hIJ.ne hL
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · simp only [pow_one] at hk_eq
    have h𝔮_norm : Ideal.absNorm 𝔮 = p := by
      rw [hk_eq] at hprod_norm; nlinarith [hp_prime.two_le]
    have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
      intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮_norm; exact hp_prime.ne_zero h𝔮_norm.symm
    have h𝔮_prime : 𝔮.IsPrime := hisPrime_of_norm 𝔮 h𝔮_norm
    have hstar_ne : starIdeal hn_sq hn8 𝔭 ≠ ⊥ := by
      intro hb; have := absNorm_starIdeal hn_sq hn8 𝔭
      rw [hb, Ideal.absNorm_bot, hk_eq] at this; exact hp_prime.ne_zero this.symm
    have hstar_dvd : starIdeal hn_sq hn8 𝔭 ∣ 𝔭 * 𝔮 := by
      rw [← h𝔮, ← starIdeal_span_int hn_sq hn8 p, h𝔮, starIdeal_mul]
      exact dvd_mul_right _ _
    have hstar_prime : (starIdeal hn_sq hn8 𝔭).IsPrime :=
      hisPrime_of_norm (starIdeal hn_sq hn8 𝔭) (by rw [absNorm_starIdeal, hk_eq])
    rw [Ideal.dvd_iff_le] at hstar_dvd
    rcases hstar_prime.mul_le.mp hstar_dvd with hle | hle
    · have heq : starIdeal hn_sq hn8 𝔭 = 𝔭 :=
        le_antisymm ((h𝔭_prime.isMaximal h𝔭_ne).eq_of_le hstar_prime.ne_top hle).symm.le hle
      by_cases h𝔭𝔮 : 𝔭 = 𝔮
      · rw [heq, hk_eq, h𝔮, h𝔭𝔮]
      · exfalso
        have hcop : 𝔭 + 𝔮 = ⊤ := by
          by_contra hne
          have h1 : 𝔭 = 𝔭 + 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le hne le_sup_left
          have h2 : 𝔮 ≤ 𝔭 := h1.symm ▸ le_sup_right
          exact h𝔭𝔮 ((h𝔮_prime.isMaximal h𝔮_ne_bot).eq_of_le h𝔭_prime.ne_top h2).symm
        -- Actually simpler: `𝔭` and `𝔮` are distinct maximal ideals, so `𝔭 ⊓ 𝔮 = 𝔭 * 𝔮 = (p)`!
        have hinf : 𝔭 ⊓ 𝔮 = Ideal.span {(p : 𝓞 K)} := by
          rw [h𝔮]
          exact le_antisymm (by
            have h1 : (𝔭 ⊓ 𝔮) * (𝔭 + 𝔮) ≤ 𝔭 * 𝔮 := by
              rw [mul_add]
              exact sup_le (by rw [mul_comm]; exact Ideal.mul_mono_right inf_le_right)
                (Ideal.mul_mono_left inf_le_left)
            rw [hcop, Ideal.mul_top] at h1; exact h1) (le_inf Ideal.mul_le_left Ideal.mul_le_right)
        -- For every `x ∈ 𝓞 K`, `x - starOK x ∈ 𝔭` AND `∈ 𝔮`, because `|𝓞 K / 𝔭| = p`!
        have hfix_mod : ∀ (𝔓 : Ideal (𝓞 K)), Ideal.absNorm 𝔓 = p →
            starIdeal hn_sq hn8 𝔓 = 𝔓 → ∀ x : 𝓞 K, x - starOK hn_sq hn8 x ∈ 𝔓 := by
          intro 𝔓 hPnorm hPstar x
          have hcard : Nat.card (𝓞 K ⧸ 𝔓) = p := by rw [← hPnorm, Ideal.absNorm_apply]; rfl
          have : Finite (𝓞 K ⧸ 𝔓) := Nat.finite_of_card_ne_zero (hcard ▸ hp_prime.ne_zero)
          have : Fintype (𝓞 K ⧸ 𝔓) := Fintype.ofFinite _
          -- In `𝓞 K / 𝔓` of prime size `p`, `ℤ → 𝓞 K / 𝔓` is surjective!
          have hsurj : Function.Surjective (Int.cast : ℤ → 𝓞 K ⧸ 𝔓) := by
            have hchar : (p : 𝓞 K ⧸ 𝔓) = 0 := by
              have hmem : (p : 𝓞 K) ∈ 𝔓 := by rw [← hPnorm]; exact Ideal.absNorm_mem 𝔓
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
            have hinj : Function.Injective (fun k : Fin p ↦ ((k : ℕ) : 𝓞 K ⧸ 𝔓)) := by
              intro a b hab
              by_contra hne
              have hd : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) ∈ 𝔓 := by
                have hsub : ((a : ℤ) - (b : ℤ) : 𝓞 K) ∈ 𝔓 := by
                  rw [← Ideal.Quotient.eq_zero_iff_mem]; push_cast; exact sub_eq_zero.mpr hab
                rcases le_total (a : ℤ) (b : ℤ) with hle | hle
                · have hneg : ((b : ℤ) - (a : ℤ) : 𝓞 K) ∈ 𝔓 := by
                    simpa using 𝔓.neg_mem hsub
                  have : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) = ((b : ℤ) - (a : ℤ) : 𝓞 K) := by
                    have hba : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
                    have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) =
                        (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : 𝓞 K) := (Int.cast_natCast _).symm
                    rw [hcast, hba]; push_cast; rfl
                  rwa [this]
                · have : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) = ((a : ℤ) - (b : ℤ) : 𝓞 K) := by
                    have hab' : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
                    have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) =
                        (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : 𝓞 K) := (Int.cast_natCast _).symm
                    rw [hcast, hab']; push_cast; rfl
                  rwa [this]
              set d := Int.natAbs ((a : ℤ) - (b : ℤ))
              have hd_pos : 0 < d := by omega
              have hd_lt : d < p := by omega
              have hcop_dp : Nat.Coprime d p := ((hp_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
              have h1_mem : (1 : 𝓞 K) ∈ 𝔓 := by
                have hbez := Nat.gcd_eq_gcd_ab d p
                rw [hcop_dp.gcd_eq_one] at hbez
                have h1eq : (1 : 𝓞 K) = (d : 𝓞 K) * (Nat.gcdA d p : 𝓞 K) + (p : 𝓞 K) * (Nat.gcdB d p : 𝓞 K) := by
                  exact_mod_cast hbez
                rw [h1eq]
                exact 𝔓.add_mem (𝔓.mul_mem_right _ hd)
                  (𝔓.mul_mem_right _ (by rw [← hPnorm]; exact Ideal.absNorm_mem 𝔓))
              have htop : 𝔓 = ⊤ := Ideal.eq_top_of_isUnit_mem 𝔓 h1_mem isUnit_one
              rw [htop, Ideal.absNorm_top] at hPnorm; exact hp_prime.ne_one hPnorm.symm
            have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
              rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
            intro y
            obtain ⟨k, hk⟩ := hbij.2 y
            exact ⟨(k : ℕ), by simpa using hk⟩
          obtain ⟨m, hm⟩ := hsurj (Ideal.Quotient.mk 𝔓 x)
          have hxm : x - (m : 𝓞 K) ∈ 𝔓 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, hm, sub_self]
          have hxm_star : starOK hn_sq hn8 x - (m : 𝓞 K) ∈ 𝔓 := by
            have h1 : starOK hn_sq hn8 (x - (m : 𝓞 K)) ∈ starIdeal hn_sq hn8 𝔓 :=
              Ideal.mem_map_of_mem _ hxm
            rw [hPstar, map_sub, map_intCast] at h1
            exact h1
          have hdiff : x - starOK hn_sq hn8 x = (x - (m : 𝓞 K)) - (starOK hn_sq hn8 x - (m : 𝓞 K)) := by ring
          rw [hdiff]; exact 𝔓.sub_mem hxm hxm_star
        have h𝔮_star : starIdeal hn_sq hn8 𝔮 = 𝔮 := by
          have h1 : 𝔭 * starIdeal hn_sq hn8 𝔮 = 𝔭 * 𝔮 := by
            rw [← heq, ← starIdeal_mul, ← h𝔮, starIdeal_span_int, h𝔮, heq]
          exact mul_left_cancel₀ h𝔭_ne h1
        let ω_half : 𝓞 K := ⟨(1 + (QuadraticAlgebra.omega : K)) / 2,
          (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨0, 1, by simp⟩⟩
        have hmem_p : ω_half - starOK hn_sq hn8 ω_half ∈ Ideal.span {(p : 𝓞 K)} := by
          rw [← hinf]
          exact ⟨hfix_mod 𝔭 hk_eq heq ω_half, hfix_mod 𝔮 h𝔮_norm h𝔮_star ω_half⟩
        rw [Ideal.mem_span_singleton] at hmem_p
        obtain ⟨r, hr⟩ := hmem_p
        obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have hcoe := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
        have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
          rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
          dsimp only [K]
          ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
            QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
        have him := congrArg QuadraticAlgebra.im hcoe
        change ((ω_half : K) - star (ω_half : K)).im = ((p : K) * (r : K)).im at him
        rw [hab] at him
        have hωim : ((ω_half : K) - star (ω_half : K)).im = 1 := by
          change ((1 + (QuadraticAlgebra.omega : K)) / 2 - star ((1 + (QuadraticAlgebra.omega : K)) / 2)).im = 1
          rw [h1w]; simp; norm_num
        have hrim : ((p : K) * ((a : K) + (b : K) * ((1 + (QuadraticAlgebra.omega : K)) / 2))).im =
            (p : ℚ) * (b : ℚ) / 2 := by
          rw [h1w, mul_add]
          dsimp only [K]
          simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
            QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast]; ring
        rw [hωim, hrim] at him
        have hpb : (p : ℤ) * b = 2 := by
          exact_mod_cast (by push_cast; linarith : (((p : ℤ) * b : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
        have hp2 : p = 2 := by
          have hdvd : (p : ℤ) ∣ 2 := ⟨b, hpb.symm⟩
          have hdvd' : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd' with h1 | h2
          · exact absurd h1 hp_prime.ne_one
          · exact h2
        -- `p = 2` means `ω_half - star ω_half = ω = 2 * r`, impossible by comparing `.re` and `.im`!
        have hre := congrArg QuadraticAlgebra.re hcoe
        change ((ω_half : K) - star (ω_half : K)).re = ((p : K) * (r : K)).re at hre
        rw [hab, hp2] at hre
        have hωre : ((ω_half : K) - star (ω_half : K)).re = 0 := by
          change ((1 + (QuadraticAlgebra.omega : K)) / 2 - star ((1 + (QuadraticAlgebra.omega : K)) / 2)).re = 0
          rw [h1w]; simp
        have hrre : (((2 : ℕ) : K) * ((a : K) + (b : K) * ((1 + (QuadraticAlgebra.omega : K)) / 2))).re =
            2 * (a : ℚ) + (b : ℚ) := by
          rw [h1w, mul_add]
          dsimp only [K]
          simp only [Nat.cast_ofNat, two_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
            QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
          ring
        rw [hωre, hrre] at hre
        have h2ab : 2 * a + b = 0 := by
          exact_mod_cast (by push_cast; linarith : ((2 * a + b : ℤ) : ℚ) = ((0 : ℤ) : ℚ))
        rw [hp2] at hpb
        omega
    · have heq : starIdeal hn_sq hn8 𝔭 = 𝔮 :=
        le_antisymm ((h𝔮_prime.isMaximal h𝔮_ne_bot).eq_of_le hstar_prime.ne_top hle).symm.le hle
      rw [heq, hk_eq, ← h𝔮]
  · have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by
      rw [hk_eq] at hprod_norm; nlinarith [hp_prime.two_le]
    have h𝔮_top : 𝔮 = ⊤ := Ideal.absNorm_eq_one_iff.mp h𝔮1
    rw [h𝔮_top, Ideal.mul_top] at h𝔮
    rw [hk_eq, ← h𝔮, starIdeal_span_int, Ideal.span_singleton_mul_span_singleton]
    apply congrArg (fun x : 𝓞 K ↦ Ideal.span {x})
    push_cast
    ring

lemma mul_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (hI : I ≠ ⊥) :
    I * starIdeal hn_sq hn8 I = Ideal.span {(Ideal.absNorm I : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) I ?_ ?_ ?_ hI
  · intro h; exact absurd Submodule.zero_eq_bot h
  · intro u hu _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have htop : starIdeal hn_sq hn8 ⊤ = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (by
        have h1 : starOK hn_sq hn8 1 ∈ starIdeal hn_sq hn8 ⊤ := Ideal.mem_map_of_mem _ Submodule.mem_top
        rwa [map_one] at h1) isUnit_one
    rw [htop, Ideal.top_mul, Ideal.absNorm_top, Nat.cast_one, Ideal.span_singleton_one]
  · intro a p ha hp ih _
    have hp_ne : p ≠ ⊥ := hp.ne_zero
    have hp_prime : p.IsPrime := Ideal.isPrime_of_prime hp
    rw [starIdeal_mul, map_mul, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
    calc p * a * (starIdeal hn_sq hn8 p * starIdeal hn_sq hn8 a)
        = (p * starIdeal hn_sq hn8 p) * (a * starIdeal hn_sq hn8 a) := by ring
      _ = Ideal.span {(Ideal.absNorm p : 𝓞 K)} * Ideal.span {(Ideal.absNorm a : 𝓞 K)} := by
          rw [mul_starIdeal_prime hn_sq hn8 hp_ne hp_prime, ih ha]

lemma classGroup_mk0_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))) :
    let I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :=
      ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
        rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
        exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
    ClassGroup.mk0 I' = (ClassGroup.mk0 I)⁻¹ := by
  intro I'
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨(Ideal.absNorm I.1 : 𝓞 _), mul_starIdeal hn_sq hn8 I.1 (nonZeroDivisors.ne_zero I.2)⟩

lemma tauX_clKAct {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    tauX n (clKAct hn_sq hn8 A x) = clKAct hn_sq hn8 A⁻¹ (tauX n x) := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨I, hI_cls, hI_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, _, hJ_ord, hord⟩ := ideal_bimod_rep hn_sq hn8 hq.1 I hI_odd
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hy_bimod ⟨m, hny⟩ hq (by rw [← hαq]; exact hord αq)
    rw [clKAct_eq_of_rep hn_sq hn8 A hq I hI_cls hI_odd ⟨m, hny⟩ hJ_ord hq'_mem]
    let I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :=
      ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
        rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
        exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
    have hI'_cls : ClassGroup.mk0 I' = A⁻¹ := by
      rw [← hI_cls]; exact classGroup_mk0_starIdeal hn_sq hn8 I
    have hI'_odd : Odd (Ideal.absNorm I'.1) := by
      change Odd (Ideal.absNorm (starIdeal hn_sq hn8 I.1))
      rw [absNorm_starIdeal]; exact hI_odd
    have hny' : ∃ m' : ℤ, nrd (conjW0 y) = 2 * m' + 1 := ⟨m, by rw [nrd_conjW0, hny]⟩
    have hJ'_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal (tauEmb q) (tauEmb_mem_EmbPos hq).1 I'.1 ↔
        ∃ b ∈ bimod j i, z = conjW0 y * b := by
      intro z
      have hconj_J : z ∈ J_of_ideal (tauEmb q) (tauEmb_mem_EmbPos hq).1 I'.1 ↔
          conjW0 z ∈ J_of_ideal q hq.1 I.1 := by
        let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
        let φ := embNeg n q (sqD_sq hq.1)
        let φ' := embNeg n (tauEmb q) (sqD_sq (tauEmb_mem_EmbPos hq).1)
        constructor
        · rintro ⟨S, hS, rfl⟩
          classical
          have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)) := by
            intro p₁ p₂ h; dsimp only at h
            exact Prod.ext ((starOK hn_sq hn8).injective (Prod.mk.inj h).1)
              (by have := congrArg conjW0 (Prod.mk.inj h).2; simpa [conjW0_invol] using this)
          refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)), ?_, ?_⟩
          · intro p hp; rw [Finset.mem_image] at hp; obtain ⟨p₀, hp₀, rfl⟩ := hp
            exact ⟨(mem_starIdeal_iff hn_sq hn8 I.1 p₀.1).mp (hS p₀ hp₀).1,
              conjW0_mem_hurwitz (hS p₀ hp₀).2⟩
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
            have hcw_sum : ∀ (s : Finset (𝓞 K × B2)) (f : 𝓞 K × B2 → B2),
                conjW0 (∑ p ∈ s, f p) = ∑ p ∈ s, conjW0 (f p) := fun s f ↦ by
              induction s using Finset.induction with
              | empty => simp [conjW0_eq]
              | @insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, conjW0_add, ih]
            rw [hcw_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only
            rw [conjW0_mul, embNeg_tauEmb (by omega : 0 < n) hq, conjW0_invol, coe_starOK]
        · rintro ⟨S, hS, hz⟩
          classical
          have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)) := by
            intro p₁ p₂ h; dsimp only at h
            exact Prod.ext ((starOK hn_sq hn8).injective (Prod.mk.inj h).1)
              (by have := congrArg conjW0 (Prod.mk.inj h).2; simpa [conjW0_invol] using this)
          refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)), ?_, ?_⟩
          · intro p hp; rw [Finset.mem_image] at hp; obtain ⟨p₀, hp₀, rfl⟩ := hp
            exact ⟨(mem_starIdeal_iff hn_sq hn8 I.1 _).mpr (by
              dsimp only; rw [starOK_invol]; exact (hS p₀ hp₀).1),
              conjW0_mem_hurwitz (hS p₀ hp₀).2⟩
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
            have hz' := congrArg conjW0 hz
            rw [conjW0_invol] at hz'
            rw [hz']
            have hcw_sum : ∀ (s : Finset (𝓞 K × B2)) (f : 𝓞 K × B2 → B2),
                conjW0 (∑ p ∈ s, f p) = ∑ p ∈ s, conjW0 (f p) := fun s f ↦ by
              induction s using Finset.induction with
              | empty => simp [conjW0_eq]
              | @insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, conjW0_add, ih]
            rw [hcw_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only
            rw [conjW0_mul, embNeg_tauEmb (by omega : 0 < n) hq, coe_starOK, star_star]
      constructor
      · rintro ⟨hz_ord, hz_J⟩
        obtain ⟨b, hb, hbe⟩ := (hJ_ord (conjW0 z)).mp ⟨conjW0_mem_ord hz_ord, hconj_J.mp hz_J⟩
        refine ⟨conjW0 b, conjW0_mem_bimod hb, ?_⟩
        have := congrArg conjW0 hbe
        rw [conjW0_invol, conjW0_mul] at this
        exact this
      · rintro ⟨b, hb, rfl⟩
        have h1 : conjW0 (conjW0 y * b) = y * conjW0 b := by rw [conjW0_mul, conjW0_invol]
        have h2 := (hJ_ord (conjW0 (conjW0 y * b))).mpr ⟨conjW0 b, conjW0_mem_bimod hb, h1⟩
        exact ⟨by simpa [conjW0_invol] using conjW0_mem_ord h2.1, hconj_J.mpr h2.2⟩
    have hq'_tau_eq : (nrd (conjW0 y))⁻¹ • (star (conjW0 y) * tauEmb q * conjW0 y) = tauEmb q' := by
      rw [nrd_conjW0, ← conjW0_star, tauEmb, tauEmb, ← conjW0_mul, ← conjW0_mul]
      have hcw_smul : ∀ (r : ℚ) (v : B2), conjW0 (r • v) = r • conjW0 v := fun r v ↦ by
        ext <;> simp [conjW0_eq]
      rw [← hcw_smul]
      congr 1
      simp only [q', Quaternion.star_smul, star_mul, star_star, mul_assoc]
    have hq'_tau_mem : (nrd (conjW0 y))⁻¹ • (star (conjW0 y) * tauEmb q * conjW0 y) ∈ EmbPos n j := by
      rw [hq'_tau_eq]; exact tauEmb_mem_EmbPos hq'_mem
    change Quotient.mk (EmbPosEquiv n) ⟨j, tauEmb q', tauEmb_mem_EmbPos hq'_mem⟩ =
      clKAct hn_sq hn8 A⁻¹ (Quotient.mk (EmbPosEquiv n) ⟨i, tauEmb q, tauEmb_mem_EmbPos hq⟩)
    rw [clKAct_eq_of_rep hn_sq hn8 A⁻¹ (tauEmb_mem_EmbPos hq) I' hI'_cls hI'_odd hny' hJ'_ord hq'_tau_mem]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq'_tau_eq.symm))

lemma mem_ideal_iff_embNeg_mem_J {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embNeg n q (sqD_sq hq) α ∈ J_of_ideal q hq I.1 ↔ α ∈ I.1 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  constructor
  · intro hαJ
    have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    have hN_pos : 0 < Ideal.absNorm I.1 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
    have hN_ne : (Ideal.absNorm I.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hmul_le : starIdeal hn_sq hn8 I.1 * Ideal.span {α} ≤ starIdeal hn_sq hn8 I.1 * I.1 := by
      rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      suffices hxa : x * α ∈ starIdeal hn_sq hn8 I.1 * I.1 by
        rw [← mul_assoc]; exact Ideal.mul_mem_right r _ hxa
      rw [mul_comm, mul_starIdeal hn_sq hn8 I.1 hI_ne, Ideal.mem_span_singleton]
      rcases hαJ with ⟨S, hS, hsum⟩
      have hxα_eq : φ ((x * α : 𝓞 K) : K) = ((Ideal.absNorm I.1 : ℚ) : B2) *
          ∑ p ∈ S.attach, φ (((Ideal.mem_span_singleton.mp (by
            have hmem : x * p.1.1 ∈ Ideal.span {(Ideal.absNorm I.1 : 𝓞 K)} := by
              rw [← mul_starIdeal hn_sq hn8 I.1 hI_ne, mul_comm]
              exact Ideal.mul_mem_mul hx (hS p.1 p.2).1
            exact hmem)).choose : 𝓞 K) : K) * p.1.2 := by
        rw [coe_mul_OK, map_mul, hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmem : x * p.1.1 ∈ Ideal.span {(Ideal.absNorm I.1 : 𝓞 K)} := by
          rw [← mul_starIdeal hn_sq hn8 I.1 hI_ne, mul_comm]
          exact Ideal.mul_mem_mul hx (hS p.1 p.2).1
        have hspec := (Ideal.mem_span_singleton.mp hmem).choose_spec
        rw [← mul_assoc, ← map_mul, ← coe_mul_OK]
        conv_lhs => rw [hspec]
        rw [coe_mul_OK, map_mul, mul_assoc]
        congr 1
        change φ ((Ideal.absNorm I.1 : ℤ) : K) = _
        rw [map_intCast]; norm_cast
      have hdiv_hur : φ (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K)) ∈ hurwitz := by
        rw [map_smul, hxα_eq, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
        exact hurwitz.sum_mem fun p _ ↦ hurwitz.mul_mem
          (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq _)) (hS p.1 p.2).2
      have hdiv_int : IsIntegral ℤ (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K)) :=
        (embNeg_mem_hurwitz_iff hn_sq hn8 hq _).mp hdiv_hur
      refine ⟨⟨((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change ((x * α : 𝓞 K) : K) = (Ideal.absNorm I.1 : K) * (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K))
      rw [Algebra.smul_def, ← mul_assoc]
      have : (Ideal.absNorm I.1 : K) = algebraMap ℚ K (Ideal.absNorm I.1 : ℚ) := by norm_cast
      rw [this, ← map_mul, mul_inv_cancel₀ hN_ne, map_one, one_mul]
    have hstar_ne : starIdeal hn_sq hn8 I.1 ≠ ⊥ := by
      intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
      rw [hb, Ideal.absNorm_bot] at this
      exact hI_ne (Ideal.absNorm_eq_zero_iff.mp this.symm)
    have hle : Ideal.span {α} ≤ I.1 := by
      rw [← Ideal.dvd_iff_le] at hmul_le ⊢
      obtain ⟨c, hc⟩ := hmul_le
      refine ⟨c, mul_left_cancel₀ hstar_ne ?_⟩
      rw [← mul_assoc]; exact hc
    exact hle (Ideal.subset_span rfl)
  · intro hα
    exact ⟨{(α, 1)}, fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hα, hurwitz.one_mem⟩, by simp ⟩

lemma nrd_ideal_bimod_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_odd : Odd (Ideal.absNorm I.1)) {y : B2}
    (hy_J : ∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) :
    nrd y = (Ideal.absNorm I.1 : ℚ) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  -- First note `y ∈ hurwitz` and `nrd y` is unique for `I` (independent of `y`!).
  have hy_hur : y ∈ hurwitz := by
    obtain ⟨S, hS, hsum⟩ := (hy_J y).mpr ⟨1, hurwitz.one_mem, (mul_one y).symm⟩
    rw [hsum]
    exact hurwitz.sum_mem fun p hp ↦
      hurwitz.mul_mem (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq p.1)) (hS p hp).2
  -- Prove by prime factorization of `I.1` (generalizing `i, q, hq, y`)!
  suffices h : ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → Odd (Ideal.absNorm J) →
      ∀ (i₀ : Fin 2) (q₀ : B2) (hq₀ : q₀ ∈ Emb (-(n : ℤ)) i₀) (y₀ : B2),
      (∀ z, z ∈ J_of_ideal q₀ hq₀ J ↔ ∃ h ∈ hurwitz, z = y₀ * h) →
      nrd y₀ = (Ideal.absNorm J : ℚ) from
    h I.1 (nonZeroDivisors.ne_zero I.2) hI_odd i q hq y hy_J
  intro J hJ_ne hJ_odd
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ_ne hJ_odd
  · intro u hu _ _ i₀ q₀ hq₀ y₀ hy₀_J
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    rw [Ideal.absNorm_top, Nat.cast_one]
    have h1_mem : (1 : B2) ∈ J_of_ideal q₀ hq₀ ⊤ :=
      ⟨{(1, 1)}, fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨Submodule.mem_top, hurwitz.one_mem⟩, by simp⟩
    obtain ⟨h, hh_hur, hh_eq⟩ := (hy₀_J 1).mp h1_mem
    have hy₀_hur : y₀ ∈ hurwitz := by
      obtain ⟨S, hS, hsum⟩ := (hy₀_J y₀).mpr ⟨1, hurwitz.one_mem, (mul_one y₀).symm⟩
      rw [hsum]; exact hurwitz.sum_mem fun p hp ↦
        hurwitz.mul_mem (ord_le_hurwitz i₀ (embNeg_mem_ord hn_sq hn8 hq₀ p.1)) (hS p hp).2
    obtain ⟨my, hmy⟩ := hurwitz_nrd_nat hy₀_hur
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hh_hur
    have hprod : nrd y₀ * nrd h = 1 := by rw [← nrd_mul_B2', ← hh_eq]; simp [nrd]
    have h1 : my * mh = 1 := by
      exact_mod_cast (by push_cast; rw [← hmy, ← hmh]; exact hprod : ((my * mh : ℕ) : ℚ) = 1)
    rw [hmy, Nat.eq_one_of_mul_eq_one_right h1]; norm_num
  · intro a p ha hp ih _ hpa_odd i₀ q₀ hq₀ y₀ hy₀_J
    have hpa_norm : Ideal.absNorm (p * a) = Ideal.absNorm p * Ideal.absNorm a := map_mul _ p a
    rw [hpa_norm] at hpa_odd
    have hp_odd : Odd (Ideal.absNorm p) := (Nat.odd_mul.mp hpa_odd).1
    have ha_odd : Odd (Ideal.absNorm a) := (Nat.odd_mul.mp hpa_odd).2
    have hp_ne : p ≠ ⊥ := hp.ne_zero
    have hp_prime : p.IsPrime := Ideal.isPrime_of_prime hp
    -- Factor `J_of_ideal q₀ hq₀ (p * a)` via `ideal_bimod_rep` for `a` and `p`!
    obtain ⟨j₁, ya, hya_bimod, ⟨ma, hnya⟩, hJa_hur, _, hord_a⟩ :=
      ideal_bimod_rep hn_sq hn8 hq₀ ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ha_odd
    have hnya_val : nrd ya = (Ideal.absNorm a : ℚ) := ih ha ha_odd i₀ q₀ hq₀ ya hJa_hur
    -- Note `qa := (nrd ya)⁻¹ • (star ya * q₀ * ya) ∈ Emb (-n) j₁`!
    set qa := (nrd ya)⁻¹ • (star ya * q₀ * ya)
    have hnya_ne : nrd ya ≠ 0 := by rw [hnya]; intro h; exact absurd (by exact_mod_cast h : 2 * ma + 1 = 0) (by omega)
    have hqa_emb : qa ∈ Emb (-(n : ℤ)) j₁ := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₀
      have hqa_ord : qa ∈ ord j₁ := by
        have h1 := hord_a αq; rw [hαq] at h1; exact h1
      have hsy_y : star ya * ya = ((nrd ya : ℚ) : B2) := by
        have := mul_star_eq_nrd (star ya); rwa [nrd_star_B2, star_star] at this
      have hy_sy : ya * star ya = ((nrd ya : ℚ) : B2) := mul_star_eq_nrd ya
      refine ⟨hqa_ord, ?_⟩
      have hmul : qa * qa = (nrd ya)⁻¹ • (star ya * (q₀ * q₀) * ya) := by
        simp only [qa, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
        have h1 : (star ya * q₀ * ya) * (star ya * q₀ * ya) = star ya * (q₀ * ((nrd ya : ℚ) : B2) * q₀) * ya := by
          calc (star ya * q₀ * ya) * (star ya * q₀ * ya)
              = star ya * q₀ * (ya * star ya) * q₀ * ya := by simp only [mul_assoc]
            _ = star ya * (q₀ * ((nrd ya : ℚ) : B2) * q₀) * ya := by rw [hy_sy]; simp only [mul_assoc]
        have hcomm : ((nrd ya : ℚ) : B2) * q₀ = q₀ * ((nrd ya : ℚ) : B2) := by ext <;> simp <;> ring
        rw [h1, ← hcomm, ← mul_assoc _ q₀ q₀, ← smul_eq_mul_rat_B2]
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
        congr 1; field_simp [hnya_ne]
      have hsmul : (-(n : ℤ) : ℚ) • qa = (nrd ya)⁻¹ • (star ya * ((-(n : ℤ) : ℚ) • q₀) * ya) := by
        simp only [qa, smul_smul, mul_comm (-(n : ℤ) : ℚ) (nrd ya)⁻¹]
        rw [← smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hconst : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) =
          (nrd ya)⁻¹ • (star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ya) := by
        have hcomm : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * star ya =
            star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by ext <;> simp <;> ring
        have hcomm2 : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ((nrd ya : ℚ) : B2) =
            ((nrd ya : ℚ) : B2) * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by ext <;> simp; ring
        rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2, smul_smul,
          inv_mul_cancel₀ hnya_ne, one_smul]
      show qa * qa - (-(n : ℤ) : ℚ) • qa + ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0
      rw [hmul, hsmul, hconst, ← smul_sub, ← smul_add]
      have hlin : star ya * (q₀ * q₀) * ya - star ya * ((-(n : ℤ) : ℚ) • q₀) * ya +
          star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ya =
          star ya * (q₀ * q₀ - (-(n : ℤ) : ℚ) • q₀ +
            ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2)) * ya := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
      have hq0_eq : q₀ * q₀ - (-(n : ℤ) : ℚ) • q₀ +
          ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0 := by
        simpa [Int.cast_neg, Int.cast_natCast] using hq₀.2
      rw [hlin, hq0_eq, mul_zero, zero_mul, smul_zero]
    obtain ⟨_, yp, hyp_bimod, ⟨mp, hnyp⟩, hJp_hur, _, _⟩ :=
      ideal_bimod_rep hn_sq hn8 hqa_emb ⟨p, mem_nonZeroDivisors_of_ne_zero hp_ne⟩ hp_odd
    -- Step 1: Show `nrd yp = Ideal.absNorm p` for prime ideal `p`!
    have hnyp_val : nrd yp = (Ideal.absNorm p : ℚ) := by
      have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne
      have hN_pos : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      have hN_gt1 : 1 < Ideal.absNorm p := by
        by_contra hle; exact hp_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
      have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ p := ⟨Ideal.absNorm p, hN_gt1, Ideal.absNorm_mem p⟩
      let q_pr := Nat.find hex
      have hq_spec := Nat.find_spec hex
      have hq_prime : q_pr.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
        obtain ⟨m, hm⟩ := hdvd
        have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ p := by
          have : (q_pr : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
          rw [← this]; exact hq_spec.2
        rcases hp_prime.mem_or_mem hmul with h | h
        · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
        · have hm1 : 1 < m := by nlinarith
          have hm_lt : m < q_pr := by nlinarith
          exact Nat.find_min hex hm_lt ⟨hm1, h⟩
      have hq_mem_J : ((q_pr : ℤ) : B2) ∈ J_of_ideal qa hqa_emb p := by
        refine ⟨{((q_pr : 𝓞 K), 1)}, fun r hr ↦ by
          simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hq_spec.2, hurwitz.one_mem⟩, ?_⟩
        simp only [Finset.sum_singleton, mul_one]
        symm
        change embNeg n qa (sqD_sq hqa_emb) ((q_pr : ℤ) : K) = _
        rw [map_intCast]
      obtain ⟨wq, hwq_hur, hwq_eq⟩ := (hJp_hur _).mp hq_mem_J
      obtain ⟨myp, hmyp⟩ := hurwitz_nrd_nat (bimod_le_hurwitz _ _ hyp_bimod)
      obtain ⟨mwq, hmwq⟩ := hurwitz_nrd_nat hwq_hur
      have hprod_q : myp * mwq = q_pr ^ 2 := by
        have h1 := congrArg nrd hwq_eq
        rw [nrd_mul_B2', hmyp, hmwq] at h1
        have h2 : nrd ((q_pr : ℤ) : B2) = ((q_pr ^ 2 : ℕ) : ℚ) := by simp [nrd]
        rw [h2] at h1
        exact_mod_cast (by push_cast at h1 ⊢; exact h1.symm : ((myp * mwq : ℕ) : ℚ) = ((q_pr ^ 2 : ℕ) : ℚ))
      have hdvd_q2 : myp ∣ q_pr ^ 2 := ⟨mwq, hprod_q.symm⟩
      have hmyp_ne1 : myp ≠ 1 := by
        intro h1
        have hn1 : nrd yp = 1 := by rw [hmyp, h1]; norm_num
        have h1_in : (1 : B2) ∈ J_of_ideal qa hqa_emb p := (hJp_hur 1).mpr
          ⟨star yp, star_mem_hurwitz (bimod_le_hurwitz _ _ hyp_bimod), by rw [mul_star_eq_nrd, hn1]; simp⟩
        exact hp_max.ne_top (embAlgHom_ideal_mul_hurwitz_eq_one hn_sq hn8 hqa_emb h1_in)
      have hnorm_q : Ideal.absNorm (Ideal.span {(q_pr : 𝓞 K)}) = q_pr ^ 2 := by
        rw [Ideal.absNorm_span_singleton]
        have hpeq : (q_pr : 𝓞 K) = algebraMap ℤ (𝓞 K) (q_pr : ℤ) := by norm_cast
        rw [hpeq, Algebra.norm_algebraMap]
        have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
          have := NumberField.RingOfIntegers.rank K
          rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
        rw [hfin]; simp
      have hNp_dvd : Ideal.absNorm p ∣ q_pr ^ 2 := by
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
        have := congrArg Ideal.absNorm hr; rw [map_mul, hnorm_q] at this
        exact ⟨Ideal.absNorm r, this⟩
      rcases (Nat.dvd_prime_pow hq_prime).mp hdvd_q2 with ⟨k₁, hk₁_le, hk₁_eq⟩
      rcases (Nat.dvd_prime_pow hq_prime).mp hNp_dvd with ⟨k₂, hk₂_le, hk₂_eq⟩
      have hk₁_ne0 : k₁ ≠ 0 := by intro h0; rw [h0] at hk₁_eq; exact hmyp_ne1 hk₁_eq
      have hk₂_ne0 : k₂ ≠ 0 := by intro h0; rw [h0, pow_zero] at hk₂_eq; omega
      rcases (by omega : k₁ = 1 ∨ k₁ = 2) with rfl | rfl <;>
      rcases (by omega : k₂ = 1 ∨ k₂ = 2) with rfl | rfl
      · rw [hmyp, hk₁_eq, hk₂_eq]
      · -- `absNorm p = q_pr^2`, so `p = Ideal.span {q_pr}`, hence `yp ∈ q_pr * hurwitz`, so `q_pr^2 ∣ myp`!
        exfalso
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
        have hr1 : Ideal.absNorm r = 1 := by
          have := congrArg Ideal.absNorm hr; rw [map_mul, hnorm_q, hk₂_eq] at this
          nlinarith [hq_prime.two_le]
        rw [Ideal.absNorm_eq_one_iff.mp hr1, Ideal.mul_top] at hr
        have hyp_J : yp ∈ J_of_ideal qa hqa_emb p := (hJp_hur yp).mpr ⟨1, hurwitz.one_mem, (mul_one yp).symm⟩
        rw [← hr] at hyp_J
        rcases hyp_J with ⟨S, hS, hsum⟩
        have hdiv_hur : ((q_pr : ℚ)⁻¹ : ℚ) • yp ∈ hurwitz := by
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have hsum_q : yp = ((q_pr : ℚ) : B2) * ∑ s ∈ S.attach,
              embNeg n qa (sqD_sq hqa_emb) (Ideal.mem_span_singleton.mp (hS s.1 s.2).1).choose * s.1.2 := by
            rw [hsum, Finset.mul_sum, ← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hspec := (Ideal.mem_span_singleton.mp (hS s.1 s.2).1).choose_spec
            conv_lhs => rw [hspec]
            rw [coe_mul_OK, map_mul, mul_assoc]
            congr 1; change embNeg n qa (sqD_sq hqa_emb) ((q_pr : ℤ) : K) = _; rw [map_intCast]; norm_cast
          rw [hsum_q, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
          exact hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
            (ord_le_hurwitz j₁ (embNeg_mem_ord hn_sq hn8 hqa_emb _)) (hS s.1 s.2).2
        obtain ⟨md, hmd⟩ := hurwitz_nrd_nat hdiv_hur
        have hq2_eq : myp = q_pr ^ 2 * md := by
          have h1 : nrd (((q_pr : ℚ)⁻¹ : ℚ) • yp) = (q_pr : ℚ)⁻¹ ^ 2 * nrd yp := by
            simp [nrd]; ring
          rw [hmd, hmyp] at h1
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have h2 : (myp : ℚ) = (q_pr : ℚ) ^ 2 * (md : ℚ) := by field_simp [hq_ne] at h1; linarith
          exact_mod_cast h2
        rw [hk₁_eq, pow_one] at hq2_eq
        have hmd_pos : 0 < md := by
          rcases Nat.eq_zero_or_pos md with rfl | hpos
          · simp at hq2_eq; exact absurd hq2_eq hq_prime.ne_zero
          · exact hpos
        nlinarith [hq_prime.two_le]
      · -- `myp = q_pr^2`, `absNorm p = q_pr`: then `mwq = 1`, so `p ≤ (q_pr)`, contradicting `absNorm p = q_pr < q_pr^2`!
        exfalso
        have hmwq1 : mwq = 1 := by rw [hk₁_eq] at hprod_q; nlinarith [hq_prime.two_le]
        have hnwq : nrd wq = 1 := by rw [hmwq, hmwq1]; norm_num
        have hp_le : p ≤ Ideal.span {(q_pr : 𝓞 K)} := by
          intro α hα
          have hα_J : embNeg n qa (sqD_sq hqa_emb) α ∈ J_of_ideal qa hqa_emb p :=
            (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hqa_emb ⟨p, mem_nonZeroDivisors_of_ne_zero hp_ne⟩ α).mpr hα
          obtain ⟨h, hh_hur, hh_eq⟩ := (hJp_hur _).mp hα_J
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have hyp_eq : yp = ((q_pr : ℚ) : B2) * star wq := by
            have := congrArg (· * star wq) hwq_eq
            rw [mul_assoc, mul_star_eq_nrd, hnwq] at this
            simpa using this.symm
          have hdiv_hur : embNeg n qa (sqD_sq hqa_emb) (((q_pr : ℚ)⁻¹ : ℚ) • (α : K)) ∈ hurwitz := by
            rw [map_smul, hh_eq, hyp_eq, mul_assoc, ← smul_eq_mul_rat_B2, smul_smul,
              inv_mul_cancel₀ hq_ne, one_smul]
            exact hurwitz.mul_mem (star_mem_hurwitz hwq_hur) hh_hur
          have hdiv_int : IsIntegral ℤ (((q_pr : ℚ)⁻¹ : ℚ) • (α : K)) :=
            (embNeg_mem_hurwitz_iff hn_sq hn8 hqa_emb _).mp hdiv_hur
          refine Ideal.mem_span_singleton.mpr ⟨⟨((q_pr : ℚ)⁻¹ : ℚ) • (α : K), hdiv_int⟩, ?_⟩
          apply Subtype.ext
          change (α : K) = (q_pr : K) * (((q_pr : ℚ)⁻¹ : ℚ) • (α : K))
          rw [Algebra.smul_def, ← mul_assoc]
          have : (q_pr : K) = algebraMap ℚ K (q_pr : ℚ) := by norm_cast
          rw [this, ← map_mul, mul_inv_cancel₀ hq_ne, map_one, one_mul]
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr hp_le
        have := congrArg Ideal.absNorm hr
        rw [map_mul, hnorm_q, hk₂_eq, pow_one] at this
        have hr0 : Ideal.absNorm r ≠ 0 := by intro h0; rw [h0, mul_zero] at this; exact hq_prime.ne_zero this
        have hr_pos : 0 < Ideal.absNorm r := Nat.pos_of_ne_zero hr0
        nlinarith [hq_prime.two_le]
      · rw [hmyp, hk₁_eq, hk₂_eq]
    -- Step 2: `J_of_ideal q₀ hq₀ (p * a) = (ya * yp) * hurwitz`, so `nrd y₀ = nrd (ya * yp)`!
    have hJpa_hur : ∀ z, z ∈ J_of_ideal q₀ hq₀ (p * a) ↔ ∃ h ∈ hurwitz, z = (ya * yp) * h := by
      have hφ_conj : ∀ α : K, embNeg n q₀ (sqD_sq hq₀) α * ya = ya * embNeg n qa (sqD_sq hqa_emb) α := by
        intro α
        have hsy_y : star ya * ya = ((nrd ya : ℚ) : B2) := by
          have := mul_star_eq_nrd (star ya); rwa [nrd_star_B2, star_star] at this
        have hy_sy : ya * star ya = ((nrd ya : ℚ) : B2) := mul_star_eq_nrd ya
        have hsq_eq : sqD (-(n : ℤ)) q₀ * ya = ya * sqD (-(n : ℤ)) qa := by
          have hsq' : nrd ya • sqD (-(n : ℤ)) qa = star ya * sqD (-(n : ℤ)) q₀ * ya := by
            simp only [qa, sqD, smul_sub, smul_smul]
            have hc : ∀ (r : ℚ) (v : B2), ((r : ℚ) : B2) * v = v * ((r : ℚ) : B2) := fun r v ↦ by
              ext <;> simp <;> ring
            have hterm : ∀ (r : ℚ), star ya * ((r : ℚ) : B2) * ya = nrd ya • ((r : ℚ) : B2) := fun r ↦ by
              rw [← hc r (star ya), mul_assoc, hsy_y, hc r ((nrd ya : ℚ) : B2), ← smul_eq_mul_rat_B2]
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [hterm]
            congr 1; congr 1; field_simp
          have h1 := congrArg (ya * ·) hsq'
          rw [Algebra.mul_smul_comm, ← mul_assoc ya, ← mul_assoc ya, hy_sy,
            ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc] at h1
          have h2 := congrArg ((nrd ya)⁻¹ • ·) h1
          simpa [smul_smul, hnya_ne, mul_assoc] using h2.symm
        change (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₀) * ya =
          ya * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) qa)
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq_eq]
        have hc : ((α.re : ℚ) : B2) * ya = ya * ((α.re : ℚ) : B2) := by ext <;> simp <;> ring
        rw [hc]
      intro z
      constructor
      · rintro ⟨S, hS_mem, rfl⟩
        have hterm : ∀ s ∈ S, ∃ h ∈ hurwitz, embNeg n q₀ (sqD_sq hq₀) s.1 * s.2 = (ya * yp) * h := by
          intro s hs
          have hsub : ∀ x ∈ p * a, ∀ h ∈ hurwitz, ∃ h' ∈ hurwitz,
              embNeg n q₀ (sqD_sq hq₀) x * h = (ya * yp) * h' := by
            intro x hx
            refine Submodule.mul_induction_on hx ?_ ?_
            · intro c hc d hd h hh
              have hd_J : embNeg n q₀ (sqD_sq hq₀) d * h ∈ J_of_ideal q₀ hq₀ a :=
                ⟨{(d, h)}, fun r hr ↦ by simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hd, hh⟩,
                  by rw [Finset.sum_singleton]⟩
              obtain ⟨hb', hhb', hb'_eq⟩ := (hJa_hur _).mp hd_J
              have hc_J : embNeg n qa (sqD_sq hqa_emb) c * hb' ∈ J_of_ideal qa hqa_emb p :=
                ⟨{(c, hb')}, fun r hr ↦ by simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hc, hhb'⟩,
                  by rw [Finset.sum_singleton]⟩
              obtain ⟨h', hh', h'_eq⟩ := (hJp_hur _).mp hc_J
              refine ⟨h', hh', ?_⟩
              calc embNeg n q₀ (sqD_sq hq₀) (c * d) * h
                  = embNeg n q₀ (sqD_sq hq₀) c * (embNeg n q₀ (sqD_sq hq₀) d * h) := by rw [map_mul, mul_assoc]
                _ = embNeg n q₀ (sqD_sq hq₀) c * (ya * hb') := by rw [hb'_eq]
                _ = ya * (embNeg n qa (sqD_sq hqa_emb) c * hb') := by rw [← mul_assoc, hφ_conj, mul_assoc]
                _ = (ya * yp) * h' := by rw [h'_eq, mul_assoc]
            · intro x₁ x₂ hx₁ hx₂ h hh
              obtain ⟨h₁, hh₁, heq₁⟩ := hx₁ h hh
              obtain ⟨h₂, hh₂, heq₂⟩ := hx₂ h hh
              exact ⟨h₁ + h₂, hurwitz.add_mem hh₁ hh₂, by rw [coe_add_OK, map_add, add_mul, heq₁, heq₂, mul_add]⟩
          exact hsub s.1 (hS_mem s hs).1 s.2 (hS_mem s hs).2
        choose h hh_hur hh_eq using hterm
        refine ⟨∑ s ∈ S.attach, h s.1 s.2, hurwitz.sum_mem fun s _ ↦ hh_hur s.1 s.2, ?_⟩
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun s _ ↦ hh_eq s.1 s.2
      · rintro ⟨h, hh_hur, rfl⟩
        obtain ⟨Sp, hSp_mem, hSp_eq⟩ := (hJp_hur yp).mpr ⟨1, hurwitz.one_mem, (mul_one yp).symm⟩
        obtain ⟨Sa, hSa_mem, hSa_eq⟩ := (hJa_hur ya).mpr ⟨1, hurwitz.one_mem, (mul_one ya).symm⟩
        have heq_sum : (ya * yp) * h = ∑ r₁ ∈ Sp, ∑ r₂ ∈ Sa,
            embNeg n q₀ (sqD_sq hq₀) (r₁.1 * r₂.1) * (r₂.2 * (r₁.2 * h)) := by
          calc (ya * yp) * h = ya * (∑ r₁ ∈ Sp, embNeg n qa (sqD_sq hqa_emb) r₁.1 * r₁.2) * h := by rw [← hSp_eq]
            _ = ∑ r₁ ∈ Sp, (ya * embNeg n qa (sqD_sq hqa_emb) r₁.1) * (r₁.2 * h) := by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
            _ = ∑ r₁ ∈ Sp, embNeg n q₀ (sqD_sq hq₀) r₁.1 * (ya * (r₁.2 * h)) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [← hφ_conj, mul_assoc]
            _ = ∑ r₁ ∈ Sp, embNeg n q₀ (sqD_sq hq₀) r₁.1 * ((∑ r₂ ∈ Sa, embNeg n q₀ (sqD_sq hq₀) r₂.1 * r₂.2) * (r₁.2 * h)) := by
                rw [← hSa_eq]
            _ = ∑ r₁ ∈ Sp, ∑ r₂ ∈ Sa, embNeg n q₀ (sqD_sq hq₀) (r₁.1 * r₂.1) * (r₂.2 * (r₁.2 * h)) := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc, mul_assoc]
        rw [heq_sum]
        refine J_of_ideal_sum hq₀ Sp _ fun r₁ hr₁ ↦ J_of_ideal_sum hq₀ Sa _ fun r₂ hr₂ ↦ ?_
        refine ⟨{(r₁.1 * r₂.1, r₂.2 * (r₁.2 * h))}, fun r hr ↦ ?_, by simp⟩
        simp only [Finset.mem_singleton] at hr; subst hr
        exact ⟨Ideal.mul_mem_mul (hSp_mem r₁ hr₁).1 (hSa_mem r₂ hr₂).1,
          hurwitz.mul_mem (hSa_mem r₂ hr₂).2 (hurwitz.mul_mem (hSp_mem r₁ hr₁).2 hh_hur)⟩
    -- Compare `y₀` and `ya * yp`: they generate the same right Hurwitz ideal, so `nrd y₀ = nrd (ya * yp)`!
    obtain ⟨h₁, hh₁_hur, hh₁_eq⟩ := (hy₀_J (ya * yp)).mp ((hJpa_hur (ya * yp)).mpr ⟨1, hurwitz.one_mem, (mul_one _).symm⟩)
    obtain ⟨h₂, hh₂_hur, hh₂_eq⟩ := (hJpa_hur y₀).mp ((hy₀_J y₀).mpr ⟨1, hurwitz.one_mem, (mul_one _).symm⟩)
    have hprod_eq : nrd (ya * yp) = nrd y₀ * nrd h₁ := by rw [← nrd_mul_B2', ← hh₁_eq]
    have hprod_eq2 : nrd y₀ = nrd (ya * yp) * nrd h₂ := by rw [← nrd_mul_B2', ← hh₂_eq]
    have hny_pos : 0 < nrd (ya * yp) := by
      rw [nrd_mul_B2', hnya_val, hnyp_val]
      have h1 : 0 < Ideal.absNorm a := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha)
      have h2 : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      positivity
    have hh12 : nrd h₁ * nrd h₂ = 1 := by
      have : nrd (ya * yp) * (nrd h₁ * nrd h₂) = nrd (ya * yp) * 1 := by
        calc nrd (ya * yp) * (nrd h₁ * nrd h₂) = (nrd (ya * yp) * nrd h₂) * nrd h₁ := by ring
          _ = nrd y₀ * nrd h₁ := by rw [← hprod_eq2]
          _ = nrd (ya * yp) * 1 := by rw [← hprod_eq, mul_one]
      exact mul_left_cancel₀ hny_pos.ne' this
    obtain ⟨m1, hm1⟩ := hurwitz_nrd_nat hh₁_hur
    obtain ⟨m2, hm2⟩ := hurwitz_nrd_nat hh₂_hur
    have hm12 : m1 * m2 = 1 := by
      exact_mod_cast (by push_cast; rw [← hm1, ← hm2]; exact hh12 : ((m1 * m2 : ℕ) : ℚ) = 1)
    have hnh1 : nrd h₁ = 1 := by rw [hm1, Nat.eq_one_of_mul_eq_one_right hm12]; norm_num
    rw [hnh1, mul_one] at hprod_eq
    rw [← hprod_eq, nrd_mul_B2', hnya_val, hnyp_val, hpa_norm, Nat.cast_mul, mul_comm]

/-! ### Section 5c-1: Fiber rewrite, intertwining count, and boundary sums -/

lemma card_units_quadratic_congr {d₁ d₂ : ℚ}
    [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (h : d₁ = d₂) :
    Nat.card (𝓞 (QuadraticAlgebra ℚ d₁ 0))ˣ = Nat.card (𝓞 (QuadraticAlgebra ℚ d₂ 0))ˣ := by
  subst h; rfl

lemma card_units_OK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ = if n = 3 then 6 else 2 := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
    isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  have h := card_units_O_D hD_neg hD_fund
  rw [card_units_quadratic_congr (by push_cast; rfl : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ)), h]
  split_ifs with h1 h2 h3 <;> omega

lemma fiber_embPos_ncard {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x : X n) :
    {q : B2 | ∃ hq : q ∈ EmbPos n x.out.1,
      Quotient.mk (EmbPosEquiv n) ⟨x.out.1, q, hq⟩ = x}.ncard *
      Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ = 2 * wOrd x.out.1 := by
  rw [card_units_OK hn_sq hn8]
  set i := x.out.1
  set q₀ := x.out.2.1
  have hq₀ : q₀ ∈ EmbPos n i := x.out.2.2
  have hx_eq : Quotient.mk (EmbPosEquiv n) ⟨i, q₀, hq₀⟩ = x := Quotient.out_eq x
  set F : Set B2 := {q : B2 | ∃ hq : q ∈ EmbPos n i, Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x}
  rcases (by omega : i = 0 ∨ i = 1) with hi | hi
  · -- `i = 0` (`R1`), `wOrd 0 = 3`
    have hF_rw : F.ncard * (if n = 3 then 6 else 2) = 2 * wOrd i ↔
        F.ncard * (if n = 3 then 6 else 2) = 6 := by rw [hi]; simp [wOrd]
    rw [hF_rw]
    have hq₀' : q₀ ∈ EmbPos n 0 := hi ▸ hq₀
    by_cases hn3 : n = 3
    · subst hn3
      simp only [↓reduceIte]
      have hsub : F = {q₀} := by
        ext q
        constructor
        · rintro ⟨hq, _⟩
          have hq' : q ∈ EmbPos 3 0 := hi ▸ hq
          have hsq_one : ∀ p ∈ EmbPos 3 0, sqD (-(3 : ℤ)) p = ⟨0, 1, 1, 1⟩ := by
            intro p hp
            obtain ⟨a, u₁, u₂, u₃, _, ha, hsq, _, _⟩ := sqD_coords_R1 (by decide : 3 % 8 = 3) hp
            have hnrd := nrd_sqD (by omega : -(3 : ℤ) < 0) hp.1
            have hsq' : sqD (-(3 : ℤ)) p = ⟨0, ((a + 8 * u₁ : ℤ) : ℚ), ((a + 8 * u₂ : ℤ) : ℚ), ((a + 8 * u₃ : ℤ) : ℚ)⟩ := hsq
            rw [hsq', nrd] at hnrd; dsimp only at hnrd
            have h3 : (a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 = 3 := by
              exact_mod_cast (by push_cast at hnrd ⊢; linarith :
                (((a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 : ℤ) : ℚ) = 3)
            have hc1 : a + 8 * u₁ = 1 := by
              have hle : (a + 8 * u₁) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₂), sq_nonneg (a + 8 * u₃)]
              have hb : -1 ≤ a + 8 * u₁ ∧ a + 8 * u₁ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            have hc2 : a + 8 * u₂ = 1 := by
              have hle : (a + 8 * u₂) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₁), sq_nonneg (a + 8 * u₃)]
              have hb : -1 ≤ a + 8 * u₂ ∧ a + 8 * u₂ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            have hc3 : a + 8 * u₃ = 1 := by
              have hle : (a + 8 * u₃) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₁), sq_nonneg (a + 8 * u₂)]
              have hb : -1 ≤ a + 8 * u₃ ∧ a + 8 * u₃ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            change sqD (-(3 : ℤ)) p = _
            rw [hsq']; simp only [hc1, hc2, hc3]; ext <;> simp
          have hsq_eq : sqD (-(3 : ℤ)) q = sqD (-(3 : ℤ)) q₀ :=
            (hsq_one q hq').trans (hsq_one q₀ hq₀').symm
          simp only [sqD] at hsq_eq
          have h2 : (2 : ℚ) • q = (2 : ℚ) • q₀ := by
            have := congrArg (· + (((-(3 : ℤ) : ℤ) : ℚ) : B2)) hsq_eq
            simpa [sub_add_cancel] using this
          have := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using this
        · rintro rfl; exact ⟨hq₀, hx_eq⟩
      rw [hsub, Set.ncard_singleton]
    · simp only [hn3, ↓reduceIte]
      have hfree : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 ≠ q := by
        intro q hq heq
        have hD_neg : -(n : ℤ) < 0 := by omega
        have hsq_eq : omR1 * sqD (-(n : ℤ)) q * star omR1 = sqD (-(n : ℤ)) q := by
          have h1 : sqD (-(n : ℤ)) (omR1 * q * star omR1) = omR1 * sqD (-(n : ℤ)) q * star omR1 := by
            simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            have hc : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
              have hcomm : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 := by
                ext <;> simp <;> ring
              rw [hcomm, mul_assoc, mul_star_eq_nrd, omR1_nrd]; simp
            rw [hc]
          rw [← h1, heq]
        obtain ⟨a, u₁, u₂, u₃, _, ha, hsq, _, _⟩ := sqD_coords_R1 hn8 hq
        have hom : omR1 = ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
          rw [omR1, ofCoord_R1]; ext <;> simp; norm_num
        rw [hsq, hom] at hsq_eq
        have h1 := congrArg QuaternionAlgebra.imI hsq_eq
        have h2 := congrArg QuaternionAlgebra.imJ hsq_eq
        have h3 := congrArg QuaternionAlgebra.imK hsq_eq
        simp at h1 h2 h3
        have hu12 : a + 8 * u₁ = a + 8 * u₂ := by
          exact_mod_cast (by push_cast at h1 h2 h3 ⊢; linarith : ((a + 8 * u₁ : ℤ) : ℚ) = ((a + 8 * u₂ : ℤ) : ℚ))
        have hu23 : a + 8 * u₂ = a + 8 * u₃ := by
          exact_mod_cast (by push_cast at h1 h2 h3 ⊢; linarith : ((a + 8 * u₂ : ℤ) : ℚ) = ((a + 8 * u₃ : ℤ) : ℚ))
        have hnrd := nrd_sqD hD_neg hq.1
        rw [hsq, nrd] at hnrd; dsimp only at hnrd
        have hn_eq : (n : ℤ) = 3 * (a + 8 * u₁) ^ 2 := by
          have : ((n : ℤ) : ℚ) = ((3 * (a + 8 * u₁) ^ 2 : ℤ) : ℚ) := by
            have h12q : ((a + 8 * u₁ : ℤ) : ℚ) = ((a + 8 * u₂ : ℤ) : ℚ) := by exact_mod_cast hu12
            have h23q : ((a + 8 * u₂ : ℤ) : ℚ) = ((a + 8 * u₃ : ℤ) : ℚ) := by exact_mod_cast hu23
            rw [← h23q, ← h12q] at hnrd
            push_cast at hnrd ⊢
            linarith
          exact_mod_cast this
        have hsq_dvd : ((a + 8 * u₁).natAbs) ^ 2 ∣ n := by
          have : (n : ℤ) = 3 * ((a + 8 * u₁).natAbs : ℤ) ^ 2 := by rw [hn_eq, Int.natAbs_sq]
          exact ⟨3, by exact_mod_cast (by linarith : (n : ℤ) = ((a + 8 * u₁).natAbs : ℤ) ^ 2 * 3)⟩
        have h1unit : (a + 8 * u₁).natAbs = 1 := by
          have := hn_sq (a + 8 * u₁).natAbs (by simpa [sq] using hsq_dvd)
          exact Nat.isUnit_iff.mp this
        have hsq1 : (a + 8 * u₁) ^ 2 = 1 := by
          rw [← Int.natAbs_sq, h1unit]; norm_num
        rw [hsq1] at hn_eq
        exact hn3 (by omega)
      have hconj_emb : ∀ u ∈ R1, nrd u = 1 → ∀ q ∈ EmbPos n 0, u * q * star u ∈ EmbPos n 0 := by
        intro u hu hnu q hq
        have hsu : star u ∈ bimod 0 0 := star_mem_ord (i := 0) hu
        have hnsu : ∃ m : ℤ, nrd (star u) = 2 * m + 1 := ⟨0, by rw [nrd_star_B2, hnu]; norm_num⟩
        have hord : (nrd (star u))⁻¹ • (star (star u) * q * star u) ∈ ord 0 := by
          rw [nrd_star_B2, hnu, inv_one, one_smul, star_star]
          exact (ord 0).mul_mem ((ord 0).mul_mem hu hq.1.1) (star_mem_ord (i := 0) hu)
        have h := embPos_conj_of_bimod hn8 hsu hnsu hq hord
        simpa [nrd_star_B2, hnu, star_star] using h
      let g : Fin 3 → B2 := fun k ↦ omR1 ^ (k : ℕ) * q₀ * star (omR1 ^ (k : ℕ))
      have hg_inj : Function.Injective g := by
        intro a b hab
        have h3 : omR1 ^ 3 = 1 := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, omR1_cube]
        have hconj_pow : ∀ k : ℕ, omR1 ^ k * q₀ * star (omR1 ^ k) ∈ EmbPos n 0 := by
          intro k
          have hnu : nrd (omR1 ^ k) = 1 := by
            induction k with
            | zero => simp [nrd]
            | succ k ih => simp [pow_succ, nrd_mul_B2', ih, omR1_nrd]
          have hu : omR1 ^ k ∈ R1 := R1.pow_mem omR1_mem k
          exact hconj_emb _ hu hnu q₀ hq₀'
        fin_cases a <;> fin_cases b
        · rfl
        · exfalso; exact hfree q₀ hq₀' (by simpa [g] using hab.symm)
        · exfalso
          have h1 := congrArg (fun z ↦ omR1 * z * star omR1) hab
          have hstep : omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1 = q₀ := by
            have h1' : omR1 * omR1 ^ 2 = 1 := by rw [pow_two, ← mul_assoc, omR1_cube]
            have h2' : star (omR1 ^ 2) * star omR1 = 1 := by rw [← star_mul, h1', star_one]
            calc omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1
                = (omR1 * omR1 ^ 2) * q₀ * (star (omR1 ^ 2) * star omR1) := by simp only [mul_assoc]
              _ = q₀ := by rw [h1', h2', one_mul, mul_one]
          simp only [g, pow_zero, one_mul, star_one, mul_one] at h1
          rw [hstep] at h1
          exact hfree q₀ hq₀' h1
        · exfalso; exact hfree q₀ hq₀' (by simpa [g] using hab)
        · rfl
        · exfalso; exact hfree (g 1) (hconj_pow 1) (by
            have h12 : omR1 * g 1 * star omR1 = g 2 := by
              change omR1 * (omR1 ^ 1 * q₀ * star (omR1 ^ 1)) * star omR1 = omR1 ^ 2 * q₀ * star (omR1 ^ 2)
              simp only [pow_one, pow_two, star_mul, mul_assoc]
            rw [h12]; exact hab.symm)
        · exfalso
          have h1 := congrArg (fun z ↦ omR1 * z * star omR1) hab
          have hstep : omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1 = q₀ := by
            have h1' : omR1 * omR1 ^ 2 = 1 := by rw [pow_two, ← mul_assoc, omR1_cube]
            have h2' : star (omR1 ^ 2) * star omR1 = 1 := by rw [← star_mul, h1', star_one]
            calc omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1
                = (omR1 * omR1 ^ 2) * q₀ * (star (omR1 ^ 2) * star omR1) := by simp only [mul_assoc]
              _ = q₀ := by rw [h1', h2', one_mul, mul_one]
          simp only [g, pow_zero, one_mul, star_one, mul_one] at h1
          rw [hstep] at h1
          exact hfree q₀ hq₀' h1.symm
        · exfalso; exact hfree (g 1) (hconj_pow 1) (by
            have h12 : omR1 * g 1 * star omR1 = g 2 := by
              change omR1 * (omR1 ^ 1 * q₀ * star (omR1 ^ 1)) * star omR1 = omR1 ^ 2 * q₀ * star (omR1 ^ 2)
              simp only [pow_one, pow_two, star_mul, mul_assoc]
            rw [h12]; exact hab)
        · rfl
      have hF_eq : F = Set.range g := by
        ext q
        constructor
        · rintro ⟨hq, hqx⟩
          rw [← hx_eq] at hqx
          obtain ⟨_, u, hu, hnu, hconj⟩ := Quotient.exact hqx
          dsimp only at hconj
          have hconj' : star u * q₀ * u = q := by
            have hsu : star u * u = 1 := by
              have := mul_star_eq_nrd (star u); rw [nrd_star_B2, star_star, hnu] at this; simpa using this
            calc star u * q₀ * u = (star u * u) * q * (star u * u) := by
                  rw [← hconj]; simp only [mul_assoc]
              _ = q := by rw [hsu, one_mul, mul_one]
          have hsu_mem : star u ∈ R1 := by
            have hu0 : u ∈ ord 0 := hi ▸ hu
            exact star_mem_ord (i := 0) hu0
          have hnsu : nrd (star u) = 1 := by rw [nrd_star_B2, hnu]
          rcases R1_unit_eq hsu_mem hnsu with h1 | h1 | h1 | h1 | h1 | h1
          · refine ⟨0, ?_⟩
            have hu_eq : u = 1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨0, ?_⟩
            have hu_eq : u = -1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨1, ?_⟩
            have hu_eq : u = star omR1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨1, ?_⟩
            have hu_eq : u = -star omR1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨2, ?_⟩
            have hu_eq : u = star (omR1 * omR1) := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g, pow_two]
          · refine ⟨2, ?_⟩
            have hu_eq : u = -star (omR1 * omR1) := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g, pow_two]
        · rintro ⟨k, rfl⟩
          have hu : omR1 ^ (k : ℕ) ∈ R1 := R1.pow_mem omR1_mem _
          have hnu : nrd (omR1 ^ (k : ℕ)) = 1 := by
            induction (k : ℕ) with
            | zero => simp [nrd]
            | succ m ih => rw [pow_succ, nrd_mul_B2', ih, omR1_nrd, one_mul]
          have hmem : g k ∈ EmbPos n i := hi ▸ hconj_emb _ hu hnu q₀ hq₀'
          refine ⟨hmem, ?_⟩
          rw [← hx_eq]
          apply Quotient.sound
          refine ⟨rfl, star (omR1 ^ (k : ℕ)), ?_, by rwa [nrd_star_B2], ?_⟩
          · show star (omR1 ^ (k : ℕ)) ∈ ord i; rw [hi]; exact star_mem_ord (i := 0) hu
          · dsimp only [g]
            have hsu : star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ) = 1 := by
              have := mul_star_eq_nrd (star (omR1 ^ (k : ℕ))); rw [nrd_star_B2, star_star, hnu] at this; simpa using this
            calc star (omR1 ^ (k : ℕ)) * (omR1 ^ (k : ℕ) * q₀ * star (omR1 ^ (k : ℕ))) * star (star (omR1 ^ (k : ℕ)))
                = (star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ)) * q₀ * (star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ)) := by
                  rw [star_star]; simp only [mul_assoc]
              _ = q₀ := by rw [hsu, one_mul, mul_one]
      rw [hF_eq, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  · -- `i = 1` (`R2`), `wOrd 1 = 1`
    have hF_rw : F.ncard * (if n = 3 then 6 else 2) = 2 * wOrd i ↔
        F.ncard * (if n = 3 then 6 else 2) = 2 := by rw [hi]; simp [wOrd]
    rw [hF_rw]
    have hq₀' : q₀ ∈ EmbPos n 1 := hi ▸ hq₀
    have hn3 : n ≠ 3 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hq₀'.1.1
      have hre := sqD_re (by omega : -(3 : ℤ) < 0) hq₀'.1
      have hsq : sqD (-(3 : ℤ)) q₀ = ⟨0, ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ),
          ((-3 * x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
        have h3B : (3 : B2) = ⟨3, 0, 0, 0⟩ := by
          change algebraMap ℚ B2 3 = ⟨3, 0, 0, 0⟩
          ext <;> simp
        ext
        · exact hre
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
      have hnrd := nrd_sqD (by omega : -(3 : ℤ) < 0) hq₀'.1
      rw [hsq, nrd] at hnrd; dsimp only at hnrd
      have h3 : (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1) ^ 2 = 3 := by
        exact_mod_cast (by push_cast at hnrd ⊢; linarith :
          (((-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1) ^ 2 : ℤ) : ℚ) = 3)
      have h1 : x 1 ^ 2 ≤ 3 := by nlinarith [sq_nonneg (-3 * x 1 + 8 * x 2), sq_nonneg (-3 * x 1 + 8 * x 3)]
      have h2 : (-3 * x 1 + 8 * x 2) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
      have h2' : (-3 * x 1 + 8 * x 3) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2)]
      have h3' : -1 ≤ x 1 ∧ x 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h4 : -1 ≤ -3 * x 1 + 8 * x 2 ∧ -3 * x 1 + 8 * x 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h5 : -1 ≤ -3 * x 1 + 8 * x 3 ∧ -3 * x 1 + 8 * x 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hx1_ne0 : x 1 ≠ 0 := by
        intro h0; rw [h0] at h3 h4 h5
        have : x 2 = 0 := by omega
        have : x 3 = 0 := by omega
        rw [‹x 2 = 0›, ‹x 3 = 0›] at h3; norm_num at h3
      omega
    simp only [hn3, ↓reduceIte]
    have hF_eq : F = {q₀} := by
      ext q
      constructor
      · rintro ⟨hq, hqx⟩
        rw [← hx_eq] at hqx
        obtain ⟨_, u, hu, hnu, hconj⟩ := Quotient.exact hqx
        dsimp only at hconj
        have hu1 : u ∈ R2 := by
          have : u ∈ ord 1 := hi ▸ hu
          exact this
        rcases R2_unit_eq_pm_one hu1 hnu with rfl | rfl <;>
          · simp only [one_mul, mul_one, star_one, neg_mul, mul_neg, star_neg, neg_neg] at hconj
            exact hconj
      · rintro rfl; exact ⟨hq₀, hx_eq⟩
    rw [hF_eq, Set.ncard_singleton]

lemma coeff32_eq_sum_X_X {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    coeff32 m (grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2)) =
      (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X n, ∑ x₂ : X n,
          ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  have hsc : grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) =
      (((if n = 3 then 3 else 1 : ℕ) : ℂ) ^ 2)⁻¹ •
        grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1 : ℕ) / 6)
          ((e2 n : ℚ) * (if n = 3 then 3 else 1 : ℕ) / 2) := by
    rw [← grossTheta32_scale n]; split_ifs <;> simp
  rw [hsc, coeff32_grossTheta32_eq_sum_bimod hn8 m]
  set wK : ℕ := Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ
  have hwK_pos : 0 < wK := by rw [show wK = if n = 3 then 6 else 2 from card_units_OK hn_sq hn8]; split_ifs <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- For each `i : Fin 2`, partition `EmbPos n i` into fibers over `{x : X n | x.out.1 = i}`.
  have hpart : ∀ i : Fin 2, ((EmbPos n i).ncard : ℂ) =
      ((2 * wOrd i : ℂ) / (wK : ℂ)) * ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) := by
    intro i
    have hfin_i : (EmbPos n i).Finite := by
      fin_cases i
      · exact (embPos0_ncard hn8).1
      · exact (embPos1_ncard hn8).1
    have hEq : (EmbPos n i).ncard * wK = (Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card * (2 * wOrd i) := by
      let S_i : Finset (X n) := Finset.univ.filter (fun x : X n ↦ x.out.1 = i)
      let fib : X n → Set B2 := fun x ↦
        {q : B2 | ∃ hq : q ∈ EmbPos n i, Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x}
      have hdisj : Set.PairwiseDisjoint (S_i : Set (X n)) fib := by
        intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro q ⟨hq₁, rfl⟩ ⟨hq₂, h2⟩
        exact hne h2
      have hunion : EmbPos n i = ⋃ x ∈ (S_i : Set (X n)), fib x := by
        ext q
        simp only [Set.mem_iUnion, fib, Set.mem_ofPred, Finset.mem_coe, S_i, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hq
          set x := Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩
          have hx_i : x.out.1 = i := (Quotient.exact (Quotient.out_eq x)).1
          exact ⟨x, hx_i, hq, rfl⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      have hncard_sum : (EmbPos n i).ncard = ∑ x ∈ S_i, (fib x).ncard := by
        classical
        rw [hunion]
        have hfin_fib : ∀ x ∈ S_i, (fib x).Finite := fun x _ ↦
          hfin_i.subset fun q ⟨hq, _⟩ ↦ hq
        have hbi : ∀ (s : Finset (X n)), Set.PairwiseDisjoint (s : Set (X n)) fib →
            (∀ x ∈ s, (fib x).Finite) → (⋃ x ∈ (s : Set (X n)), fib x).ncard = ∑ x ∈ s, (fib x).ncard := by
          intro s
          induction s using Finset.induction with
          | empty => intros; simp
          | @insert a s ha ih =>
            intro hdisj' hfin'
            rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
            have hdisj_a : Disjoint (fib a) (⋃ x ∈ (s : Set (X n)), fib x) := by
              rw [Set.disjoint_iUnion₂_right]
              intro x hx
              exact hdisj' (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
                (fun h ↦ ha (h ▸ Finset.mem_coe.mp hx))
            have hfin_u : (⋃ x ∈ (s : Set (X n)), fib x).Finite :=
              s.finite_toSet.biUnion fun x hx ↦ hfin' x (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
            rw [Set.ncard_union_eq hdisj_a (hfin' a (Finset.mem_insert_self a s)) hfin_u,
              ih (hdisj'.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
                (fun x hx ↦ hfin' x (Finset.mem_insert_of_mem hx))]
        exact hbi S_i hdisj hfin_fib
      rw [hncard_sum, Finset.sum_mul]
      have hterm : ∀ x ∈ S_i, (fib x).ncard * wK = 2 * wOrd i := by
        intro x hx
        have hx_i : x.out.1 = i := (Finset.mem_filter.mp hx).2
        have h := fiber_embPos_ncard hn_sq hn8 x
        rw [hx_i] at h
        exact h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hEq_c : ((EmbPos n i).ncard : ℂ) * (wK : ℂ) =
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) * (2 * (wOrd i : ℂ)) := by
      exact_mod_cast hEq
    field_simp [hwK_ne]
    linear_combination hEq_c
  have hterm_ij : ∀ i j : Fin 2,
      (1 / (2 * (wOrd i : ℂ) * (wOrd j : ℂ))) *
        (((EmbPos n i) ×ˢ (EmbPos n j) ×ˢ {b ∈ bimod i j | nrd b = (m : ℚ)}).ncard : ℂ) =
      (2 / (wK : ℂ) ^ 2) *
        ∑ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
          ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) := by
    intro i j
    rw [Set.ncard_prod, Set.ncard_prod]
    push_cast
    rw [hpart i, hpart j]
    have hwi : (wOrd i : ℂ) ≠ 0 := by fin_cases i <;> simp [wOrd]
    have hwj : (wOrd j : ℂ) ≠ 0 := by fin_cases j <;> simp [wOrd]
    have hsum_const : ∑ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
        ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
          ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) *
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = j)).card : ℂ) *
        ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
      have h1 : ∀ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
          ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
          ((Finset.univ.filter (fun x : X n ↦ x.out.1 = j)).card : ℂ) *
            ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
        intro x₁ hx₁
        have h1' : x₁.out.1 = i := (Finset.mem_filter.mp hx₁).2
        have h2 : ∀ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
              ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
          intro x₂ hx₂
          rw [h1', (Finset.mem_filter.mp hx₂).2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_const]
    field_simp [hwi, hwj, hwK_ne]
  simp_rw [hterm_ij, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : X n ↦ x.out.1)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  exact Finset.sum_fiberwise_of_maps_to (g := fun x : X n ↦ x.out.1)
    (fun _ _ ↦ Finset.mem_univ _) _

open Classical in
noncomputable def idealClassCountNeg {n : ℕ} [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) : ℕ :=
  ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) m).filter
    (fun I ↦ ClassGroup.mk0 I = A)).card

noncomputable def classGroupNegEquivD_aux {d₁ d₂ : ℚ}
    [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (h : d₁ = d₂) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ d₂ 0)) := by
  subst h; exact MulEquiv.refl _

noncomputable def classGroupNegEquivD {n : ℕ}
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))] :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0)) :=
  classGroupNegEquivD_aux (by push_cast; rfl)

lemma idealClassCountNeg_eq {n : ℕ}
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) :
    idealClassCountNeg A m = idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD A) m := by
  have h : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  classical
  have hgen : ∀ (d₁ d₂ : ℚ) [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (heq : d₁ = d₂)
      (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0))),
      ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ d₁ 0)) m).filter
        (fun I ↦ ClassGroup.mk0 I = A)).card =
      ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ d₂ 0)) m).filter
        (fun I ↦ ClassGroup.mk0 I = classGroupNegEquivD_aux heq A)).card := by
    intro d₁ d₂ _ _ heq A; subst heq; rfl
  exact hgen _ _ h A

lemma idealClassCountNeg_inv {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) :
    idealClassCountNeg A⁻¹ m = idealClassCountNeg A m := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  simp only [idealClassCountNeg]
  let f : nonZeroDivisors (Ideal (𝓞 K)) → nonZeroDivisors (Ideal (𝓞 K)) := fun I ↦
    ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
      intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
      rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
      exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
  have hf_invol : ∀ I, f (f I) = I := by
    intro I; apply Subtype.ext; ext α
    change α ∈ starIdeal hn_sq hn8 (starIdeal hn_sq hn8 I.1) ↔ α ∈ I.1
    rw [mem_starIdeal_iff, mem_starIdeal_iff, starOK_invol]
  refine Finset.card_bij (fun I _ ↦ f I) ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Ideal.mem_absNormFiber] at hI ⊢
    exact ⟨by change Ideal.absNorm (starIdeal hn_sq hn8 I.1) = m; rw [absNorm_starIdeal, hI.1],
      by rw [classGroup_mk0_starIdeal hn_sq hn8 I, hI.2, inv_inv]⟩
  · intro I₁ _ I₂ _ h
    have := congrArg f h; rwa [hf_invol, hf_invol] at this
  · intro I hI
    refine ⟨f I, ?_, hf_invol I⟩
    simp only [Finset.mem_filter, Ideal.mem_absNormFiber] at hI ⊢
    exact ⟨by change Ideal.absNorm (starIdeal hn_sq hn8 I.1) = m; rw [absNorm_starIdeal, hI.1],
      by rw [classGroup_mk0_starIdeal hn_sq hn8 I, hI.2]⟩

lemma comm_sqD_iff_mem_range_embNeg {n : ℕ} (hn_pos : 0 < n) {i : Fin 2}
    {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) (z : B2) :
    sqD (-(n : ℤ)) q * z = z * sqD (-(n : ℤ)) q ↔
      ∃ α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0, embNeg n q (sqD_sq hq) α = z := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let v := sqD (-(n : ℤ)) q
  have hv_re : v.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
  have hv_sq : v * v = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
  constructor
  · intro hcomm
    let w : B2 := z - ((z.re : ℚ) : B2)
    have hw_re : w.re = 0 := by simp [w]
    have hv_star : star v = -v := by ext <;> simp [hv_re]
    have hw_star : star w = -w := by ext <;> simp [hw_re]
    have hvw_comm : v * w = w * v := by
      have hc : v * ((z.re : ℚ) : B2) = ((z.re : ℚ) : B2) * v := by ext <;> simp <;> ring
      dsimp only [w]
      rw [mul_sub, sub_mul, hc]
      exact congrArg (· - ((z.re : ℚ) : B2) * v) hcomm
    have hvw_star : star (v * w) = v * w := by
      rw [star_mul, hw_star, hv_star, neg_mul, mul_neg, neg_neg, ← hvw_comm]
    have hvw_rat : v * w = (((v * w).re : ℚ) : B2) := by
      have hi := congrArg QuaternionAlgebra.imI hvw_star
      have hj := congrArg QuaternionAlgebra.imJ hvw_star
      have hk := congrArg QuaternionAlgebra.imK hvw_star
      simp at hi hj hk
      ext
      · simp
      · simp; linarith
      · simp; linarith
      · simp; linarith
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hw_eq : w = (-(v * w).re / (n : ℚ)) • v := by
      have h1 := congrArg (v * ·) hvw_rat
      rw [← mul_assoc, hv_sq, ← smul_eq_mul_rat_B2] at h1
      have h2 : v * (((v * w).re : ℚ) : B2) = (v * w).re • v := by
        rw [show v * (((v * w).re : ℚ) : B2) = (((v * w).re : ℚ) : B2) * v by ext <;> simp <;> ring,
          ← smul_eq_mul_rat_B2]
      rw [h2] at h1
      have h3 := congrArg ((-(n : ℚ))⁻¹ • ·) h1
      simp only [Int.cast_natCast, smul_smul] at h3
      have hinv : (-(n : ℚ))⁻¹ * -(n : ℚ) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hn_ne)
      rw [hinv, one_smul] at h3
      exact h3.trans (by congr 1; ring)
    refine ⟨⟨z.re, -(v * w).re / (n : ℚ)⟩, ?_⟩
    change ((z.re : ℚ) : B2) + (-(v * w).re / (n : ℚ)) • v = z
    rw [← hw_eq]; simp [w]
  · rintro ⟨α, rfl⟩
    change v * (((α.re : ℚ) : B2) + α.im • v) = (((α.re : ℚ) : B2) + α.im • v) * v
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hc : v * ((α.re : ℚ) : B2) = ((α.re : ℚ) : B2) * v := by ext <;> simp <;> ring
    rw [hc]

lemma card_intertwining_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i j : Fin 2} {q₁ q₂ : B2}
    (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    (hA : clKAct hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q₁, hq₁⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨j, q₂, hq₂⟩)
    {m : ℕ} (hm : 0 < m) :
    {b ∈ bimod i j | nrd b = (m : ℚ) ∧ q₁ * b = b * q₂}.ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ * idealClassCountNeg A m := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q₁ (sqD_sq hq₁.1)
  have hn_pos : 0 < n := by omega
  obtain ⟨I₀, hI₀_cls, hI₀_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd
  have hny₀_val : nrd y₀ = (Ideal.absNorm I₀.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₁ * y₀)
  have hq'_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₁.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₁ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 A hq₁ I₀ hI₀_cls hI₀_odd ⟨m₀, hny₀⟩ hJ₀_ord hq'_mem] at hA
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hA
  dsimp only at hj_eq hu₀_conj
  subst hj_eq
  let y : B2 := y₀ * star u₀
  have hny_eq : nrd y = (Ideal.absNorm I₀.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_val, hnu₀, mul_one]
  have hny_pos : 0 < nrd y := by
    rw [hny_eq]
    have hI₀_ne : I₀.1 ≠ ⊥ := nonZeroDivisors.ne_zero I₀.2
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI₀_ne))
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
  have hq₁y : q₁ * y = y * q₂ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_val, ← hny_eq]; exact hny_pos.ne'
    have h1 : star y * q₁ * y = nrd y • q₂ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₁ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y * q₁ * y = (u₀ * star y₀) * q₁ * (y₀ * star u₀) := by simp [y, star_mul, hsu]
        _ = u₀ * (star y₀ * q₁ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y • q₂ := by rw [hu₀_conj, hny_eq, hny₀_val]
    have h2 := congrArg (y * ·) h1
    rw [← mul_assoc y, ← mul_assoc y, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y)⁻¹ • ·) h2
    simpa [smul_smul, hny_pos.ne', mul_assoc] using h3
  have hJ_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁.1 I₀.1 ↔ ∃ c ∈ bimod j₀ i, z = y * c := by
    intro z
    rw [hJ₀_ord]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨u₀ * c, ord_mul_bimod_mem hu₀_ord hc, ?_⟩
      have hsu : star u₀ * u₀ = 1 := by
        have := mul_star_eq_nrd (star u₀); rw [nrd_star_B2, star_star, hnu₀] at this; simpa using this
      simp only [y, mul_assoc, ← mul_assoc (star u₀) u₀, hsu, one_mul]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, ord_mul_bimod_mem (star_mem_ord hu₀_ord) hc, by simp only [y, mul_assoc]⟩
  rw [← idealClassCountNeg_inv hn_sq hn8 A m]
  set Sb : Set B2 := {b ∈ bimod i j₀ | nrd b = (m : ℚ) ∧ q₁ * b = b * q₂}
  set SI : Finset (nonZeroDivisors (Ideal (𝓞 K))) :=
    (Ideal.absNormFiber (𝓞 K) m).filter (fun I ↦ ClassGroup.mk0 I = A⁻¹)
  change Sb.ncard = Nat.card (𝓞 K)ˣ * SI.card
  -- Every `b ∈ Sb` gives a unique `α ∈ I₀.1` with `φ α = y * star b` and `absNorm (span {α}) = absNorm I₀ * m`!
  have hb_to_α : ∀ b ∈ Sb, ∃ α : 𝓞 K, α ∈ I₀.1 ∧ φ α = y * star b ∧
      Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
    intro b ⟨hb_bimod, hnb, hqb⟩
    have hsb : star b ∈ bimod j₀ i := star_mem_bimod hb_bimod
    have hyb_mem := (hJ_ord (y * star b)).mpr ⟨star b, hsb, rfl⟩
    have hcomm_q : q₁ * (y * star b) = (y * star b) * q₁ := by
      have hsb_q : star b * q₁ = q₂ * star b := by
        have h1 := congrArg star hqb
        simp only [star_mul] at h1
        have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
          simp [sqD] at this
          ext <;> simp; linarith
        have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
          simp [sqD] at this
          ext <;> simp; linarith
        have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
        have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
        rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
        have hc : star b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star b := by ext <;> simp <;> ring
        rw [hc] at h1
        have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star b - z) h1
        simpa using this
      rw [← mul_assoc q₁ y (star b), hq₁y, mul_assoc y q₂ (star b), ← hsb_q, ← mul_assoc y (star b) q₁]
    have hcomm_sq : sqD (-(n : ℤ)) q₁ * (y * star b) = (y * star b) * sqD (-(n : ℤ)) q₁ := by
      simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm_q]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (y * star b) = (y * star b) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [hc]
    obtain ⟨αK, hαK⟩ := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 _).mp hcomm_sq
    have hα_int : IsIntegral ℤ αK :=
      (embNeg_mem_hurwitz_iff hn_sq hn8 hq₁.1 αK).mp (by rw [hαK]; exact ord_le_hurwitz i hyb_mem.1)
    let α : 𝓞 K := ⟨αK, hα_int⟩
    have hα_I₀ : α ∈ I₀.1 := (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mp
      (by change φ αK ∈ J_of_ideal q₁ hq₁.1 I₀.1; rw [hαK]; exact hyb_mem.2)
    have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
      rw [Ideal.absNorm_span_singleton]
      have hφ_nrd_gen : ∀ α : 𝓞 K, nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
        intro α
        have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
        have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
          have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
        have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
        have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
          change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
          rw [hcoe_q]
          simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
          simp [hv_re]
          linear_combination ((α : K).im ^ 2) * hv_nrd
        rw [hφ_nrd]
        have h1 := Algebra.coe_norm_int α
        have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
        have h3 := QuadraticAlgebra.norm_def (α : K)
        have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
        rw [h1', h2, h3]; push_cast; ring
      have hnrd_α : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := hφ_nrd_gen α
      have hprod : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
        rw [← hnrd_α]
        change nrd (φ αK) = _
        rw [hαK, nrd_mul_B2', nrd_star_B2, hny_eq, hnb]
      have hprod_z : Algebra.norm ℤ α = (Ideal.absNorm I₀.1 * m : ℕ) := by
        exact_mod_cast (by push_cast; exact hprod : (Algebra.norm ℤ α : ℚ) = ((Ideal.absNorm I₀.1 * m : ℕ) : ℚ))
      rw [hprod_z, Int.natAbs_natCast]
    exact ⟨α, hα_I₀, hαK, hα_norm⟩
  -- For each `I ∈ SI`, `I₀ * I` is principal: choose a generator `α_I`!
  have hgen : ∀ I ∈ SI, ∃ α : 𝓞 K, I₀.1 * I.1 = Ideal.span {α} := by
    intro I hI
    have hcls : ClassGroup.mk0 (I₀ * I) = 1 := by
      rw [map_mul, hI₀_cls, (Finset.mem_filter.mp hI).2, mul_inv_cancel]
    rw [ClassGroup.mk0_eq_one_iff] at hcls
    obtain ⟨α, hα⟩ := hcls
    exact ⟨α, hα⟩
  choose αI hαI using hgen
  -- Build a bijection `(SI × (𝓞 K)ˣ) ≃ Sb`!
  have hcard_Sb : Sb.ncard = (SI.card * Nat.card (𝓞 K)ˣ) := by
    have : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_OK hn_sq hn8]; split_ifs <;> omega)
    have : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe, ← Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := ↥SI × (𝓞 K)ˣ)]
    symm
    -- Map `(I, u) ↦ star c` where `y * c = φ (αI I * u)`!
    have hmap_ex : ∀ p : ↥SI × (𝓞 K)ˣ, ∃ b ∈ Sb, y * star b = φ (αI p.1.1 p.1.2 * (p.2 : 𝓞 K)) := by
      intro ⟨⟨I, hI⟩, u⟩
      set α := αI I hI * (u : 𝓞 K)
      have hα_span : Ideal.span {α} = I₀.1 * I.1 := by
        rw [hαI I hI]
        exact Ideal.span_singleton_mul_right_unit u.isUnit _
      have hα_I₀ : α ∈ I₀.1 := by
        have hle : Ideal.span {α} ≤ I₀.1 := by rw [hα_span]; exact Ideal.mul_le_left
        exact hle (Ideal.subset_span rfl)
      have hφ_mem : φ α ∈ ord i ∧ φ α ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
        ⟨embNeg_mem_ord hn_sq hn8 hq₁.1 α, (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mpr hα_I₀⟩
      obtain ⟨c, hc_bimod, hc_eq⟩ := (hJ_ord (φ α)).mp hφ_mem
      refine ⟨star c, ⟨star_mem_bimod hc_bimod, ?_, ?_⟩, by rw [star_star]; exact hc_eq.symm⟩
      · -- `nrd (star c) = m`
        have hN_α : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
          rw [hα_span, map_mul, (Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI).1)]
        have hnrd_α : nrd (φ α) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
          have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
          have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
            have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
          have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
          have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
            change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
            rw [hcoe_q]
            simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
            simp [hv_re]
            linear_combination ((α : K).im ^ 2) * hv_nrd
          have h1 := Algebra.coe_norm_int α
          have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
          have h3 := QuadraticAlgebra.norm_def (α : K)
          have h4 : (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 = (Algebra.norm ℤ α : ℚ) := by
            have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
            rw [h1', h2, h3]; push_cast; ring
          have h5 : (0 : ℚ) ≤ (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
            have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
            nlinarith [sq_nonneg (α : K).re, sq_nonneg (α : K).im]
          have h6 : 0 ≤ Algebra.norm ℤ α := by exact_mod_cast (h4 ▸ h5)
          have h7 : Ideal.absNorm (Ideal.span {α}) = (Algebra.norm ℤ α).natAbs := Ideal.absNorm_span_singleton α
          have h8 : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm (Ideal.span {α}) : ℚ) := by
            rw [h7]
            have h9 : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg h6
            rw [← Int.cast_natCast (Algebra.norm ℤ α).natAbs, h9]
          rw [hφ_nrd, h4, h8, hN_α, Nat.cast_mul]
        rw [hc_eq, nrd_mul_B2', hny_eq] at hnrd_α
        rw [nrd_star_B2]
        exact mul_left_cancel₀ (by linarith [hny_pos, hny_eq] : (Ideal.absNorm I₀.1 : ℚ) ≠ 0) hnrd_α
      · -- `q₁ * star c = star c * q₂`
        have hcomm : q₁ * (y * c) = (y * c) * q₁ := by
          rw [← hc_eq]
          have := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 (φ α)).mpr ⟨(α : K), rfl⟩
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at this
          have hcc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * φ α = φ α * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hcc] at this
          have h2 : (2 : ℚ) • (q₁ * φ α) = (2 : ℚ) • (φ α * q₁) := by
            have h' := congrArg (· + φ α * (((-(n : ℤ) : ℤ) : ℚ) : B2)) this
            simpa [sub_add_cancel] using h'
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using h3
        have hcq : c * q₁ = q₂ * c := by
          have h1 : y * (q₂ * c) = y * (c * q₁) := by
            rw [← mul_assoc, ← hq₁y, mul_assoc, hcomm, mul_assoc]
          have h2 := congrArg (star y * ·) h1
          rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
          have h3 := congrArg ((nrd y)⁻¹ • ·) h2
          simpa [smul_smul, hny_pos.ne'] using h3.symm
        have h1 := congrArg star hcq
        simp only [star_mul] at h1
        have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1; simp [sqD] at this; ext <;> simp; linarith
        have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1; simp [sqD] at this; ext <;> simp; linarith
        have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
        have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
        rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
        have hcc : star c * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star c := by ext <;> simp <;> ring
        rw [hcc] at h1
        have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star c - z) h1
        simpa using this
    choose g hg_mem hg_eq using hmap_ex
    refine Set.ncard_congr (fun p _ ↦ g p) (fun p _ ↦ hg_mem p) ?_ ?_
    · intro p₁ p₂ _ _ hgp
      have hφ_eq : φ (αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K)) = φ (αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K)) := by
        rw [← hg_eq p₁, ← hg_eq p₂, hgp]
      have hα_eq : αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K) = αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K) :=
        Subtype.ext (RingHom.injective φ.toRingHom hφ_eq)
      have hI_eq : p₁.1 = p₂.1 := by
        apply Subtype.ext; apply Subtype.ext
        have h1 : I₀.1 * p₁.1.1.1 = I₀.1 * p₂.1.1.1 := by
          calc I₀.1 * p₁.1.1.1 = Ideal.span {αI p₁.1.1 p₁.1.2} := hαI p₁.1.1 p₁.1.2
            _ = Ideal.span {αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K)} :=
                (Ideal.span_singleton_mul_right_unit p₁.2.isUnit _).symm
            _ = Ideal.span {αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K)} := by rw [hα_eq]
            _ = Ideal.span {αI p₂.1.1 p₂.1.2} :=
                Ideal.span_singleton_mul_right_unit p₂.2.isUnit _
            _ = I₀.1 * p₂.1.1.1 := (hαI p₂.1.1 p₂.1.2).symm
        exact mul_left_cancel₀ (nonZeroDivisors.ne_zero I₀.2) h1
      rcases p₁ with ⟨I₁, u₁⟩; rcases p₂ with ⟨I₂, u₂⟩
      dsimp only at hI_eq hα_eq
      subst hI_eq
      have hα_ne0 : αI I₁.1 I₁.2 ≠ 0 := by
        intro h0
        have h1 := hαI I₁.1 I₁.2
        rw [h0, Ideal.span_singleton_zero] at h1
        have h2 := congrArg Ideal.absNorm h1
        rw [map_mul, Ideal.absNorm_bot, Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I₁.2).1] at h2
        have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
        nlinarith
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ hα_ne0 hα_eq))
    · intro b hb
      obtain ⟨α, hα_I₀, hα_eq, hα_norm⟩ := hb_to_α b hb
      obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_I₀))
      have hI_norm : Ideal.absNorm I = m := by
        have h1 := congrArg Ideal.absNorm hI_eq
        rw [map_mul, hα_norm] at h1
        have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
        exact mul_left_cancel₀ hI₀_pos.ne' h1.symm
      have hI_ne : I ≠ ⊥ := by
        intro hb'; rw [hb', Ideal.absNorm_bot] at hI_norm; omega
      let I' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩
      have hI'_cls : ClassGroup.mk0 I' = A⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← hI₀_cls, ← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, hI_eq.symm⟩
      have hI'_mem : I' ∈ SI := Finset.mem_filter.mpr ⟨Ideal.mem_absNormFiber.mpr hI_norm, hI'_cls⟩
      have hspan_eq : Ideal.span {α} = Ideal.span {αI I' hI'_mem} := by
        rw [hI_eq]; exact hαI I' hI'_mem
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
      refine ⟨(⟨I', hI'_mem⟩, u), Set.mem_univ _, ?_⟩
      have h1 : y * star (g (⟨I', hI'_mem⟩, u)) = y * star b := by
        rw [hg_eq]
        dsimp only
        have h1' : (αI I' hI'_mem : K) * ((u : 𝓞 K) : K) = (α : K) := by exact_mod_cast hu
        rw [h1']
        exact hα_eq
      have h2 := congrArg (star y * ·) h1
      rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
      have h3 := congrArg ((nrd y)⁻¹ • ·) h2
      simp only [smul_smul, inv_mul_cancel₀ hny_pos.ne', one_smul] at h3
      have h4 := congrArg star h3
      simpa [star_star] using h4
  rw [hcard_Sb, mul_comm]

lemma sum_idealClassCountNeg_eq_rK {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)),
      (idealClassCountNeg A m : ℂ) = RankinSelbergOne.rK hD_fund m := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  simp_rw [idealClassCountNeg_eq]
  change ∑ x, (idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD.toEquiv x) m : ℂ) = _
  rw [Equiv.sum_comp classGroupNegEquivD.toEquiv
    (fun A ↦ (idealClassCount (D := -(n : ℤ)) A m : ℂ))]
  have h := sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund (Finset.empty_subset _) m
  dsimp only at h
  have h1 : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0)),
      (genusCharClassGroup hD_neg hD_fund (Finset.empty_subset _) A : ℂ) *
        (idealClassCount (D := -(n : ℤ)) A m : ℂ) =
        (idealClassCount (D := -(n : ℤ)) A m : ℂ) := by
    intro A
    rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund (Finset.empty_subset _)]
    have h1' : (∏ P : ↥(∅ : Finset ℤ), genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr ((Finset.empty_subset _) P.2))) = 1 := Finset.prod_empty
    rw [h1', MonoidHom.one_apply]
    simp
  simp_rw [h1] at h
  rw [h]
  have hprod_empty : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
  have hprod_all : (∏ Q ∈ primeDiscrsOf hD_fund \ ∅, Q) = -(n : ℤ) := by
    rw [Finset.sdiff_empty, primeDiscrsOf_prod hD_fund]
  convert rGenus_one_left hD_fund m using 2

lemma sum_boundary_n2_zero {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {m : ℕ} (hm : 0 < m) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hX_nonempty : Nonempty (X n) := by
    have hcard : Nat.card (X n) = NumberField.classNumber K := natCard_X_eq_classNumber hn_sq hn8
    have hpos : 0 < Nat.card (X n) := by rw [hcard]; exact Fintype.card_pos
    exact Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨x₀⟩ := hX_nonempty
  let eX := clK_equiv_X hn_sq hn8 x₀
  have hterm : ∀ A B : ClassGroup (𝓞 K),
      ({b ∈ bimod (eX A).out.1 (eX B).out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0}.ncard : ℂ) =
      (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) := by
    intro A B
    have hset : {b ∈ bimod (eX A).out.1 (eX B).out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0} =
        {b ∈ bimod (eX A).out.1 (eX B).out.1 |
          nrd b = (m : ℚ) ∧ (eX A).out.2.1 * b = b * (eX B).out.2.1} := by
      ext b
      simp only [Set.mem_ofPred, and_congr_right_iff]
      intro _ _
      have hn0 : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
      have hcomm_iff : bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0 ↔
          sqD (-(n : ℤ)) (eX A).out.2.1 * b = b * sqD (-(n : ℤ)) (eX B).out.2.1 := by
        have h1 : bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0 ↔
            sqD (-(n : ℤ)) (eX A).out.2.1 * b * sqD (-(n : ℤ)) (eX B).out.2.1 =
              ((-(n : ℤ) : ℤ) : ℚ) • b := by
          simp only [bMinus]
          constructor
          · intro h0
            have h2 := congrArg ((2 : ℚ) • ·) h0
            simp only [smul_smul, smul_zero, mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul] at h2
            have h3 := sub_eq_zero.mp h2
            have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ) • ·) h3
            simp only [smul_smul, mul_one_div_cancel hn0, one_smul] at h4
            exact h4.symm
          · intro heq
            rw [heq, smul_smul, one_div_mul_cancel hn0, one_smul, sub_self, smul_zero]
        rw [h1]
        have hsqB : sqD (-(n : ℤ)) (eX B).out.2.1 * sqD (-(n : ℤ)) (eX B).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) :=
          sqD_sq (eX B).out.2.2.1
        constructor
        · intro heq
          have h2 := congrArg (· * sqD (-(n : ℤ)) (eX B).out.2.1) heq
          rw [mul_assoc, hsqB, Algebra.smul_mul_assoc] at h2
          have hcomm_r : ∀ v : B2, v * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * v := fun v ↦ by
            ext <;> simp <;> ring
          rw [hcomm_r, ← smul_eq_mul_rat_B2] at h2
          have h3 := congrArg ((((-(n : ℤ) : ℤ) : ℚ))⁻¹ • ·) h2
          simp only [smul_smul, inv_mul_cancel₀ hn0, one_smul] at h3
          exact h3
        · intro heq
          rw [heq, mul_assoc, hsqB]
          rw [show b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b by ext <;> simp <;> ring,
            ← smul_eq_mul_rat_B2]
      rw [hcomm_iff]
      simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * b = b * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
      rw [hc]
      constructor
      · intro h
        have h2 : (2 : ℚ) • ((eX A).out.2.1 * b) = (2 : ℚ) • (b * (eX B).out.2.1) := by
          have h' := congrArg (· + b * (((-(n : ℤ) : ℤ) : ℚ) : B2)) h
          simpa [sub_add_cancel] using h'
        have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
        simpa [smul_smul] using h3
      · intro h; rw [h]
    rw [hset]
    have hact : clKAct hn_sq hn8 (B * A⁻¹) (Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩) =
        Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ := by
      have hA_out : Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩ = eX A :=
        Quotient.out_eq (eX A)
      have hB_out : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ = eX B :=
        Quotient.out_eq (eX B)
      rw [hA_out, hB_out]
      change clKAct hn_sq hn8 (B * A⁻¹) (clKAct hn_sq hn8 A x₀) = clKAct hn_sq hn8 B x₀
      rw [← clKAct_mul, inv_mul_cancel_right]
    exact_mod_cast card_intertwining_eq hn_sq hn8 (eX A).out.2.2 (eX B).out.2.2 (B * A⁻¹) hact hm
  have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
      ({b ∈ bimod x₁.out.1 x₂.out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
        (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) := by
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Equiv.sum_comp eX]
    exact Finset.sum_congr rfl fun B _ ↦ hterm A B
  rw [hreindex]
  have hinner : ∀ A : ClassGroup (𝓞 K),
      ∑ B : ClassGroup (𝓞 K), (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) =
        (Nat.card (𝓞 K)ˣ : ℂ) * RankinSelbergOne.rK hD_fund m := by
    intro A
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund m]
    exact Equiv.sum_comp (Equiv.mulRight A⁻¹) (fun C ↦ (idealClassCountNeg C m : ℂ))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  have heq_d : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hcnf' : (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
      -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
    rw [classNumber_quadratic_congr heq_d, card_units_quadratic_congr heq_d]
    exact hcnf
  have hcard_cls : (Fintype.card (ClassGroup (𝓞 K)) : ℂ) = (NumberField.classNumber K : ℂ) := by
    rw [NumberField.classNumber]
  rw [hcard_cls]
  have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
    rw [card_units_OK hn_sq hn8]; split_ifs <;> norm_num
  dsimp only [thetaKConstTerm]
  rw [← hcnf']
  dsimp only [K] at hwK_ne ⊢
  field_simp [hwK_ne]

lemma sum_boundary_n1_zero {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {m : ℕ} (hm : 0 < m) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      if 32 ∣ m then 2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / 32) else 0 := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hbij_W : ∀ {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j),
      {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}.ncard =
        if 32 ∣ m then
          {u ∈ bimod i j | nrd u = ((m / 32 : ℕ) : ℚ) ∧ q₁ * u = u * tauEmb q₂}.ncard
        else 0 := by
    intro i j q₁ q₂ hq₁ hq₂
    have hW_mem : WAL ∈ ord j := WAL_mem_ord j
    have hW_nrd : nrd WAL = 32 := nrd_WAL
    have hWinv_nrd : nrd WinvAL = 1 / 32 := by simp [nrd, WinvAL]; norm_num
    have hW_mul_inv : WAL * WinvAL = 1 := WAL_mul_WinvAL
    have hWinv_mul : WinvAL * WAL = 1 := WinvAL_mul_WAL
    have hW_conj_sqD : WAL * sqD (-(n : ℤ)) (tauEmb q₂) = -sqD (-(n : ℤ)) q₂ * WAL := by
      have := WAL_mul_sqD_tauEmb (sqD_re hD_neg hq₂.1)
      simpa [neg_mul] using this
    have hn0 : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
    have hbp_iff : ∀ b : B2, bPlus (-(n : ℤ)) q₁ q₂ b = 0 ↔
        sqD (-(n : ℤ)) q₁ * (b * WinvAL) = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := by
      intro b
      have h1 : bPlus (-(n : ℤ)) q₁ q₂ b = 0 ↔
          sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂ = -(((-(n : ℤ) : ℤ) : ℚ) • b) := by
        simp only [bPlus]
        constructor
        · intro h0
          have h2 := congrArg ((2 : ℚ) • ·) h0
          simp only [smul_smul, smul_zero, mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul] at h2
          have h3 := eq_neg_of_add_eq_zero_right h2
          have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ) • ·) h3
          simp only [smul_neg, smul_smul, mul_one_div_cancel hn0, one_smul] at h4
          exact h4
        · intro heq
          rw [heq, smul_neg, smul_smul, one_div_mul_cancel hn0, one_smul, add_neg_cancel, smul_zero]
      rw [h1]
      have h2 : sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂ = -(((-(n : ℤ) : ℤ) : ℚ) • b) ↔
          sqD (-(n : ℤ)) q₁ * b = -(b * sqD (-(n : ℤ)) q₂) := by
        have hsq2 : sqD (-(n : ℤ)) q₂ * sqD (-(n : ℤ)) q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₂.1
        constructor
        · intro heq
          have h' := congrArg (· * sqD (-(n : ℤ)) q₂) heq
          rw [mul_assoc, hsq2, neg_mul, Algebra.smul_mul_assoc] at h'
          have hc : ∀ v : B2, v * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * v := fun v ↦ by
            ext <;> simp <;> ring
          rw [hc, ← smul_eq_mul_rat_B2, ← smul_neg] at h'
          have h'' := congrArg ((((-(n : ℤ) : ℤ) : ℚ))⁻¹ • ·) h'
          simp only [smul_smul, inv_mul_cancel₀ hn0, one_smul] at h''
          exact h''
        · intro heq
          rw [heq, neg_mul, mul_assoc, hsq2]
          rw [show b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b by ext <;> simp <;> ring,
            ← smul_eq_mul_rat_B2]
      rw [h2]
      have hW_conj2 : -sqD (-(n : ℤ)) q₂ * WinvAL = WinvAL * sqD (-(n : ℤ)) (tauEmb q₂) := by
        have hre := sqD_re hD_neg hq₂.1
        simp [sqD] at hre
        ext <;> simp [sqD, tauEmb, conjW0_eq, WinvAL] <;> linarith
      constructor
      · intro heq
        calc sqD (-(n : ℤ)) q₁ * (b * WinvAL) = (sqD (-(n : ℤ)) q₁ * b) * WinvAL := by rw [mul_assoc]
          _ = -(b * sqD (-(n : ℤ)) q₂) * WinvAL := by rw [heq]
          _ = b * (-sqD (-(n : ℤ)) q₂ * WinvAL) := by simp only [neg_mul, mul_neg, mul_assoc]
          _ = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := by rw [hW_conj2, mul_assoc]
      · intro heq
        have h' := congrArg (· * WAL) heq
        calc sqD (-(n : ℤ)) q₁ * b = sqD (-(n : ℤ)) q₁ * (b * WinvAL) * WAL := by
              simp only [mul_assoc, hWinv_mul, mul_one]
          _ = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) * WAL := h'
          _ = b * (WinvAL * sqD (-(n : ℤ)) (tauEmb q₂)) * WAL := by simp only [mul_assoc]
          _ = b * (-sqD (-(n : ℤ)) q₂ * WinvAL) * WAL := by rw [← hW_conj2]
          _ = -(b * sqD (-(n : ℤ)) q₂) := by
              simp only [neg_mul, mul_neg, mul_assoc, hWinv_mul, mul_one]
    have hu_mem_bimod : ∀ {b : B2}, b ∈ bimod i j → bPlus (-(n : ℤ)) q₁ q₂ b = 0 → b * WinvAL ∈ bimod i j := by
      intro b hb hbp0
      have hbm_eq : bMinus (-(n : ℤ)) q₁ q₂ b = b := by
        have hsum := bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b
        rw [hbp0, zero_add] at hsum; exact hsum
      have hn_mem : (n : ℤ) • (b * WinvAL) ∈ bimod i j := by
        have hD := D_bMinus_mul_Winv_mem_bimod hn8 hq₁ hq₂ hb
        rw [hbm_eq] at hD
        have hneg : (n : ℤ) • (b * WinvAL) = (-1 : ℤ) • (((-(n : ℤ) : ℤ) : ℚ) • (b * WinvAL)) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]; push_cast; ring_nf
        rw [hneg]
        exact bimod_zsmul_mem (-1) hD
      have h32_mem : (32 : ℤ) • (b * WinvAL) ∈ bimod i j := by
        have h32eq : (32 : ℤ) • (b * WinvAL) = b * star WAL := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
          congr 1; ext <;> simp [WinvAL, WAL] <;> norm_num
        rw [h32eq]
        exact bimod_mul_ord_mem hb (star_mem_ord hW_mem)
      have hcop : Nat.Coprime n 32 := by
        exact Nat.Coprime.pow_right 5 (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
      have hbez := Nat.gcd_eq_gcd_ab n 32
      rw [hcop.gcd_eq_one] at hbez
      have hlin : b * WinvAL = (Nat.gcdA n 32 : ℤ) • ((n : ℤ) • (b * WinvAL)) +
          (Nat.gcdB n 32 : ℤ) • ((32 : ℤ) • (b * WinvAL)) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : Nat.gcdA n 32 * (n : ℤ) + Nat.gcdB n 32 * 32 = 1 := by
          have hbez' : (1 : ℤ) = (n : ℤ) * Nat.gcdA n 32 + 32 * Nat.gcdB n 32 := by exact_mod_cast hbez
          linarith
        rw [h1, one_zsmul]
      rw [hlin]
      exact bimod_add_mem (bimod_zsmul_mem _ hn_mem) (bimod_zsmul_mem _ h32_mem)
    split_ifs with h32
    · refine Set.ncard_congr (fun b _ ↦ b * WinvAL) ?_ ?_ ?_
      · rintro b ⟨hb, hnb, hbp0⟩
        refine ⟨hu_mem_bimod hb hbp0, ?_, ?_⟩
        · rw [nrd_mul_B2', hnb, hWinv_nrd]
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 32)]
          push_cast; ring
        · have hcomm := (hbp_iff b).mp hbp0
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at hcomm
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (b * WinvAL) = (b * WinvAL) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            ext <;> simp <;> ring
          rw [hc] at hcomm
          have h2 : (2 : ℚ) • (q₁ * (b * WinvAL)) = (2 : ℚ) • ((b * WinvAL) * tauEmb q₂) := by
            have h' := congrArg (· + (b * WinvAL) * (((-(n : ℤ) : ℤ) : ℚ) : B2)) hcomm
            simpa [sub_add_cancel] using h'
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using h3
      · intro b₁ b₂ _ _ heq
        have h1 := congrArg (· * WAL) heq
        simpa [mul_assoc, hWinv_mul] using h1
      · rintro u ⟨hu, hnu, hqu⟩
        refine ⟨u * WAL, ⟨bimod_mul_ord_mem hu hW_mem, ?_, ?_⟩, by rw [mul_assoc, hW_mul_inv, mul_one]⟩
        · rw [nrd_mul_B2', hnu, hW_nrd]
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 32)]
          push_cast; ring
        · rw [hbp_iff, mul_assoc, hW_mul_inv, mul_one]
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hqu]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
    · rw [Set.ncard_eq_zero ((bimod_shell_finite i j m).subset
          (fun b (hb : b ∈ {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}) ↦ ⟨hb.1, hb.2.1⟩))]
      ext b; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hb, hnb, hbp0⟩
      have hu := hu_mem_bimod hb hbp0
      obtain ⟨k, hk⟩ := hurwitz_nrd_nat (bimod_le_hurwitz i j hu)
      have h1 : (k : ℚ) = (m : ℚ) / 32 := by
        rw [← hk, nrd_mul_B2', hnb, hWinv_nrd]; ring
      have h2 : m = 32 * k := by exact_mod_cast (by linarith : (m : ℚ) = 32 * (k : ℚ))
      exact h32 ⟨k, h2⟩
  split_ifs with h32
  · have hm32_pos : 0 < m / 32 := by obtain ⟨k, rfl⟩ := h32; omega
    have hX_nonempty : Nonempty (X n) := by
      have hcard : Nat.card (X n) = NumberField.classNumber K := natCard_X_eq_classNumber hn_sq hn8
      exact Nat.card_pos_iff.mp (hcard ▸ Fintype.card_pos) |>.1
    obtain ⟨x₀⟩ := hX_nonempty
    let eX := clK_equiv_X hn_sq hn8 x₀
    let C_W : ClassGroup (𝓞 K) := eX.symm (tauX n x₀)
    have htau_eX : ∀ B : ClassGroup (𝓞 K), tauX n (eX B) = eX (B⁻¹ * C_W) := by
      intro B
      change tauX n (clKAct hn_sq hn8 B x₀) = clKAct hn_sq hn8 (B⁻¹ * C_W) x₀
      rw [tauX_clKAct, clKAct_mul]
      congr 1
      exact (eX.apply_symm_apply (tauX n x₀)).symm
    have hterm : ∀ A B : ClassGroup (𝓞 K),
        ({b ∈ bimod (eX A).out.1 (eX B).out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0}.ncard : ℂ) =
        (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) := by
      intro A B
      rw [hbij_W (eX A).out.2.2 (eX B).out.2.2, ite_eq_left h32]
      have hact : clKAct hn_sq hn8 (B⁻¹ * C_W * A⁻¹)
          (Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩) =
          Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, tauEmb (eX B).out.2.1, tauEmb_mem_EmbPos (eX B).out.2.2⟩ := by
        have hA_out : Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩ = eX A :=
          Quotient.out_eq (eX A)
        have hmk : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, tauEmb (eX B).out.2.1, tauEmb_mem_EmbPos (eX B).out.2.2⟩ =
            tauX n (eX B) := by
          have hB_out : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ = eX B :=
            Quotient.out_eq (eX B)
          conv_rhs => rw [← hB_out]
          rfl
        rw [hA_out, hmk, htau_eX B]
        change clKAct hn_sq hn8 (B⁻¹ * C_W * A⁻¹) (clKAct hn_sq hn8 A x₀) = clKAct hn_sq hn8 (B⁻¹ * C_W) x₀
        rw [← clKAct_mul, inv_mul_cancel_right]
      exact_mod_cast card_intertwining_eq hn_sq hn8 (eX A).out.2.2
        (tauEmb_mem_EmbPos (eX B).out.2.2) (B⁻¹ * C_W * A⁻¹) hact hm32_pos
    have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
        ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
          (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) := by
      rw [← Equiv.sum_comp eX]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Equiv.sum_comp eX]
      exact Finset.sum_congr rfl fun B _ ↦ hterm A B
    rw [hreindex]
    have hinner : ∀ A : ClassGroup (𝓞 K),
        ∑ B : ClassGroup (𝓞 K), (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) =
          (Nat.card (𝓞 K)ˣ : ℂ) * RankinSelbergOne.rK hD_fund (m / 32) := by
      intro A
      rw [← Finset.mul_sum]
      congr 1
      rw [← sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund (m / 32)]
      let eB : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
        (Equiv.inv (ClassGroup (𝓞 K))).trans (Equiv.mulRight (C_W * A⁻¹))
      have heB : ∀ B, eB B = B⁻¹ * C_W * A⁻¹ := fun B ↦ by simp [eB, mul_assoc]
      simp_rw [← heB]
      exact Equiv.sum_comp eB (fun C ↦ (idealClassCountNeg C (m / 32) : ℂ))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
    have heq_d : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    have hcnf' : (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
        -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
      rw [classNumber_quadratic_congr heq_d, card_units_quadratic_congr heq_d]
      exact hcnf
    have hcard_cls : (Fintype.card (ClassGroup (𝓞 K)) : ℂ) = (NumberField.classNumber K : ℂ) := by
      rw [NumberField.classNumber]
    rw [hcard_cls]
    have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
      rw [card_units_OK hn_sq hn8]; split_ifs <;> norm_num
    dsimp only [thetaKConstTerm]
    rw [← hcnf']
    dsimp only [K] at hwK_ne ⊢
    field_simp [hwK_ne]
  · have hzero : ∀ x₁ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) = 0 := by
      intro x₁ x₂
      rw [hbij_W x₁.out.2.2 x₂.out.2.2, ite_eq_right h32, Nat.cast_zero]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]

end GrossProp64

end TauTrack.GrossZagier.GrossHeightTunnell
