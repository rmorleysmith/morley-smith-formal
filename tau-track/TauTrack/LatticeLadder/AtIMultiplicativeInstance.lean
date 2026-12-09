module

public import TauTrack.LatticeLadder.AtIEulerFactors
public import TauTrack.LatticeLadder.Multiplicative

/-!
# The rungs at `i` as an instance of `LadderMul`

`ℤ[i]` (Mathlib's `GaussianInt`) with conductor `2 + 2i` is a `LadderRing` (`ladderGauss`), and
the sums `cG j N` of `LatticeLadder/AtIMultiplicative.lean` are the sums `cS j N` of the abstract theorem
(`cG_eq_cS`). So the statements proved at `i` in `LatticeLadder/AtIMultiplicative.lean` and `LatticeLadder/AtIEulerFactors.lean`
are also instances of the uniform theorem that gives the rungs at `ρ`
(`LatticeLadder/AtRhoMultiplicative.lean`):

* `cG_mul_ladder`: `c_j(MN) = c_j(M)·c_j(N)` for coprime `M > 0`, `N`, from `LadderRing.cS_mul`;
* `cG_split_rec_ladder`: `c_j(p^{e+2}) = c_j(p)·c_j(p^{e+1}) − pʲ·c_j(pᵉ)` at a split prime, from
  `LadderRing.cS_split_rec`;
* `cG_two_pow_ladder`: `c_j(2^{e+1}) = 0`, from `LadderRing.cS_of_not_coprime`.

The two tori share one proof.
-/

@[expose] public section

open Finset

namespace TauTrack.LatticeLadder

local notation "ℤ[i]" => GaussianInt

/-- **`ℤ[i]` with conductor `2 + 2i`** as a ring of lattice points. -/
noncomputable def ladderGauss : LadderRing ℤ[i] where
  nrm a := a.re ^ 2 + a.im ^ 2
  mul_star := mul_star_eq
  nrm_nonneg a := by positivity
  bez x y := ⟨EuclideanDomain.gcd x y, EuclideanDomain.gcdA x y, EuclideanDomain.gcdB x y,
    EuclideanDomain.gcd_dvd_left x y, EuclideanDomain.gcd_dvd_right x y, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      ring⟩
  c := ⟨2, 2⟩
  c_dvd_star := ⟨⟨0, -1⟩, by decide⟩
  f := 2
  primary_unit u hu hp := primary_unit hu ((primary_iff u).mpr hp)
  coprime_of_primary a ha := by
    obtain ⟨p1, p2⟩ := (primary_iff a).mpr ha
    have h2 := sq_add_sq_mod_two a.re a.im
    have hodd : (a.re + a.im) % 2 = 1 := by omega
    rw [hodd] at h2
    exact ⟨1, -((a.re ^ 2 + a.im ^ 2) / 2), by omega⟩
  exists_primary g hg := by
    have hodd : (g.re + g.im) % 2 = 1 := by
      rw [← sq_add_sq_mod_two]
      by_contra h0
      obtain ⟨a, b, hab⟩ := hg
      have hdvd : (2 : ℤ) ∣ g.re ^ 2 + g.im ^ 2 := Int.dvd_of_emod_eq_zero (by omega)
      have : (2 : ℤ) ∣ 1 := by
        rw [← hab]
        exact dvd_add (Dvd.dvd.mul_left hdvd a) (dvd_mul_left 2 b)
      omega
    obtain ⟨u, u', huu, hus, hprim⟩ := exists_unit_primary g hodd
    exact ⟨u, u', huu, hus, (primary_iff _).mp hprim⟩
  fin N := by
    refine ((gaussFibre_finite N).image toG).subset ?_
    rintro a ⟨ha, hp⟩
    have hprim : Primary a := (primary_iff a).mpr hp
    refine ⟨(-a.re, a.im / 2), ?_, toG_of_primary hprim⟩
    rw [mem_gaussFibre_iff, toG_of_primary hprim]
    exact ⟨ha, hprim⟩

theorem ladderGauss_primary (a : ℤ[i]) : ladderGauss.Primary a ↔ Primary a :=
  (primary_iff a).symm

/-- The sums at `i` are the sums of the abstract theorem. -/
theorem cG_eq_cS (j : ℕ) (N : ℤ) : cG j N = ladderGauss.cS j N := by
  rw [cG_eq_sum (N := N) (ladderGauss.fib N) id ?_ Function.injective_id.injOn ?_ j]
  · rfl
  · intro a ha
    obtain ⟨h1, h2⟩ := ladderGauss.mem_fib.mp ha
    exact ⟨h1, (ladderGauss_primary a).mp h2⟩
  · intro z hz hp
    exact ⟨z, ladderGauss.mem_fib.mpr ⟨hz, (ladderGauss_primary z).mpr hp⟩, rfl⟩

/-- `cG_mul` again, from the uniform theorem. -/
theorem cG_mul_ladder {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N) (j : ℕ) :
    cG j (M * N) = cG j M * cG j N := by
  rw [cG_eq_cS, cG_eq_cS, cG_eq_cS]
  exact ladderGauss.cS_mul hM hcop j

/-- The recurrence at a split prime again, from the uniform theorem. -/
theorem cG_split_rec_ladder {p : ℕ} {m k : ℤ} (hp : p.Prime) (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) (j e : ℕ) :
    cG j ((p : ℤ) ^ (e + 2)) =
      cG j (p : ℤ) * cG j ((p : ℤ) ^ (e + 1)) - (p : ℤ[i]) ^ j * cG j ((p : ℤ) ^ e) := by
  obtain ⟨hπ, hprim, hprime, hnd⟩ := split_setup hp h hm
  rw [cG_eq_cS, cG_eq_cS, cG_eq_cS, cG_eq_cS]
  exact ladderGauss.cS_split_rec hπ ((ladderGauss_primary _).mpr hprim) hprime hnd j e

/-- `c_j(2^{e+1}) = 0` again: 2 is not prime to the conductor. -/
theorem cG_two_pow_ladder (j e : ℕ) : cG j ((2 : ℤ) ^ (e + 1)) = 0 := by
  rw [cG_eq_cS]
  refine ladderGauss.cS_of_not_coprime (fun hc ↦ ?_) j
  have h2 : IsCoprime (2 : ℤ) 2 := by
    refine IsCoprime.of_isCoprime_of_dvd_left hc ?_
    exact dvd_pow_self 2 (by omega)
  have := isCoprime_self.mp h2
  rw [Int.isUnit_iff] at this
  omega

end TauTrack.LatticeLadder
