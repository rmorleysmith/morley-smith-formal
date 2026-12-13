module

public import TauTrack.HurwitzQuaternions.HurwitzClassOne
public import Mathlib.Tactic

/-!
# Orbits of `Pic(R)` on optimal embeddings into the Hurwitz order (S73 route B, B5)

The Hurwitz specialisation of `HurwitzQuaternions/OptimalEmbeddingsPic.lean`. Let `𝒪` be the Hurwitz order
(`HurwitzClassOne.hurwitz`) and `π = 1 + i`, of reduced norm `2`.

* `det_mulRight`: `det(x ↦ xy) = nrd(y)²` on any `ℍ[ℚ, c₁, 0, c₃]`.
* `star_mem`, `piH`, `mem_hurwitz_iff_conj_piU`: `𝒪` is closed under conjugation, and `π`
  normalises `𝒪`.
* `exists_piH_mul`: an element of `𝒪` of even norm is `π·u` with `u ∈ 𝒪`.
* **`relIndex_om_mul_span`**: `[𝒪 : 𝒪y] = nrd(y)²` for `y ∈ 𝒪`, `y ≠ 0`, by
  `AddSubgroup.relIndex_eq_abs_det` on the `ℚ`-basis `1, i, j, ζ`.
* `RankTwo R K`: `[R : mR] = m²` for all `m > 0` (true for every quadratic order).
* `two_mul_map_mul_self_eq_zero`, **`two_eq_zero_of_ringHom`** (the char-2 lemma): a ring map
  from `𝒪` to a commutative ring kills `2`, since `ij = −ji` and `(ij)² = −1`.
* **`nrd_inv_eq_one_or_two`** (the char-2 bound): for the `γ` of the generic reduction
  (`OptimalEmbeddingsPic.exists_reduce`), `m = nrd(γ⁻¹)` is `1` or `2`. Put `L = m·𝒪γ = 𝒪γ̄⁻¹`.
  Then `[𝒪 : L] = m² = [φ(R) : L ∩ φ(R)]`, so `𝒪 = φ(R) + L`, and `𝒪 → R/mR` is multiplicative.
  From `ij = −ji` and `(ij)² = −1` one gets `2 ∈ mR`, so `2/m ∈ R ⊆ 𝒪` and `m² ∣ 4`.
* **`orbit_cover`**: if `ψ = εφε⁻¹` for some `ε ∈ ℍˣ`, then `[ψ] = 𝔞·[φ]` or `[ψ] = 𝔞·[π⁻¹φπ]`
  for an invertible `𝔞`. At `m = 1`, `γ ∈ 𝒪ˣ`; at `m = 2`, `γ⁻¹ = πu` with `u ∈ 𝒪ˣ`.

* `piO` (`π𝒪 = 𝒪π`): the coordinate criterion, `x ∈ π𝒪 ↔ nrd x` even on `𝒪`, primality, and
  **`comm_mem_piO`**: commutators lie in `π𝒪` (`𝒪/π𝒪 = 𝔽₄` is commutative).
* `SameOrient R φ ψ`: `φ ≡ ψ` on `R` modulo `π𝒪`. It is `𝒪ˣ`-invariant, and
  **`sameOrient_of_acts`**: `[𝔞]φ` has the orientation of `φ` (some `e = αφ(b)`, `b ∈ 𝔞⁻¹`, lies
  outside `π𝒪`, and `e(φ − [𝔞]φ)` is a commutator).
* **`smul_ne_piConj`** (2 inert): if `R` has an element of odd trace, `[φ]` and `[π⁻¹φπ]` lie in
  different orbits, since `nrd(x − π⁻¹xπ)` is odd when `tr x` is odd.
* **`exists_smul_eq_piConj`** (2 ramified): if `R` has an element of norm `≡ 2 (mod 4)`, then
  `[π⁻¹φπ] = [𝔭]·[φ]` for `𝔭 = φ⁻¹(𝒪π)`.
* **`isEmpty_emb_of_split`** (2 split): if `R` has an element of odd trace and even norm, there
  are no optimal embeddings: such an element `x` of `𝒪` would lie in `π𝒪` together with `x − 1`.
* `card_orbits_eq_two`, `card_orbits_eq_one`: the cover and the separation as `Nat.card` of the
  orbit space `MulAction.orbitRel.Quotient`.

This is Eichler's count of optimal embeddings at the ramified prime `2` of the Hurwitz order
(Eichler 1955; Vignéras 1980, Ch. III §5): `1 − (D/2)` orbits, that is two when `2` is inert
and one when `2` ramifies. It is proved here globally from class number one, the index formula,
and computations modulo `L` and modulo `π𝒪`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Quaternion Submodule
open scoped nonZeroDivisors

namespace TauTrack.HurwitzQuaternions.HurwitzOrbits

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.HurwitzQuaternions.QuaternionOrders
  TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic TauTrack.HurwitzQuaternions.HurwitzClassOne

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-! ## The determinant of right multiplication -/

/-- **`det(x ↦ xy) = nrd(y)²`.** -/
theorem det_mulRight {c₁ c₃ : ℚ} (y : ℍ[ℚ, c₁, 0, c₃]) :
    LinearMap.det (LinearMap.mulRight ℚ y) = nrd y ^ 2 := by
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₃)]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, LinearMap.toMatrix_apply, Matrix.submatrix,
    QuaternionAlgebra.basisOneIJK, nrd]
  have h1 : (Fin.succAbove 1 2 : Fin 4) = 3 := by decide
  have h2 : (Fin.succAbove 2 2 : Fin 4) = 3 := by decide
  have h3 : (Fin.succAbove 3 2 : Fin 4) = 2 := by decide
  simp only [h1, h2, h3, Pi.single_eq_same]
  ring

/-- The inverse of a unit is `nrd(u)⁻¹·ū`. -/
theorem coe_inv_eq {c₁ c₃ : ℚ} (u : ℍ[ℚ, c₁, 0, c₃]ˣ) :
    ((u⁻¹ : ℍ[ℚ, c₁, 0, c₃]ˣ) : ℍ[ℚ, c₁, 0, c₃]) = (nrd (u : ℍ[ℚ, c₁, 0, c₃]))⁻¹ • star ↑u := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hn := nrd_ne_zero_of_unit u
  rw [mul_smul_comm, mul_star_eq_nrd]
  ext <;> simp [hn]

/-! ## Coordinates on `𝒪` -/

theorem star_ofCoord (c : Fin 4 → ℤ) :
    star (ofCoord hurB c) = ofCoord hurB ![c 0 + c 3, -c 1, -c 2, -c 3] := by
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp <;> ring

/-- `𝒪` is closed under quaternion conjugation. -/
theorem star_mem {x : 𝐇} (hx : x ∈ hurwitz) : star x ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨_, (star_ofCoord c).symm⟩

/-- A unit of `𝒪` of norm one has its inverse in `𝒪`. -/
theorem inv_mem_of_nrd_eq_one {u : 𝐇ˣ} (hu : (u : 𝐇) ∈ hurwitz) (h1 : nrd (u : 𝐇) = 1) :
    ((u⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz := by
  rw [coe_inv_eq, h1, inv_one, one_smul]
  exact star_mem hu

/-- `π = 1 + i`. -/
def piH : 𝐇 := ⟨1, 1, 0, 0⟩

theorem piH_mem : piH ∈ hurwitz := by
  simpa [piH] using mem_hurwitz_of_int 1 1 0 0

theorem nrd_piH : nrd piH = 2 := by norm_num [nrd, piH]

/-- `π` as a unit of `ℍ`. -/
noncomputable def piU : 𝐇ˣ := mkUnit piH (by rw [nrd_piH]; norm_num)

@[simp] theorem coe_piU : (piU : 𝐇) = piH := rfl

theorem coe_piU_inv : ((piU⁻¹ : 𝐇ˣ) : 𝐇) = ⟨1 / 2, -1 / 2, 0, 0⟩ := by
  rw [coe_inv_eq, coe_piU, nrd_piH]
  ext <;> norm_num [piH]

theorem piU_inv_mul_ofCoord_mul (c : Fin 4 → ℤ) :
    ((piU⁻¹ : 𝐇ˣ) : 𝐇) * ofCoord hurB c * piH =
      ofCoord hurB ![c 0 + c 2 + c 3, c 1 + c 2 + c 3, c 2 + c 3, -2 * c 2 - c 3] := by
  rw [coe_piU_inv, ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH] <;> ring

theorem piH_mul_ofCoord_mul_inv (c : Fin 4 → ℤ) :
    piH * ofCoord hurB c * ((piU⁻¹ : 𝐇ˣ) : 𝐇) =
      ofCoord hurB ![c 0 - c 2, c 1 - c 2, -c 2 - c 3, 2 * c 2 + c 3] := by
  rw [coe_piU_inv, ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH] <;> ring

/-- **`π` normalises `𝒪`**: `x ∈ 𝒪 ↔ π⁻¹xπ ∈ 𝒪`. -/
theorem mem_hurwitz_iff_conj_piU (x : 𝐇) :
    x ∈ hurwitz ↔ ((piU⁻¹ : 𝐇ˣ) : 𝐇) * x * piH ∈ hurwitz := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (piU_inv_mul_ofCoord_mul c).symm⟩
  · rintro ⟨c, hc⟩
    have hx : x = piH * ofCoord hurB c * ((piU⁻¹ : 𝐇ˣ) : 𝐇) := by
      rw [hc, ← coe_piU]
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [hx, piH_mul_ofCoord_mul_inv]
    exact ⟨_, rfl⟩

/-- The norm on coordinates. -/
theorem nrd_ofCoord (c : Fin 4 → ℤ) :
    nrd (ofCoord hurB c) = ((c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 +
      c 3 ^ 2 : ℤ) : ℚ) := by
  rw [ofCoord_hurB, nrd]
  push_cast
  ring

theorem parity_of_even (a b c d : ZMod 2)
    (h : a ^ 2 + a * d + b ^ 2 + b * d + c ^ 2 + c * d + d ^ 2 = 0) : d = 0 ∧ a + b + c = 0 := by
  revert a b c d
  decide

/-- **`π𝒪`**, the two-sided ideal of `𝒪` above `2`. -/
def piO : Submodule ℤ 𝐇 := (om hurwitz).map (LinearMap.mulLeft ℤ piH)

theorem mem_piO {x : 𝐇} : x ∈ piO ↔ ∃ u ∈ hurwitz, piH * u = x := by
  simp [piO]

/-- The coordinate criterion: `c₃` and `c₀ + c₁ + c₂` even. -/
theorem mem_piO_of_coord {c : Fin 4 → ℤ} (h3 : (2 : ℤ) ∣ c 3) (h012 : (2 : ℤ) ∣ c 0 + c 1 + c 2) :
    ofCoord hurB c ∈ piO := by
  obtain ⟨k, hk⟩ := h3
  obtain ⟨l, hl⟩ := h012
  refine mem_piO.mpr ⟨ofCoord hurB ![l + k, l - c 0, c 2 + k, -c 2], ⟨_, rfl⟩, ?_⟩
  have hk' : (c 3 : ℚ) = 2 * k := by exact_mod_cast hk
  have hl' : (c 0 : ℚ) = 2 * l - c 1 - c 2 := by
    have : c 0 = 2 * l - c 1 - c 2 := by omega
    exact_mod_cast this
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [piH, hk', hl'] <;> ring

/-- **An element of `𝒪` of even norm lies in `π𝒪`.** -/
theorem mem_piO_of_nrd {x : 𝐇} (hx : x ∈ hurwitz) {n : ℤ} (hn : nrd x = 2 * n) : x ∈ piO := by
  obtain ⟨c, rfl⟩ := hx
  rw [nrd_ofCoord] at hn
  have hn' : c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 + c 3 ^ 2 = 2 * n := by
    exact_mod_cast hn
  have h2 := congrArg (fun t : ℤ => (t : ZMod 2)) hn'
  push_cast at h2
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h2
  obtain ⟨hd, habc⟩ := parity_of_even _ _ _ _ h2
  exact mem_piO_of_coord ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hd)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact habc))

/-- **An element of even norm is `π·u` with `u ∈ 𝒪`.** -/
theorem exists_piH_mul {x : 𝐇} (hx : x ∈ hurwitz) {n : ℤ} (hn : nrd x = 2 * n) :
    ∃ u ∈ hurwitz, x = piH * u := by
  obtain ⟨u, hu, h⟩ := mem_piO.mp (mem_piO_of_nrd hx hn)
  exact ⟨u, hu, h.symm⟩

theorem mem_hurwitz_of_mem_piO {x : 𝐇} (hx : x ∈ piO) : x ∈ hurwitz := by
  obtain ⟨u, hu, rfl⟩ := mem_piO.mp hx
  exact hurwitz.mul_mem piH_mem hu

theorem nrd_of_mem_piO {x : 𝐇} (hx : x ∈ piO) : ∃ k : ℕ, nrd x = 2 * k := by
  obtain ⟨u, hu, rfl⟩ := mem_piO.mp hx
  obtain ⟨k, hk⟩ := exists_nrd_eq_nat hu
  exact ⟨k, by rw [nrd_mul, nrd_piH, hk]⟩

theorem one_not_mem_piO : (1 : 𝐇) ∉ piO := by
  intro h
  obtain ⟨k, hk⟩ := nrd_of_mem_piO h
  rw [nrd_one] at hk
  have : (1 : ℕ) = 2 * k := by exact_mod_cast hk
  omega

theorem mul_mem_piO_right {x o : 𝐇} (hx : x ∈ piO) (ho : o ∈ hurwitz) : x * o ∈ piO := by
  obtain ⟨u, hu, rfl⟩ := mem_piO.mp hx
  exact mem_piO.mpr ⟨u * o, hurwitz.mul_mem hu ho, (mul_assoc _ _ _).symm⟩

/-- `π𝒪` is a left ideal, since `π` normalises `𝒪`. -/
theorem mul_mem_piO_left {o x : 𝐇} (ho : o ∈ hurwitz) (hx : x ∈ piO) : o * x ∈ piO := by
  obtain ⟨u, hu, rfl⟩ := mem_piO.mp hx
  refine mem_piO.mpr ⟨((piU⁻¹ : 𝐇ˣ) : 𝐇) * o * piH * u,
    hurwitz.mul_mem ((mem_hurwitz_iff_conj_piU o).mp ho) hu, ?_⟩
  rw [← coe_piU]
  simp only [← mul_assoc, Units.mul_inv, one_mul]

/-- `π𝒪 = 𝒪π`. -/
theorem mem_om_mul_span_piH {x : 𝐇} (hx : x ∈ piO) : x ∈ om hurwitz * span ℤ {piH} := by
  obtain ⟨u, hu, rfl⟩ := mem_piO.mp hx
  refine mem_om_mul_span.mpr ⟨piH * u * ((piU⁻¹ : 𝐇ˣ) : 𝐇), ?_, ?_⟩
  · rw [mem_hurwitz_iff_conj_piU, ← coe_piU]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    exact hu
  · rw [← coe_piU, mul_assoc, Units.inv_mul, mul_one]

theorem ofCoord_sub (x y : Fin 4 → ℤ) : ofCoord hurB (x - y) = ofCoord hurB x - ofCoord hurB y := by
  rw [sub_eq_add_neg, ofCoord_add, ofCoord_neg, ← sub_eq_add_neg]

/-- **Commutators of `𝒪` lie in `π𝒪`**: `𝒪/π𝒪 = 𝔽₄` is commutative. -/
theorem comm_mem_piO {y z : 𝐇} (hy : y ∈ hurwitz) (hz : z ∈ hurwitz) : y * z - z * y ∈ piO := by
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  rw [ofCoord_hurB_mul, ofCoord_hurB_mul, ← ofCoord_sub]
  apply mem_piO_of_coord
  · exact ⟨2 * a 1 * b 2 + a 1 * b 3 - 2 * a 2 * b 1 - a 2 * b 3 - a 3 * b 1 + a 3 * b 2,
      by simp [hurMul]; ring⟩
  · exact ⟨-3 * a 1 * b 2 - 2 * a 1 * b 3 + 3 * a 2 * b 1 + 2 * a 2 * b 3 + 2 * a 3 * b 1 -
      2 * a 3 * b 2, by simp [hurMul]; ring⟩

/-- `π𝒪` is prime: `e ∉ π𝒪` and `ed ∈ π𝒪` give `d ∈ π𝒪`. -/
theorem mem_piO_of_mul {e d : 𝐇} (he : e ∈ hurwitz) (he' : e ∉ piO) (hd : d ∈ hurwitz)
    (hed : e * d ∈ piO) : d ∈ piO := by
  obtain ⟨a, ha⟩ := exists_nrd_eq_nat he
  obtain ⟨b, hb⟩ := exists_nrd_eq_nat hd
  obtain ⟨k, hk⟩ := nrd_of_mem_piO hed
  rw [nrd_mul, ha, hb] at hk
  have hk' : a * b = 2 * k := by exact_mod_cast hk
  have ha' : ¬ 2 ∣ a := by
    rintro ⟨j, rfl⟩
    exact he' (mem_piO_of_nrd he (n := j) (by rw [ha]; push_cast; ring))
  obtain ⟨j, rfl⟩ := ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨k, hk'⟩).resolve_left ha'
  exact mem_piO_of_nrd hd (n := j) (by rw [hb]; push_cast; ring)

/-- Conjugation by a unit of `𝒪` is trivial modulo `π𝒪`. -/
theorem conj_sub_mem_piO {u : 𝐇ˣ} (hu : u ∈ hurwitz.toSubmonoid.units) {y : 𝐇}
    (hy : y ∈ hurwitz) : (u : 𝐇) * y * ↑u⁻¹ - y ∈ piO := by
  rw [Submonoid.mem_units_iff] at hu
  have e : (u : 𝐇) * y * ↑u⁻¹ - y = ((u : 𝐇) * y - y * u) * ↑u⁻¹ := by
    rw [sub_mul, mul_assoc y, Units.mul_inv, mul_one]
  rw [e]
  exact mul_mem_piO_right (comm_mem_piO hu.1 hy) hu.2

/-- `x − π⁻¹xπ` in coordinates. -/
theorem sub_conj_piU (c : Fin 4 → ℤ) :
    ofCoord hurB c - ((piU⁻¹ : 𝐇ˣ) : 𝐇) * ofCoord hurB c * piH =
      ofCoord hurB ![-c 2 - c 3, -c 2 - c 3, -c 3, 2 * c 2 + 2 * c 3] := by
  rw [piU_inv_mul_ofCoord_mul, ← ofCoord_sub]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

/-- **`x − π⁻¹xπ ∉ π𝒪` when `tr x` is odd.** -/
theorem sub_conj_not_mem_piO {q : 𝐇} (hq : q ∈ hurwitz) {t : ℤ} (ht : Odd t)
    (hre : 2 * q.re = t) : q - ((piU⁻¹ : 𝐇ˣ) : 𝐇) * q * piH ∉ piO := by
  obtain ⟨c, rfl⟩ := hq
  rw [sub_conj_piU]
  intro h
  obtain ⟨k, hk⟩ := nrd_of_mem_piO h
  have h2 := twice_re c
  rw [hre] at h2
  have ht' : t = 2 * c 0 + c 3 := by exact_mod_cast h2
  have hk' : (2 * (c 2 + c 3) ^ 2 + c 3 ^ 2 - 2 * c 3 * (c 2 + c 3) : ℤ) = 2 * k := by
    have e : nrd (ofCoord hurB ![-c 2 - c 3, -c 2 - c 3, -c 3, 2 * c 2 + 2 * c 3]) =
        ((2 * (c 2 + c 3) ^ 2 + c 3 ^ 2 - 2 * c 3 * (c 2 + c 3) : ℤ) : ℚ) := by
      rw [ofCoord_hurB, nrd]
      simp
      ring
    rw [e] at hk
    exact_mod_cast hk
  have hc3 : Odd (c 3) := by
    rw [show c 3 = t - 2 * c 0 by omega]
    exact ht.sub_even (even_two_mul _)
  exact Int.not_even_iff_odd.mpr (hc3.pow : Odd (c 3 ^ 2))
    ⟨k - ((c 2 + c 3) ^ 2 - c 3 * (c 2 + c 3)), by linear_combination hk'⟩

/-! ## The index `[𝒪 : 𝒪y] = nrd(y)²` -/

/-- Coordinates in the basis `1, i, j, ζ`, as a `ℚ`-linear equivalence `ℚ⁴ ≃ ℍ`. -/
def hurEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] 𝐇 where
  toFun v := ⟨v 0 + v 3 / 2, v 1 + v 3 / 2, v 2 + v 3 / 2, v 3 / 2⟩
  invFun q := ![q.re - q.imK, q.imI - q.imK, q.imJ - q.imK, 2 * q.imK]
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp
    ring
  right_inv q := by ext <;> simp

/-- The `ℚ`-basis `1, i, j, ζ` of `ℍ`. -/
noncomputable def hurBasis : Module.Basis (Fin 4) ℚ 𝐇 := (Pi.basisFun ℚ (Fin 4)).map hurEquiv

theorem hurBasis_apply (i : Fin 4) : hurBasis i = hurB i := by
  fin_cases i <;> ext <;> simp [hurBasis, hurEquiv, hurB]

theorem ofCoord_eq_sum (c : Fin 4 → ℤ) : ofCoord hurB c = ∑ i, c i • hurB i := by
  simp only [ofCoord, Int.cast_smul_eq_zsmul]

theorem hurB_mem (i : Fin 4) : hurB i ∈ hurwitz := by
  refine ⟨Pi.single i 1, ?_⟩
  rw [ofCoord_eq_sum, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (by simp)]
  simp

/-- `𝒪y` as the additive span of `ζ_i·y`, for any basis `b` with `b i = ζ_i·y`. -/
theorem toAddSubgroup_om_mul_span (y : 𝐇) (b : Module.Basis (Fin 4) ℚ 𝐇)
    (hb : ∀ i, b i = hurB i * y) :
    (om hurwitz * span ℤ {y}).toAddSubgroup = AddSubgroup.closure (Set.range b) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_toAddSubgroup, mem_om_mul_span] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := mem_hurwitz.mp ho
    rw [ofCoord_eq_sum, Finset.sum_mul]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc, ← hb]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  · refine (AddSubgroup.closure_le _).mpr (Set.range_subset_iff.mpr fun i => ?_)
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, mem_om_mul_span, hb]
    exact ⟨hurB i, hurB_mem i, rfl⟩

theorem toAddSubgroup_om :
    (om hurwitz).toAddSubgroup = AddSubgroup.closure (Set.range hurBasis) := by
  rw [← toAddSubgroup_om_mul_span 1 hurBasis (fun i => by rw [mul_one, hurBasis_apply]),
    ← Submodule.one_eq_span, mul_one]

/-- Right multiplication by a unit, as a `ℚ`-linear equivalence. -/
noncomputable def mulRightEquiv (u : 𝐇ˣ) : 𝐇 ≃ₗ[ℚ] 𝐇 :=
  LinearEquiv.ofLinearMap (f := LinearMap.mulRight ℚ (u : 𝐇))
    (g := LinearMap.mulRight ℚ ((u⁻¹ : 𝐇ˣ) : 𝐇)) (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

theorem om_mul_span_le {y : 𝐇} (hy : y ∈ hurwitz) :
    (om hurwitz * span ℤ {y}).toAddSubgroup ≤ (om hurwitz).toAddSubgroup := by
  intro x hx
  rw [Submodule.mem_toAddSubgroup, mem_om_mul_span] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  exact hurwitz.mul_mem ho hy

/-- **`[𝒪 : 𝒪y] = nrd(y)²`** for a unit `y` of `ℍ` lying in `𝒪`. -/
theorem relIndex_om_mul_span (u : 𝐇ˣ) (hu : (u : 𝐇) ∈ hurwitz) :
    ((om hurwitz * span ℤ {(u : 𝐇)}).toAddSubgroup.relIndex (om hurwitz).toAddSubgroup : ℚ) =
      nrd (u : 𝐇) ^ 2 := by
  rw [AddSubgroup.relIndex_eq_abs_det _ _ (om_mul_span_le hu) (hurBasis.map (mulRightEquiv u))
    hurBasis (toAddSubgroup_om_mul_span _ _ fun i => by
      rw [Module.Basis.map_apply, hurBasis_apply]; rfl) toAddSubgroup_om]
  rw [Module.Basis.coe_map]
  change |hurBasis.det ((mulRightEquiv u : 𝐇 →ₗ[ℚ] 𝐇) ∘ hurBasis)| = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  change |LinearMap.det (LinearMap.mulRight ℚ (u : 𝐇))| = _
  rw [det_mulRight, abs_of_nonneg (sq_nonneg _)]

/-! ## Small facts about `ℍ` -/

theorem nrd_star (q : 𝐇) : nrd (star q) = nrd q := by simp [nrd]

theorem nrd_natCast (m : ℕ) : nrd (m : 𝐇) = (m : ℚ) ^ 2 := by simp [nrd]

theorem natCast_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : 𝐇) ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_natCast, QuaternionAlgebra.re_zero, Nat.cast_eq_zero] at this
  exact hm this

/-- Clearing denominators: some `N > 0` has `N·q ∈ 𝒪`. -/
theorem exists_nat_mul_mem (q : 𝐇) : ∃ N : ℕ, 0 < N ∧ (N : 𝐇) * q ∈ hurwitz := by
  have key : ∀ (t : ℚ) (M : ℕ), t.den ∣ M → ∃ z : ℤ, (M : ℚ) * t = z := by
    rintro t M ⟨k, rfl⟩
    refine ⟨k * t.num, ?_⟩
    push_cast
    rw [mul_comm (t.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  set N := q.re.den * q.imI.den * q.imJ.den * q.imK.den
  obtain ⟨a, ha⟩ := key q.re N ⟨q.imI.den * q.imJ.den * q.imK.den, by ring⟩
  obtain ⟨b, hb⟩ := key q.imI N ⟨q.re.den * q.imJ.den * q.imK.den, by ring⟩
  obtain ⟨c, hc⟩ := key q.imJ N ⟨q.re.den * q.imI.den * q.imK.den, by ring⟩
  obtain ⟨d, hd⟩ := key q.imK N ⟨q.re.den * q.imI.den * q.imJ.den, by ring⟩
  refine ⟨N, by positivity, ?_⟩
  have hq : (N : 𝐇) * q = ⟨a, b, c, d⟩ := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    ext <;> simp [ha, hb, hc, hd]
  rw [hq]
  exact mem_hurwitz_of_int a b c d

/-- A nonzero natural number, as a unit of `ℍ`. -/
noncomputable def natUnit {N : ℕ} (hN : N ≠ 0) : 𝐇ˣ :=
  mkUnit (N : 𝐇) (by rw [nrd_natCast]; positivity)

theorem conj_natUnit {K : Type*} [Ring K] {N : ℕ} (hN : N ≠ 0) (φ : K →+* 𝐇) :
    conj (natUnit hN) φ = φ := by
  refine RingHom.ext fun x => ?_
  rw [conj_apply, show ((natUnit hN : 𝐇ˣ) : 𝐇) = N from rfl, (Nat.cast_commute N (φ x)).eq,
    mul_assoc, show (N : 𝐇) = ((natUnit hN : 𝐇ˣ) : 𝐇) from rfl, Units.mul_inv, mul_one]

/-- `i`, a unit of `𝒪`. -/
noncomputable def iU : 𝐇ˣ := mkUnit ⟨0, 1, 0, 0⟩ (by norm_num [nrd])

theorem iU_mem_units : iU ∈ hurwitz.toSubmonoid.units := by
  refine (Submonoid.mem_units_iff _ _).mpr ⟨?_, ?_⟩
  · show (⟨0, 1, 0, 0⟩ : 𝐇) ∈ hurwitz
    simpa using mem_hurwitz_of_int 0 1 0 0
  · rw [coe_inv_eq]
    show (nrd (⟨0, 1, 0, 0⟩ : 𝐇))⁻¹ • star (⟨0, 1, 0, 0⟩ : 𝐇) ∈ hurwitz
    have : (nrd (⟨0, 1, 0, 0⟩ : 𝐇))⁻¹ • star (⟨0, 1, 0, 0⟩ : 𝐇) = ⟨(0 : ℤ), (-1 : ℤ), (0 : ℤ),
        (0 : ℤ)⟩ := by ext <;> norm_num [nrd]
    rw [this]
    exact mem_hurwitz_of_int 0 (-1) 0 0

/-- `π = 2i·π⁻¹`, i.e. `π² = 2i`. -/
theorem piU_eq : piU = iU * natUnit (N := 2) two_ne_zero * piU⁻¹ := by
  refine Units.ext ?_
  simp only [Units.val_mul, coe_piU_inv]
  show piH = (⟨0, 1, 0, 0⟩ : 𝐇) * ((2 : ℕ) : 𝐇) * ⟨1 / 2, -1 / 2, 0, 0⟩
  ext <;> norm_num [piH, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]

/-! ## The char-2 bound -/

/-- **The char-2 lemma, generic.** If `ij = −ji` in a ring `A`, every ring map `f` from `A` to a
commutative ring has `2·f((ij)²) = 0`: `f(ij) = f(j)f(i) = −f(ij)`. -/
theorem two_mul_map_mul_self_eq_zero {A C : Type*} [Ring A] [CommRing C] (f : A →+* C) {i j : A}
    (h : i * j = -(j * i)) : 2 * f (i * j * (i * j)) = 0 := by
  have h1 : f i * f j = -(f i * f j) := by
    have := congrArg f h
    rw [map_mul, map_neg, map_mul, mul_comm (f j)] at this
    exact this
  have h2 : 2 * (f i * f j) = 0 := by linear_combination h1
  rw [map_mul, map_mul]
  linear_combination (f i * f j) * h2

/-- **The char-2 lemma for the Hurwitz order**: a ring map from `𝒪` to a commutative ring kills
`2`, since `(ij)² = k² = −1`. -/
theorem two_eq_zero_of_ringHom {C : Type*} [CommRing C] (f : hurwitz →+* C) : (2 : C) = 0 := by
  let i : hurwitz := ⟨⟨0, 1, 0, 0⟩, by simpa using mem_hurwitz_of_int 0 1 0 0⟩
  let j : hurwitz := ⟨⟨0, 0, 1, 0⟩, by simpa using mem_hurwitz_of_int 0 0 1 0⟩
  have hij : i * j = -(j * i) := by
    apply Subtype.ext
    ext <;> simp [i, j]
  have hsq : i * j * (i * j) = -1 := by
    apply Subtype.ext
    ext <;> simp [i, j]
  have h := two_mul_map_mul_self_eq_zero f hij
  rw [hsq, map_neg, map_one] at h
  linear_combination -h

section RankTwoDef

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

variable (R K) in
/-- `R ⊆ K` as an additive subgroup. -/
def rSub : AddSubgroup K := ((1 : FractionalIdeal R⁰ K) : Submodule R K).toAddSubgroup

theorem mem_rSub {x : K} : x ∈ rSub R K ↔ x ∈ (1 : FractionalIdeal R⁰ K) := Iff.rfl

variable (R K) in
/-- **`[R : mR] = m²`** for every `m > 0`: `R` is a lattice of rank two. -/
def RankTwo : Prop :=
  ∀ m : ℕ, 0 < m → ((rSub R K).map (AddMonoidHom.mulLeft (m : K))).relIndex (rSub R K) = m ^ 2

theorem one_mul_mem {a b : K} (ha : a ∈ (1 : FractionalIdeal R⁰ K))
    (hb : b ∈ (1 : FractionalIdeal R⁰ K)) : a * b ∈ (1 : FractionalIdeal R⁰ K) := by
  obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp ha
  obtain ⟨b', rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hb
  exact (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a' * b', map_mul _ _ _⟩

end RankTwoDef

section PiConj

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **`π⁻¹φπ`**, optimal since `π` normalises `𝒪`. -/
noncomputable def piConj (φ : Emb R K hurwitz) : Emb R K hurwitz :=
  ⟨conj piU⁻¹ φ.1, fun x => by
    rw [conj_apply, inv_inv, coe_piU, ← mem_hurwitz_iff_conj_piU]
    exact φ.2 x⟩

theorem piConj_val (φ : Emb R K hurwitz) : (piConj φ).1 = conj piU⁻¹ φ.1 := rfl

end PiConj

section Orbits

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **The char-2 bound.** Let `γ` come from the reduction (`exists_reduce`): `γ⁻¹ ∈ 𝒪`,
`𝒪γ ∩ φ(K) = φ(R)`, `𝒪γ·φ(R) ⊆ 𝒪γ`. Then `m = nrd(γ⁻¹)` is `1` or `2`. With `L = 𝒪γ̄⁻¹ = m·𝒪γ`,
`[𝒪 : L] = m² = [R : mR]` forces `𝒪 = φ(R) + L`; reducing `i`, `j`, `ij` modulo `L` gives
`2 ∈ L`, so `2/m ∈ R ⊆ 𝒪` and `m² ∣ 4`. -/
theorem nrd_inv_eq_one_or_two (hR : RankTwo R K) {φ : K →+* 𝐇}
    (hφ : IsOptimal R hurwitz φ) (γ : 𝐇ˣ) (hγ1 : ((γ⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz)
    (hγ2 : ∀ y : K, φ y ∈ om hurwitz * span ℤ {(γ : 𝐇)} ↔ y ∈ (1 : FractionalIdeal R⁰ K))
    (hγ3 : om hurwitz * span ℤ {(γ : 𝐇)} * imI φ (1 : FractionalIdeal R⁰ K) =
      om hurwitz * span ℤ {(γ : 𝐇)}) :
    nrd ((γ⁻¹ : 𝐇ˣ) : 𝐇) = 1 ∨ nrd ((γ⁻¹ : 𝐇ˣ) : 𝐇) = 2 := by
  set δ : 𝐇 := ((γ⁻¹ : 𝐇ˣ) : 𝐇) with hδ
  obtain ⟨m, hm⟩ := exists_nrd_eq_nat hγ1
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact nrd_ne_zero_of_unit γ⁻¹ (by rw [← hδ, hm]; simp)
  have hmK : (m : K) ≠ 0 := by
    intro h
    have := congrArg φ h
    rw [map_natCast, map_zero] at this
    exact natCast_ne_zero hm0 this
  have hφm : φ (m : K) = (m : 𝐇) := map_natCast φ m
  set ℓ : 𝐇 := star δ with hℓdef
  have hℓ : ℓ = (m : 𝐇) * γ := by
    have h1 : δ * (γ : 𝐇) = 1 := Units.inv_mul γ
    calc ℓ = star δ * δ * γ := by rw [mul_assoc, h1, mul_one]
      _ = (m : 𝐇) * γ := by rw [star_mul_eq_nrd, hm, QuaternionAlgebra.coe_natCast]
  have hℓmem : ℓ ∈ hurwitz := star_mem hγ1
  have hnℓ : nrd ℓ ≠ 0 := by rw [hℓdef, nrd_star, hm]; exact_mod_cast hm0
  set L := om hurwitz * span ℤ {ℓ} with hL
  -- `L ∩ φ(K) = m·φ(R)`
  have hcapL : ∀ y : K, φ y ∈ L ↔ ∃ r ∈ (1 : FractionalIdeal R⁰ K), y = m * r := by
    intro y
    constructor
    · intro hy
      obtain ⟨o, ho, hoy⟩ := mem_om_mul_span.mp hy
      refine ⟨y * (m : K)⁻¹, (hγ2 _).mp (mem_om_mul_span.mpr ⟨o, ho, ?_⟩), ?_⟩
      · rw [map_mul, ← hoy, hℓ, (Nat.cast_commute m (γ : 𝐇)).eq, mul_assoc, mul_assoc,
          ← hφm, ← map_mul, mul_inv_cancel₀ hmK, map_one, mul_one]
      · rw [mul_comm, mul_assoc, inv_mul_cancel₀ hmK, mul_one]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨o, ho, hor⟩ := mem_om_mul_span.mp ((hγ2 r).mpr hr)
      refine mem_om_mul_span.mpr ⟨o, ho, ?_⟩
      rw [map_mul, hφm, ← hor, hℓ, ← mul_assoc, ← mul_assoc, (Nat.cast_commute m o).eq]
  -- `L` is a left `𝒪`-module and a right `φ(R)`-module
  have hLl : ∀ o ∈ hurwitz, ∀ x ∈ L, o * x ∈ L := by
    intro o ho x hx
    obtain ⟨o₁, ho₁, rfl⟩ := mem_om_mul_span.mp hx
    exact mem_om_mul_span.mpr ⟨o * o₁, hurwitz.mul_mem ho ho₁, (mul_assoc _ _ _)⟩
  have hLr : ∀ x ∈ L, ∀ r ∈ (1 : FractionalIdeal R⁰ K), x * φ r ∈ L := by
    intro x hx r hr
    obtain ⟨o, ho, rfl⟩ := mem_om_mul_span.mp hx
    have h := Submodule.mul_mem_mul
      (mem_om_mul_span.mpr ⟨o, ho, rfl⟩ : o * (γ : 𝐇) ∈ om hurwitz * span ℤ {(γ : 𝐇)})
      (apply_mem_imI φ hr)
    rw [hγ3] at h
    obtain ⟨o', ho', ho'γ⟩ := mem_om_mul_span.mp h
    refine mem_om_mul_span.mpr ⟨o', ho', ?_⟩
    have e1 : o' * ℓ = (m : 𝐇) * (o' * γ) := by
      rw [hℓ]
      simp only [← mul_assoc]
      rw [(Nat.cast_commute m o').eq]
    have e2 : o * ℓ * φ r = (m : 𝐇) * (o * γ * φ r) := by
      rw [hℓ]
      simp only [← mul_assoc]
      rw [(Nat.cast_commute m o).eq]
    rw [e1, e2, ho'γ]
  -- the indices
  set O := (om hurwitz).toAddSubgroup with hO
  set Lg := L.toAddSubgroup with hLg
  set P := (rSub R K).map φ.toAddMonoidHom with hP
  have hPO : P ≤ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hφ x).mpr hx
  have hLO : Lg ≤ O := om_mul_span_le hℓmem
  have hidx1 : Lg.relIndex O = m ^ 2 := by
    have h := relIndex_om_mul_span (mkUnit ℓ hnℓ) hℓmem
    rw [coe_mkUnit, hℓdef, nrd_star, hm] at h
    exact_mod_cast h
  have hcapP : P ⊓ Lg = ((rSub R K).map (AddMonoidHom.mulLeft (m : K))).map φ.toAddMonoidHom := by
    ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      obtain ⟨r, hr, rfl⟩ := (hcapL a).mp hx
      exact ⟨m * r, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨⟨m * r, ?_, rfl⟩, (hcapL _).mpr ⟨r, hr, rfl⟩⟩
      rw [← nsmul_eq_mul]
      exact AddSubgroup.nsmul_mem _ hr m
  have hidx2 : Lg.relIndex (P ⊔ Lg) = m ^ 2 := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_left, hcapP,
      AddSubgroup.relIndex_map_map_of_injective _ _ φ.injective]
    exact hR m (Nat.pos_of_ne_zero hm0)
  have hmul := AddSubgroup.relIndex_mul_relIndex Lg (P ⊔ Lg) O le_sup_right (sup_le hPO hLO)
  rw [hidx2, hidx1] at hmul
  have hA : (P ⊔ Lg).relIndex O = 1 :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans (mul_one _).symm)
  have hOA : O ≤ P ⊔ Lg := AddSubgroup.relIndex_eq_one.mp hA
  -- reduction modulo `L`
  have cong : ∀ x ∈ hurwitz, ∃ a ∈ (1 : FractionalIdeal R⁰ K), x - φ a ∈ L := by
    intro x hx
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, hxz⟩ := AddSubgroup.mem_sup.mp (hOA hx)
    refine ⟨a, ha, ?_⟩
    rw [← hxz, show φ.toAddMonoidHom a = φ a from rfl, add_sub_cancel_left]
    exact hz
  have congMul : ∀ x y : 𝐇, ∀ a b : K, x ∈ hurwitz → b ∈ (1 : FractionalIdeal R⁰ K) →
      x - φ a ∈ L → y - φ b ∈ L → x * y - φ (a * b) ∈ L := by
    intro x y a b hx hb hxa hyb
    have e : x * y - φ (a * b) = x * (y - φ b) + (x - φ a) * φ b := by
      rw [map_mul]
      noncomm_ring
    rw [e]
    exact L.add_mem (hLl x hx _ hyb) (hLr _ hxa b hb)
  set qi : 𝐇 := ⟨0, 1, 0, 0⟩
  set qj : 𝐇 := ⟨0, 0, 1, 0⟩
  have hqi : qi ∈ hurwitz := by simpa using mem_hurwitz_of_int 0 1 0 0
  have hqj : qj ∈ hurwitz := by simpa using mem_hurwitz_of_int 0 0 1 0
  obtain ⟨a, ha, hia⟩ := cong qi hqi
  obtain ⟨b, hb, hjb⟩ := cong qj hqj
  have h1 := congMul qi qj a b hqi hb hia hjb
  have h2 := congMul qj qi b a hqj ha hjb hia
  have hab : a * b ∈ (1 : FractionalIdeal R⁰ K) := one_mul_mem ha hb
  have h3 := congMul _ _ _ _ (hurwitz.mul_mem hqi hqj) hab h1 h1
  have hji : qj * qi = -(qi * qj) := by ext <;> simp [qi, qj]
  have hsq : qi * qj * (qi * qj) = -1 := by ext <;> simp [qi, qj]
  have h2c : φ (2 * (a * b)) ∈ L := by
    have e : φ (2 * (a * b)) = -((qi * qj - φ (a * b)) + (qj * qi - φ (b * a))) := by
      rw [hji, mul_comm b a, map_mul, map_ofNat]
      noncomm_ring
    rw [e]
    exact L.neg_mem (L.add_mem h1 h2)
  have h1c : φ (1 + a * b * (a * b)) ∈ L := by
    have e : φ (1 + a * b * (a * b)) = -(qi * qj * (qi * qj) - φ (a * b * (a * b))) := by
      rw [hsq, map_add, map_one]
      noncomm_ring
    rw [e]
    exact L.neg_mem h3
  have h2L : φ 2 ∈ L := by
    have e : φ 2 = φ (1 + a * b * (a * b)) + φ (1 + a * b * (a * b)) -
        φ (2 * (a * b)) * φ (a * b) := by
      rw [← map_add, ← map_mul, ← map_sub]
      congr 1
      ring
    rw [e]
    exact L.sub_mem (L.add_mem h1c h1c) (hLr _ h2c _ hab)
  obtain ⟨r, hr, h2r⟩ := (hcapL 2).mp h2L
  obtain ⟨n, hn⟩ := exists_nrd_eq_nat ((hφ r).mpr hr)
  have h4 : ((m ^ 2 * n : ℕ) : ℚ) = 4 := by
    have e := congrArg (fun y => nrd (φ y)) h2r
    simp only [map_mul, hφm, nrd_mul, nrd_natCast, hn, map_ofNat] at e
    push_cast
    rw [← e, show (2 : 𝐇) = ((2 : ℕ) : 𝐇) by norm_num, nrd_natCast]
    norm_num
  have h4' : m ^ 2 * n = 4 := by exact_mod_cast h4
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · simp at h4'
    · omega
  have hm2 : m ≤ 2 := by nlinarith
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  interval_cases m
  · exact Or.inl (by rw [hm]; norm_num)
  · exact Or.inr (by rw [hm]; norm_num)

/-! ## Every class is `[𝔞]φ` or `[𝔞](π⁻¹φπ)` -/

/-- A unit of `ℍ` in `𝒪` of norm one is a unit of `𝒪`. -/
theorem mem_units_of_nrd_eq_one {u : 𝐇ˣ} (hu : (u : 𝐇) ∈ hurwitz) (h1 : nrd (u : 𝐇) = 1) :
    u ∈ hurwitz.toSubmonoid.units :=
  (Submonoid.mem_units_iff _ _).mpr ⟨hu, inv_mem_of_nrd_eq_one hu h1⟩

/-- **The orbit cover (B5).** If `ψ = εφε⁻¹` for some `ε ∈ ℍˣ`, then `[ψ] = 𝔞·[φ]` or
`[ψ] = 𝔞·[π⁻¹φπ]` for some invertible `𝔞`. -/
theorem orbit_cover (hR : RankTwo R K) (φ ψ : Emb R K hurwitz) (ε : 𝐇ˣ)
    (hε : ψ.1 = conj ε φ.1) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ, (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦φ⟧ ∨
      (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦piConj φ⟧ := by
  -- an intertwiner in `𝒪`
  obtain ⟨N, hN, hNε⟩ := exists_nat_mul_mem (ε : 𝐇)
  set ε' : 𝐇ˣ := natUnit hN.ne' * ε with hε'
  have hε'mem : (ε' : 𝐇) ∈ hurwitz := hNε
  have hψε' : ψ.1 = conj ε' φ.1 := by
    rw [hε', OptimalEmbeddingsPic.conj_mul, conj_natUnit, hε]
  obtain ⟨k, hk⟩ := exists_nrd_eq_nat hε'mem
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact nrd_ne_zero_of_unit ε' (by rw [hk]; simp)
  have hz0 : (k : K) ≠ 0 := by
    intro h
    have := congrArg φ.1 h
    rw [map_natCast, map_zero] at this
    exact natCast_ne_zero hk0 this
  have hz : φ.1 (k : K) ∈ om hurwitz * span ℤ {(ε' : 𝐇)} := by
    refine mem_om_mul_span.mpr ⟨star (ε' : 𝐇), star_mem hε'mem, ?_⟩
    rw [star_mul_eq_nrd, hk, map_natCast, QuaternionAlgebra.coe_natCast]
  obtain ⟨I, γ, hγ1, hγ2, hγ3, hγopt, hacts⟩ :=
    exists_reduce classNumberOne φ.2 ψ.2 ε' hε'mem hψε' hz0 hz
  have hI : I • (⟦⟨conj γ φ.1, hγopt⟩⟧ : EmbClass R K hurwitz) = ⟦ψ⟧ :=
    smul_mk_eq_of_acts (φ := ⟨conj γ φ.1, hγopt⟩) hacts
  refine ⟨I, ?_⟩
  rcases nrd_inv_eq_one_or_two hR φ.2 γ hγ1 hγ2 hγ3 with h1 | h2
  · -- `γ ∈ 𝒪ˣ`
    left
    have hγu : γ⁻¹ ∈ hurwitz.toSubmonoid.units := mem_units_of_nrd_eq_one hγ1 h1
    rw [← hI]
    congr 1
    exact (Quotient.sound (emb_equiv_iff.mpr ⟨γ, inv_mem_iff.mp hγu, rfl⟩ :
      φ ≈ ⟨conj γ φ.1, hγopt⟩)).symm
  · -- `γ⁻¹ = πu` with `u ∈ 𝒪ˣ`
    right
    obtain ⟨u, hu, hδ⟩ := exists_piH_mul hγ1 (n := 1) (by rw [h2]; norm_num)
    have hnu : nrd u = 1 := by
      have := congrArg nrd hδ
      rw [nrd_mul, nrd_piH, h2] at this
      linarith
    set uU : 𝐇ˣ := mkUnit u (by rw [hnu]; norm_num) with huU
    have huUm : uU ∈ hurwitz.toSubmonoid.units := mem_units_of_nrd_eq_one hu hnu
    have hγinv : γ⁻¹ = piU * uU := Units.ext (by rw [Units.val_mul]; exact hδ)
    have hγeq : γ = uU⁻¹ * piU⁻¹ := by rw [← mul_inv_rev, ← hγinv, inv_inv]
    rw [← hI]
    congr 1
    refine (Quotient.sound (emb_equiv_iff.mpr ⟨uU⁻¹, inv_mem huUm, ?_⟩ :
      piConj φ ≈ ⟨conj γ φ.1, hγopt⟩)).symm
    show conj γ φ.1 = conj uU⁻¹ (piConj φ).1
    rw [piConj_val, ← OptimalEmbeddingsPic.conj_mul, ← hγeq]

/-! ## Orientation at `2` -/

/-- **Trace and norm from a quadratic relation**: if `q² = tq − n` with `t² < 4n`, then
`2·re q = t` and `nrd q = n`. -/
theorem re_nrd_of_sq {q : 𝐇} {t n : ℤ} (h : q * q = (t : 𝐇) * q - (n : 𝐇))
    (hdisc : t ^ 2 < 4 * n) : 2 * q.re = t ∧ nrd q = n := by
  have hm := mul_self_eq q
  rw [h] at hm
  have e0 := congrArg QuaternionAlgebra.re hm
  have e1 := congrArg QuaternionAlgebra.imI hm
  have e2 := congrArg QuaternionAlgebra.imJ hm
  have e3 := congrArg QuaternionAlgebra.imK hm
  simp at e0 e1 e2 e3
  by_cases ht : 2 * q.re = t
  · refine ⟨ht, ?_⟩
    rw [← ht] at e0
    linarith
  · exfalso
    have h1 : q.imI = 0 := e1.resolve_left fun h => ht h.symm
    have h2 : q.imJ = 0 := e2.resolve_left fun h => ht h.symm
    have h3 : q.imK = 0 := e3.resolve_left fun h => ht h.symm
    have hn : nrd q = q.re ^ 2 := by
      unfold nrd
      rw [h1, h2, h3]
      ring
    rw [hn] at e0
    have hd : ((t : ℚ) ^ 2 - 4 * n) < 0 := by exact_mod_cast (by linarith : t ^ 2 - 4 * n < 0)
    nlinarith [sq_nonneg (2 * q.re - t)]

variable (R) in
/-- **Same orientation at `2`**: `φ ≡ ψ` on `R` modulo `π𝒪`. -/
def SameOrient (φ ψ : K →+* 𝐇) : Prop :=
  ∀ x ∈ (1 : FractionalIdeal R⁰ K), φ x - ψ x ∈ piO

/-- The orientation is invariant under `𝒪ˣ`, since `𝒪/π𝒪` is commutative. -/
theorem SameOrient.conj_right {φ ψ : K →+* 𝐇} (hψ : IsOptimal R hurwitz ψ)
    (h : SameOrient R φ ψ) {u : 𝐇ˣ} (hu : u ∈ hurwitz.toSubmonoid.units) :
    SameOrient R φ (conj u ψ) := by
  intro x hx
  have e : φ x - conj u ψ x = (φ x - ψ x) - ((u : 𝐇) * ψ x * ↑u⁻¹ - ψ x) := by
    rw [conj_apply]
    abel
  rw [e]
  exact piO.sub_mem (h x hx) (conj_sub_mem_piO hu ((hψ x).mpr hx))

/-- **`[𝔞]φ` has the orientation of `φ`.** Some `e = αφ(b)`, `b ∈ 𝔞⁻¹`, lies in `𝒪 ∖ π𝒪`, because
`𝒪αφ(𝔞⁻¹) = 𝒪 ∋ 1`. Then `ψ(x)e = eφ(x)`, so `e(φ(x) − ψ(x))` is a commutator, in `π𝒪`. -/
theorem sameOrient_of_acts {φ ψ : K →+* 𝐇} (hφ : IsOptimal R hurwitz φ)
    {I : (FractionalIdeal R⁰ K)ˣ} (h : Acts hurwitz I φ ψ) : SameOrient R φ ψ := by
  obtain ⟨α, hα, rfl⟩ := h
  have hψ := isOptimal_conj hφ I hα
  have hO : om hurwitz * span ℤ {(α : 𝐇)} * imU φ I⁻¹ = om hurwitz := by
    rw [← hα, mul_assoc, ← imU_mul, mul_inv_cancel, om_mul_imU_one hφ]
  have hex : ∃ b ∈ ((I⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K),
      (α : 𝐇) * φ b ∉ piO := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    apply one_not_mem_piO
    have hle : om hurwitz * span ℤ {(α : 𝐇)} * imU φ I⁻¹ ≤ piO := by
      refine Submodule.mul_le.mpr fun m hm n hn => ?_
      obtain ⟨o, ho, rfl⟩ := mem_om_mul_span.mp hm
      obtain ⟨b, hb, rfl⟩ := mem_imU.mp hn
      rw [mul_assoc]
      exact mul_mem_piO_left ho (hne b hb)
    have h1 : (1 : 𝐇) ∈ om hurwitz * span ℤ {(α : 𝐇)} * imU φ I⁻¹ := by
      rw [hO]
      exact one_mem_om hurwitz
    exact hle h1
  obtain ⟨b, hb, heb⟩ := hex
  have he : (α : 𝐇) * φ b ∈ hurwitz := by
    have h' : (α : 𝐇) * φ b ∈ om hurwitz * span ℤ {(α : 𝐇)} * imU φ I⁻¹ :=
      Submodule.mul_mem_mul (self_mem_om_mul_span _ _) (apply_mem_imU hb)
    rw [hO] at h'
    exact h'
  intro x hx
  have hψx : conj α φ x ∈ hurwitz := (hψ x).mpr hx
  refine mem_piO_of_mul he heb (hurwitz.sub_mem ((hφ x).mpr hx) hψx) ?_
  have hcomm : conj α φ x * ((α : 𝐇) * φ b) = ((α : 𝐇) * φ b) * φ x := by
    rw [← mul_assoc, conj_mul_self, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm x b]
  have e : ((α : 𝐇) * φ b) * (φ x - conj α φ x) =
      -(((α : 𝐇) * φ b) * conj α φ x - conj α φ x * ((α : 𝐇) * φ b)) := by
    rw [mul_sub, hcomm]
    abel
  rw [e]
  exact piO.neg_mem (comm_mem_piO he hψx)

/-- **Two orbits when `2` is inert.** If some `ω ∈ R` has `ω² = tω − n` with `t` odd and
`t² < 4n`, then `[φ]` and `[π⁻¹φπ]` lie in different `Pic`-orbits. -/
theorem smul_ne_piConj (φ : Emb R K hurwitz) {ω : K} (hω : ω ∈ (1 : FractionalIdeal R⁰ K))
    {t n : ℤ} (hω2 : ω * ω = t * ω - n) (ht : Odd t) (hdisc : t ^ 2 < 4 * n)
    (I : (FractionalIdeal R⁰ K)ˣ) : I • (⟦φ⟧ : EmbClass R K hurwitz) ≠ ⟦piConj φ⟧ := by
  intro h
  rw [smul_mk] at h
  obtain ⟨u, hu, hu'⟩ := Quotient.exact h
  have h2 := (sameOrient_of_acts φ.2 (acts_act I φ)).conj_right (act I φ).2 hu
  rw [← hu', piConj_val] at h2
  have h3 := h2 ω hω
  rw [conj_apply, inv_inv, coe_piU] at h3
  have hq : φ.1 ω * φ.1 ω = (t : 𝐇) * φ.1 ω - (n : 𝐇) := by
    rw [← map_mul, hω2, map_sub, map_mul, map_intCast, map_intCast]
  exact sub_conj_not_mem_piO ((φ.2 ω).mpr hω) ht (re_nrd_of_sq hq hdisc).1 h3

/-- **One orbit when `2` ramifies.** If some `x ∈ R` has `x² = tx − n` with `n ≡ 2 (mod 4)` and
`t² < 4n`, then `[π⁻¹φπ] = [𝔭]·[φ]` for `𝔭 = φ⁻¹(𝒪π)`: `𝒪φ(𝔭) = 𝒪α` with `nrd α ∣ 4`, `nrd α`
even and `nrd α ∣ n`, so `nrd α = 2` and `𝒪α = 𝒪π`. -/
theorem exists_smul_eq_piConj (φ : Emb R K hurwitz) {x : K}
    (hx : x ∈ (1 : FractionalIdeal R⁰ K)) {t n : ℤ} (hx2 : x * x = t * x - n) (hn : n % 4 = 2)
    (hdisc : t ^ 2 < 4 * n) : ∃ I : (FractionalIdeal R⁰ K)ˣ,
      I • (⟦φ⟧ : EmbClass R K hurwitz) = ⟦piConj φ⟧ := by
  have hq : φ.1 x * φ.1 x = (t : 𝐇) * φ.1 x - (n : 𝐇) := by
    rw [← map_mul, hx2, map_sub, map_mul, map_intCast, map_intCast]
  have hnx := (re_nrd_of_sq hq hdisc).2
  -- `𝔭 = φ⁻¹(𝒪π)`, containing `2`
  have h20 : (2 : K) ≠ 0 := by
    intro h
    have := congrArg φ.1 h
    rw [map_ofNat, map_zero] at this
    exact natCast_ne_zero (m := 2) two_ne_zero (by exact_mod_cast this)
  have h2π : φ.1 2 ∈ om hurwitz * span ℤ {piH} := by
    refine mem_om_mul_span.mpr ⟨star piH, star_mem piH_mem, ?_⟩
    rw [star_mul_eq_nrd, nrd_piH, map_ofNat]
    rfl
  set P := preIdeal φ.2 piH_mem h20 h2π with hP
  obtain ⟨α, hα⟩ := exists_gen classNumberOne φ.2 P
  -- `α ∈ 𝒪π`
  have hle : om hurwitz * imU φ.1 P ≤ om hurwitz * span ℤ {piH} := by
    refine Submodule.mul_le.mpr fun m hm v hv => ?_
    obtain ⟨y, hy, rfl⟩ := mem_imU.mp hv
    obtain ⟨o, ho, hoy⟩ := mem_om_mul_span.mp ((mem_preIdeal φ.2 piH_mem h20 h2π).mp hy)
    exact mem_om_mul_span.mpr ⟨m * o, hurwitz.mul_mem hm ho, by rw [mul_assoc, hoy]⟩
  obtain ⟨o, ho, hoα⟩ := mem_om_mul_span.mp (hle (hα ▸ self_mem_om_mul_span _ _))
  have hαmem : (α : 𝐇) ∈ hurwitz := hoα ▸ hurwitz.mul_mem ho piH_mem
  -- `2 ∈ 𝒪α` and `φ(x) ∈ 𝒪α`
  have hmemP : ∀ y ∈ (P : FractionalIdeal R⁰ K), φ.1 y ∈ om hurwitz * span ℤ {(α : 𝐇)} := by
    intro y hy
    rw [← hα]
    simpa using Submodule.mul_mem_mul (one_mem_om hurwitz) (apply_mem_imU (φ := φ.1) hy)
  obtain ⟨o₁, ho₁, ho₁α⟩ := mem_om_mul_span.mp (hmemP 2 h2π)
  have hxP : x ∈ (P : FractionalIdeal R⁰ K) := by
    refine (mem_preIdeal φ.2 piH_mem h20 h2π).mpr (mem_om_mul_span_piH ?_)
    refine mem_piO_of_nrd ((φ.2 x).mpr hx) (n := n / 2) ?_
    rw [hnx]
    have : n = 2 * (n / 2) := by omega
    exact_mod_cast this
  obtain ⟨o₂, ho₂, ho₂α⟩ := mem_om_mul_span.mp (hmemP x hxP)
  -- `nrd α = 2`
  obtain ⟨a, ha⟩ := exists_nrd_eq_nat hαmem
  obtain ⟨a₀, ha₀⟩ := exists_nrd_eq_nat ho
  obtain ⟨a₁, ha₁⟩ := exists_nrd_eq_nat ho₁
  obtain ⟨a₂, ha₂⟩ := exists_nrd_eq_nat ho₂
  have e0 : a = a₀ * 2 := by
    have := congrArg nrd hoα
    rw [nrd_mul, nrd_piH, ha, ha₀] at this
    exact_mod_cast this.symm
  have e1 : a₁ * a = 4 := by
    have := congrArg nrd ho₁α
    rw [nrd_mul, ha, ha₁, map_ofNat, show (2 : 𝐇) = ((2 : ℕ) : 𝐇) by norm_num, nrd_natCast] at this
    have h4 : ((a₁ * a : ℕ) : ℚ) = 4 := by
      push_cast
      rw [this]
      norm_num
    exact_mod_cast h4
  have e2 : (a₂ * a : ℤ) = n := by
    have := congrArg nrd ho₂α
    rw [nrd_mul, ha, ha₂, hnx] at this
    exact_mod_cast this
  have ha2 : a = 2 := by
    subst e0
    have h12 : a₁ * a₀ = 2 := by linarith
    have ha₀2 : a₀ ≤ 2 := Nat.le_of_dvd two_pos ⟨a₁, by linarith⟩
    interval_cases a₀
    · simp at h12
    · rfl
    · push_cast at e2
      omega
  -- `α = πu`, `u ∈ 𝒪ˣ`, so `𝒪α = 𝒪π`
  obtain ⟨u, hu, hαu⟩ := exists_piH_mul hαmem (n := 1) (by rw [ha, ha2]; norm_num)
  have hnu : nrd u = 1 := by
    have := congrArg nrd hαu
    rw [nrd_mul, nrd_piH, ha, ha2] at this
    push_cast at this
    linarith
  set uU : 𝐇ˣ := mkUnit u (by rw [hnu]; norm_num) with huU
  have huUm : uU ∈ hurwitz.toSubmonoid.units := mem_units_of_nrd_eq_one hu hnu
  set w : 𝐇ˣ := piU * uU⁻¹ * piU⁻¹ with hw
  have hwm : w ∈ hurwitz.toSubmonoid.units := by
    refine (Submonoid.mem_units_iff _ _).mpr ⟨?_, ?_⟩
    · show ((piU * uU⁻¹ * piU⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz
      rw [mem_hurwitz_iff_conj_piU, ← coe_piU]
      simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
      exact ((Submonoid.mem_units_iff _ _).mp huUm).2
    · show (((piU * uU⁻¹ * piU⁻¹)⁻¹ : 𝐇ˣ) : 𝐇) ∈ hurwitz
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mem_hurwitz_iff_conj_piU, ← coe_piU]
      simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
      exact hu
  have hwα : w * α = piU := by
    refine Units.ext ?_
    have hu' : ((uU⁻¹ : 𝐇ˣ) : 𝐇) * u = 1 := Units.inv_mul uU
    rw [hw, Units.val_mul, Units.val_mul, Units.val_mul, hαu, ← coe_piU]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hu', mul_one]
  have hspan : om hurwitz * imU φ.1 P = om hurwitz * span ℤ {(piU : 𝐇)} := by
    rw [hα, ← om_mul_span_unit hwm (span ℤ {(α : 𝐇)}), mul_span_mul_span, ← Units.val_mul, hwα]
  have hacts : Acts hurwitz P φ.1 (conj piU φ.1) := ⟨piU, hspan, rfl⟩
  refine ⟨P, ?_⟩
  rw [smul_mk_eq_of_acts (ψ := ⟨conj piU φ.1, isOptimal_conj φ.2 P hspan⟩) hacts]
  refine (Quotient.sound (emb_equiv_iff.mpr ⟨iU, iU_mem_units, ?_⟩ :
    piConj φ ≈ ⟨conj piU φ.1, isOptimal_conj φ.2 P hspan⟩)).symm
  show conj piU φ.1 = conj iU (conj piU⁻¹ φ.1)
  conv_lhs => rw [piU_eq]
  rw [OptimalEmbeddingsPic.conj_mul, OptimalEmbeddingsPic.conj_mul, conj_natUnit]

end Orbits

/-! ## No embeddings when `2` splits; the orbit count -/

/-- **No element of `𝒪` with odd trace and even norm.** If `q² = tq − n` with `t` odd, `n` even
and `t² < 4n`, then `q ∉ 𝒪`: `nrd q` even puts `q` in `π𝒪`, and `nrd(q − 1) = n − t + 1` is even
too, so `1 = q − (q − 1) ∈ π𝒪`. -/
theorem not_mem_hurwitz_of_split {q : 𝐇} {t n : ℤ} (h : q * q = (t : 𝐇) * q - (n : 𝐇))
    (ht : Odd t) (hn : Even n) (hdisc : t ^ 2 < 4 * n) : q ∉ hurwitz := by
  intro hq
  obtain ⟨hre, hnrd⟩ := re_nrd_of_sq h hdisc
  obtain ⟨k, hk⟩ := hn
  obtain ⟨m, hm⟩ := ht
  have h1 : q ∈ piO := mem_piO_of_nrd hq (n := k) (by rw [hnrd, hk]; push_cast; ring)
  have h2 : q - 1 ∈ piO := by
    refine mem_piO_of_nrd (Subalgebra.sub_mem _ hq hurwitz.one_mem) (n := k - m) ?_
    have e : nrd (q - 1) = nrd q - 2 * q.re + 1 := by
      rw [nrd_hamilton, nrd_hamilton]
      simp
      ring
    rw [e, hnrd, hre, hk, hm]
    push_cast
    ring
  have h3 := piO.sub_mem h1 h2
  rw [sub_sub_cancel] at h3
  exact one_not_mem_piO h3

section Count

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **No optimal embeddings when `2` splits in `K`**: some `ω ∈ R` has `ω² = tω − n` with `t` odd,
`n` even and `t² < 4n`. -/
theorem isEmpty_emb_of_split {ω : K} (hω : ω ∈ (1 : FractionalIdeal R⁰ K)) {t n : ℤ}
    (hω2 : ω * ω = t * ω - n) (ht : Odd t) (hn : Even n) (hdisc : t ^ 2 < 4 * n) :
    IsEmpty (Emb R K hurwitz) := by
  refine ⟨fun φ => not_mem_hurwitz_of_split (q := φ.1 ω) ?_ ht hn hdisc ((φ.2 ω).mpr hω)⟩
  rw [← map_mul, hω2, map_sub, map_mul, map_intCast, map_intCast]

/-- **Two orbits.** If the classes of `φ` and `π⁻¹φπ` reach every class and lie in different
orbits, the `Pic`-action has exactly two orbits. -/
theorem card_orbits_eq_two (φ : Emb R K hurwitz)
    (hcover : ∀ ψ : Emb R K hurwitz, ∃ I : (FractionalIdeal R⁰ K)ˣ,
      (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦φ⟧ ∨ (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦piConj φ⟧)
    (hne : ∀ I : (FractionalIdeal R⁰ K)ˣ, I • (⟦φ⟧ : EmbClass R K hurwitz) ≠ ⟦piConj φ⟧) :
    Nat.card (MulAction.orbitRel.Quotient (FractionalIdeal R⁰ K)ˣ (EmbClass R K hurwitz)) = 2 := by
  let f : Bool → MulAction.orbitRel.Quotient (FractionalIdeal R⁰ K)ˣ (EmbClass R K hurwitz) :=
    fun b => Quotient.mk _ (if b then ⟦piConj φ⟧ else ⟦φ⟧)
  have hf : Function.Bijective f := by
    constructor
    · have h : f true ≠ f false := by
        intro h
        obtain ⟨I, hI⟩ :=
          MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
        exact hne I hI
      intro a b hab
      cases a <;> cases b
      · rfl
      · exact absurd hab.symm h
      · exact absurd hab h
      · rfl
    · intro y
      induction y using Quotient.inductionOn with
      | h c =>
        induction c using Quotient.inductionOn with
        | h ψ =>
          obtain ⟨I, hI | hI⟩ := hcover ψ
          · exact ⟨false, Quotient.sound (MulAction.orbitRel_apply.mpr
              (MulAction.mem_orbit_iff.mpr ⟨I⁻¹, by rw [hI, inv_smul_smul]; rfl⟩))⟩
          · exact ⟨true, Quotient.sound (MulAction.orbitRel_apply.mpr
              (MulAction.mem_orbit_iff.mpr ⟨I⁻¹, by rw [hI, inv_smul_smul]; rfl⟩))⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **One orbit.** If every class is `[𝔞]φ`, the `Pic`-action has exactly one orbit. -/
theorem card_orbits_eq_one (φ : Emb R K hurwitz)
    (hcover : ∀ ψ : Emb R K hurwitz, ∃ I : (FractionalIdeal R⁰ K)ˣ,
      (⟦ψ⟧ : EmbClass R K hurwitz) = I • ⟦φ⟧) :
    Nat.card (MulAction.orbitRel.Quotient (FractionalIdeal R⁰ K)ˣ (EmbClass R K hurwitz)) = 1 := by
  let f : Unit → MulAction.orbitRel.Quotient (FractionalIdeal R⁰ K)ˣ (EmbClass R K hurwitz) :=
    fun _ => Quotient.mk _ ⟦φ⟧
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ _ => rfl, fun y => ?_⟩
    induction y using Quotient.inductionOn with
    | h c =>
      induction c using Quotient.inductionOn with
      | h ψ =>
        obtain ⟨I, hI⟩ := hcover ψ
        exact ⟨(), Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨I⁻¹, by rw [hI, inv_smul_smul]⟩))⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_unique]

end Count

end TauTrack.HurwitzQuaternions.HurwitzOrbits
