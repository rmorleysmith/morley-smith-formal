module

public import TauTrack.SingularSeries.PluckerContent

/-!
# S65 F7: the local Siegel series of genus two counts roots of the genus-one form

For `T = (n, r, m)` with `p ∤ n`, at every prime `p` (`p = 2` included), and every power:

  `L_p(T, X) = Σ_j S_T(p^j) X^j = (1 − X)(1 − pX) Σ_{K ≥ 0} N_T(p^K) (pX)^K`,

where `N_T(p^K) = #{t mod p^K : nt² + rt + m ≡ 0}`. At `K = 1` this is the Veronese rule
`S_T(p) = p N_p(T) − (p + 1)` (`plSum_prime_veronese`); the formula climbs it to every power of `p`.
For odd `p`, `t ↦ 2nt + r` turns `N_T(p^K)` into the number of square roots of `Δ = r² − 4nm`
mod `p^K` (`rootCount_eq_sqrtCount`). The ramified base `(1 − X)(1 − p²X²)` at `p ∥ Δ` follows
(`plSum_ramified`): `Δ` has the one square root `0` mod `p` and none mod `p²`.

## The proof

* `uPar_eq_sum_units`: in `U_T(N) = Σ_{b unit, x} e((mb + nx²/b + rx)/N)` put `x = bt`; the phase is
  `b·Q_T(t)` with `Q_T(t) = m + rt + nt²`, so `U_T(N) = Σ_t Σ_{b unit} e(b Q_T(t)/N)`.
* `sum_units_ramanujan`: the inner sum is a Ramanujan sum,
  `Σ_{b unit mod p^{j+1}} e(ab/p^{j+1}) = p^{j+1}[a ≡ 0] − p^j[a ≡ 0 mod p^j]`.
* `uPar_rootCount`: hence `U_T(p^{j+1}) = p^{j+1}(N_T(p^{j+1}) − N_T(p^j))`.
* `plSum_rootCount`: with `S_T(p^{j+2}) = U_T(p^{j+2}) − U_T(p^{j+1})` (`plSum_eq_uSum`, `p ∤ n`).

Script check: `siegel_bad_prime_moves.py`, K5 (`p = 2, 3, 5`, 32 forms with `Δ = 0` included).

## Status

Done (30 Nov 2026): the root-count formula at every prime, the square-root form at odd `p`, the
ramified base. Open: the count of square roots of `p^e Δ₀` in closed form (Kaufhold's polynomial for
every `T` with `p ∤ n` at once), and `p ∣ n` by the swap `(n, r, m) ↦ (m, r, n)`.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

section RootCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- `Q_T(t) = m + rt + nt²`. -/
def qT (T : ℤ × ℤ × ℤ) {N : ℕ} (t : ZMod N) : ZMod N :=
  (T.2.2 : ZMod N) + (T.2.1 : ZMod N) * t + (T.1 : ZMod N) * t ^ 2

open Classical in
/-- `N_T(N) = #{t mod N : nt² + rt + m ≡ 0}`. -/
noncomputable def rootCount (T : ℤ × ℤ × ℤ) (N : ℕ) [NeZero N] : ℕ :=
  (Finset.univ.filter fun t : ZMod N ↦ qT T t = 0).card

open Classical in
/-- `#{z mod N : z² ≡ D}`. -/
noncomputable def sqrtCount (D : ℤ) (N : ℕ) [NeZero N] : ℕ :=
  (Finset.univ.filter fun z : ZMod N ↦ z ^ 2 = (D : ZMod N)).card

omit hp in
open Classical in
/-- **`x = bt`**: `U_T(N) = Σ_t Σ_{b unit} e(b Q_T(t)/N)`. -/
theorem uPar_eq_sum_units (T : ℤ × ℤ × ℤ) (N : ℕ) [NeZero N] :
    uPar T N = ∑ t : ZMod N, ∑ b : ZMod N,
      if IsUnit b then ZMod.stdAddChar (qT T t * b) else 0 := by
  unfold uPar
  have h : ∀ b : ZMod N, (∑ x : ZMod N, if IsUnit b then ZMod.stdAddChar ((T.2.2 : ZMod N) * b +
      (T.1 : ZMod N) * x ^ 2 * b⁻¹ + (T.2.1 : ZMod N) * x) else 0) =
      ∑ t : ZMod N, if IsUnit b then ZMod.stdAddChar (qT T t * b) else 0 := by
    intro b
    by_cases hb : IsUnit b
    · simp only [hb, ↓reduceIte]
      rw [← Equiv.sum_comp (Units.mulLeft hb.unit)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      simp only [Units.mulLeft_apply, IsUnit.unit_spec, qT]
      have h1 := ZMod.mul_inv_of_unit b hb
      linear_combination (T.1 : ZMod N) * t ^ 2 * b * h1
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun b _ ↦ h b, Finset.sum_comm]

open Classical in
/-- **The Ramanujan sum mod `p^{j+1}`**: `Σ_{b unit} e(ab/p^{j+1}) = p^{j+1}[a = 0] − p^j[a ≡ 0 mod p^j]`. -/
theorem sum_units_ramanujan (j : ℕ) (a : ZMod (p ^ (j + 1))) :
    ∑ b : ZMod (p ^ (j + 1)), (if IsUnit b then ZMod.stdAddChar (a * b) else 0) =
      (if a = 0 then (p : ℂ) ^ (j + 1) else 0) -
        (if ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a = 0 then (p : ℂ) ^ j
          else 0) := by
  have hsplit : ∀ b : ZMod (p ^ (j + 1)), (if IsUnit b then ZMod.stdAddChar (a * b) else 0 : ℂ) =
      ZMod.stdAddChar (a * b) - (if IsUnit b then 0 else ZMod.stdAddChar (a * b)) := fun b ↦ by
    by_cases hb : IsUnit b <;> simp [hb]
  rw [Finset.sum_congr rfl fun b _ ↦ hsplit b, Finset.sum_sub_distrib,
    sum_nonunit j (fun b ↦ (ZMod.stdAddChar (a * b) : ℂ))]
  have hfull : ∑ b : ZMod (p ^ (j + 1)), (ZMod.stdAddChar (a * b) : ℂ) =
      if a = 0 then (p : ℂ) ^ (j + 1) else 0 := by
    have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p ^ (j + 1))) a
      (ZMod.isPrimitive_stdAddChar _)
    simp only [mul_comm _ a] at this
    rw [this, ZMod.card]
    push_cast
    rfl
  have hlow : ∑ z : ZMod (p ^ j), (ZMod.stdAddChar (a * upP p j z) : ℂ) =
      if ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a = 0 then (p : ℂ) ^ j
        else 0 := by
    have e : ∀ z : ZMod (p ^ j), (ZMod.stdAddChar (a * upP p j z) : ℂ) =
        ZMod.stdAddChar (z * ZMod.castHom (pow_dvd_pow p (Nat.le_succ j)) (ZMod (p ^ j)) a) :=
      fun z ↦ by
        have : a * upP p j z = (p : ZMod (p ^ (j + 1))) * (a * (z.val : ZMod (p ^ (j + 1)))) := by
          simp only [upP]; push_cast; ring
        rw [this, stdAddChar_p_mul, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_comm]
    rw [Finset.sum_congr rfl fun z _ ↦ e z,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
    push_cast
    rfl
  rw [hfull, hlow]

omit hp in
theorem qT_castHom {M N : ℕ} (h : N ∣ M) (T : ℤ × ℤ × ℤ) (t : ZMod M) :
    ZMod.castHom h (ZMod N) (qT T t) = qT T (ZMod.castHom h (ZMod N) t) := by
  simp only [qT, map_add, map_mul, map_pow, map_intCast]

open Classical in
/-- **The unit part counts roots**: `U_T(p^{j+1}) = p^{j+1}(N_T(p^{j+1}) − N_T(p^j))`, every `T`. -/
theorem uPar_rootCount (T : ℤ × ℤ × ℤ) (j : ℕ) :
    uPar T (p ^ (j + 1)) = (p : ℂ) ^ (j + 1) * rootCount T (p ^ (j + 1)) -
      (p : ℂ) ^ (j + 1) * rootCount T (p ^ j) := by
  rw [uPar_eq_sum_units, Finset.sum_congr rfl fun t _ ↦ sum_units_ramanujan j (qT T t),
    Finset.sum_sub_distrib]
  simp only [qT_castHom]
  rw [sum_castHom (pow_dvd_pow p (Nat.le_succ j))
    (fun s ↦ if qT T s = 0 then (p : ℂ) ^ j else 0), card_div_succ]
  simp only [rootCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- `N_T(1) = 1`. -/
theorem rootCount_one (T : ℤ × ℤ × ℤ) : rootCount T 1 = 1 := by
  classical
  unfold rootCount
  rw [Finset.filter_true_of_mem fun t _ ↦ Subsingleton.elim _ _, Finset.card_univ, ZMod.card]

/-- **The genus-two local factor counts roots of the genus-one form**, `p ∤ n`, every prime `p`:
`S_T(p^{j+2}) = p^{j+2} N_T(p^{j+2}) − (p^{j+2} + p^{j+1}) N_T(p^{j+1}) + p^{j+1} N_T(p^j)`, i.e.
`L_p(T, X) = (1 − X)(1 − pX) Σ_K N_T(p^K)(pX)^K`. -/
theorem plSum_rootCount (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) (j : ℕ) :
    plSum T (p ^ (j + 2)) = (p : ℂ) ^ (j + 2) * rootCount T (p ^ (j + 2)) -
      ((p : ℂ) ^ (j + 2) + (p : ℂ) ^ (j + 1)) * rootCount T (p ^ (j + 1)) +
      (p : ℂ) ^ (j + 1) * rootCount T (p ^ j) := by
  have h2 := uPar_rootCount (p := p) T (j + 1)
  have h1 := uPar_rootCount (p := p) T j
  simp only [add_assoc, Nat.reduceAdd] at h2
  rw [plSum_eq_uSum T hn j, uSum_eq_uPar T (by omega), uSum_eq_uPar T (by omega), h2, h1]
  ring

/-- At the prime: `S_T(p) = p N_T(p) − (p + 1)`, `p ∤ n`. -/
theorem plSum_prime_rootCount (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    plSum T p = (p : ℂ) * rootCount T p - (p + 1) := by
  have h := uPar_rootCount (p := p) T 0
  have hu := uSum_eq_uPar (p := p) T (K := 1) le_rfl
  simp only [zero_add, pow_one, pow_zero] at h hu
  rw [plSum_prime_eq_uSum T hn, hu, h, rootCount_one]
  push_cast
  ring

/-! ## Odd `p`: square roots of the discriminant -/

omit hp in
theorem isUnit_intCast_primePow {K : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hpp : p.Prime) : IsUnit ((a : ℤ) : ZMod (p ^ K)) := by
  have hc : Nat.Coprime a.natAbs (p ^ K) := by
    refine Nat.Coprime.pow_right K (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr ?_))
    exact fun h ↦ ha (Int.ofNat_dvd_left.mpr h)
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact (IsUnit.neg_iff _).mpr ((ZMod.isUnit_iff_coprime _ _).mpr hc)

/-- **For odd `p`, `N_T(p^K)` is the number of square roots of `Δ = r² − 4nm`** (`t ↦ 2nt + r`). -/
theorem rootCount_eq_sqrtCount (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2) (hn : ¬ (p : ℤ) ∣ T.1) {K : ℕ}
    (hK : 1 ≤ K) : rootCount T (p ^ K) = sqrtCount (T.2.1 ^ 2 - 4 * T.1 * T.2.2) (p ^ K) := by
  classical
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp (by exact_mod_cast h))
    have := hp.out.two_le
    omega
  have hu : IsUnit ((2 * T.1 : ℤ) : ZMod (p ^ K)) :=
    isUnit_intCast_primePow (fun h ↦ (Int.Prime.dvd_mul' hp.out h).elim h2 hn) hp.out
  have h4 : IsUnit ((4 * T.1 : ℤ) : ZMod (p ^ K)) := by
    have : ((4 * T.1 : ℤ) : ZMod (p ^ K)) = ((2 : ℤ) : ZMod (p ^ K)) * ((2 * T.1 : ℤ) : ZMod (p ^ K)) := by
      push_cast; ring
    rw [this]
    exact (isUnit_intCast_primePow h2 hp.out).mul hu
  let e : ZMod (p ^ K) ≃ ZMod (p ^ K) := (Units.mulLeft hu.unit).trans (Equiv.addRight (T.2.1 : ZMod (p ^ K)))
  unfold rootCount sqrtCount
  refine Finset.card_equiv e fun t ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he : e t = ((2 * T.1 : ℤ) : ZMod (p ^ K)) * t + T.2.1 := by
    simp [e, Units.mulLeft_apply, IsUnit.unit_spec]
  rw [he]
  have key : (((2 * T.1 : ℤ) : ZMod (p ^ K)) * t + T.2.1) ^ 2 -
      ((T.2.1 ^ 2 - 4 * T.1 * T.2.2 : ℤ) : ZMod (p ^ K)) = ((4 * T.1 : ℤ) : ZMod (p ^ K)) * qT T t := by
    simp only [qT]; push_cast; ring
  constructor
  · intro h
    rw [← sub_eq_zero, key, h, mul_zero]
  · intro h
    rw [← sub_eq_zero, key] at h
    exact (h4.mul_right_eq_zero).mp h

/-- **No square root of a ramified `Δ` mod `p²`**: `p ∥ Δ`, `K ≥ 2`. -/
theorem sqrtCount_ramified (D : ℤ) (hD2 : ¬ ((p : ℤ) ^ 2 ∣ D)) (hD : (p : ℤ) ∣ D) {K : ℕ}
    (hK : 2 ≤ K) : sqrtCount D (p ^ K) = 0 := by
  classical
  unfold sqrtCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ hz
  have hdvd : ((p ^ K : ℕ) : ℤ) ∣ (z.val : ℤ) ^ 2 - D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hz, sub_self]
  have hp2 : (p : ℤ) ^ 2 ∣ (z.val : ℤ) ^ 2 - D :=
    dvd_trans (by push_cast; exact pow_dvd_pow _ hK) hdvd
  have hpz : (p : ℤ) ∣ (z.val : ℤ) := by
    have : (p : ℤ) ∣ (z.val : ℤ) ^ 2 := by
      have := (dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2)
      have := dvd_add this hD
      simpa using this
    exact Int.Prime.dvd_pow' hp.out this
  apply hD2
  have : (p : ℤ) ^ 2 ∣ (z.val : ℤ) ^ 2 := pow_dvd_pow_of_dvd hpz 2
  have := dvd_sub this hp2
  simpa using this

/-- Mod `p`, a ramified `Δ` has the one square root `0`. -/
theorem sqrtCount_prime_of_dvd (D : ℤ) (hD : (p : ℤ) ∣ D) : sqrtCount D (p ^ 1) = 1 := by
  classical
  unfold sqrtCount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h0 : (D : ZMod (p ^ 1)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa using hD
  rw [h0]
  have : Fact (p ^ 1).Prime := ⟨by simpa using hp.out⟩
  exact pow_eq_zero_iff two_ne_zero

/-- **The ramified base**: for odd `p`, `p ∤ n` and `p ∥ Δ`, `L_p(T, X) = (1 − X)(1 − p²X²)`:
`S_T(p) = −1`, `S_T(p²) = −p²`, `S_T(p³) = p²`, `S_T(p^{j+4}) = 0`. -/
theorem plSum_ramified (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2) (hn : ¬ (p : ℤ) ∣ T.1)
    (hD : (p : ℤ) ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) (hD2 : ¬ (p : ℤ) ^ 2 ∣ T.2.1 ^ 2 - 4 * T.1 * T.2.2) :
    plSum T p = -1 ∧ plSum T (p ^ 2) = -(p : ℂ) ^ 2 ∧ plSum T (p ^ 3) = (p : ℂ) ^ 2 ∧
      ∀ j, plSum T (p ^ (j + 4)) = 0 := by
  have N1 : rootCount T (p ^ 1) = 1 := by
    rw [rootCount_eq_sqrtCount T hp2 hn le_rfl, sqrtCount_prime_of_dvd _ hD]
  have N2 : ∀ K, 2 ≤ K → rootCount T (p ^ K) = 0 := fun K hK ↦ by
    rw [rootCount_eq_sqrtCount T hp2 hn (by omega), sqrtCount_ramified _ hD2 hD hK]
  have N0 : rootCount T (p ^ 0) = 1 := by simp only [pow_zero]; exact rootCount_one T
  refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [plSum_prime_rootCount T hn]
    simp only [pow_one] at N1
    rw [N1]; push_cast; ring
  · have h := plSum_rootCount T hn 0
    simp only [zero_add] at h
    rw [h, N2 2 le_rfl, N1, N0]; push_cast; ring
  · have h := plSum_rootCount T hn 1
    simp only [Nat.reduceAdd] at h
    rw [h, N2 3 (by omega), N2 2 le_rfl, N1]; push_cast; ring
  · have h := plSum_rootCount T hn (j + 2)
    simp only [add_assoc, Nat.reduceAdd] at h
    rw [h, N2 (j + 4) (by omega), N2 (j + 3) (by omega), N2 (j + 2) (by omega)]; push_cast; ring

end RootCount

end TauTrack.Siegel
