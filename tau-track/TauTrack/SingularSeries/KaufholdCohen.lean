module

public import TauTrack.SingularSeries.PluckerRootCount
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# S65 F7: Kaufhold's polynomial and Cohen's local factor

For odd `p` and every `T = p^α T₀` with `T₀ = (n, r, m)` primitive at `p`, `Δ(T₀) = p^{2β}Δ₁` with
`p ∤ Δ₁` (`χ = (Δ₁/p)`) or `p ∥ Δ₁` (`χ = 0`):

  `(1 − χpX) L_p(T, X) = (1 − X)(1 − p²X²) F_p(T, X)`,
  `F_p(T, X) = Σ_{i ≤ α} (p²X)^i G_{β+α−i}(X)`,   `G_{b+1} = 1 − χpX + p³X² G_b`,  `G_0 = 1`,

and `G_b = Σ_{j ≤ b} (p³X²)^j − χpX Σ_{j < b} (p³X²)^j` is Kaufhold's polynomial (`kaufhold`).
At `X = p^{−k}`, `p^{(2k−3)b} G_b(p^{−k}) = σ_{2k−3}(p^b) − χp^{k−2}σ_{2k−3}(p^{b−1})`, the `p`-part
of the divisor sum in Cohen's `H(k − 1, N)`, and `F_p(T, p^{−k})` is the local form of Maass's
`Σ_{d ∣ (n, r, m)} d^{k−1} H(k − 1, N/d²)` (`cohen_G`, `cohen_F`).

## The route (the links used)

Everything is read off the whole-cone sums `C_T(K) = Z(p^K, p^K)`, `c_T = Σ_K C_T(K)X^K`, with
`L_p(T, X) = (1 − X) c_T` (`locSer_eq`).

* **The content tower** (`cSer_content_prim`, `cSer_content_imprim`, `content_tower`): from
  `C_{pT}(j + 2) = p² Hens_{j+1}(T) + p³ C_T(j)` (Hensel in counting form, `zSum_content`) and the free
  digit, `c_{pT} = Q + (p²X + p³X²)c_T − p⁵X³ c_{T'}` (`T = pT'`; no last term for primitive `T`),
  `Q = 1 − p²X²`. This closes on itself: for any chain `c_{b+1} = Q + p³X² c_b` through `c_{T₀}`,
  `c_{p^αT₀} = Σ_{i ≤ α} (p²X)^i c_{β+α−i}`. That is Cohen's divisor sum over `d ∣ p^α`, produced by
  the content of `T`.
* **The conductor chain** (`cSer_sublattice`): the sublattice move is `c_{T[g]} = Q + p³X² c_T`.
* **The base** (`cSer_eq_of_disc`): for `p ∤ n` the local factor depends only on `Δ` (it counts the
  square roots of `Δ`, `SingularSeries/PluckerRootCount.lean`), so `T₀` may be replaced by
  `(1, p^β r, p^{2β} m₁)` with the same discriminant, which is `T₁[g^β]` for `T₁ = (1, r, m₁)`, and
  `c_{T₁}` is the good factor `1 + χpX` or the ramified factor `Q`. The swap `(n, r, m) ↦ (m, r, n)`
  covers `p ∤ m`; if `p` divides both, `p ∤ r` and `p` is good.
-/

@[expose] public section

open Complex PowerSeries
open scoped Real

namespace TauTrack.Siegel

/-- `cT = (cn, cr, cm)`. -/
def scaleContent (c : ℤ) (T : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (c * T.1, c * T.2.1, c * T.2.2)

/-- `c_T = Σ_K C_T(K) X^K`, `C_T(K) = Z(p^K, p^K)` the whole cone sum mod `p^K`. -/
noncomputable def cSer (T : ℤ × ℤ × ℤ) (p : ℕ) [Fact p.Prime] : PowerSeries ℂ :=
  mk fun K ↦ zSum T (p ^ K) (p ^ K)

/-- `L_p(T, X) = Σ_j S_T(p^j) X^j`. -/
noncomputable def locSer (T : ℤ × ℤ × ℤ) (p : ℕ) [Fact p.Prime] : PowerSeries ℂ :=
  mk fun j ↦ plSum T (p ^ j)

/-- `Q = 1 − p²X²`. -/
noncomputable def qSer (p : ℕ) : PowerSeries ℂ := 1 - C ((p : ℂ) ^ 2) * X ^ 2

section Series

variable {p : ℕ} [hp : Fact p.Prime]

theorem plSum_succ_eq (T : ℤ × ℤ × ℤ) (n : ℕ) :
    plSum T (p ^ (n + 1)) = zSum T (p ^ (n + 1)) (p ^ (n + 1)) - zSum T (p ^ n) (p ^ n) := by
  rcases n with _ | j
  · have h := zSum_prime (p := p) T
    have h1 : zSum T (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one T
    simp only [zero_add, pow_one] at h h1 ⊢
    rw [h, h1]; ring
  · have h := plSum_climb (p := p) T j
    have h2 := zSum_split (p := p) T j
    simp only [add_assoc, Nat.reduceAdd] at h h2 ⊢
    rw [h, h2]

/-- **`L_p(T, X) = (1 − X) c_T`**, every `T`, every prime. -/
theorem locSer_eq (T : ℤ × ℤ × ℤ) : locSer T p = (1 - X) * cSer T p := by
  ext n
  rcases n with _ | n
  · simp only [locSer, cSer, coeff_mk, sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero]
    simp [plSum_one, zSum_one_one]
  · simp only [locSer, cSer, coeff_mk, sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    exact plSum_succ_eq T n

theorem cSer_coeff (T : ℤ × ℤ × ℤ) (K : ℕ) : coeff K (cSer T p) = zSum T (p ^ K) (p ^ K) :=
  coeff_mk _ _

/-! ### The content tower -/

theorem zSum_scale_one (T : ℤ × ℤ × ℤ) : zSum (scaleContent p T) p p = (p : ℂ) ^ 2 := by
  rw [zSum_prime, scaleContent, plSum_content_prime]; ring

theorem zSum_scale_two (T : ℤ × ℤ × ℤ) :
    zSum (scaleContent p T) (p ^ 2) (p ^ 2) =
      (p : ℂ) ^ 2 * (zSum T p p - 1) + (p : ℂ) ^ 3 := by
  have h := zSum_content (p := p) T 0
  have h1 := hensSum_one (p := p) T
  have h2 := zSum_prime (p := p) T
  have h0 : zSum T (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one T
  simp only [zero_add, pow_one, pow_zero] at h h1 h2 h0 ⊢
  rw [scaleContent, h, h1, h2, zSum_one_one]; ring

theorem zSum_scale_succ (T : ℤ × ℤ × ℤ) (j : ℕ) :
    zSum (scaleContent p T) (p ^ (j + 3)) (p ^ (j + 3)) =
      (p : ℂ) ^ 2 * (zSum T (p ^ (j + 2)) (p ^ (j + 2)) - zSum T (p ^ (j + 1)) (p ^ j)) +
        (p : ℂ) ^ 3 * zSum T (p ^ (j + 1)) (p ^ (j + 1)) := by
  have h := zSum_content (p := p) T (j + 1)
  have h2 := zSum_split (p := p) T j
  simp only [add_assoc, Nat.reduceAdd] at h h2 ⊢
  rw [scaleContent, h, h2]; ring

theorem zSum_low_prim (T : ℤ × ℤ × ℤ) (hT : ¬ AllDvd p T.2.2 T.1 T.2.1) (j : ℕ) :
    zSum T (p ^ (j + 1)) (p ^ j) = 0 :=
  zSum_eq_zero_of_free_digit T (q' := p ^ j) (pow_succ' p j) dvd_rfl hT

theorem zSum_low_scale (T : ℤ × ℤ × ℤ) (j : ℕ) :
    zSum (scaleContent p T) (p ^ (j + 1)) (p ^ j) = (p : ℂ) ^ 3 * zSum T (p ^ j) (p ^ j) := by
  rw [scaleContent]; exact zSum_content_low T j

/-- Coefficients of `C a · X^k · f`. -/
theorem coeff_CXf (a : ℂ) (k n : ℕ) (f : PowerSeries ℂ) :
    coeff n (C a * X ^ k * f) = if k ≤ n then a * coeff (n - k) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

omit hp in
theorem coeff_qSer (n : ℕ) :
    coeff n (qSer p) = if n = 0 then 1 else if n = 2 then -(p : ℂ) ^ 2 else 0 := by
  rw [qSer, map_sub, coeff_one, show C ((p : ℂ) ^ 2) * X ^ 2 = C ((p : ℂ) ^ 2) * X ^ 2 * 1 by ring,
    coeff_CXf, coeff_one]
  rcases n with _ | _ | _ | n <;> simp

/-- **The content step, primitive `T`**: `c_{pT} = Q + (p²X + p³X²) c_T`. -/
theorem cSer_content_prim (T : ℤ × ℤ × ℤ) (hT : ¬ AllDvd p T.2.2 T.1 T.2.1) :
    cSer (scaleContent p T) p = qSer p + C ((p : ℂ) ^ 2) * X ^ 1 * cSer T p +
      C ((p : ℂ) ^ 3) * X ^ 2 * cSer T p := by
  ext n
  simp only [map_add, coeff_CXf, coeff_qSer, cSer_coeff]
  rcases n with _ | _ | _ | j
  · simp [zSum_one_one]
  · simp [zSum_scale_one, zSum_one_one]
  · simp [zSum_scale_two, zSum_one_one]; ring
  · rw [zSum_scale_succ, zSum_low_prim T hT]
    simp only [show ¬ (j + 3 = 0) by omega, show ¬ (j + 3 = 2) by omega, ↓reduceIte,
      show 1 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega, show j + 3 - 1 = j + 2 by omega,
      show j + 3 - 2 = j + 1 by omega]
    ring

/-- **The content step, `T = pT'`**: `c_{pT} = Q + (p²X + p³X²) c_T − p⁵X³ c_{T'}`. -/
theorem cSer_content_imprim (T : ℤ × ℤ × ℤ) :
    cSer (scaleContent p (scaleContent p T)) p = qSer p + C ((p : ℂ) ^ 2) * X ^ 1 * cSer (scaleContent p T) p +
      C ((p : ℂ) ^ 3) * X ^ 2 * cSer (scaleContent p T) p - C ((p : ℂ) ^ 5) * X ^ 3 * cSer T p := by
  ext n
  simp only [map_add, map_sub, coeff_CXf, coeff_qSer, cSer_coeff]
  rcases n with _ | _ | _ | j
  · simp [zSum_one_one]
  · simp [zSum_scale_one, zSum_one_one]
  · simp [zSum_scale_two, zSum_scale_one, zSum_one_one]; ring
  · rw [zSum_scale_succ, zSum_low_scale]
    simp only [show ¬ (j + 3 = 0) by omega, show ¬ (j + 3 = 2) by omega, ↓reduceIte,
      show 1 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega, show 3 ≤ j + 3 by omega,
      show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega]
    ring

omit hp in
theorem scaleT_one (T : ℤ × ℤ × ℤ) : scaleContent 1 T = T := by simp [scaleContent]

omit hp in
theorem scaleT_pow_succ (T : ℤ × ℤ × ℤ) (α : ℕ) :
    scaleContent ((p : ℤ) ^ (α + 1)) T = scaleContent p (scaleContent ((p : ℤ) ^ α) T) := by
  simp only [scaleContent, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- The divisor-sum shape `Σ_{i ≤ α} (p²X)^i c_{β+α−i}`. -/
noncomputable def divSum (p : ℕ) (c : ℕ → PowerSeries ℂ) (β α : ℕ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.range (α + 1), C ((p : ℂ) ^ 2) ^ i * X ^ i * c (β + α - i)

omit hp in
theorem divSum_succ (c : ℕ → PowerSeries ℂ) (β α : ℕ) :
    divSum p c β (α + 1) = c (β + (α + 1)) + C ((p : ℂ) ^ 2) * X * divSum p c β α := by
  unfold divSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have e : ∀ i ∈ Finset.range (α + 1), C ((p : ℂ) ^ 2) ^ (i + 1) * X ^ (i + 1) *
      c (β + (α + 1) - (i + 1)) = C ((p : ℂ) ^ 2) * X * (C ((p : ℂ) ^ 2) ^ i * X ^ i *
        c (β + α - i)) := fun i _ ↦ by
    rw [show β + (α + 1) - (i + 1) = β + α - i by omega]; ring
  rw [Finset.sum_congr rfl e, pow_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]
  exact add_comm _ _

/-- **The content tower**: for primitive `T₀` and any chain `c_{b+1} = Q + p³X² c_b` with
`c_{T₀} = c_β`, `c_{p^αT₀} = Σ_{i ≤ α} (p²X)^i c_{β+α−i}` for every `α`. -/
theorem content_tower (T₀ : ℤ × ℤ × ℤ) (hT : ¬ AllDvd p T₀.2.2 T₀.1 T₀.2.1)
    (c : ℕ → PowerSeries ℂ) (hc : ∀ b, c (b + 1) = qSer p + C ((p : ℂ) ^ 3) * X ^ 2 * c b)
    (β : ℕ) (h0 : cSer T₀ p = c β) (α : ℕ) :
    cSer (scaleContent ((p : ℤ) ^ α) T₀) p = divSum p c β α := by
  suffices H : ∀ α, cSer (scaleContent ((p : ℤ) ^ α) T₀) p = divSum p c β α ∧
      cSer (scaleContent ((p : ℤ) ^ (α + 1)) T₀) p = divSum p c β (α + 1) from (H α).1
  intro α
  induction α with
  | zero =>
    have e0 : divSum p c β 0 = c β := by simp [divSum]
    refine ⟨by rw [pow_zero, scaleT_one, h0, e0], ?_⟩
    rw [zero_add, pow_one, divSum_succ, e0, hc]
    have := cSer_content_prim T₀ hT
    rw [this, h0]
    ring
  | succ α ih =>
    refine ⟨ih.2, ?_⟩
    rw [scaleT_pow_succ, scaleT_pow_succ, cSer_content_imprim, ← scaleT_pow_succ, ih.2, ih.1,
      divSum_succ c β (α + 1), show β + (α + 1 + 1) = β + (α + 1) + 1 by omega, hc,
      divSum_succ c β α]
    simp only [map_pow]
    ring

/-! ### The conductor chain, the swap and the bases -/

theorem cSer_coeff_succ (T : ℤ × ℤ × ℤ) (n : ℕ) :
    zSum T (p ^ (n + 1)) (p ^ (n + 1)) = zSum T (p ^ n) (p ^ n) + plSum T (p ^ (n + 1)) := by
  rw [plSum_succ_eq]; ring

theorem zSum_pow_one (T : ℤ × ℤ × ℤ) : zSum T (p ^ 1) (p ^ 1) = 1 + plSum T p := by
  simp only [pow_one]; exact zSum_prime T

/-- **The sublattice move on the cone sums**: `c_{T[g]} = Q + p³X² c_T`, `p ∤ n`. -/
theorem cSer_sublattice (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) :
    cSer (T.1, p * T.2.1, p ^ 2 * T.2.2) p = qSer p + C ((p : ℂ) ^ 3) * X ^ 2 * cSer T p := by
  obtain ⟨g1, gp, gp2, gp3, gpj⟩ := plSum_sublattice T hn
  set Tg : ℤ × ℤ × ℤ := (T.1, p * T.2.1, p ^ 2 * T.2.2)
  have z0 : zSum Tg (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one _
  have z1 : zSum Tg (p ^ 1) (p ^ 1) = 0 := by
    rw [zSum_pow_one, gp]; ring
  have z2 : zSum Tg (p ^ 2) (p ^ 2) = (p : ℂ) ^ 3 - p ^ 2 := by
    rw [cSer_coeff_succ, z1, gp2]; ring
  have z3 : zSum Tg (p ^ 3) (p ^ 3) = (p : ℂ) ^ 3 * zSum T (p ^ 1) (p ^ 1) := by
    rw [cSer_coeff_succ, z2, gp3, zSum_pow_one]; ring
  have zj : ∀ j, zSum Tg (p ^ (j + 3)) (p ^ (j + 3)) = (p : ℂ) ^ 3 * zSum T (p ^ (j + 1)) (p ^ (j + 1)) := by
    intro j
    induction j with
    | zero => exact z3
    | succ j ih =>
      rw [cSer_coeff_succ, ih, show j + 3 + 1 = j + 4 by omega, gpj j, cSer_coeff_succ T (j + 1)]
      ring
  ext n
  simp only [map_add, coeff_CXf, coeff_qSer, cSer_coeff]
  rcases n with _ | _ | _ | j
  · simpa using z0
  · simpa using z1
  · simp only [z2]; simp [zSum_one_one]; ring
  · rw [zj j]
    simp only [show ¬ (j + 3 = 0) by omega, show ¬ (j + 3 = 2) by omega, ↓reduceIte,
      show 2 ≤ j + 3 by omega, show j + 3 - 2 = j + 1 by omega]
    ring

omit hp in
/-- The swap `(n, r, m) ↦ (m, r, n)` exchanges `b` and `c`. -/
theorem zSum_swap (T : ℤ × ℤ × ℤ) (q : ℕ) [NeZero q] (d : ℕ) :
    zSum (T.2.2, T.2.1, T.1) q d = zSum T q d := by
  classical
  unfold zSum
  let e : ZMod q × ZMod q × ZMod q ≃ ZMod q × ZMod q × ZMod q :=
    ⟨fun v ↦ (v.2.1, v.1, v.2.2), fun v ↦ (v.2.1, v.1, v.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun v ↦ ?_
  simp only [e, Equiv.coe_fn_mk, coneF, linT]
  have hiff : (d : ℤ) ∣ (v.1.val : ℤ) * v.2.1.val - (v.2.2.val : ℤ) ^ 2 ↔
      (d : ℤ) ∣ (v.2.1.val : ℤ) * v.1.val - (v.2.2.val : ℤ) ^ 2 := by rw [mul_comm]
  by_cases h : (d : ℤ) ∣ (v.1.val : ℤ) * v.2.1.val - (v.2.2.val : ℤ) ^ 2
  · simp only [h, hiff.mp h, ↓reduceIte]
    congr 1; ring
  · have h2 : ¬ (d : ℤ) ∣ (v.2.1.val : ℤ) * v.1.val - (v.2.2.val : ℤ) ^ 2 := fun h' ↦ h (hiff.mpr h')
    simp only [h, h2, ↓reduceIte]

theorem cSer_swap (T : ℤ × ℤ × ℤ) : cSer (T.2.2, T.2.1, T.1) p = cSer T p := by
  ext n; simp only [cSer_coeff, zSum_swap]

omit hp in
theorem discT_swap (T : ℤ × ℤ × ℤ) : discT (T.2.2, T.2.1, T.1) = discT T := by
  unfold discT; ring

/-- **For `p ∤ n` and odd `p`, the local factor depends only on `Δ`.** -/
theorem cSer_eq_of_disc (hp2 : p ≠ 2) (T T' : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1)
    (hn' : ¬ (p : ℤ) ∣ T'.1) (hΔ : discT T = discT T') : cSer T p = cSer T' p := by
  have hN : ∀ K, rootCount T (p ^ K) = rootCount T' (p ^ K) := by
    intro K
    rcases K with _ | K
    · simp only [pow_zero]; rw [rootCount_one, rootCount_one]
    · rw [rootCount_eq_sqrtCount T hp2 hn (by omega), rootCount_eq_sqrtCount T' hp2 hn' (by omega)]
      unfold discT at hΔ
      rw [hΔ]
  ext K
  simp only [cSer_coeff]
  rcases K with _ | j
  · simp only [pow_zero]; rw [zSum_one_one, zSum_one_one]
  · rw [zSum_top_eq_uSum T hn (pow_succ' p j), zSum_top_eq_uSum T' hn' (pow_succ' p j),
      uSum_eq_uPar T (by omega), uSum_eq_uPar T' (by omega), uPar_rootCount, uPar_rootCount,
      hN, hN]

/-- **The good base**: `c_T = 1 + χpX` at `p ∤ 2Δ`, every `T`. -/
theorem cSer_good (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ) (hD : ¬ (p : ℤ) ∣ discT T) :
    cSer T p = 1 + C ((quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ) * p) * X := by
  have hc : ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) = ((discT T : ℤ) : ZMod p) := by
    simp only [discT]; push_cast; ring
  have hS := fun j ↦ plSum_primePow_good (p := p) T hp2 hD j
  simp only [hc] at hS
  set χ : ℂ := (quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ)
  have z0 : zSum T (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one _
  have z1 : zSum T (p ^ 1) (p ^ 1) = χ * p := by
    have h1 := hS 1
    simp only [pow_one] at h1
    rw [zSum_pow_one, h1]; simp [χ]
  have z2 : zSum T (p ^ 2) (p ^ 2) = 0 := by
    rw [cSer_coeff_succ, z1, hS 2]; simp
  have zj : ∀ j, zSum T (p ^ (j + 2)) (p ^ (j + 2)) = 0 := by
    intro j
    induction j with
    | zero => exact z2
    | succ j ih =>
      rw [cSer_coeff_succ, ih, show j + 2 + 1 = j + 3 by omega, hS (j + 3)]; simp
  ext n
  simp only [cSer_coeff, map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases n with _ | _ | j
  · simpa using z0
  · simpa using z1
  · rw [zj j]; simp

/-- **The ramified base**: `c_T = Q` at `p ∥ Δ`, odd `p`, `p ∤ n`. -/
theorem cSer_ramified (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1)
    (hD : (p : ℤ) ∣ discT T) (hD2 : ¬ (p : ℤ) ^ 2 ∣ discT T) : cSer T p = qSer p := by
  obtain ⟨s1, s2, s3, sj⟩ := plSum_ramified T hp2 hn hD hD2
  have z0 : zSum T (p ^ 0) (p ^ 0) = 1 := by simp only [pow_zero]; exact zSum_one_one _
  have z1 : zSum T (p ^ 1) (p ^ 1) = 0 := by rw [zSum_pow_one, s1]; ring
  have z2 : zSum T (p ^ 2) (p ^ 2) = -(p : ℂ) ^ 2 := by rw [cSer_coeff_succ, z1, s2]; ring
  have z3 : zSum T (p ^ 3) (p ^ 3) = 0 := by rw [cSer_coeff_succ, z2, s3]; ring
  have zj : ∀ j, zSum T (p ^ (j + 3)) (p ^ (j + 3)) = 0 := by
    intro j
    induction j with
    | zero => exact z3
    | succ j ih => rw [cSer_coeff_succ, ih, show j + 3 + 1 = j + 4 by omega, sj j]; ring
  ext n
  simp only [cSer_coeff, coeff_qSer]
  rcases n with _ | _ | _ | j
  · simpa using z0
  · simpa using z1
  · simpa using z2
  · rw [zj j]; simp

/-! ### Kaufhold's polynomial -/

/-- Kaufhold's polynomial: `G₀ = 1`, `G_{b+1} = 1 − χpX + p³X² G_b`. -/
noncomputable def kaufG (p : ℕ) (χ : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | b + 1 => 1 - Polynomial.C (χ * p) * Polynomial.X +
      Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2 * kaufG p χ b

/-- `F_{α, B} = Σ_{i ≤ α} (p²X)^i G_{B−i}`. -/
noncomputable def kaufF (p : ℕ) (χ : ℂ) (α B : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (α + 1), (Polynomial.C ((p : ℂ) ^ 2) * Polynomial.X) ^ i * kaufG p χ (B - i)

/-- **Kaufhold's closed form**: `G_b = Σ_{j ≤ b} (p³X²)^j − χpX Σ_{j < b} (p³X²)^j`. -/
theorem kaufG_eq (p : ℕ) (χ : ℂ) (b : ℕ) :
    kaufG p χ b = ∑ j ∈ Finset.range (b + 1), (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j -
      Polynomial.C (χ * p) * Polynomial.X *
        ∑ j ∈ Finset.range b, (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j := by
  induction b with
  | zero => simp [kaufG]
  | succ b ih =>
    rw [kaufG, ih]
    simp only [geom_sum_succ]
    ring

theorem kaufG_coe_succ (p : ℕ) (χ : ℂ) (b : ℕ) :
    ((kaufG p χ (b + 1) : Polynomial ℂ) : PowerSeries ℂ) =
      1 - C (χ * p) * X + C ((p : ℂ) ^ 3) * X ^ 2 * (kaufG p χ b : PowerSeries ℂ) := by
  show Polynomial.coeToPowerSeries.ringHom (R := ℂ) (kaufG p χ (b + 1)) = _
  simp only [kaufG, map_sub, map_add, map_mul, map_one, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-! ### The conductor chain from `T₁ = (1, r, m₁)` -/

/-- `T₁[g^b] = (n, p^b r, p^{2b} m)`. -/
def chainT (p : ℕ) (T : ℤ × ℤ × ℤ) (b : ℕ) : ℤ × ℤ × ℤ :=
  (T.1, (p : ℤ) ^ b * T.2.1, (p : ℤ) ^ (2 * b) * T.2.2)

omit hp in
theorem discT_chainT (T : ℤ × ℤ × ℤ) (b : ℕ) :
    discT (chainT p T b) = (p : ℤ) ^ (2 * b) * discT T := by
  unfold discT chainT; ring

theorem cSer_chain_succ (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1) (b : ℕ) :
    cSer (chainT p T (b + 1)) p = qSer p + C ((p : ℂ) ^ 3) * X ^ 2 * cSer (chainT p T b) p := by
  have e : chainT p T (b + 1) = ((chainT p T b).1, p * (chainT p T b).2.1,
      p ^ 2 * (chainT p T b).2.2) := by
    simp only [chainT, Prod.mk.injEq, true_and]; constructor <;> ring
  rw [e]; exact cSer_sublattice _ hn

/-- **The base**: `(1 − χpX) c_{T₁} = Q` when `p ∤ n`, `p² ∤ Δ(T₁)`, `χ = (Δ(T₁)/p)`. -/
theorem cSer_base (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1)
    (hD2 : ¬ (p : ℤ) ^ 2 ∣ discT T) :
    (1 - C ((quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ) * p) * X) * cSer T p =
      qSer p := by
  by_cases hD : (p : ℤ) ∣ discT T
  · have h0 : ((discT T : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hD
    rw [cSer_ramified hp2 T hn hD hD2, h0, quadraticChar_zero]; simp
  · have h0 : ((discT T : ℤ) : ZMod p) ≠ 0 := fun h ↦ hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have hsq := quadraticChar_sq_one h0
    set χ := quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p)
    have hsqC : ((χ : ℂ)) ^ 2 = 1 := by exact_mod_cast hsq
    rw [cSer_good hp2 T hD, qSer]
    have : C ((χ : ℂ) * p) * C ((χ : ℂ) * p) = C ((p : ℂ) ^ 2) := by
      rw [← map_mul]; congr 1; linear_combination (p : ℂ) ^ 2 * hsqC
    linear_combination (-(X : PowerSeries ℂ) ^ 2) * this

/-- **The chain times `1 − χpX` is `Q·G_b`.** -/
theorem chain_mul (hp2 : p ≠ 2) (T : ℤ × ℤ × ℤ) (hn : ¬ (p : ℤ) ∣ T.1)
    (hD2 : ¬ (p : ℤ) ^ 2 ∣ discT T) (b : ℕ) :
    (1 - C ((quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ) * p) * X) *
      cSer (chainT p T b) p =
        qSer p * (kaufG p (quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ) b : PowerSeries ℂ) := by
  set χ : ℂ := (quadraticChar (ZMod p) ((discT T : ℤ) : ZMod p) : ℂ)
  induction b with
  | zero =>
    have e : chainT p T 0 = T := by simp [chainT]
    rw [e, cSer_base hp2 T hn hD2]; simp [kaufG]
  | succ b ih =>
    rw [cSer_chain_succ T hn, kaufG_coe_succ]
    linear_combination (C ((p : ℂ) ^ 3) * X ^ 2) * ih

/-! ### Kaufhold's identity for every `T` at odd `p` -/

/-- **Kaufhold's polynomial, every `T`, odd `p`.** For `T = p^α T₀`, `T₀` primitive at `p`,
`Δ(T₀) = p^{2β} Δ₁` with `p² ∤ Δ₁` and `χ = (Δ₁/p)` (zero when `p ∣ Δ₁`):
`(1 − χpX) L_p(T, X) = (1 − X)(1 − p²X²) F_{α, β+α}(X)`. -/
theorem kaufhold (hp2 : p ≠ 2) (T₀ : ℤ × ℤ × ℤ) (hT : ¬ AllDvd p T₀.2.2 T₀.1 T₀.2.1) (Δ₁ : ℤ)
    (β : ℕ) (hΔ : discT T₀ = (p : ℤ) ^ (2 * β) * Δ₁) (hΔ1 : ¬ (p : ℤ) ^ 2 ∣ Δ₁) (α : ℕ) :
    (1 - C ((quadraticChar (ZMod p) ((Δ₁ : ℤ) : ZMod p) : ℂ) * p) * X) *
      locSer (scaleContent ((p : ℤ) ^ α) T₀) p =
        (1 - X) * qSer p *
          (kaufF p (quadraticChar (ZMod p) ((Δ₁ : ℤ) : ZMod p) : ℂ) α (β + α) : PowerSeries ℂ) := by
  -- `T₁ = (1, r₀, n₀m₀ + (v² + v)Δ₁)` with `p^β = 2v + 1` has discriminant `Δ₁`.
  have hodd : Odd ((p : ℤ) ^ β) := by
    have := hp.out.odd_of_ne_two hp2
    exact (by exact_mod_cast this : Odd (p : ℤ)).pow
  obtain ⟨v, hv⟩ := hodd
  set T₁ : ℤ × ℤ × ℤ := (1, T₀.2.1, T₀.1 * T₀.2.2 + (v ^ 2 + v) * Δ₁) with hT₁
  have hT1 : discT T₁ = Δ₁ := by
    have hΔ' : T₀.2.1 ^ 2 - 4 * T₀.1 * T₀.2.2 = (2 * v + 1) ^ 2 * Δ₁ := by
      rw [← hv, ← pow_mul, mul_comm β 2]; exact hΔ
    simp only [discT, hT₁]
    linear_combination hΔ'
  have hn1 : ¬ (p : ℤ) ∣ T₁.1 := by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    exact hp.out.one_lt.ne' (by exact_mod_cast this)
  have hD2' : ¬ (p : ℤ) ^ 2 ∣ discT T₁ := hT1 ▸ hΔ1
  have hc : ∀ b, cSer (chainT p T₁ (b + 1)) p =
      qSer p + C ((p : ℂ) ^ 3) * X ^ 2 * cSer (chainT p T₁ b) p := cSer_chain_succ T₁ hn1
  have hdc : discT T₀ = discT (chainT p T₁ β) := by rw [discT_chainT, hT1, hΔ]
  have h0 : cSer T₀ p = cSer (chainT p T₁ β) p := by
    by_cases hn : (p : ℤ) ∣ T₀.1
    · by_cases hm : (p : ℤ) ∣ T₀.2.2
      · have hr : ¬ (p : ℤ) ∣ T₀.2.1 := fun hr ↦ hT ⟨hm, hn, hr⟩
        have hD : ¬ (p : ℤ) ∣ discT T₀ := by
          intro h
          apply hr
          have h2 : (p : ℤ) ∣ T₀.2.1 ^ 2 := by
            have : T₀.2.1 ^ 2 = discT T₀ + 4 * T₀.1 * T₀.2.2 := by unfold discT; ring
            rw [this]; exact dvd_add h (Dvd.dvd.mul_right (Dvd.dvd.mul_left hn _) _)
          exact (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h2
        have hβ : β = 0 := by
          by_contra hβ
          apply hD
          rw [hΔ]
          exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
        subst hβ
        have e : chainT p T₁ 0 = T₁ := by simp [chainT]
        have hD1 : ¬ (p : ℤ) ∣ discT T₁ := by
          rw [hT1]; simpa [hΔ] using hD
        rw [e, cSer_good hp2 T₀ hD, cSer_good hp2 T₁ hD1, hT1, hΔ]
        simp
      · rw [← cSer_swap]
        exact cSer_eq_of_disc hp2 _ _ hm hn1 (by rw [discT_swap]; exact hdc)
    · exact cSer_eq_of_disc hp2 _ _ hn hn1 hdc
  have hcm := chain_mul hp2 T₁ hn1 hD2'
  simp only [hT1] at hcm
  set χ : ℂ := (quadraticChar (ZMod p) ((Δ₁ : ℤ) : ZMod p) : ℂ)
  have hF : ((kaufF p χ α (β + α) : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ i ∈ Finset.range (α + 1), C ((p : ℂ) ^ 2) ^ i * X ^ i *
        (kaufG p χ (β + α - i) : PowerSeries ℂ) := by
    show Polynomial.coeToPowerSeries.ringHom (R := ℂ) (kaufF p χ α (β + α)) = _
    simp only [kaufF, map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, mul_pow]
  have key : ∀ i, (1 - C (χ * p) * X) * (C ((p : ℂ) ^ 2) ^ i * X ^ i *
      cSer (chainT p T₁ (β + α - i)) p) = qSer p * (C ((p : ℂ) ^ 2) ^ i * X ^ i *
        (kaufG p χ (β + α - i) : PowerSeries ℂ)) := by
    intro i
    rw [show (1 - C (χ * p) * X) * (C ((p : ℂ) ^ 2) ^ i * X ^ i *
      cSer (chainT p T₁ (β + α - i)) p) = C ((p : ℂ) ^ 2) ^ i * X ^ i *
        ((1 - C (χ * p) * X) * cSer (chainT p T₁ (β + α - i)) p) by ring, hcm]
    ring
  rw [locSer_eq, content_tower T₀ hT (fun b ↦ cSer (chainT p T₁ b) p) hc β h0 α, divSum,
    mul_left_comm, Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ key i), ← Finset.mul_sum, hF]
  ring

/-! ### Cohen's local factor -/

/-- `σ(n) = Σ_{i < n} P^i`, `P = p^{2k−3}`. -/
noncomputable def sigP (P : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, P ^ i

omit hp in
/-- **Cohen's `p`-factor**: at `x = p^{−k}`, `k = k' + 2`,
`p^{(2k−3)b} G_b(x) = σ_{2k−3}(p^b) − χ p^{k−2} σ_{2k−3}(p^{b−1})`. -/
theorem cohen_G (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (b : ℕ) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ b * (kaufG p χ b).eval x =
      sigP ((p : ℂ) ^ (2 * k' + 1)) (b + 1) - χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) b := by
  induction b with
  | zero => simp [kaufG, sigP]
  | succ b ih =>
    simp only [kaufG, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    simp only [sigP, Finset.sum_range_succ _ (b + 1)] at ih ⊢
    rw [Finset.sum_range_succ _ b] at ih ⊢
    linear_combination ih + (((p : ℂ) ^ (2 * k' + 1)) ^ b * (kaufG p χ b).eval x *
      ((p : ℂ) ^ (k' + 2) * x + 1) - χ * (p : ℂ) ^ k' * ((p : ℂ) ^ (2 * k' + 1)) ^ b) * hx

omit hp in
/-- **Cohen's local factor**: `p^{(2k−3)B} F_{α,B}(p^{−k}) = Σ_{i ≤ α} p^{(k−1)i}·[σ_{2k−3}(p^{B−i})
− χp^{k−2}σ_{2k−3}(p^{B−i−1})]`, the `p`-part of Maass's `Σ_{d ∣ e} d^{k−1} H(k − 1, N/d²)`. -/
theorem cohen_F (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (α B : ℕ)
    (hαB : α ≤ B) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ B * (kaufF p χ α B).eval x =
      ∑ i ∈ Finset.range (α + 1), ((p : ℂ) ^ (k' + 1)) ^ i *
        (sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i + 1) -
          χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i)) := by
  rw [kaufF, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  have hi' : i ≤ B := by rw [Finset.mem_range] at hi; omega
  rw [← cohen_G χ k' x hx (B - i)]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hP : (p : ℂ) ^ (2 * k' + 1) * ((p : ℂ) ^ 2 * x) = (p : ℂ) ^ (k' + 1) := by
    linear_combination (p : ℂ) ^ (k' + 1) * hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [show i + j - i = j by omega, pow_add, ← hP, mul_pow]
  ring

end Series

end TauTrack.Siegel
