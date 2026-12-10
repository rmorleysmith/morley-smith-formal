module

public import TauTrack.SingularSeries.PluckerSingularSeries
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# S65 T1: the genus-`n` prime rule by the Veronese map

In degree `n`, the part of Siegel's singular series of `E⁽ⁿ⁾_k` with `ν(R) = p` runs over
`R = S/p` with `S` symmetric of rank one modulo `p`. Here, for every `n`, every prime `p` and every
coefficient matrix `A` (the quadratic form `Q_A(v) = Σ A_ij v_i v_j`; for a half-integral `T` take `A`
upper triangular with diagonal `t_ii` and entries `t_ij`), we prove

  `(p − 1) · Σ_{S symmetric, rank S = 1} e(⟨A, S⟩/p) = p · #{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)`,

with `⟨A, S⟩ = Σ A_ij S_ij` (`= tr(TS)`). Dividing by `p − 1` (the zeros of `Q_A` come in lines):
`S⁽ⁿ⁾_T(p) = p · #Q_T(𝔽_p) − #ℙⁿ⁻¹(𝔽_p)`, the point count of the quadric of `T`.

## Main results

* `rank_eq_one_iff_of_isSymm`: **a symmetric matrix over a field has rank one iff it is `λ vvᵗ`**
  with `λ ≠ 0`, `v ≠ 0` (the Veronese image of `K^× × (Kⁿ ∖ 0)`).
* `veronese_fibre`: `λ vvᵗ = μ wwᵗ` forces `w = c v`, `λ = μ c²`; so every fibre is a `K^×`-orbit.
* `card_veronese_fibre`, `sum_veronese`: the fibres over `ZMod p` have `p − 1` points, and
  `Σ_{(λ, v)} f(λ vvᵗ) = (p − 1) Σ_{rank one} f`.
* `pair_veronese`: `⟨A, λ vvᵗ⟩ = λ Q_A(v)`.
* `genus_prime_rule`: **the genus-`n` prime rule** above.
* `sum_sq_char`, `sum_diag_char`: `Σ_x e(bx²/p) = χ(b) g` and `Σ_v e(λQ(v)/p) = χ(λ)ⁿ χ(∏aᵢ) gⁿ`
  for a diagonal form, `g` the quadratic Gauss sum (Mathlib's `gaussSum`, `g² = χ(−1)p`).
* `genus_prime_rule_diag`: **the closed form**: for `p` odd and `Q = Σ aᵢvᵢ²` with all `aᵢ ≠ 0`,
  `S⁽ⁿ⁾_T(p) = χ((−1)^{n/2} ∏ aᵢ) p^{n/2} − 1` (`n` even) and `−1` (`n` odd): the coefficient of
  `X` in Katsurada's good factor `(1 − X)∏_{i ≤ n/2}(1 − p^{2i}X²)/(1 − χp^{n/2}X)`. Odd degrees
  see no character; each even degree brings the character of `(−1)^{n/2} det`.
* `plSum_eq_rankOne`: **genus two is the case `n = 2`**: `S_T(p)` of `SingularSeries/PluckerSingularSeries.lean`
  equals the rank-one sum with `⟨A_T, S⟩ = nS₀₀ + rS₀₁ + mS₁₁`; the Plücker residues `(b, c, x)` are
  the rank-one symmetric matrices `(c x; x b)`.

## Status

Done (30 Nov 2026): all of the above. Not done: the identification `ν(S/p) = p^{rank_𝔽_p S}` (the
elementary-divisor side, which makes the rank-one sum the `ν = p` part of Siegel's series in every
degree; in degree two it is `plSum_eq_rankOne`), and prime powers in degree `n ≥ 3`.
-/

@[expose] public section

open Matrix Finset

namespace TauTrack.Siegel

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- `λ vvᵗ`. -/
def veron (l : K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K := l • vecMulVec v v

theorem veron_apply (l : K) (v : Fin n → K) (i j : Fin n) : veron l v i j = l * (v i * v j) := by
  simp [veron, vecMulVec_apply]

theorem veron_isSymm (l : K) (v : Fin n → K) : (veron l v).IsSymm := by
  ext i j; simp only [transpose_apply, veron_apply]; ring

theorem rank_eq_finrank_span_col (S : Matrix (Fin n) (Fin n) K) :
    S.rank = Module.finrank K (Submodule.span K (Set.range S.col)) := rfl

theorem rank_veron {l : K} (hl : l ≠ 0) {v : Fin n → K} (hv : v ≠ 0) : (veron l v).rank = 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hcol : ∀ j, (veron l v).col j = (l * v j) • v := fun j ↦ by
    ext i; simp only [col_apply, veron_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hspan : Submodule.span K (Set.range (veron l v).col) = Submodule.span K {v} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hcol j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hc : l * v i₀ ≠ 0 := mul_ne_zero hl hi₀
      have hv' : v = (l * v i₀)⁻¹ • (veron l v).col i₀ := by
        rw [hcol, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hmem : (veron l v).col i₀ ∈ Submodule.span K (Set.range (veron l v).col) :=
        Submodule.subset_span ⟨i₀, rfl⟩
      have := Submodule.smul_mem _ (l * v i₀)⁻¹ hmem
      rwa [← hv'] at this
  rw [rank_eq_finrank_span_col, hspan, finrank_span_singleton hv]

/-- **A symmetric matrix of rank one is `λ vvᵗ`.** -/
theorem exists_veron_of_rank_one {S : Matrix (Fin n) (Fin n) K} (hS : S.IsSymm) (h1 : S.rank = 1) :
    ∃ l : K, l ≠ 0 ∧ ∃ v : Fin n → K, v ≠ 0 ∧ S = veron l v := by
  set V := Submodule.span K (Set.range S.col)
  have hS0 : ∃ j, S.col j ≠ 0 := by
    by_contra h
    push Not at h
    have : V = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact h j
    rw [rank_eq_finrank_span_col] at h1
    change Module.finrank K V = 1 at h1
    rw [this, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨j₀, hj₀⟩ := hS0
  set u := S.col j₀
  have huV : u ∈ V := Submodule.subset_span ⟨j₀, rfl⟩
  have hu0 : (⟨u, huV⟩ : V) ≠ 0 := fun h ↦ hj₀ (congrArg Subtype.val h)
  rw [rank_eq_finrank_span_col] at h1
  have hall := (finrank_eq_one_iff_of_ne_zero' (⟨u, huV⟩ : V) hu0).mp h1
  have hc : ∀ j, ∃ c : K, S.col j = c • u := fun j ↦ by
    obtain ⟨c, hc⟩ := hall ⟨S.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  choose c hc using hc
  have hent : ∀ i j, S i j = c j * u i := fun i j ↦ by
    have := congrFun (hc j) i; simpa [col_apply] using this
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hj₀ (funext h)
  have hsym : ∀ i j, c j * u i = c i * u j := fun i j ↦ by
    rw [← hent i j, ← hent j i]
    have := congrFun (congrFun hS i) j
    simpa [transpose_apply] using this.symm
  set l := c i₀ / u i₀
  have hS' : S = veron l u := by
    ext i j
    rw [hent, veron_apply]
    have := hsym i₀ j
    simp only [l]
    field_simp
    linear_combination u i * this
  refine ⟨l, fun hl ↦ hj₀ ?_, u, fun hu ↦ hi₀ (by rw [hu]; rfl), hS'⟩
  ext i
  have := congrFun (congrFun hS' i) j₀
  rw [veron_apply, hl, zero_mul] at this
  simpa [u, col_apply] using this

theorem rank_eq_one_iff_of_isSymm {S : Matrix (Fin n) (Fin n) K} (hS : S.IsSymm) :
    S.rank = 1 ↔ ∃ l : K, l ≠ 0 ∧ ∃ v : Fin n → K, v ≠ 0 ∧ S = veron l v :=
  ⟨exists_veron_of_rank_one hS, fun ⟨_, hl, _, hv, h⟩ ↦ h ▸ rank_veron hl hv⟩

/-- **The fibres of the Veronese map are `K^×`-orbits**: `λ vvᵗ = μ wwᵗ` gives `w = c v` with
`c ≠ 0` and `λ = μ c²`. -/
theorem veronese_fibre {l m : K} (hl : l ≠ 0) (hm : m ≠ 0) {v w : Fin n → K} (hv : v ≠ 0)
    (h : veron l v = veron m w) : ∃ c : K, c ≠ 0 ∧ w = c • v ∧ l = m * c ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
  have he : ∀ j, l * (v j * v i) = m * (w j * w i) := fun j ↦ by
    rw [← veron_apply, ← veron_apply, h]
  have hwi : w i ≠ 0 := by
    intro h0
    have := he i
    rw [h0, mul_zero, mul_zero] at this
    exact mul_ne_zero hl (mul_ne_zero hi hi) this
  refine ⟨l * v i / (m * w i), div_ne_zero (mul_ne_zero hl hi) (mul_ne_zero hm hwi), ?_, ?_⟩
  · ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -(he j)
  · have := he i
    field_simp
    linear_combination -this

end Field

/-! ## Over `𝔽_p` -/

section Prime

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

open Classical in
/-- The symmetric rank-one matrices modulo `p`. -/
noncomputable def rankOneSym (p n : ℕ) [Fact p.Prime] : Finset (Matrix (Fin n) (Fin n) (ZMod p)) :=
  univ.filter fun S ↦ S.IsSymm ∧ S.rank = 1

open Classical in
/-- The Veronese domain `𝔽_p^× × (𝔽_pⁿ ∖ 0)`. -/
noncomputable def veronDom (p n : ℕ) [Fact p.Prime] : Finset (ZMod p × (Fin n → ZMod p)) :=
  (univ.filter fun l : ZMod p ↦ l ≠ 0) ×ˢ (univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0)

theorem mem_veronDom {x : ZMod p × (Fin n → ZMod p)} : x ∈ veronDom p n ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  simp [veronDom]

theorem veron_mem_rankOneSym {x : ZMod p × (Fin n → ZMod p)} (hx : x ∈ veronDom p n) :
    veron x.1 x.2 ∈ rankOneSym p n := by
  rw [mem_veronDom] at hx
  simp only [rankOneSym, mem_filter, mem_univ, true_and]
  exact ⟨veron_isSymm _ _, rank_veron hx.1 hx.2⟩

open Classical in
/-- **Each fibre of the Veronese map has `p − 1` points.** -/
theorem card_veronese_fibre {S : Matrix (Fin n) (Fin n) (ZMod p)} (hS : S ∈ rankOneSym p n) :
    #((veronDom p n).filter fun x ↦ veron x.1 x.2 = S) = p - 1 := by
  simp only [rankOneSym, mem_filter, mem_univ, true_and] at hS
  obtain ⟨l₀, hl₀, v₀, hv₀, rfl⟩ := exists_veron_of_rank_one hS.1 hS.2
  rw [← ZMod.card_units p, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun c _ ↦ (l₀ * ((c : ZMod p)⁻¹) ^ 2, (c : ZMod p) • v₀)) ?_ ?_ ?_
  · intro c _
    simp only [mem_filter, mem_veronDom]
    refine ⟨⟨mul_ne_zero hl₀ (pow_ne_zero _ (inv_ne_zero c.ne_zero)), smul_ne_zero c.ne_zero hv₀⟩, ?_⟩
    ext i j
    simp only [veron_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · intro c _ c' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by by_contra h'; push Not at h'; exact hv₀ (funext h')
    have := congrFun h.2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Units.ext (mul_right_cancel₀ hi this)
  · intro x hx
    simp only [mem_filter, mem_veronDom] at hx
    obtain ⟨⟨hx1, hx2⟩, hxS⟩ := hx
    obtain ⟨c, hc, hw, hlc⟩ := veronese_fibre hx1 hl₀ hx2 hxS
    -- `x.2 = ...`: invert the roles
    obtain ⟨c', hc', hw', hl'⟩ := veronese_fibre hl₀ hx1 hv₀ hxS.symm
    refine ⟨Units.mk0 c' hc', mem_univ _, Prod.ext ?_ ?_⟩
    · simp only [Units.val_mk0]
      rw [hl']; field_simp
    · simp only [Units.val_mk0]; exact hw'.symm

open Classical in
/-- **`Σ_{(λ, v)} f(λ vvᵗ) = (p − 1) Σ_{rank one} f`.** -/
theorem sum_veronese (f : Matrix (Fin n) (Fin n) (ZMod p) → ℂ) :
    ∑ x ∈ veronDom p n, f (veron x.1 x.2) = ((p : ℂ) - 1) * ∑ S ∈ rankOneSym p n, f S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ veron x.1 x.2) (t := rankOneSym p n)
    (fun x hx ↦ veron_mem_rankOneSym hx), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    card_veronese_fibre hS, nsmul_eq_mul]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  push_cast [hp1]
  ring

/-- `⟨A, S⟩ = Σ A_ij S_ij` (`= tr(TS)` for `S` symmetric and `A` the coefficients of `T`). -/
def pairA (A S : Matrix (Fin n) (Fin n) (ZMod p)) : ZMod p := ∑ i, ∑ j, A i j * S i j

/-- `Q_A(v) = Σ A_ij v_i v_j`. -/
def quadA (A : Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → ZMod p) : ZMod p :=
  ∑ i, ∑ j, A i j * (v i * v j)

theorem pair_veronese (A : Matrix (Fin n) (Fin n) (ZMod p)) (l : ZMod p) (v : Fin n → ZMod p) :
    pairA A (veron l v) = l * quadA A v := by
  simp only [pairA, quadA, veron_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem sum_units_char (y : ZMod p) :
    ∑ l ∈ (univ.filter fun l : ZMod p ↦ l ≠ 0), (ZMod.stdAddChar (l * y) : ℂ) =
      (if y = 0 then (p : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) y
    (ZMod.isPrimitive_stdAddChar p)
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun l : ZMod p ↦ l ≠ 0)] at h
  have h0 : ∑ l ∈ (univ.filter fun l : ZMod p ↦ ¬ l ≠ 0), (ZMod.stdAddChar (l * y) : ℂ) = 1 := by
    rw [Finset.sum_eq_single 0 (fun b hb hb0 ↦ by simp at hb; exact absurd hb hb0) (by simp)]
    simp
  rw [h0, ZMod.card] at h
  rw [eq_sub_iff_add_eq, h]
  split_ifs <;> simp

open Classical in
/-- **The genus-`n` prime rule**: `(p − 1) Σ_{rank one} e(⟨A, S⟩/p) = p #{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)`. -/
theorem genus_prime_rule (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    ((p : ℂ) - 1) * ∑ S ∈ rankOneSym p n, (ZMod.stdAddChar (pairA A S) : ℂ) =
      p * #((univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0).filter fun v ↦ quadA A v = 0) -
        ((p : ℂ) ^ n - 1) := by
  rw [← sum_veronese (fun S ↦ (ZMod.stdAddChar (pairA A S) : ℂ)), veronDom, Finset.sum_product_right]
  simp only [pair_veronese]
  rw [Finset.sum_congr rfl fun v _ ↦ sum_units_char (quadA A v), Finset.sum_sub_distrib,
    Finset.sum_const, ← Finset.sum_filter, Finset.sum_const]
  have hcard : #(univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0) = p ^ n - 1 := by
    rw [Finset.filter_ne' univ (0 : Fin n → ZMod p), Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  have hp1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  push_cast [hp1]
  ring

end Prime

/-! ## The closed form for a diagonal form: Gauss sums -/

section Diagonal

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem addChar_sum {ι : Type*} (ψ : AddChar (ZMod p) ℂ) (s : Finset ι) (c : ι → ZMod p) :
    ψ (∑ i ∈ s, c i) = ∏ i ∈ s, ψ (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem quadA_diagonal (a : Fin n → ZMod p) (v : Fin n → ZMod p) :
    quadA (diagonal a) v = ∑ i, a i * v i ^ 2 := by
  unfold quadA
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [diagonal_apply_ne _ (Ne.symm hj), zero_mul])
    (by simp), diagonal_apply_eq]
  ring

/-- The quadratic character with values in `ℂ`. -/
noncomputable def chiC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem chiC_apply (x : ZMod p) : chiC p x = (quadraticChar (ZMod p) x : ℂ) := rfl

theorem chiC_isQuadratic : (chiC p).IsQuadratic := (quadraticChar_isQuadratic _).comp _

theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp2

theorem chiC_ne_one (hp2 : p ≠ 2) : chiC p ≠ 1 := by
  exact (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (ringChar_ne_two hp2))

theorem chiC_sq {x : ZMod p} (hx : x ≠ 0) : chiC p x * chiC p x = 1 := by
  rw [chiC_apply, ← Int.cast_mul, ← map_mul, ← sq, quadraticChar_sq_one' hx, Int.cast_one]

/-- `g = Σ_x χ(x) e(x/p)`, the quadratic Gauss sum. -/
noncomputable def gaussQ (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiC p) ZMod.stdAddChar

/-- **`Σ_x e(bx²/p) = χ(b) g`** for `b ≠ 0`, `p` odd. -/
theorem sum_sq_char (hp2 : p ≠ 2) {b : ZMod p} (hb : b ≠ 0) :
    ∑ x : ZMod p, (ZMod.stdAddChar (b * x ^ 2) : ℂ) = chiC p b * gaussQ p := by
  classical
  have hfib : ∑ x : ZMod p, (ZMod.stdAddChar (b * x ^ 2) : ℂ) =
      ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℂ) + 1) * ZMod.stdAddChar (b * y) := by
    rw [← Finset.sum_fiberwise univ (fun x : ZMod p ↦ x ^ 2)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have h := quadraticChar_card_sqrts (ringChar_ne_two hp2) y
    have : (univ.filter fun x : ZMod p ↦ x ^ 2 = y) = {x : ZMod p | x ^ 2 = y}.toFinset := by
      ext; simp
    rw [this]
    exact_mod_cast h
  rw [hfib]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ y : ZMod p, (ZMod.stdAddChar (b * y) : ℂ) = 0 := by
    calc ∑ y : ZMod p, (ZMod.stdAddChar (b * y) : ℂ) = ∑ y : ZMod p, (ZMod.stdAddChar (y * b) : ℂ) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm]
      _ = 0 := by
          rw [AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) b
            (ZMod.isPrimitive_stdAddChar p)]
          simp [hb]
  rw [h0, add_zero]
  have hg := gaussSum_mulShift (chiC p) (ZMod.stdAddChar) (Units.mk0 b hb)
  simp only [Units.val_mk0] at hg
  have hshift : gaussSum (chiC p) (AddChar.mulShift ZMod.stdAddChar b) =
      ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar (b * y) := by
    simp only [gaussSum, AddChar.mulShift_apply, chiC_apply]
  rw [← hshift, gaussQ, ← hg, ← mul_assoc, chiC_sq hb, one_mul]

theorem sum_diag_char (hp2 : p ≠ 2) (a : Fin n → ZMod p) (ha : ∀ i, a i ≠ 0) {l : ZMod p}
    (hl : l ≠ 0) :
    ∑ v : Fin n → ZMod p, (ZMod.stdAddChar (l * quadA (diagonal a) v) : ℂ) =
      chiC p l ^ n * chiC p (∏ i, a i) * gaussQ p ^ n := by
  rw [Finset.sum_congr rfl fun v _ ↦ by rw [quadA_diagonal, Finset.mul_sum, addChar_sum]]
  rw [← Fintype.prod_sum (fun i x ↦ (ZMod.stdAddChar (l * (a i * x ^ 2)) : ℂ))]
  rw [Finset.prod_congr rfl fun i _ ↦ (show ∑ x : ZMod p, (ZMod.stdAddChar (l * (a i * x ^ 2)) : ℂ) =
      chiC p (l * a i) * gaussQ p by
    simp only [← mul_assoc]; exact sum_sq_char hp2 (mul_ne_zero hl (ha i)))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← map_prod]

theorem sum_units_chi_pow (hp2 : p ≠ 2) (n : ℕ) :
    ∑ l ∈ (univ.filter fun l : ZMod p ↦ l ≠ 0), chiC p l ^ n =
      if Even n then (p : ℂ) - 1 else 0 := by
  classical
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [Finset.sum_congr rfl fun l hl ↦ by
      rw [show k + k = 2 * k by ring, pow_mul, sq, chiC_sq (Finset.mem_filter.mp hl).2, one_pow]]
    rw [Finset.sum_const, Finset.filter_ne' univ (0 : ZMod p), Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    push_cast [hp1]; ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    rw [Finset.sum_congr rfl fun l hl ↦ by
      rw [pow_succ, pow_mul, sq, chiC_sq (Finset.mem_filter.mp hl).2, one_pow, one_mul]]
    rw [Finset.filter_ne' univ (0 : ZMod p), Finset.sum_erase_eq_sub (mem_univ _),
      MulChar.sum_eq_zero_of_ne_one (chiC_ne_one hp2), MulChar.map_zero, sub_zero]

open Classical in
/-- **The genus-`n` prime factor of a diagonal form**, `p` odd, `a_i ≠ 0`:
`S⁽ⁿ⁾_T(p) = χ((−1)^{n/2} ∏ aᵢ) p^{n/2} − 1` for `n` even and `−1` for `n` odd. These are the
coefficients of `X` in Katsurada's good factors `(1 − X)∏(1 − p^{2i}X²)/(1 − χp^{n/2}X)`. -/
theorem genus_prime_rule_diag (hp2 : p ≠ 2) (a : Fin n → ZMod p) (ha : ∀ i, a i ≠ 0) :
    ∑ S ∈ rankOneSym p n, (ZMod.stdAddChar (pairA (diagonal a) S) : ℂ) =
      if Even n then chiC p ((-1) ^ (n / 2) * ∏ i, a i) * (p : ℂ) ^ (n / 2) - 1 else -1 := by
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hp.out.one_lt.ne'
  refine mul_left_cancel₀ hp1 ?_
  rw [← sum_veronese (fun S ↦ (ZMod.stdAddChar (pairA (diagonal a) S) : ℂ)), veronDom,
    Finset.sum_product]
  simp only [pair_veronese]
  -- remove `v = 0`
  have hrem : ∀ l : ZMod p, l ≠ 0 →
      ∑ v ∈ (univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0),
        (ZMod.stdAddChar (l * quadA (diagonal a) v) : ℂ) =
      chiC p l ^ n * chiC p (∏ i, a i) * gaussQ p ^ n - 1 := by
    intro l hl
    rw [← sum_diag_char hp2 a ha hl, Finset.filter_ne' univ (0 : Fin n → ZMod p),
      Finset.sum_erase_eq_sub (mem_univ _)]
    simp [quadA]
  rw [Finset.sum_congr rfl fun l hl ↦ hrem l (Finset.mem_filter.mp hl).2, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_units_chi_pow hp2, Finset.sum_const,
    Finset.filter_ne' univ (0 : ZMod p), Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one]
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    have : 1 ≤ p := hp.out.one_lt.le
    push_cast [this]; ring
  rw [hcast]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    have hk : (k + k) / 2 = k := by omega
    rw [hk, show gaussQ p ^ (k + k) = (gaussQ p ^ 2) ^ k by ring, gaussQ,
      gaussSum_sq (χ := chiC p) (chiC_ne_one hp2) chiC_isQuadratic (ZMod.isPrimitive_stdAddChar p), ZMod.card,
      map_mul, map_pow, mul_pow]
    ring
  · ring

end Diagonal

/-! ## Genus two is the case `n = 2` -/

section GenusTwo

variable {p : ℕ} [hp : Fact p.Prime]

/-- The coefficient matrix of `T = (n, r, m)`: `⟨A_T, S⟩ = n S₀₀ + r S₀₁ + m S₁₁`. -/
def coeffT (p : ℕ) (T : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(T.1 : ZMod p), (T.2.1 : ZMod p); 0, (T.2.2 : ZMod p)]

open Classical in
/-- **The genus-two singular series at `p` is the `n = 2` rank-one sum**: the Plücker residues
`(b, c, x)` mod `p` are the rank-one symmetric matrices `(c x; x b)`. -/
theorem plSum_eq_rankOne (T : ℤ × ℤ × ℤ) :
    plSum T p = ∑ S ∈ rankOneSym p 2, (ZMod.stdAddChar (pairA (coeffT p T) S) : ℂ) := by
  set n : ZMod p := (T.1 : ZMod p)
  set r : ZMod p := (T.2.1 : ZMod p)
  set m : ZMod p := (T.2.2 : ZMod p)
  have h1 : plSum T p = ∑ v : ZMod p × ZMod p × ZMod p,
      if IsCone v then (ZMod.stdAddChar (m * v.1 + n * v.2.1 + r * v.2.2) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold plTerm
    rw [propext (plCond_prime_iff v.1 v.2.1 v.2.2)]
    unfold IsCone
    split_ifs
    · rw [one_mul, ePh_eq_stdAddChar]
      simp only [m, n, r]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    · rfl
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v ↦ !![v.2.1, v.2.2; v.2.2, v.1]) (fun S ↦ (S 1 1, S 0 0, S 0 1))
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨_, hv0, hvc⟩ := hv
    simp only [rankOneSym, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsym : (!![v.2.1, v.2.2; v.2.2, v.1] : Matrix (Fin 2) (Fin 2) (ZMod p)).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine ⟨hsym, (rank_eq_one_iff_of_isSymm hsym).mpr ?_⟩
    by_cases hc : v.2.1 = 0
    · have hx : v.2.2 = 0 := by
        have : v.2.2 ^ 2 = 0 := by rw [← hvc, hc, mul_zero]
        exact (pow_eq_zero_iff two_ne_zero).mp this
      have hb : v.1 ≠ 0 := fun hb ↦ hv0 ⟨hb, hc, hx⟩
      refine ⟨v.1, hb, ![0, 1], fun h ↦ by simpa using congrFun h 1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [veron_apply, hc, hx]
    · refine ⟨v.2.1, hc, ![1, v.2.2 / v.2.1], fun h ↦ by simpa using congrFun h 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [veron_apply]
      · field_simp
      · field_simp
      · field_simp; linear_combination hvc
  · intro S hS
    simp only [rankOneSym, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨l, hl, w, hw, rfl⟩ := exists_veron_of_rank_one hS.1 hS.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h ↦ ?_, by simp only [veron_apply]; ring⟩
    simp only [veron_apply] at h
    apply hw
    have h0 : w 0 = 0 := by
      have := h.2.1; simpa [hl] using this
    have h1 : w 1 = 0 := by
      have := h.1; simpa [hl] using this
    ext i; fin_cases i <;> simp [h0, h1]
  · intro v _; simp
  · intro S hS
    simp only [rankOneSym, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have h10 : S 1 0 = S 0 1 := by
      have := congrFun (congrFun hS.1 0) 1; simpa [transpose_apply] using this
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
  · intro v _
    congr 1
    simp only [pairA, coeffT, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, n, r, m]
    simp
    ring

end GenusTwo

end TauTrack.Siegel
