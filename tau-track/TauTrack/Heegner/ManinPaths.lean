module

public import TauTrack.Heegner.BirchManin
public import TauTrack.ManinSymbols.LinearSystem
public import TauTrack.Manin.Level11Lattice
public import Mathlib.Tactic

/-!
# Manin symbols at a prime level: reductions, Farey paths and twisted sums

Let `N` be an odd prime and `f` a weight-2 cusp form on `Γ₀(N)` with `T₂ f = e f`. S52's
`stdSym f j` are the `N + 1` Manin symbols of `f` (`ManinSymbols/LinearSystem.lean`), and a list of S52 `Line`s
is a certificate for a linear relation among them. This file adds the pieces that turn the
Birch–Manin formula (`BirchManin.lean`) into exact statements about twisted central values.

* `evalForm_eq_zero_of_certCheck`: a certificate that passes `certCheck` proves that its target,
  any integer linear form in the symbols, vanishes.
* `reduce_of_redCheck`: certificates for `D·Y_j = a_j Y_{i₁} + b_j Y_{i₂}` for every `j ≤ N`
  (a **reduction** of all symbols to two of them).
* `exists_stdSym_eq`: every Manin symbol `∫_{g0}^{g∞} f` (`g ∈ SL₂(ℤ)`) is one of the `stdSym`.
* `ne_zero_of_reduce`, `stdSym_ne_zero_of_reduce`: **if `f ≠ 0` and every symbol satisfies
  `D·Y_j = a_j u + b_j w`, then `u ≠ 0`.** Otherwise every symbol, hence every period, lies in
  `ℤ·(w/D)`, and `Manin/Level11Lattice`'s theorem (a weight-2 cusp form with cyclic periods is
  zero) applies.
* `Step`, `chainOk`, `cuspIntegral_eq_of_chainOk`: **Farey paths.** For `p'q − pq' = 1`,
  `∫_{p/q}^{p'/q'} f` is the symbol of the matrix `(p' p; q' q)`, which is `stdSym` of the point
  `(q' : q)`. A checked chain of such steps from `0` to `a/m` computes `∫₀^{a/m} f`.
* `fareySteps`: the Farey path from `0` to `a/m` by the Euclidean algorithm, computed (and then
  checked by `chainOk`) in the kernel.
* `twistSum_eq`: for a character with integer values `v`, the Birch–Manin sum
  `∑_a ψ(a) ∫₀^{a/m} f` is the linear form `twistList v paths` in the symbols.
* `mul_evalForm_eq_of_reduce`: a reduction evaluates any linear form as
  `A·Y_{i₁} + B·Y_{i₂}` with integers `A`, `B` computed by the kernel.

Sources: Manin (1972) for the symbols and the Farey-path (continued fraction) evaluation of
`∫₀^{a/m}`; Cremona, *Algorithms for modular elliptic curves*, §2.2–§2.8 (from memory), for the
reduction of the symbols modulo the relations.

Lane D, S79 (8 Dec 2026).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN TauTrack.ManinSymbols
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Heegner.ManinPaths

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Certificates for arbitrary targets -/

/-- A certificate `cert` for the linear form `t`: the lines are correct, all indices are at most
`N`, and the lines add up to `t`. -/
def certCheck (N : ℕ) (e : ℤ) (cert : List Line) (t : List (ℕ × ℤ)) : Bool :=
  cert.all (Line.ok N) && (cert.flatMap (Line.form e) ++ t).all (fun q ↦ decide (q.1 < N + 1)) &&
    (List.range (N + 1)).all fun i ↦ coeffAt (cert.flatMap (Line.form e)) i == coeffAt t i

variable {N : ℕ} (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) [Fact N.Prime]

/-- **A checked certificate proves its target.** -/
theorem evalForm_eq_zero_of_certCheck [NeZero N] (hN2 : N ≠ 2) {e : ℤ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = (e : ℂ) • res f)
    (cert : List Line) (t : List (ℕ × ℤ)) (h : certCheck N e cert t = true) :
    evalForm (stdSym f) t = 0 := by
  simp only [certCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at h
  obtain ⟨⟨hok, hidx⟩, hsum⟩ := h
  have hzero : evalForm (stdSym f) (cert.flatMap (Line.form e)) = 0 := by
    clear hidx hsum
    induction cert with
    | nil => simp [evalForm]
    | cons l cert ih =>
      rw [List.flatMap_cons, evalForm_append,
        Line.evalForm_eq_zero f hN2 hT l (hok l List.mem_cons_self),
        ih fun l' hl' ↦ hok l' (List.mem_cons_of_mem _ hl'), add_zero]
  rw [evalForm_eq_sum (stdSym f) (N + 1) t fun q hq ↦ hidx q (List.mem_append_right _ hq),
    ← hzero, evalForm_eq_sum (stdSym f) (N + 1) _ fun q hq ↦ hidx q (List.mem_append_left _ hq)]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hsum i (Finset.mem_range.mp hi)]

/-! ## Reductions to two symbols -/

/-- The check that `certs[j]` proves `D·Y_j = a_j Y_{i₁} + b_j Y_{i₂}`, `(a_j, b_j) = coefs[j]`. -/
def redCheck (N : ℕ) (e D : ℤ) (i₁ i₂ : ℕ) (certs : List (List Line)) (coefs : List (ℤ × ℤ))
    (j : ℕ) : Bool :=
  certCheck N e (certs.getD j []) [(j, D), (i₁, -(coefs.getD j (0, 0)).1),
    (i₂, -(coefs.getD j (0, 0)).2)]

theorem reduce_of_redCheck [NeZero N] (hN2 : N ≠ 2) {e : ℤ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = (e : ℂ) • res f)
    {D : ℤ} {i₁ i₂ : ℕ} {certs : List (List Line)} {coefs : List (ℤ × ℤ)} {j : ℕ}
    (h : redCheck N e D i₁ i₂ certs coefs j = true) :
    (D : ℂ) * stdSym f j = ((coefs.getD j (0, 0)).1 : ℂ) * stdSym f i₁ +
      ((coefs.getD j (0, 0)).2 : ℂ) * stdSym f i₂ := by
  have h0 := evalForm_eq_zero_of_certCheck f hN2 hT _ _ h
  simp only [evalForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg] at h0
  linear_combination h0

/-! ## Every Manin symbol is a standard one -/

theorem rowSym_one_val [NeZero N] (x : ZMod N) :
    rowSym f ((1 : ℤ) : ZMod N) (((x.val : ℕ) : ℤ) : ZMod N) =
      LevelN.sym f (rowMat (x.val : ℤ)) := by
  have h1 : ((1 : ℤ) : ZMod N) ≠ 0 := by simp
  simp only [rowSym, h1, ↓reduceIte]
  simp

/-- **Every symbol `∫_{g0}^{g∞} f` is one of the `N + 1` standard symbols.** -/
theorem exists_stdSym_eq [NeZero N] (g : SL(2, ℤ)) : ∃ j ≤ N, LevelN.sym f g = stdSym f j := by
  rw [sym_eq_rowSym f g]
  by_cases hc : ((g 1 0 : ℤ) : ZMod N) = 0
  · refine ⟨N, le_rfl, ?_⟩
    simp [rowSym, hc, stdSym, intSym]
  · set x := ((g 1 1 : ℤ) : ZMod N) / ((g 1 0 : ℤ) : ZMod N)
    have hx : x.val ≠ N := (ZMod.val_lt x).ne
    refine ⟨x.val, (ZMod.val_lt x).le, ?_⟩
    simp only [stdSym, hx, ↓reduceIte, intSym]
    rw [rowSym_one_val f x]
    simp only [rowSym, hc, ↓reduceIte, x]

/-- **A reduction makes its first vector nonzero**: if `D ≠ 0`, every standard symbol satisfies
`D·Y_j = a_j u + b_j w`, and `f ≠ 0`, then `u ≠ 0`. -/
theorem ne_zero_of_reduce [NeZero N] (hf : f ≠ 0) {D : ℤ} (hD : D ≠ 0) {u w : ℂ}
    (a b : ℕ → ℤ) (hred : ∀ j ≤ N, (D : ℂ) * stdSym f j = a j * u + b j * w) : u ≠ 0 := by
  intro h0
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  set ν := w / D
  have hmem : ∀ j ≤ N, stdSym f j ∈ AddSubgroup.zmultiples ν := by
    intro j hj
    refine ⟨b j, ?_⟩
    have h := hred j hj
    rw [h0, mul_zero, zero_add] at h
    simp only [ν, zsmul_eq_mul]
    field_simp
    linear_combination -h
  obtain ⟨μ, hμ, hνμ⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ ν ∈ AddSubgroup.zmultiples μ := by
    by_cases hν : ν = 0
    · exact ⟨1, one_ne_zero, by rw [hν]; exact zero_mem _⟩
    · exact ⟨ν, hν, AddSubgroup.mem_zmultiples ν⟩
  have hle : AddSubgroup.closure (Set.range (LevelN.sym f)) ≤ AddSubgroup.zmultiples μ := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨j, hj, he⟩ := exists_stdSym_eq f g
    rw [he]
    exact (AddSubgroup.zmultiples_le.mpr hνμ) (hmem j hj)
  exact hf (TauTrack.Manin.CuspForm.eq_zero_of_periods_mem_zmultiples (Γ := Gamma0 N) f hμ
    fun σ _ ↦ hle (cuspIntegral_mem_closure_sym f _ _))

/-- **A reduction makes the first basis symbol nonzero**: `ne_zero_of_reduce` with
`u = Y_{i₁}`, `w = Y_{i₂}`. -/
theorem stdSym_ne_zero_of_reduce [NeZero N] (hf : f ≠ 0) {D : ℤ} (hD : D ≠ 0) {i₁ i₂ : ℕ}
    (a b : ℕ → ℤ) (hred : ∀ j ≤ N, (D : ℂ) * stdSym f j = a j * stdSym f i₁ + b j * stdSym f i₂) :
    stdSym f i₁ ≠ 0 :=
  ne_zero_of_reduce f hf hD a b hred

omit [Fact N.Prime] in
/-- **A reduction evaluates a linear form**: `D·∑ cᵢ Yᵢ = A·Y_{i₁} + B·Y_{i₂}`. -/
theorem mul_evalForm_eq_of_reduce {D : ℤ} {i₁ i₂ : ℕ} (a b : ℕ → ℤ) (Y : ℕ → ℂ)
    (hred : ∀ j ≤ N, (D : ℂ) * Y j = a j * Y i₁ + b j * Y i₂) (l : List (ℕ × ℤ))
    (hl : ∀ q ∈ l, q.1 ≤ N) :
    (D : ℂ) * evalForm Y l = ((l.map fun q ↦ q.2 * a q.1).sum : ℤ) * Y i₁ +
      ((l.map fun q ↦ q.2 * b q.1).sum : ℤ) * Y i₂ := by
  induction l with
  | nil => simp [evalForm]
  | cons q l ih =>
    have hq := hred q.1 (hl q List.mem_cons_self)
    have ih' := ih fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
    simp only [evalForm, List.map_cons, List.sum_cons] at ih' ⊢
    push_cast at ih' ⊢
    linear_combination (q.2 : ℂ) * hq + ih'

/-! ## Farey paths -/

/-- One step of a Farey path, from `p/q` to `p'/q'`, with the sign `s` and the index `j` of the
symbol it equals. -/
structure Step where
  (p q p' q' s : ℤ)
  (j : ℕ)

/-- The step is correct: either `p'q − pq' = 1`, `s = 1` and `j` is the index of `(q' : q)`, or
`pq' − p'q = 1`, `s = −1` and `j` is the index of `(q : q')`. -/
def Step.ok (N : ℕ) (st : Step) : Bool :=
  (st.s == 1 && st.p' * st.q - st.p * st.q' == 1 && valid N st.q' st.q st.j) ||
    (st.s == -1 && st.p * st.q' - st.p' * st.q == 1 && valid N st.q st.q' st.j)

omit [Fact N.Prime] in
/-- For `p'q − pq' = 1` and `q, q' ≠ 0`: `∫_{p/q}^{p'/q'} f` is the symbol of `(p' p; q' q)`. -/
theorem cuspIntegral_eq_sym {p q p' q' : ℤ} (hdet : p' * q - p * q' = 1) (hq : q ≠ 0)
    (hq' : q' ≠ 0) :
    cuspIntegral f (((p : ℚ) / q : ℚ) : OnePoint ℚ) (((p' : ℚ) / q' : ℚ) : OnePoint ℚ) =
      LevelN.sym f (mk2 p' p q' q hdet) := by
  rw [LevelN.sym, mapGL_smul_infty', mapGL_smul_zero']
  simp [hq, hq']

/-- **A correct step is a signed standard symbol.** For `q, q' ≠ 0`,
`∫_{p/q}^{p'/q'} f = s·Y_j`. -/
theorem Step.cuspIntegral_eq [NeZero N] (st : Step) (hok : st.ok N = true) (hq : st.q ≠ 0)
    (hq' : st.q' ≠ 0) :
    cuspIntegral f (((st.p : ℚ) / st.q : ℚ) : OnePoint ℚ) (((st.p' : ℚ) / st.q' : ℚ) : OnePoint ℚ) =
      st.s * stdSym f st.j := by
  simp only [Step.ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hs, hdet⟩, hv⟩ | ⟨⟨hs, hdet⟩, hv⟩
  · rw [cuspIntegral_eq_sym f hdet hq hq', sym_eq_rowSym, hs]
    simpa using intSym_eq_stdSym f hv
  · rw [cuspIntegral_symm, cuspIntegral_eq_sym f hdet hq' hq, sym_eq_rowSym, hs]
    simpa using intSym_eq_stdSym f hv

/-- A chain of steps from the point `P` to the point `Q` (points as numerator–denominator pairs
with nonzero denominators). -/
def chainOk (N : ℕ) : ℤ × ℤ → List Step → ℤ × ℤ → Bool
  | P, [], Q => P == Q && P.2 != 0
  | P, st :: sts, Q => (st.p, st.q) == P && P.2 != 0 && st.ok N && chainOk N (st.p', st.q') sts Q

/-- The linear form of a chain: `∑ sᵢ Y_{jᵢ}`. -/
def chainForm (sts : List Step) : List (ℕ × ℤ) := sts.map fun st ↦ (st.j, st.s)

/-- **A checked chain computes the integral between its end points.** -/
theorem cuspIntegral_eq_of_chainOk [NeZero N] (sts : List Step) (P Q : ℤ × ℤ)
    (h : chainOk N P sts Q = true) :
    cuspIntegral f (((P.1 : ℚ) / P.2 : ℚ) : OnePoint ℚ) (((Q.1 : ℚ) / Q.2 : ℚ) : OnePoint ℚ) =
      evalForm (stdSym f) (chainForm sts) := by
  induction sts generalizing P with
  | nil =>
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rw [h.1, cuspIntegral_same]
    simp [chainForm, evalForm]
  | cons st sts ih =>
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨hP, hq⟩, hok⟩, hrest⟩ := h
    subst hP
    have hq' : st.q' ≠ 0 := by
      cases sts with
      | nil =>
        simp only [chainOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrest
        exact hrest.2
      | cons st' sts' =>
        simp only [chainOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrest
        exact hrest.1.1.2
    have h1 := Step.cuspIntegral_eq f st hok hq hq'
    have h2 := ih (st.p', st.q') hrest
    have hadd := cuspIntegral_add_adjacent' (Γ := (Gamma0 N).map (mapGL ℝ)) f
      (((st.p : ℚ) / st.q : ℚ) : OnePoint ℚ) (((st.p' : ℚ) / st.q' : ℚ) : OnePoint ℚ)
      (((Q.1 : ℚ) / Q.2 : ℚ) : OnePoint ℚ)
    simp only at h2 ⊢
    rw [← hadd, h1, h2]
    simp [chainForm, evalForm]

/-! ## Twisted sums -/

/-- The linear form of the twisted sum `∑_{k < m} v(k) ∫₀^{k/m} f`, from one chain per `k`. -/
def twistList (v : ℕ → ℤ) (paths : ℕ → List Step) (m : ℕ) : List (ℕ × ℤ) :=
  (List.range m).flatMap fun k ↦ (chainForm (paths k)).map fun q ↦ (q.1, v k * q.2)

/-- The chains of a twisted sum are checked: for every `k < m` with `v(k) ≠ 0`, the chain goes
from `0/1` to `k/m`. -/
def twistCheck (N : ℕ) (v : ℕ → ℤ) (paths : ℕ → List Step) (m : ℕ) : Bool :=
  (List.range m).all fun k ↦ v k == 0 || chainOk N (0, 1) (paths k) (k, m)

/-! ## Farey paths by the Euclidean algorithm -/

/-- The standard index of the point `(u : v)` of `ℙ¹(ℤ/N)`: `N` if `u ≡ 0`, else `v·u^{N−2}`
(the inverse by Fermat's little theorem, for `N` prime). -/
def stdIdx (N : ℕ) (u v : ℤ) : ℕ :=
  if (u % N).toNat = 0 then N else ((v % N).toNat * (u % N).toNat ^ (N - 2)) % N

/-- The convergents of `a/m` after `p₀/q₀`, `p₁/q₁` (continued fractions, with fuel). -/
def convs : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, _, _, _, _, _, _ => []
  | fuel + 1, num, den, p0, q0, p1, q1 =>
    if den = 0 then [] else
      ((num / den : ℕ) * p1 + p0, (num / den : ℕ) * q1 + q0) ::
        convs fuel den (num % den) p1 q1 ((num / den : ℕ) * p1 + p0) ((num / den : ℕ) * q1 + q0)

/-- **The Farey path from `0` to `a/m`**: consecutive convergents, each step with its sign and
index. It is checked by `chainOk`, so its correctness is not needed. -/
def fareySteps (N a m : ℕ) : List Step :=
  let cv := convs (m + 2) a m 0 1 1 0
  (cv.zip cv.tail).map fun x ↦
    if x.2.1 * x.1.2 - x.1.1 * x.2.2 = 1 then ⟨x.1.1, x.1.2, x.2.1, x.2.2, 1, stdIdx N x.2.2 x.1.2⟩
    else ⟨x.1.1, x.1.2, x.2.1, x.2.2, -1, stdIdx N x.1.2 x.2.2⟩

omit [Fact N.Prime] in
theorem evalForm_map_mul (Y : ℕ → ℂ) (c : ℤ) (l : List (ℕ × ℤ)) :
    evalForm Y (l.map fun q ↦ (q.1, c * q.2)) = c * evalForm Y l := by
  induction l with
  | nil => simp [evalForm]
  | cons q l ih =>
    simp only [evalForm, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

omit [Fact N.Prime] in
theorem evalForm_flatMap (Y : ℕ → ℂ) {α : Type*} (s : List α) (F : α → List (ℕ × ℤ)) :
    evalForm Y (s.flatMap F) = (s.map fun x ↦ evalForm Y (F x)).sum := by
  induction s with
  | nil => simp [evalForm]
  | cons x s ih => rw [List.flatMap_cons, evalForm_append, ih, List.map_cons, List.sum_cons]

/-- **The twisted sum as a linear form in the symbols.** If `ψ(k) = v(k)` for every `k < m` and
the chains are checked, `∑_a ψ(a) ∫₀^{a/m} f = twistList`. -/
theorem twistSum_eq [NeZero N] {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (v : ℕ → ℤ)
    (hψ : ∀ k < m, ψ k = v k) (paths : ℕ → List Step) (h : twistCheck N v paths m = true) :
    ∑ a : ZMod m, ψ a * cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) =
      evalForm (stdSym f) (twistList v paths m) := by
  simp only [twistCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rw [twistList, evalForm_flatMap]
  have hterm : ∀ k < m, (v k : ℂ) * cuspIntegral f 𝟎 (((k : ℚ) / m : ℚ) : OnePoint ℚ) =
      evalForm (stdSym f) ((chainForm (paths k)).map fun q ↦ (q.1, v k * q.2)) := by
    intro k hk
    rw [evalForm_map_mul]
    rcases h k hk with h0 | hc
    · rw [h0]
      simp
    · have := cuspIntegral_eq_of_chainOk f _ (0, 1) (k, m) hc
      simp only [Int.cast_zero, Int.cast_one, div_one, Int.cast_natCast] at this
      rw [this]
  rw [← List.sum_toFinset _ List.nodup_range]
  · rw [List.toFinset_range]
    have hsum : ∑ a : ZMod m, ψ a * cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) =
        ∑ k ∈ Finset.range m, (v k : ℂ) * cuspIntegral f 𝟎 (((k : ℚ) / m : ℚ) : OnePoint ℚ) := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (v k : ℂ) *
        cuspIntegral f 𝟎 (((k : ℚ) / (n + 1 : ℕ) : ℚ) : OnePoint ℚ)) (n + 1)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha := hψ a.val (ZMod.val_lt a)
      rw [ZMod.natCast_zmod_val] at ha
      rw [ha]
      rfl
    rw [hsum]
    exact Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.mp hk)

end TauTrack.Heegner.ManinPaths
