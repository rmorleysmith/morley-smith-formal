module

public import TauTrack.GrossZagier.Embeddings
public import TauTrack.HurwitzQuaternions.LatticeShells
public import Mathlib.Tactic

/-!
# Embeddings of quadratic orders in the Hurwitz order count three squares (S73 §23, B1)

The Hurwitz order `𝒪 = ℤ⟨1, i, j, ζ⟩`, `ζ = (1 + i + j + k)/2`, in Hamilton's quaternions over `ℚ`.
Lane D's `GrossZagier.ncard_embSet_eq` (read-only import) counts the embeddings of
`O_D = ℤ[(D + √D)/2]` into an order by Gross's ternary form `4·nrd − tr²` on the order modulo
`ℤ`. For `𝒪` that form is

  `(2x₁ + x₃)² + (2x₂ + x₃)² + x₃²`   (`hurS`, `tf_hurS`),

the sum of three squares on the vectors of `ℤ³` whose coordinates share one parity.

* `hurB`, `twice_re`, `two_nrd`, `ternary_hur`: the three identities lane D's lemma asks for.
* **`ncard_ternSet_four_mul`**: `#{T = 4n} = r₃(n)` (the vectors are all even).
* **`ncard_ternSet_of_mod_eight`**: `#{T = n} = r₃(n)` for `n ≡ 3 (mod 8)` (all odd).
* **`ncard_embSet_four_mul`**, **`ncard_embSet_of_mod_eight`**: the embeddings of the order of
  discriminant `−4n`, and of `−n` for `n ≡ 3 (mod 8)`, into `𝒪` number `r₃(n)`.

When `D` is fundamental, `O_D` is maximal and every embedding is optimal; these are Gauss's two
squarefree classes (S73-PLAN §22.4). Classical: Hurwitz (1896) for the order; Venkov (1929) for
three squares as embeddings; Gross (1987, §§ 1–3) for the ternary form. No novelty is claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.HurwitzQuaternions.HurwitzEmbeddings

open TauTrack.GrossZagier LatticeShells GalerkinEnergy

/-- The basis `1, i, j, ζ = (1 + i + j + k)/2` of the Hurwitz order in `ℍ[ℚ, −1, 0, −1]`. -/
def hurB : Fin 4 → ℍ[ℚ, -1, 0, -1] :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩]

theorem ofCoord_hurB (x : Fin 4 → ℤ) :
    ofCoord hurB x = ⟨x 0 + x 3 / 2, x 1 + x 3 / 2, x 2 + x 3 / 2, x 3 / 2⟩ := by
  ext <;> simp [ofCoord, hurB, Fin.sum_univ_four] <;> ring

/-- Twice the real part: `tr = 2x₀ + x₃`. -/
theorem twice_re (x : Fin 4 → ℤ) :
    2 * (ofCoord hurB x).re = ((2 * x 0 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_hurB]
  push_cast
  ring

/-- `2·nrd`, an even integral form. -/
def hurQ (x : Fin 4 → ℤ) : ℤ :=
  2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * x 3 * (x 0 + x 1 + x 2) + 2 * x 3 ^ 2

theorem two_nrd (x : Fin 4 → ℤ) : 2 * nrd (ofCoord hurB x) = (hurQ x : ℚ) := by
  rw [ofCoord_hurB, nrd, hurQ]
  push_cast
  ring

theorem even_hurQ (x : Fin 4 → ℤ) : Even (hurQ x) :=
  ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 * (x 0 + x 1 + x 2) + x 3 ^ 2, by rw [hurQ]; ring⟩

/-- Gross's ternary form of the Hurwitz order. -/
def hurS : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 4, 2; 2, 2, 3]

theorem tf_hurS (a b c : ℤ) :
    tf hurS a b c = (2 * a + c) ^ 2 + (2 * b + c) ^ 2 + c ^ 2 := by
  simp [tf, hurS]
  ring

theorem ternary_hur (x : Fin 4 → ℤ) :
    2 * hurQ x - (2 * x 0 + x 3) ^ 2 = tf hurS (x 1) (x 2) (x 3) := by
  rw [tf_hurS, hurQ]
  ring

/-- **Lane D's count for the Hurwitz order.** -/
theorem ncard_embSet_hur {D : ℤ} (hD : D < 0) :
    (embSet hurB D).ncard = (ternSet hurS (-D)).ncard :=
  ncard_embSet_eq (fun _ _ c => c) hurQ twice_re two_nrd ternary_hur even_hurQ hD

/-! ### Same-parity vectors and three squares -/

theorem normSq_int (k : Wave) :
    (LatticeShells.normSq k : ℤ) = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
  simp only [LatticeShells.normSq, Fin.sum_univ_three]
  push_cast
  rw [sq_abs, sq_abs, sq_abs]

theorem sq_emod_four_of_even {k : ℤ} (h : k % 2 = 0) : k ^ 2 % 4 = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  omega

theorem sq_emod_four_of_odd {k : ℤ} (h : k % 2 = 1) : k ^ 2 % 4 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
  have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
  omega

theorem sq_emod_four (k : ℤ) : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · exact Or.inl (sq_emod_four_of_even h)
  · exact Or.inr (sq_emod_four_of_odd h)

/-- On `T = 4n` the last coordinate is even. -/
theorem even_of_tf_four_mul {a b c : ℤ} {n : ℤ}
    (h : (2 * a + c) ^ 2 + (2 * b + c) ^ 2 + c ^ 2 = 4 * n) : c % 2 = 0 := by
  by_contra hc
  have hc' : c % 2 = 1 := by omega
  have h1 := sq_emod_four_of_odd (k := 2 * a + c) (by omega)
  have h2 := sq_emod_four_of_odd (k := 2 * b + c) (by omega)
  have h3 := sq_emod_four_of_odd hc'
  omega

/-- **`#{T = 4n} = r₃(n)`**: `(a, b, c) ↦ (a + c/2, b + c/2, c/2)`. -/
theorem ncard_ternSet_four_mul (n : ℕ) : (ternSet hurS (4 * n)).ncard = r3 n := by
  rw [r3, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun k _ => (k 0 - k 2, k 1 - k 2, 2 * k 2)) ?_ ?_ ?_
  · intro k hk
    have hk' := mem_shell_iff.mp (Finset.mem_coe.mp hk)
    have e := normSq_int k
    rw [hk'] at e
    simp only [ternSet, Set.mem_ofPred_eq, tf_hurS]
    linear_combination -4 * e
  · intro k k' _ _ h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · show k 0 = k' 0
      omega
    · show k 1 = k' 1
      omega
    · show k 2 = k' 2
      omega
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_hurS] at hy
    have hc := even_of_tf_four_mul (n := n) hy
    obtain ⟨t, rfl⟩ : ∃ t, c = 2 * t := ⟨c / 2, by omega⟩
    refine ⟨![a + t, b + t, t], ?_, ?_⟩
    · rw [Finset.mem_coe, mem_shell_iff]
      have e := normSq_int ![a + t, b + t, t]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at e
      have : (LatticeShells.normSq ![a + t, b + t, t] : ℤ) = n := by
        rw [e]
        have h4 : 4 * ((a + t) ^ 2 + (b + t) ^ 2 + t ^ 2) = 4 * (n : ℤ) := by
          linear_combination hy
        omega
      exact_mod_cast this
    · simp

/-- Three squares summing to `3 (mod 4)` are all odd. -/
theorem odd_of_sum_sq {x y z m : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = m) (hm : m % 4 = 3) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have ex : x % 2 = 0 → False := fun h0 => by
    have := sq_emod_four_of_even h0
    rcases sq_emod_four y with hy | hy <;> rcases sq_emod_four z with hz | hz <;> omega
  have ey : y % 2 = 0 → False := fun h0 => by
    have := sq_emod_four_of_even h0
    rcases sq_emod_four x with hx | hx <;> rcases sq_emod_four z with hz | hz <;> omega
  have ez : z % 2 = 0 → False := fun h0 => by
    have := sq_emod_four_of_even h0
    rcases sq_emod_four x with hx | hx <;> rcases sq_emod_four y with hy | hy <;> omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    exact ex (by omega)
  · by_contra hne
    exact ey (by omega)
  · by_contra hne
    exact ez (by omega)

/-- **`#{T = n} = r₃(n)` for `n ≡ 3 (mod 8)`**: `(a, b, c) ↦ (2a + c, 2b + c, c)`. -/
theorem ncard_ternSet_of_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    (ternSet hurS n).ncard = r3 n := by
  rw [r3, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun k _ => ((k 0 - k 2) / 2, (k 1 - k 2) / 2, k 2)) ?_ ?_ ?_
  · intro k hk
    have hk' := mem_shell_iff.mp (Finset.mem_coe.mp hk)
    have e := normSq_int k
    rw [hk'] at e
    obtain ⟨h0, h1, h2⟩ := odd_of_sum_sq e.symm (by omega)
    simp only [ternSet, Set.mem_ofPred_eq, tf_hurS]
    have d0 : 2 * ((k 0 - k 2) / 2) + k 2 = k 0 := by omega
    have d1 : 2 * ((k 1 - k 2) / 2) + k 2 = k 1 := by omega
    rw [d0, d1]
    linear_combination e.symm
  · intro k k' hk hk' h
    have ek := normSq_int k
    rw [mem_shell_iff.mp (Finset.mem_coe.mp hk)] at ek
    have ek' := normSq_int k'
    rw [mem_shell_iff.mp (Finset.mem_coe.mp hk')] at ek'
    obtain ⟨p0, p1, p2⟩ := odd_of_sum_sq ek.symm (by omega)
    obtain ⟨q0, q1, q2⟩ := odd_of_sum_sq ek'.symm (by omega)
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · show k 0 = k' 0
      omega
    · show k 1 = k' 1
      omega
    · show k 2 = k' 2
      omega
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_hurS] at hy
    refine ⟨![2 * a + c, 2 * b + c, c], ?_, ?_⟩
    · rw [Finset.mem_coe, mem_shell_iff]
      have e := normSq_int ![2 * a + c, 2 * b + c, c]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at e
      have : (LatticeShells.normSq ![2 * a + c, 2 * b + c, c] : ℤ) = n := by rw [e, hy]
      exact_mod_cast this
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq]
      refine ⟨?_, ?_, trivial⟩ <;> omega

/-! ### B1 -/

/-- **B1, `D = −4n`**: the embeddings of `ℤ[√−n]` into the Hurwitz order number `r₃(n)`. -/
theorem ncard_embSet_four_mul {n : ℕ} (hn : 0 < n) :
    (embSet hurB (-(4 * n : ℤ))).ncard = r3 n := by
  rw [ncard_embSet_hur (by omega), neg_neg]
  exact_mod_cast ncard_ternSet_four_mul n

/-- **B1, `D = −n`, `n ≡ 3 (mod 8)`**: the embeddings of `ℤ[(1 + √−n)/2]` into the Hurwitz order
number `r₃(n)`. -/
theorem ncard_embSet_of_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    (embSet hurB (-(n : ℤ))).ncard = r3 n := by
  rw [ncard_embSet_hur (by omega), neg_neg]
  exact ncard_ternSet_of_mod_eight hn

end TauTrack.HurwitzQuaternions.HurwitzEmbeddings
