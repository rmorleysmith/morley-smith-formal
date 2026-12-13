module

public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
public import Mathlib.Tactic

/-!
# Quadratic characters from tables of values

A Dirichlet character modulo `m` is determined by finitely many values, and the conditions that
make a function `v : ℕ → ℤ` the table of a primitive quadratic character are finite checks. This
file turns them into a construction and a uniqueness statement that the kernel can use.

* `kron D n`: a computable Kronecker symbol `(D / n)` (the binary Jacobi algorithm with the
  `χ₈` rule at 2). It is only a generator of tables: nothing below depends on its correctness.
* `charCheck`, `tableChar`: if `v(1) = 1`, `v(k) ≠ 0 ↔ gcd(k, m) = 1` and `v` is multiplicative
  modulo `m`, then `a ↦ v(a.val)` is a Dirichlet character modulo `m`.
* `isPrimitive_of_primCheck`: **a primitivity criterion by witnesses.** If for every proper
  divisor `d` of `m` some unit `k ≡ 1 (mod d)` has `χ(k) ≠ 1`, then `χ` does not factor through
  `d`, so its conductor is `m`.
* `eq_of_isPrimitive_of_isQuadratic`: **a primitive quadratic character is determined by its
  parity**, from TauCeti's classification
  (`IsPrimitive.apply_eq_fundamentalDiscriminantCharCast_ite`: it is the Kronecker character of
  the fundamental discriminant `±m`).
* `apply_eq_of_checks`: so a checked table `v` of a primitive quadratic odd character gives the
  values of **every** primitive quadratic odd character modulo `m`, which is `χ_D` for `D = −m`.

Lane D, S79 (8 Dec 2026).
-/

@[expose] public section

open DirichletCharacter

namespace TauTrack.Heegner.TableChar

/-! ## A computable Kronecker symbol -/

/-- `t·(a / m)` for odd `m` by the binary Jacobi algorithm, with fuel. -/
def jacLoop : ℕ → ℤ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | fuel + 1, t, a, m =>
    if a = 0 then (if m = 1 then t else 0)
    else if a % 2 = 0 then jacLoop fuel (if m % 8 = 3 ∨ m % 8 = 5 then -t else t) (a / 2) m
    else jacLoop fuel (if a % 4 = 3 ∧ m % 4 = 3 then -t else t) (m % a) a

/-- `n = 2^e·n'` with `n'` odd (for `n ≠ 0`), with fuel. -/
def twos : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n => if n ≠ 0 ∧ n % 2 = 0 then ((twos fuel (n / 2)).1 + 1, (twos fuel (n / 2)).2)
      else (0, n)

/-- `χ₈(D) = (D / 2)`. -/
def chi8 (D : ℤ) : ℤ := if D % 8 = 1 ∨ D % 8 = 7 then 1 else if D % 8 = 3 ∨ D % 8 = 5 then -1 else 0

/-- **The Kronecker symbol** `(D / n)` for `n ≥ 0`. -/
def kron (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then (if D = 1 ∨ D = -1 then 1 else 0)
  else chi8 D ^ (twos n n).1 *
    jacLoop (4 * (twos n n).2 + 4) 1 (D % (twos n n).2).toNat (twos n n).2

/-! ## Characters from tables -/

/-- The table `v` is that of a Dirichlet character modulo `m`. -/
def charCheck (m : ℕ) (v : ℕ → ℤ) : Bool :=
  v 1 == 1 && (List.range m).all (fun k ↦ (Nat.gcd k m == 1) == (v k != 0)) &&
    (List.range m).all fun a ↦ (List.range m).all fun b ↦ v (a * b % m) == v a * v b

/-- Every proper divisor `d` of `m` has a witness unit `k ≡ 1 (mod d)` with `v(k) ≠ 1`. -/
def primCheck (m : ℕ) (v : ℕ → ℤ) : Bool :=
  (List.range m).all fun d ↦ d == 0 || m % d != 0 ||
    (List.range m).any fun k ↦ k % d == 1 % d && Nat.gcd k m == 1 && v k != 1

/-- The table takes the values `0, ±1`. -/
def quadCheck (m : ℕ) (v : ℕ → ℤ) : Bool :=
  (List.range m).all fun k ↦ v k == 0 || v k == 1 || v k == -1

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem charCheck_spec {v : ℕ → ℤ} (h : charCheck m v = true) :
    v 1 = 1 ∧ (∀ k < m, (Nat.gcd k m = 1 ↔ v k ≠ 0)) ∧
      ∀ a < m, ∀ b < m, v (a * b % m) = v a * v b := by
  simp only [charCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun k hk ↦ ?_, fun a ha b hb ↦ h3 a ha b hb⟩
  have := h2 k hk
  rw [Bool.eq_iff_iff] at this
  simpa using this

/-- **The character of a checked table**: `a ↦ v(a.val)`. -/
def tableChar (hm : 1 < m) (v : ℕ → ℤ) (h : charCheck m v = true) : DirichletCharacter ℂ m where
  toFun a := (v a.val : ℂ)
  map_one' := by
    have : Fact (1 < m) := ⟨hm⟩
    simp [ZMod.val_one, (charCheck_spec h).1]
  map_mul' a b := by
    rw [ZMod.val_mul, (charCheck_spec h).2.2 a.val (ZMod.val_lt a) b.val (ZMod.val_lt b)]
    push_cast
    ring
  map_nonunit' a ha := by
    have hcop : ¬ Nat.gcd a.val m = 1 := by
      intro hc
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hc
    have := (charCheck_spec h).2.1 a.val (ZMod.val_lt a)
    have h0 : v a.val = 0 := by
      by_contra h0
      exact hcop (this.mpr h0)
    simp [h0]

theorem tableChar_natCast (hm : 1 < m) {v : ℕ → ℤ} (h : charCheck m v = true) {k : ℕ}
    (hk : k < m) : tableChar hm v h k = v k := by
  change (v (k : ZMod m).val : ℂ) = v k
  rw [ZMod.val_natCast_of_lt hk]

/-- **The primitivity criterion.** -/
theorem isPrimitive_of_primCheck (χ : DirichletCharacter ℂ m) {v : ℕ → ℤ}
    (hv : ∀ k < m, χ k = v k) (h : primCheck m v = true) : χ.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hne
  set c := χ.conductor
  have hc : c ∣ m := conductor_dvd_level χ
  have hc0 : c ≠ 0 := conductor_ne_zero χ
  have hlt : c < m := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos m) hc) hne
  simp only [primCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true] at h
  have hmc : m % c = 0 := Nat.mod_eq_zero_of_dvd hc
  rcases h c hlt with (h0 | h0) | ⟨k, hk, ⟨hk1, hkc⟩, hkv⟩
  · exact hc0 h0
  · exact h0 hmc
  have hf := (factorsThrough_iff_ker_unitsMap (χ := χ) hc).mp (factorsThrough_conductor χ)
  have hcop : Nat.Coprime k m := hkc
  have hu : ZMod.unitOfCoprime k hcop ∈ (ZMod.unitsMap hc).ker := by
    rw [MonoidHom.mem_ker]
    ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hc, Units.val_one,
      ← ZMod.natCast_mod, hk1, ZMod.natCast_mod]
    simp
  have h1 := hf hu
  rw [MonoidHom.mem_ker] at h1
  have h2 : χ (ZMod.unitOfCoprime k hcop : ZMod m) = 1 := by
    rw [← MulChar.coe_toUnitHom, h1, Units.val_one]
  rw [ZMod.coe_unitOfCoprime, hv k hk] at h2
  exact hkv (by exact_mod_cast h2)

theorem isQuadratic_of_quadCheck (χ : DirichletCharacter ℂ m) {v : ℕ → ℤ}
    (hv : ∀ k < m, χ k = v k) (h : quadCheck m v = true) : χ.IsQuadratic := by
  intro a
  simp only [quadCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rw [← ZMod.natCast_zmod_val a, hv a.val (ZMod.val_lt a)]
  rcases h a.val (ZMod.val_lt a) with (h0 | h0) | h0 <;> simp [h0]

theorem apply_neg_one_of (χ : DirichletCharacter ℂ m) {v : ℕ → ℤ} (hv : ∀ k < m, χ k = v k)
    (ho : v (m - 1) = -1) : χ (-1) = -1 := by
  have hm : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
    rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]
    simp
  rw [hm, hv _ (Nat.sub_lt (NeZero.pos m) one_pos), ho]
  simp

/-- **A primitive quadratic character is determined by its parity** (TauCeti: it is the
Kronecker character of the fundamental discriminant `±m`). -/
theorem eq_of_isPrimitive_of_isQuadratic {χ₁ χ₂ : DirichletCharacter ℂ m} (h1p : χ₁.IsPrimitive)
    (h1q : χ₁.IsQuadratic) (h2p : χ₂.IsPrimitive) (h2q : χ₂.IsQuadratic)
    (h : χ₁ (-1) = χ₂ (-1)) : χ₁ = χ₂ := by
  refine MulChar.ext' fun a ↦ ?_
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  rw [h1p.apply_eq_fundamentalDiscriminantCharCast_ite h1q n,
    h2p.apply_eq_fundamentalDiscriminantCharCast_ite h2q n]
  have key : ∀ (D₁ D₂ : ℤ) (_ : D₁ = D₂) (e₁ : Int.IsFundamentalDiscr D₁)
      (e₂ : Int.IsFundamentalDiscr D₂),
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₁ e₁ (n : ZMod D₁.natAbs) =
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₂ e₂ (n : ZMod D₂.natAbs) := by
    rintro D _ rfl e₁ e₂
    rfl
  exact key _ _ (by rw [h]) _ _

/-- **The values of every primitive quadratic odd character modulo `m`**, from a checked table. -/
theorem apply_eq_of_checks (hm : 1 < m) {v : ℕ → ℤ} (hc : charCheck m v = true)
    (hp : primCheck m v = true) (hq : quadCheck m v = true) (ho : v (m - 1) = -1)
    (ψ : DirichletCharacter ℂ m) (hψp : ψ.IsPrimitive) (hψq : ψ.IsQuadratic)
    (hψo : ψ (-1) = -1) : ∀ k < m, ψ k = v k := by
  have hv := fun k (hk : k < m) ↦ tableChar_natCast hm hc hk
  have he : ψ = tableChar hm v hc :=
    eq_of_isPrimitive_of_isQuadratic hψp hψq (isPrimitive_of_primCheck _ hv hp)
      (isQuadratic_of_quadCheck _ hv hq) (by rw [hψo, apply_neg_one_of _ hv ho])
  intro k hk
  rw [he, hv k hk]

/-- **The character exists**: a checked table is a primitive quadratic odd character. -/
theorem exists_of_checks (hm : 1 < m) {v : ℕ → ℤ} (hc : charCheck m v = true)
    (hp : primCheck m v = true) (hq : quadCheck m v = true) (ho : v (m - 1) = -1) :
    ∃ ψ : DirichletCharacter ℂ m, ψ.IsPrimitive ∧ ψ.IsQuadratic ∧ ψ (-1) = -1 := by
  have hv := fun k (hk : k < m) ↦ tableChar_natCast hm hc hk
  exact ⟨tableChar hm v hc, isPrimitive_of_primCheck _ hv hp, isQuadratic_of_quadCheck _ hv hq,
    apply_neg_one_of _ hv ho⟩

end TauTrack.Heegner.TableChar
