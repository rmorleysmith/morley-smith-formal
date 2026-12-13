module

public import TauTrack.HurwitzQuaternions.HurwitzEichler
public import TauTrack.HurwitzQuaternions.GaussSquareClass
public import Mathlib.Tactic

/-!
# Gauss's three-squares formula from Eichler's count (S73 route B, B8)

For `D < 0` a fundamental discriminant and `𝒪` the Hurwitz order:

* `isOptimal_of_fundamental`: every ring map `ℚ(√D) → ℍ` sending `ω = (D + √D)/2` into `𝒪` is
  optimal, since `𝒪` is a finitely generated `ℤ`-module (`fg_hurwitz`), so `φ⁻¹(𝒪)` is integral
  over `ℤ` and lies in `O_D`, the ring of integers.
* `embOfRoot`: a root `q` of `X² − DX + (D² − D)/4` gives the ring map with `√D ↦ 2q − D`
  (`two_root_mul_self`) and `ω ↦ q`.
* **`card_emb_eq_ncard`**: `φ ↦ φ(ω)` in coordinates is a bijection
  `Emb(O_D, 𝒪) ≃ embSet hurB D`, the integer points of B1.
* `r3_eq_of_four_mul`, `r3_eq_of_mod_eight_three`: for squarefree `n` with `r₃(n) ≠ 0`,
  `r₃(n) = 12 H(4n)` (`n ≡ 1, 2 mod 4`) and `r₃(n) = 24 H(n)` (`n ≡ 3 mod 8`), from B1, B7 and
  `χ₈(−4n) = 0`, `χ₈(−n) = −1`.
* **`gauss_of_legendre`**: Gauss's `r₃(n) = 12(H(4n) − 2H(n))` for every `n`, given Legendre's
  existence statement (every squarefree `n ≢ 7 mod 8` is a sum of three squares), witnessed below
  `12` by `legendre_lt_twelve`.

Classical: Gauss (1801, *Disquisitiones* art. 291–292); Legendre (1798); the quaternionic proof
through optimal embeddings is Venkov's (1929) and Eichler's (1955). No novelty is claimed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Quaternion Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.HurwitzQuaternions.HurwitzGauss

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.QuaternionOrders TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
  TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzOrbits
  TauTrack.HurwitzQuaternions.HurwitzOrbitsQuadratic TauTrack.HurwitzQuaternions.HurwitzCount TauTrack.HurwitzQuaternions.HurwitzEichler
  TauTrack.HurwitzQuaternions.GaussSquareClass TauCeti.QuadraticOrder LatticeShells

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-! ## Integrality -/

/-- The Hurwitz order is spanned over `ℤ` by `1, i, j, ζ`. -/
theorem fg_hurwitz : hurwitz.toSubmodule.FG := by
  classical
  refine ⟨Finset.univ.image hurB, ?_⟩
  ext q
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Submodule.mem_span_range_iff_exists_fun,
    Subalgebra.mem_toSubmodule, mem_hurwitz]
  simp only [ofCoord, Int.cast_smul_eq_zsmul]

/-- **Elements of the Hurwitz order are integral over `ℤ`.** -/
theorem isIntegral_of_mem {q : 𝐇} (hq : q ∈ hurwitz) : IsIntegral ℤ q :=
  IsIntegral.of_mem_of_fg hurwitz fg_hurwitz q hq

/-! ## Embeddings from roots -/

/-- `2q − d` squares to `d` when `q` has trace `d` and norm `(d² − d)/4`. -/
theorem two_root_mul_self {q : 𝐇} {d : ℚ} (h1 : 2 * q.re = d) (h2 : nrd q = (d ^ 2 - d) / 4) :
    ((2 : ℚ) • q - (d : 𝐇)) * ((2 : ℚ) • q - (d : 𝐇)) =
      d • (1 : 𝐇) + (0 : ℚ) • ((2 : ℚ) • q - (d : 𝐇)) := by
  rw [nrd] at h2
  ext
  · simp
    linear_combination (4 * q.re) * h1 - 4 * h2
  · simp
    linear_combination (4 * q.imI) * h1
  · simp
    linear_combination (4 * q.imJ) * h1
  · simp
    linear_combination (4 * q.imK) * h1

variable (D : ℤ)

/-- `−((D − D²)/4) = (D² − D)/4` in `ℚ` for `D ≡ 0, 1 (mod 4)`. -/
theorem cast_neg_ediv (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (((-((D - D ^ 2) / 4)) : ℤ) : ℚ) = ((D : ℚ) ^ 2 - D) / 4 := by
  have h4 : 4 * ((D - D ^ 2) / 4) = D - D ^ 2 := by
    apply Int.mul_ediv_cancel'
    rcases hD with h | h
    · obtain ⟨k, hk⟩ : ∃ k, D = 4 * k := ⟨D / 4, by omega⟩
      exact ⟨k - 4 * k ^ 2, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, D = 4 * k + 1 := ⟨D / 4, by omega⟩
      exact ⟨-(4 * k ^ 2 + k), by rw [hk]; ring⟩
  have h4q : (4 : ℚ) * (((D - D ^ 2) / 4 : ℤ) : ℚ) = (D : ℚ) - (D : ℚ) ^ 2 := by
    exact_mod_cast h4
  push_cast
  linear_combination (-1 / 4 : ℚ) * h4q

/-- **The ring map `ℚ(√D) → ℍ` with `√D ↦ 2q − D`**, for `q` a root of `X² − DX + (D² − D)/4`. -/
noncomputable def embOfRoot (hD0 : D < 0) {q : 𝐇}
    (hq : q * q - (D : ℚ) • q + ((((D : ℚ) ^ 2 - D) / 4 : ℚ) : 𝐇) = 0) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇 :=
  (QuadraticAlgebra.lift ⟨(2 : ℚ) • q - ((D : ℚ) : 𝐇), two_root_mul_self
    ((root_iff q (by exact_mod_cast hD0 : (D : ℚ) < 0)).mp hq).1
    ((root_iff q (by exact_mod_cast hD0 : (D : ℚ) < 0)).mp hq).2⟩).toRingHom

/-- `embOfRoot` sends `ω = (D + √D)/2` to `q`. -/
theorem embOfRoot_generator (hD0 : D < 0) {q : 𝐇}
    (hq : q * q - (D : ℚ) • q + ((((D : ℚ) ^ 2 - D) / 4 : ℚ) : 𝐇) = 0) :
    embOfRoot D hD0 hq (generator D) = q := by
  show (generator D).re • (1 : 𝐇) + (generator D).im • ((2 : ℚ) • q - ((D : ℚ) : 𝐇)) = q
  rw [generator_re, generator_im]
  ext <;> simp
  ring

/-- Membership in `embSet` is the root equation. -/
theorem root_of_mem {x : Fin 4 → ℤ} (hx : x ∈ embSet hurB D) :
    ofCoord hurB x * ofCoord hurB x - (D : ℚ) • ofCoord hurB x +
      ((((D : ℚ) ^ 2 - D) / 4 : ℚ) : 𝐇) = 0 := hx

/-- **The coordinates of `χ(ω)` lie in `embSet`**, for any ring map `χ : ℚ(√D) → ℍ`. -/
theorem mem_embSet_of_map (hD : D % 4 = 0 ∨ D % 4 = 1) (hD0 : D < 0)
    (χ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) {x : Fin 4 → ℤ}
    (hx : ofCoord hurB x = χ (generator D)) : x ∈ embSet hurB D := by
  have hq : χ (generator D) * χ (generator D) =
      (D : 𝐇) * χ (generator D) - ((-((D - D ^ 2) / 4) : ℤ) : 𝐇) := by
    rw [← map_mul, generator_mul_self D hD, map_sub, map_mul, map_intCast, map_intCast]
  obtain ⟨h1, h2⟩ := re_nrd_of_sq hq (generator_disc D hD hD0)
  rw [← hx] at h1 h2
  exact (root_iff _ (by exact_mod_cast hD0 : (D : ℚ) < 0)).mpr
    ⟨h1, by rw [h2, cast_neg_ediv D hD]⟩

/-! ## Embeddings are integer points -/

variable (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

/-- **Every embedding of the maximal order is optimal**: `φ⁻¹(𝒪)` is integral over `ℤ`. -/
theorem isOptimal_of_fundamental (hfund : Int.IsFundamentalDiscr D)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* 𝐇) (hω : φ (generator D) ∈ hurwitz) :
    IsOptimal (toSubalgebra D hD) hurwitz φ := by
  intro x
  constructor
  · intro hx
    have hint : IsIntegral ℤ x :=
      (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp (isIntegral_of_mem hx)
    have hmem : x ∈ toSubalgebra D hD := by
      rw [(toSubalgebra_eq_integralClosure_iff D hD).mpr hfund]
      exact hint
    exact mem_one_of_mem D hD hmem
  · intro hx
    obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff (S := (toSubalgebra D hD)⁰)).mp hx
    obtain ⟨m, n, hmn⟩ := (mem_toSubalgebra_iff D hD _).mp y.2
    have e : algebraMap (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) y = y := rfl
    rw [e, hmn, map_add, map_zsmul, map_zsmul, map_one]
    exact hurwitz.add_mem (hurwitz.zsmul_mem hurwitz.one_mem _) (hurwitz.zsmul_mem hω _)

/-- **Embeddings are integer points (B8)**: for `D < 0` fundamental, `φ ↦ φ(ω)` in coordinates
is a bijection `Emb(O_D, 𝒪) ≃ embSet hurB D`. -/
theorem card_emb_eq_ncard (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D) :
    Nat.card (Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz) =
      (embSet hurB D).ncard := by
  rw [← Nat.card_coe_set_eq]
  let f : embSet hurB D → Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz :=
    fun x => ⟨embOfRoot D hD0 (root_of_mem D x.2), isOptimal_of_fundamental D hD hfund _
      (by rw [embOfRoot_generator]; exact mem_hurwitz.mpr ⟨x.1, rfl⟩)⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro x y h
    have h' := congrArg
      (fun φ : Emb (toSubalgebra D hD) (QuadraticAlgebra ℚ (D : ℚ) 0) hurwitz =>
        φ.1 (generator D)) h
    simp only [f, embOfRoot_generator] at h'
    exact Subtype.ext (ofCoord_injective h')
  · intro φ
    obtain ⟨x, hx⟩ := mem_hurwitz.mp ((φ.2 _).mpr (mem_one_of_mem D hD (generator_mem D hD)))
    have hroot : x ∈ embSet hurB D := mem_embSet_of_map D hD hD0 φ.1 hx
    refine ⟨⟨x, hroot⟩, Subtype.ext (ringHom_ext_generator D ?_)⟩
    simp only [f, embOfRoot_generator, hx]

/-! ## Gauss's formula -/

theorem squarefree_neg_int {m : ℤ} (h : Squarefree m) : Squarefree (-m) :=
  fun x hx => h x (dvd_neg.mp hx)

/-- `−4n` is fundamental for squarefree `n ≡ 1, 2 (mod 4)`. -/
theorem fundamental_four_mul {n : ℕ} (hsq : Squarefree n) (h12 : n % 4 = 1 ∨ n % 4 = 2) :
    Int.IsFundamentalDiscr (-(4 * n : ℤ)) := by
  rw [show -(4 * n : ℤ) = 4 * (-(n : ℤ)) by ring, Int.isFundamentalDiscr_four_mul]
  exact ⟨squarefree_neg_int (Int.squarefree_natCast.mpr hsq), by omega⟩

/-- `−n` is fundamental for squarefree `n ≡ 3 (mod 8)`. -/
theorem fundamental_of_mod_eight {n : ℕ} (hsq : Squarefree n) (h3 : n % 8 = 3) :
    Int.IsFundamentalDiscr (-(n : ℤ)) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  exact Or.inl ⟨by omega, squarefree_neg_int (Int.squarefree_natCast.mpr hsq)⟩

/-- **Gauss for squarefree `n ≡ 1, 2 (mod 4)`**, given one representation: `r₃(n) = 12 H(4n)`. -/
theorem r3_eq_of_four_mul {n : ℕ} (hsq : Squarefree n) (h12 : n % 4 = 1 ∨ n % 4 = 2)
    (hne : r3 n ≠ 0) : (r3 n : ℚ) = 12 * TauCeti.hurwitzClassNumber (4 * n) := by
  have hn : 0 < n := by omega
  have hD0 : -(4 * n : ℤ) < 0 := by omega
  have hD : -(4 * n : ℤ) % 4 = 0 ∨ -(4 * n : ℤ) % 4 = 1 := by omega
  have : Fact (¬ IsSquare (-(4 * n : ℤ))) := ⟨HurwitzOrbitsQuadratic.not_isSquare_of_neg hD0⟩
  have hfund := fundamental_four_mul hsq h12
  have hcard := card_emb_eq_ncard _ hD hD0 hfund
  rw [ncard_embSet_four_mul hn] at hcard
  obtain ⟨⟨φ⟩, -⟩ := Nat.card_ne_zero.mp (hcard ▸ hne)
  have h := card_emb_eq _ hD hD0 hfund φ
  have habs : (-(4 * n : ℤ)).natAbs = 4 * n := by omega
  rw [hcard, habs, ZMod.χ₈_int_eq_if_mod_eight] at h
  rw [h]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **Gauss for squarefree `n ≡ 3 (mod 8)`**, given one representation: `r₃(n) = 24 H(n)`. -/
theorem r3_eq_of_mod_eight_three {n : ℕ} (hsq : Squarefree n) (h3 : n % 8 = 3)
    (hne : r3 n ≠ 0) : (r3 n : ℚ) = 24 * TauCeti.hurwitzClassNumber n := by
  have hD0 : -(n : ℤ) < 0 := by omega
  have hD : -(n : ℤ) % 4 = 0 ∨ -(n : ℤ) % 4 = 1 := by omega
  have : Fact (¬ IsSquare (-(n : ℤ))) := ⟨HurwitzOrbitsQuadratic.not_isSquare_of_neg hD0⟩
  have hfund := fundamental_of_mod_eight hsq h3
  have hcard := card_emb_eq_ncard _ hD hD0 hfund
  rw [ncard_embSet_of_mod_eight h3] at hcard
  obtain ⟨⟨φ⟩, -⟩ := Nat.card_ne_zero.mp (hcard ▸ hne)
  have h := card_emb_eq _ hD hD0 hfund φ
  have habs : (-(n : ℤ)).natAbs = n := by omega
  rw [hcard, habs, ZMod.χ₈_int_eq_if_mod_eight] at h
  rw [h]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **Gauss's three-squares formula from Legendre's existence statement (B8)**: if every
squarefree `n ≢ 7 (mod 8)` is a sum of three squares, then `r₃(n) = 12(H(4n) − 2H(n))` for
every `n`. -/
theorem gauss_of_legendre (hL : ∀ n, Squarefree n → n % 8 ≠ 7 → r3 n ≠ 0) (n : ℕ) :
    (r3 n : ℚ) = gaussRHS n :=
  gauss_of_squarefree_classical
    (fun m hm h12 => r3_eq_of_four_mul hm h12 (hL m hm (by omega)))
    (fun m hm h3 => r3_eq_of_mod_eight_three hm h3 (hL m hm (by omega))) n

/-- **Witness**: Legendre's existence statement holds below `12` (by computation). -/
theorem legendre_lt_twelve : ∀ n < 12, Squarefree n → n % 8 ≠ 7 → r3 n ≠ 0 := by
  decide +kernel

end TauTrack.HurwitzQuaternions.HurwitzGauss
