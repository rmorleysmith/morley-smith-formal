module

public import TauTrack.Siegel.HeckeRep
public import TauTrack.Siegel.Generators
import Mathlib.Tactic

/-!
# `O(p)` is a single double coset in degree two

For `p` prime, `O(p) = Γ · diag(1, 1, p, p) · Γ` with `Γ = Sp(4, ℤ)`.

* `exists_mulRight_diagRep`: `Γ` acts transitively, by right multiplication, on the
  `p³ + p² + p + 1` left cosets `Γ \ O(p)`.
* `exists_smul_mulRight_diagRep`, `exists_eq_mul_diagRep_mul`: every `γ ∈ O(p)` is
  `g · diag(1, 1, p, p) · h` with `g, h ∈ Γ`.

Proof: by `exists_heckeRep` it is enough to treat the four families of representatives, and for
each there are explicit `g, h` (`δ = diag(1, 1, p, p)`):

* `rep₁ a b c = δ · (1 S; 0 1)`, `S = (a b; b c)`;
* `J · rep₀ = δ · J`;
* `rep₂ a = K · δ · h₂(a)`, where `K` is `J` in the second pair of coordinates and the identity
  in the first (`gK`);
* `rep₃ b a = g₃ · δ · h₃(b, a)`, obtained from the previous case by exchanging the two
  coordinates and a unimodular change of basis.

In the language of `HeckeLagrangian.lean`: `Sp(4, ℤ)` acts transitively on the Lagrangian planes
of `𝔽_p⁴` that occur as row spaces.

The statement is the one cited in `Hecke.lean` from G. van der Geer, *Siegel modular forms*,
arXiv:math/0605346, Definition 16.4.

Batch S18(c) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The element `(A B; C D)` of `Sp(4, ℤ)`. -/
def sp₄ (A B C D : Matrix (Fin 2) (Fin 2) ℤ) (h1 : Aᵀ * C = Cᵀ * A) (h2 : Bᵀ * D = Dᵀ * B)
    (h3 : Aᵀ * D - Cᵀ * B = 1) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks A B C D, SymplecticGroup.fromBlocks_mem_iff.mpr ⟨h1, h2, h3⟩⟩

/-- `δ = diag(1, 1, p, p)`. -/
def diagRep (p : ℕ) : Sim (Fin 2) p := rep₁ p 0 0 0

theorem diagRep_val (p : ℕ) :
    (diagRep p).1 = fromBlocks !![1, 0; 0, 1] !![0, 0; 0, 0] 0 !![(p : ℤ), 0; 0, p] := rfl

/-- `J` in the second pair of coordinates, the identity in the first. -/
def gK : symplecticGroup (Fin 2) ℤ :=
  sp₄ !![1, 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The right factor for `rep₂ a`. -/
def h₂ (a : ℤ) : symplecticGroup (Fin 2) ℤ :=
  sp₄ !![1, 0; 0, 0] !![a, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The left factor for `rep₃ b a`. -/
def g₃ : symplecticGroup (Fin 2) ℤ :=
  sp₄ !![0, 0; 1, 0] !![0, -1; 0, 0] !![0, 1; 0, 0] !![0, 0; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The right factor for `rep₃ b a`. -/
def h₃ (b a : ℤ) : symplecticGroup (Fin 2) ℤ :=
  sp₄ !![-b, 1; 0, 0] !![0, a; 1, b] !![0, 0; -1, 0] !![0, 1; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `δ · (1 S; 0 1) = rep₁ a b c`. -/
theorem diagRep_mulRight_gT (p : ℕ) (a b c : ℤ) (hS : (!![a, b; b, c] : Matrix _ _ ℤ).IsSymm) :
    (diagRep p).mulRight (gT !![a, b; b, c] hS) = rep₁ p a b c := by
  apply Subtype.ext
  change fromBlocks !![1, 0; 0, 1] !![0, 0; 0, 0] 0 !![(p : ℤ), 0; 0, p] *
    fromBlocks 1 !![a, b; b, c] 0 1 =
      fromBlocks !![1, 0; 0, 1] !![a, b; b, c] 0 !![(p : ℤ), 0; 0, p]
  rw [fromBlocks_multiply]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `δ · J = J · rep₀`. -/
theorem diagRep_mulRight_gJ (p : ℕ) :
    (diagRep p).mulRight (gJ : symplecticGroup (Fin 2) ℤ) =
      (gJ : symplecticGroup (Fin 2) ℤ) • rep₀ p := by
  apply Subtype.ext
  change fromBlocks !![1, 0; 0, 1] !![0, 0; 0, 0] 0 !![(p : ℤ), 0; 0, p] *
    fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 *
      fromBlocks !![(p : ℤ), 0; 0, p] !![0, 0; 0, 0] 0 !![1, 0; 0, 1]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `K · δ · h₂(a) = rep₂ a`. -/
theorem gK_smul_diagRep_mulRight (p : ℕ) (a : ℤ) :
    gK • (diagRep p).mulRight (h₂ a) = rep₂ p a := by
  apply Subtype.ext
  change fromBlocks !![1, 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0] *
    (fromBlocks !![1, 0; 0, 1] !![0, 0; 0, 0] 0 !![(p : ℤ), 0; 0, p] *
      fromBlocks !![1, 0; 0, 0] !![a, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0]) =
      fromBlocks !![1, 0; 0, (p : ℤ)] !![a, 0; 0, 0] 0 !![(p : ℤ), 0; 0, 1]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `g₃ · δ · h₃(b, a) = rep₃ b a`. -/
theorem g₃_smul_diagRep_mulRight (p : ℕ) (b a : ℤ) :
    g₃ • (diagRep p).mulRight (h₃ b a) = rep₃ p b a := by
  apply Subtype.ext
  change fromBlocks !![0, 0; 1, 0] !![0, -1; 0, 0] !![0, 1; 0, 0] !![0, 0; 1, 0] *
    (fromBlocks !![1, 0; 0, 1] !![0, 0; 0, 0] 0 !![(p : ℤ), 0; 0, p] *
      fromBlocks !![-b, 1; 0, 0] !![0, a; 1, b] !![0, 0; -1, 0] !![0, 1; 0, 0]) =
      fromBlocks !![(p : ℤ), 0; -b, 1] !![0, 0; 0, a] 0 !![1, b; 0, (p : ℤ)]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- **`Sp(4, ℤ)` acts transitively on `Sp(4, ℤ) \ O(p)` by right multiplication.** -/
theorem exists_mulRight_diagRep {p : ℕ} [NeZero p] (hp : p.Prime) (q : HeckeQuot (Fin 2) p) :
    ∃ h : symplecticGroup (Fin 2) ℤ, (Sim.mk (diagRep p)).mulRight h = q := by
  obtain ⟨x, rfl⟩ := exists_heckeRep hp q
  rcases x with _ | ⟨a, b, c⟩ | a | ⟨b, a⟩
  · refine ⟨gJ, ?_⟩
    rw [HeckeQuot.mk_mulRight, diagRep_mulRight_gJ, Sim.mk_smul]
    rfl
  · refine ⟨gT !![((a : ℕ) : ℤ), ((b : ℕ) : ℤ); ((b : ℕ) : ℤ), ((c : ℕ) : ℤ)]
      (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl), ?_⟩
    rw [HeckeQuot.mk_mulRight, diagRep_mulRight_gT]
    rfl
  · refine ⟨h₂ ((a : ℕ) : ℤ), ?_⟩
    rw [HeckeQuot.mk_mulRight, ← Sim.mk_smul gK, gK_smul_diagRep_mulRight]
    rfl
  · refine ⟨h₃ ((b : ℕ) : ℤ) ((a : ℕ) : ℤ), ?_⟩
    rw [HeckeQuot.mk_mulRight, ← Sim.mk_smul g₃, g₃_smul_diagRep_mulRight]
    rfl

/-- **`O(p)` is the double coset of `diag(1, 1, p, p)`.** -/
theorem exists_smul_mulRight_diagRep {p : ℕ} [NeZero p] (hp : p.Prime) (γ : Sim (Fin 2) p) :
    ∃ g h : symplecticGroup (Fin 2) ℤ, γ = g • (diagRep p).mulRight h := by
  obtain ⟨h, hh⟩ := exists_mulRight_diagRep hp (Sim.mk γ)
  rw [HeckeQuot.mk_mulRight] at hh
  obtain ⟨g, hg⟩ := Quotient.exact hh
  exact ⟨g⁻¹, h, by rw [← hg, inv_smul_smul]⟩

/-- The same statement for matrices: `γ = g · diag(1, 1, p, p) · h`. -/
theorem exists_eq_mul_diagRep_mul {p : ℕ} [NeZero p] (hp : p.Prime) (γ : Sim (Fin 2) p) :
    ∃ g h : symplecticGroup (Fin 2) ℤ, γ.1 = g.1 * ((diagRep p).1 * h.1) := by
  obtain ⟨g, h, e⟩ := exists_smul_mulRight_diagRep hp γ
  exact ⟨g, h, by rw [e]; rfl⟩

end TauTrack.Siegel
