import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset

/-!
# JSP-000492 (Erdős Problem #605) — Core Definitions

Formal definitions for repeated distances on a two-dimensional sphere in `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`):
- `unorderedDistPairs P d`: the number of unordered 2-element subsets `{x, y} ⊆ P` with
  `dist x y = d`.
- `orderedDistPairs P d`: the number of ordered pairs `(x, y) ∈ P × P` with `x ≠ y` and
  `dist x y = d`.
-/

namespace Erdos605

open scoped Classical

/-- The number of unordered 2-element subsets `{x, y} ⊆ P` whose Euclidean distance equals `d`. -/
noncomputable def unorderedDistPairs (P : Finset (EuclideanSpace ℝ (Fin 3))) (d : ℝ) : ℕ :=
  ((P.powersetCard 2).filter (fun S => ∃ x y, S = {x, y} ∧ dist x y = d)).card

/-- The number of ordered pairs `(x, y)` of distinct points in `P` with `dist x y = d`. -/
noncomputable def orderedDistPairs (P : Finset (EuclideanSpace ℝ (Fin 3))) (d : ℝ) : ℕ :=
  (P.offDiag.filter (fun p => dist p.1 p.2 = d)).card

/-- Unordered pairs at distance `d` are at least `|I|` whenever an injective map sends `I` into
2-element subsets `{x, y} ⊆ P` with `dist x y = d`. -/
lemma card_le_unorderedDistPairs_of_inj {ι : Type*} (I : Finset ι)
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (d : ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i ∈ I, x i ∈ P) (hy : ∀ i ∈ I, y i ∈ P)
    (hne : ∀ i ∈ I, x i ≠ y i) (hd : ∀ i ∈ I, dist (x i) (y i) = d)
    (hinj : ∀ i₁ ∈ I, ∀ i₂ ∈ I, ({x i₁, y i₁} : Finset _) = {x i₂, y i₂} → i₁ = i₂) :
    I.card ≤ unorderedDistPairs P d := by
  unfold unorderedDistPairs
  apply Finset.card_le_card_of_injOn (fun i => ({x i, y i} : Finset _))
  · intro i hi
    rw [Finset.mem_coe] at hi ⊢
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair (hne i hi)⟩, x i, y i, rfl, hd i hi⟩
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx i hi
    · exact hy i hi
  · intro i₁ hi₁ i₂ hi₂ heq
    exact hinj i₁ (Finset.mem_coe.mp hi₁) i₂ (Finset.mem_coe.mp hi₂) heq

end Erdos605
