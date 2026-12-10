import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonEventMass

/-!
# Literal event masses for summable countable weights

This elementary interface is shared by the actual product-Poisson law and
the finite event bookkeeping. It applies to any summable weights; no
event estimate or independence property is built into the definition.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

variable {Ω ι : Type*}

def weightedEventMass (w : Ω → ℝ) (E : Set Ω) : ℝ := ∑' x, E.indicator w x

theorem weightedEventMass_summable {w : Ω → ℝ} (hs : Summable w) (E : Set Ω) :
    Summable (E.indicator w) := hs.indicator E

theorem weightedEventMass_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (E : Set Ω) :
    0 ≤ weightedEventMass w E := by
  apply tsum_nonneg
  intro x
  by_cases hx : x ∈ E <;> simp [Set.indicator, hx, hw x]

theorem weightedEventMass_univ (w : Ω → ℝ) :
    weightedEventMass w Set.univ = ∑' x, w x := by simp [weightedEventMass]

theorem weightedEventMass_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable w)
    {E F : Set Ω} (hEF : E ⊆ F) : weightedEventMass w E ≤ weightedEventMass w F := by
  apply Summable.tsum_le_tsum _ (hs.indicator E) (hs.indicator F)
  intro x
  by_cases hx : x ∈ E
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hEF hx), le_refl]
  · rw [Set.indicator_of_notMem hx]
    by_cases hf : x ∈ F
    · simpa only [Set.indicator_of_mem hf] using hw x
    · simp only [Set.indicator_of_notMem hf, le_refl]

theorem weightedEventMass_union_add_inter {w : Ω → ℝ} (hs : Summable w) (E F : Set Ω) :
    weightedEventMass w (E ∪ F) + weightedEventMass w (E ∩ F) =
      weightedEventMass w E + weightedEventMass w F := by
  unfold weightedEventMass
  rw [← (hs.indicator (E ∪ F)).tsum_add (hs.indicator (E ∩ F)),
    ← (hs.indicator E).tsum_add (hs.indicator F)]
  apply tsum_congr
  intro x
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;> simp [Set.indicator, he, hf]

theorem weightedEventMass_union_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Summable w) (E F : Set Ω) :
    weightedEventMass w (E ∪ F) ≤ weightedEventMass w E + weightedEventMass w F := by
  linarith [weightedEventMass_union_add_inter hs E F, weightedEventMass_nonneg hw (E ∩ F)]

theorem weightedEventMass_empty (w : Ω → ℝ) : weightedEventMass w ∅ = 0 := by
  simp [weightedEventMass]

theorem weightedEventMass_compl {w : Ω → ℝ} (hs : HasSum w 1) (E : Set Ω) :
    weightedEventMass w Eᶜ = 1 - weightedEventMass w E := by
  have h := weightedEventMass_union_add_inter hs.summable E Eᶜ
  simp only [Set.union_compl_self, Set.inter_compl_self, weightedEventMass_empty,
    weightedEventMass_univ, hs.tsum_eq, add_zero] at h
  linarith

theorem weightedEventMass_le_one {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : HasSum w 1) (E : Set Ω) : weightedEventMass w E ≤ 1 := by
  have hh := weightedEventMass_mono hw hs.summable (Set.subset_univ E)
  simpa only [weightedEventMass_univ, hs.tsum_eq] using hh

theorem weightedEventMass_biUnion_le [DecidableEq ι] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (J : Finset ι) (E : ι → Set Ω) :
    weightedEventMass w (⋃ i ∈ J, E i) ≤ ∑ i ∈ J, weightedEventMass w (E i) := by
  induction J using Finset.induction_on with
  | empty => simp [weightedEventMass_empty]
  | @insert i J hi ih =>
      have he : (⋃ j ∈ insert i J, E j) = E i ∪ (⋃ j ∈ J, E j) := by ext x; simp
      rw [he, sum_insert hi]
      exact (weightedEventMass_union_le hw hs (E i) (⋃ j ∈ J, E j)).trans
        (add_le_add (le_refl _) ih)

theorem weightedEventMass_diff_lower {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Summable w) (E F : Set Ω) :
    weightedEventMass w E - weightedEventMass w F ≤ weightedEventMass w (E \ F) := by
  have hsub : E ⊆ (E \ F) ∪ F := by
    intro x hx
    by_cases hf : x ∈ F
    · exact Or.inr hf
    · exact Or.inl ⟨hx, hf⟩
  have h := (weightedEventMass_mono hw hs hsub).trans (weightedEventMass_union_le hw hs (E \ F) F)
  linarith

theorem weightedEventMass_poisson (mu : ℝ) (E : Set ℕ) :
    weightedEventMass (LambertDigits.Digits.Foundation.PoissonCells.poissonWeight mu) E = poissonEventMass mu E := rfl

end
end LambertDigits.Digits.Foundation.EntropyTransfer
