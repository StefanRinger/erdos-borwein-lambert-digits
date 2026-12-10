import LambertDigits.Probability.Foundations

/-! A finite square identity for disjoint target lists. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- In a disjoint list family, at most one value contributes to each cell. -/
theorem disjoint_lists_square_at {α β : Type*} [Fintype α]
    (A : α → Finset β) (w : α → ℝ)
    (hd : ∀ z z', z ≠ z' → Disjoint (A z) (A z')) (a : β) :
    (∑ z, if a ∈ A z then w z else 0) ^ 2 =
      ∑ z, if a ∈ A z then (w z) ^ 2 else 0 := by
  classical
  by_cases ha : ∃ z, a ∈ A z
  · obtain ⟨z, hz⟩ := ha
    have hn : ∀ z', z' ≠ z → a ∉ A z' := by
      intro z' hzz haz
      exact (Finset.disjoint_left.mp (hd z' z hzz)) haz hz
    have hsum : (∑ z', if a ∈ A z' then w z' else 0) = w z := by
      rw [Finset.sum_eq_single z]
      · simp [hz]
      · intro z' _ hzz
        simp [hn z' hzz]
      · simp
    have hsum2 : (∑ z', if a ∈ A z' then (w z') ^ 2 else 0) = (w z) ^ 2 := by
      rw [Finset.sum_eq_single z]
      · simp [hz]
      · intro z' _ hzz
        simp [hn z' hzz]
      · simp
    rw [hsum, hsum2]
  · have hn : ∀ z, a ∉ A z := by simpa only [not_exists] using ha
    simp [hn]

/-- The exact square balance: no sign assumption on the weights is needed. -/
theorem disjoint_lists_square_sum {α β : Type*} [Fintype α] [Fintype β]
    (A : α → Finset β) (w : α → ℝ)
    (hd : ∀ z z', z ≠ z' → Disjoint (A z) (A z')) :
    (∑ a, (∑ z, if a ∈ A z then w z else 0) ^ 2) =
      ∑ z, ((A z).card : ℝ) * (w z) ^ 2 := by
  simp_rw [disjoint_lists_square_at A w hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_filter]
  simp

#print axioms disjoint_lists_square_sum
end LambertDigits.Probability
