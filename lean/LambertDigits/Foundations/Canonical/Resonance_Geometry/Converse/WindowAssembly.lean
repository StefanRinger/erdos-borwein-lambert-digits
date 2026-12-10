import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowCounting

/-! The actual full cells read disjoint subsets of the same word interval.
Their total integer window length is at most the literal word length. -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Geometry.Converse

theorem sum_cellWindowLength_le {angle μ : ℝ} {vbar : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv₀ : 0 ≤ vbar)
    (hvμ : (vbar : ℝ) < μ) (hH : 0 < H) :
    ∑ k ∈ paperCellNumbers angle μ L H,
      cellWindowLength angle μ vbar H k ≤ L := by
  have hdisj : (paperCellNumbers angle μ L H : Set ℤ).PairwiseDisjoint
      (integerCellWindow angle μ vbar H) := by
    intro k hk k' hk' hne
    exact integerCellWindow_disjoint hangle vbar hH hne
  have hsub : (paperCellNumbers angle μ L H).biUnion
      (integerCellWindow angle μ vbar H) ⊆ Ioc (0 : ℤ) (L : ℤ) := by
    intro j hj
    obtain ⟨k, hk, hj⟩ := mem_biUnion.mp hj
    obtain ⟨hlo,hhi⟩ := cellWindow_index_bounds hangle hμ hv₀ hvμ hH hk
      ((mem_integerCellWindow_iff hangle μ vbar H k j).mp hj)
    exact mem_Ioc.mpr ⟨by omega,hhi⟩
  have hh := card_le_card hsub
  rw [card_biUnion hdisj] at hh
  simpa only [integerCellWindow, Int.card_Ioc, cellWindowLength,
    sub_zero, Int.toNat_natCast] using hh

#print axioms sum_cellWindowLength_le
end LambertDigits.Resonance.Geometry.Converse
