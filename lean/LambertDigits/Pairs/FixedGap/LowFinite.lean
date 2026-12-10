import LambertDigits.Pairs.FixedGap.LowArithmetic
import LambertDigits.Collision.KernelRemainder

/-! # Finite low-frequency comparison without independence of the shift -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the globally recorded
low test, including the actual dependent correction. -/
def recordedLowPart {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) (L : ℝ) (n : ℕ) : ℂ :=
  recordedIndicator d u b m n * kernel L
    ((pairDifference (modelPrimes u) (b : ℤ) n : ℝ) + recordedShift d u b m n)

/-- Paper: lem:sg-progressions (Lemma C.2), replacing two bounded
tests that agree on the good set costs precisely its actual bad cardinality. -/
theorem sumDifferenceOnBadSet (A : Finset ℕ) (P : ℕ → Prop)
    (F G : ℕ → ℂ) {M : ℝ} (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (heq : ∀ n ∈ A, P n → F n = G n) :
    ‖(∑ n ∈ A, F n) - ∑ n ∈ A, G n‖ ≤
      (2 * M) * ((A.filter (fun n => ¬P n)).card : ℝ) := by
  rw [← sum_sub_distrib]
  have he : (∑ n ∈ A, (F n - G n)) =
      ∑ n ∈ A.filter (fun k => ¬P k), (F n - G n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hp : P n := by
      by_contra hp
      exact hnot (mem_filter.mpr ⟨hn, hp⟩)
    rw [heq n hn hp, sub_self]
  rw [he]
  calc
    _ ≤ ∑ n ∈ A.filter (fun n => ¬P n), ‖F n - G n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ A.filter (fun n => ¬P n), 2 * M := by
      apply sum_le_sum
      intro n _
      exact (norm_sub_le _ _).trans (by linarith [hF n, hG n])
    _ = _ := by simp [mul_comm]

/-- Paper: lem:sg-progressions (Lemma C.2), one common kernel
bound controls both the actual and globally recorded low terms. -/
theorem lowPartsNormBound {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) {L M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M) (n : ℕ) :
    ‖trueLowPart d b m L n‖ ≤ M ∧ ‖recordedLowPart d u b m L n‖ ≤ M := by
  constructor
  · unfold trueLowPart
    split_ifs
    · exact hK _
    · simpa only [norm_zero] using hM
  · unfold recordedLowPart
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (recordedIndicatorNorm d u b m n)
      (norm_nonneg _)).trans_eq (one_mul _)).trans (hK _)

/-- Paper: lem:sg-progressions (Lemma C.2), the unconditioned
arithmetic replacement uses the same previously bounded joint bad set. -/
theorem lowArithmeticExchange {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {u : ℝ} (hu : 0 ≤ u) (b : ℕ) (m : ℤ) (W s : ℕ)
    (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u)
    {L M : ℝ} (hM : 0 ≤ M) (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M) :
    ‖(∑ n ∈ initialClass u W s, trueLowPart d b m L n) -
      ∑ n ∈ initialClass u W s, recordedLowPart d u b m L n‖ ≤
        2 * M * ((badSource u W s b).card : ℝ) := by
  apply sumDifferenceOnBadSet _ (goodSource u b)
    (trueLowPart d b m L) (recordedLowPart d u b m L)
    (fun n => (lowPartsNormBound d u b m hM hK n).1)
    (fun n => (lowPartsNormBound d u b m hM hK n).2)
  intro n hn hgood
  have hn0 : n ≠ 0 := by
    have h := (mem_Ioc.mp (mem_filter.mp hn).1).1
    omega
  exact trueLowPartOnGood d hu b m L hn0 hgood hS horder

/-- Paper: lem:sg-progressions (Lemma C.2), the kernel shift
comparison is pointwise and allows arbitrary dependence on the source. -/
theorem kernelShiftSumBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (L w : ℝ), 0 < L → 0 ≤ w → w ≤ L →
      ∀ (g : ℕ → ℂ) (z δ : ℕ → ℝ), (∀ n, ‖g n‖ ≤ 1) → (∀ n, |δ n| ≤ w) →
      ‖(∑ n ∈ A, g n * kernel L (z n + δ n)) -
        ∑ n ∈ A, g n * kernel L (z n)‖ ≤
          (C * w / L ^ 2) * ∑ n ∈ A, gridProfile L (z n) := by
  obtain ⟨C, hC, hshift⟩ := kernel_small_shift_bound
  refine ⟨C, hC, ?_⟩
  intro A L w hL hw hwL g z δ hg hδ
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ A, ‖g n * kernel L (z n + δ n) - g n * kernel L (z n)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ A, (C * w / L ^ 2) * gridProfile L (z n) := by
      apply sum_le_sum
      intro n _
      rw [← mul_sub, norm_mul]
      exact ((mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)).trans_eq
        (one_mul _)).trans (hshift L hL w hw hwL (z n) (δ n) (hδ n))
    _ = _ := by rw [mul_sum]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.lowArithmeticExchange
#print axioms LambertDigits.Pairs.FixedGap.kernelShiftSumBound
