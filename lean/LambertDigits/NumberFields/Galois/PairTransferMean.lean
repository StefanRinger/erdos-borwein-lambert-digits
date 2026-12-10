import LambertDigits.Arithmetic.Model.RecoveryMean

/-! # Original class weights for arbitrary real-valued tests -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PairTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem sample_sum_class_eq (Y : ℝ) (s : Fin (Q Y)) (f : ℕ → ℝ) :
    (∑ n ∈ classSample Y s, sampleWeight Y s n * f n) =
      ∑ n ∈ probe Y, sampleWeight Y s n * f n := by
  apply sum_subset (filter_subset _ _)
  intro n hn hnot
  change n ∉ classSample Y s at hnot
  simp only [sampleWeight, if_neg hnot, zero_mul]

theorem weighted_class_sum (Y : ℝ) (f : ℕ → ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ classSample Y s, sampleWeight Y s n * f n) =
      ∑ n ∈ probe Y, totalWeight Y n * f n := by
  simp_rw [sample_sum_class_eq]
  exact class_mean_eq_assembly Y f

theorem weighted_sample_majorant (Y : ℝ) (F : Fin (Q Y) → ℕ → ℝ) (G : ℕ → ℝ)
    (h : ∀ s, ∀ n ∈ classSample Y s, F s n ≤ G n) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ classSample Y s, sampleWeight Y s n * F s n) ≤
      ∑ n ∈ probe Y, totalWeight Y n * G n := by
  refine (sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left
    (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (h s n hn)
      (sample_weight_nonneg Y s n))) (initial_weight_nonneg Y s))).trans_eq ?_
  exact weighted_class_sum Y G

end LambertDigits.NumberFields.Galois.PairTransfer

#print axioms LambertDigits.NumberFields.Galois.PairTransfer.weighted_class_sum
