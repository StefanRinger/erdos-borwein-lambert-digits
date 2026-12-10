import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairClasses
import LambertDigits.NumberFields.Galois.PairTransferMean

/-! # Finite pair transfer of the actual partially active class field -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_Ptwo_eq (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R γ Y η good K).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (modelMarkedPath d r C R γ Y η good s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * (field d r C R γ Y η good K).expectation s pairStatistic = _
  rw [field_expectation]

theorem sourceError_mean (C : ℕ) (Y : ℝ) :
    (∑ n ∈ probe Y, totalWeight Y n * sourceError C Y n) =
      restCapMass C Y + squareMass C Y := by
  unfold sourceError LambertDigits.Additive.Model.TameModel.restCapMass LambertDigits.Additive.Model.TameModel.squareMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  unfold LambertDigits.Additive.Model.TameModel.remainderCapping LambertDigits.Additive.Model.TameModel.squareError
  ring

theorem field_Ptwo_le_sourceSample (r C R γ : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C R γ Y η (goodClass C Y) K).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n * classSourcePairs d r C R γ Y η n) +
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) := by
  let V : ℝ := (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η
  have hb (s : Fin (Q Y)) :
      (K s).law.mean (fun nz => pairStatistic
        (modelMarkedPath d r C R γ Y η (goodClass C Y) s nz)) ≤
      (∑ n ∈ classSample Y s, sampleWeight Y s n *
        (classSourcePairs d r C R γ Y η n + V * sourceError C Y n)) + V * (4 / lambda Y ^ 4) := by
    refine (modelClass_pair_le d r C R γ Y η (goodClass C Y) s (K s)).trans ?_
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_left
      (empiricalClass_pairs_le d r C R γ Y η s n (mem_filter.mp hn).2 hdQ hPU hS)
      (sample_weight_nonneg Y s n)
  rw [field_Ptwo_eq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ classSample Y s, sampleWeight Y s n *
          (classSourcePairs d r C R γ Y η n + V * sourceError C Y n)) +
          V * (4 / lambda Y ^ 4)) :=
      sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hb s) (initial_weight_nonneg Y s))
    _ = (∑ n ∈ probe Y, totalWeight Y n *
        (classSourcePairs d r C R γ Y η n + V * sourceError C Y n)) + V * (4 / lambda Y ^ 4) := by
      simp only [mul_add, sum_add_distrib]
      rw [PairTransfer.weighted_class_sum, PairTransfer.weighted_class_sum,
        ← sum_mul, initial_weight_sum, one_mul]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      have he : (∑ n ∈ probe Y, totalWeight Y n * (V * sourceError C Y n)) =
          V * (restCapMass C Y + squareMass C Y) := by
        rw [← sourceError_mean C Y, mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [he]
      dsimp [V]
      ring

theorem sourceSample_pair_transfer (r C R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n * classSourcePairs d r C R γ Y η n) ≤
      2 * (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ a ∈ words Y η,
          (d.collision r R γ (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) := by
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  calc
    _ = 2 * ∑ a ∈ words Y η, ∑ n ∈ sample (N Y), pointMass (N Y) (Q Y) n *
        PairTransfer.intervalPairs (PartiallyActiveField.physicalHeight d r) (d.actualUnitClass r R γ)
          (coverIndex a n) (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y) := by
      unfold classSourcePairs PairTransfer.intervalPairs
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    _ ≤ 2 * ∑ a ∈ words Y η,
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
          (d.collision r R γ (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro a ha
      simpa only [d.physicalCollision_actualUnitClass] using
        d.physical_probe_windows_le hr hC (d.actualUnitClass r R γ) (Q_pos Y) hN
          (dilations_pos ha) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    _ = _ := by rw [← mul_sum]; ring

theorem field_Ptwo_transfer_finite (r C R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C R γ Y η (goodClass C Y) K).Ptwo ≤
      2 * (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ a ∈ words Y η,
          (d.collision r R γ (N Y / a) +
            d.physicalBoundary C (N Y / a) (LambertDigits.Additive.Model.TameParameters.LPrime C Y))) +
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η *
        (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) :=
  (field_Ptwo_le_sourceSample d r C R γ Y η K hdQ hPU hS).trans
    (add_le_add (sourceSample_pair_transfer d r C R γ hr hC Y η hN) le_rfl)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
