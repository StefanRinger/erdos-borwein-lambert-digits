import LambertDigits.Additive.Model.TameCouplingMean
import LambertDigits.Additive.Model.TameOutsideSources
import LambertDigits.Additive.Model.TamePositions
import LambertDigits.Additive.Model.TameDeletionCost

/-!
# Complete finite restoration for the general plus shift

The actual f-model is transferred to the test H_f=0. All costs appear
separately in the inequality: coupling, bad initial classes, remainder
cap, large prime squares, local incidence deletions, and outer sources.
The summation adapters are the existing cell encoding and the unchanged
two-stage class average; all lists and costs depend on C.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

/-- Complete inner lists count exactly the actual empty target cells. -/
theorem full_arith_list_empty_proportion_eq (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList f C Y η s n) =
      (∑ c ∈ cells (words Y η) (TameParameters.x0 C Y) (ell Y),
        if innerEmpty f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2
        then (1 : ℝ) else 0) / TameParameters.J C Y η := by
  rw [empty_proportion_eq_sum]
  apply congrArg (fun r : ℝ => r / (TameParameters.J C Y η : ℝ))
  calc
    (∑ a : Fin (TameParameters.J C Y η),
        if ReadField.hits (fullArithList f C Y η s n) a = 0
        then (1 : ℝ) else 0) =
      ∑ a : Fin (TameParameters.J C Y η),
        if innerEmpty f
          (coverIndex ((cellsEncoding (words Y η) (TameParameters.x0 C Y)
            (ell Y)).symm a).val.1 n)
          (TameParameters.LPrime C Y)
          ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val.2
        then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      have heq : ReadField.hits (fullArithList f C Y η s n) a = 0 ↔
          a ∈ emptyCells (fullArithList f C Y η s n) := by
        simp only [emptyCells, mem_filter, mem_univ, true_and]
      have hi := heq.trans (full_arith_list_empty_iff f C Y η s n a)
      by_cases hh : ReadField.hits (fullArithList f C Y η s n) a = 0
      · have hh' := hi.mp hh
        simp only [hh, hh', if_true]
      · have hh' := mt hi.mpr hh
        simp only [hh, hh', if_false]
    _ = _ := by
      simpa only [TameParameters.J, M] using
        sum_cells_encoding (words Y η) (TameParameters.x0 C Y) (ell Y)
          (fun c => if innerEmpty f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2
            then (1 : ℝ) else 0)

theorem full_arith_list_empty_proportion_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList f C Y η s n) ≤ cellTest (emptyIndicator f) C Y η n +
      (∑ d ∈ words Y η, outsideCellTest f (coverIndex d n)
        (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y)) / M Y η := by
  rw [full_arith_list_empty_proportion_eq]
  have hpoint := sum_le_sum
    (s := cells (words Y η) (TameParameters.x0 C Y) (ell Y))
    (fun c _ => inner_empty_indicator_le f (coverIndex c.1 n) (TameParameters.LPrime C Y) c.2)
  have hdiv := div_le_div_of_nonneg_right hpoint (Nat.cast_nonneg (TameParameters.J C Y η))
  rw [sum_add_distrib, add_div] at hdiv
  apply hdiv.trans_eq
  congr 1
  simp only [cells, sum_product, outsideCellTest, outsideHits, ← sum_div, div_div,
    TameParameters.J, M, Nat.cast_mul, mul_comm]

/-- Averaging the full inner comparison gives the actual outer test. -/
theorem full_arith_mean_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList f C Y η s n)) ≤
      arithCellMean (emptyIndicator f) C Y η + outsideMean f C Y η := by
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (cellTest (emptyIndicator f) C Y η n +
          (∑ d ∈ words Y η, outsideCellTest f (coverIndex d n)
            (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y)) / M Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (full_arith_list_empty_proportion_le f C Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      rw [class_mean_eq_assembly]
      simp only [mul_add, sum_add_distrib, arithCellMean, outsideMean]
      congr 1
      simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]

/-- A bad class retains its weight and costs at most one. -/
theorem retained_empty_proportion_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (arithList f C Y η (goodClass C Y) s n) ≤
      emptyProportion (fullArithList f C Y η s n) +
      (if ¬goodClass C Y s then 1 else 0) +
      deletionSum C Y η s / TameParameters.J C Y η := by
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    have hNat := empty_loss_arith_deletion f C Y η (goodClass C Y) s n
    have hreal : ((emptyCells (arithList f C Y η (goodClass C Y) s n)).card : ℝ) ≤
        ((emptyCells (fullArithList f C Y η s n)).card : ℝ) + deletionSum C Y η s := by
      rw [← deletion_sum_eq_on_good_class C Y η s hs]
      exact_mod_cast hNat
    unfold emptyProportion
    rw [← add_div]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  · simp only [hs, not_false_eq_true, if_true]
    have hdel : 0 ≤ deletionSum C Y η s / (TameParameters.J C Y η : ℝ) :=
      div_nonneg (deletionSum_nonneg C Y η s) (Nat.cast_nonneg _)
    linarith [empty_proportion_nonneg (fullArithList f C Y η s n),
      empty_proportion_le_one (arithList f C Y η (goodClass C Y) s n)]

theorem retained_arith_mean_le (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    retainedArithMean f C Y η ≤
      (∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * emptyProportion (fullArithList f C Y η s n)) +
      badClassMass C Y + deletionMass C Y η := by
  unfold retainedArithMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * (emptyProportion (fullArithList f C Y η s n) +
          (if ¬goodClass C Y s then 1 else 0) +
          deletionSum C Y η s / TameParameters.J C Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (retained_empty_proportion_le f C Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      have hs (s : Fin (Q Y)) :
          (∑ n ∈ probe Y, sampleWeight Y s n *
            (emptyProportion (fullArithList f C Y η s n) +
              (if ¬goodClass C Y s then 1 else 0) +
              deletionSum C Y η s / TameParameters.J C Y η)) =
          (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList f C Y η s n)) +
            (if ¬goodClass C Y s then 1 else 0) +
            deletionSum C Y η s / TameParameters.J C Y η := by
        simp only [mul_add, sum_add_distrib, ← sum_mul,
          model_coupling_sample_sum C Y s (K s), one_mul]
      simp_rw [hs]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass,
        ← mul_div_assoc, ← sum_div]

/-- All finite restoration costs of the concrete f-model. -/
theorem recovery_finite {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (Y η : ℝ) (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (modelField f C Y η (goodClass C Y) K).empty ≤
      arithCellMean (emptyIndicator f) C Y η + outsideMean f C Y η + 4 / lambda Y ^ 4 +
        badClassMass C Y + restCapMass C Y + squareMass C Y + deletionMass C Y η := by
  have hmodel := model_field_le_retained_mean hf C Y η K hdQ hdP hcover hPU
  have hinnen := retained_arith_mean_le f C Y η K
  have haussen := full_arith_mean_le f C Y η
  linarith

#print axioms full_arith_list_empty_proportion_eq
#print axioms full_arith_mean_le
#print axioms retained_arith_mean_le
#print axioms recovery_finite

end LambertDigits.Additive.Model.TameModel
