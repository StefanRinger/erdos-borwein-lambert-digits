import LambertDigits.Arithmetic.Model.RecoveryMean
import LambertDigits.Arithmetic.Model.ClassesExceptions
import LambertDigits.Arithmetic.Model.DeletionCost

/-! # Complete finite restoration costs

The core field is transferred to the actual H₊ void test. Every cost
appears separately in the inequality: the global model coupling,
original initial classes, the uncapped remainder field, deleted
incidences and exterior sources. The only distributional assumption
is the visible coupling from Lemma; no e⁻¹ lower value is assumed
in the transfer.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

set_option backward.isDefEq.respectTransparency false

/-- The actual arithmetic cell average after the fixed deletion decisions. -/
def retainedArithMean (Y η : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
    sampleWeight Y s n * emptyProportion (arithList Y η (goodClass Y) s n)

/-- On a good class, exactly the two local conditions must be paid for. -/
theorem deletion_sum_eq_on_good_class (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass Y s) :
    ((∑ i : Fin (k Y), if retained Y (goodClass Y) s i.val then 0
      else (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℕ) : ℝ) =
      deletionSum Y η s := by
  rw [Nat.cast_sum]
  unfold deletionSum
  apply sum_congr rfl
  intro i _
  have hkeep : retained Y (goodClass Y) s i.val ↔
      ¬(mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
        smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)) := by
    simp only [retained, arithRetained, hs, true_and, not_or, not_lt]
  simp only [hkeep, ite_not, Nat.cast_ite, Nat.cast_zero]

/-- Every bad initial class retains its weight and costs at most one. -/
theorem retained_empty_proportion_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (arithList Y η (goodClass Y) s n) ≤
      emptyProportion (fullArithList Y η s n) +
      (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η := by
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    have hNat := empty_loss_arith_deletion Y η (goodClass Y) s n
    have hreal : ((emptyCells (arithList Y η (goodClass Y) s n)).card : ℝ) ≤
        ((emptyCells (fullArithList Y η s n)).card : ℝ) + deletionSum Y η s := by
      rw [← deletion_sum_eq_on_good_class Y η s hs]
      exact_mod_cast hNat
    unfold emptyProportion
    rw [← add_div]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  · simp only [hs, not_false_eq_true, if_true]
    have hdel : 0 ≤ deletionSum Y η s / (J Y η : ℝ) :=
      div_nonneg (deletionSum_nonneg Y η s) (Nat.cast_nonneg _)
    linarith [empty_proportion_nonneg (fullArithList Y η s n),
      empty_proportion_le_one (arithList Y η (goodClass Y) s n)]

theorem retained_arith_mean_le (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    retainedArithMean Y η ≤
      (∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) +
      badClassMass Y + deletionMass Y η := by
  unfold retainedArithMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * (emptyProportion (fullArithList Y η s n) +
          (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (retained_empty_proportion_le Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      have hs (s : Fin (Q Y)) :
          (∑ n ∈ probe Y, sampleWeight Y s n *
            (emptyProportion (fullArithList Y η s n) +
              (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η)) =
          (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) +
            (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η := by
        simp only [mul_add, sum_add_distrib, ← sum_mul,
          model_coupling_sample_sum Y s (K s), one_mul]
      simp_rw [hs]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass,
        ← mul_div_assoc, ← sum_div]

/-- Coupling costs are summed with the original class masses. -/
theorem kernel_field_le_retained_mean (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).empty ≤
      retainedArithMean Y η + 4 / lambda Y ^ 4 + restCapMass Y := by
  change (modelField Y η (goodClass Y) K).empty ≤ _
  rw [model_field_empty_eq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          emptyProportion (arithList Y η (goodClass Y) s n)) + 4 / lambda Y ^ 4 +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
      exact sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (model_coupling_empty_comparison Y η (goodClass Y) s (K s) hdQ hdP hcover hPU)
        (initial_weight_nonneg Y s))
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, initial_weight_sum, one_mul, class_mean_eq_assembly]
      unfold retainedArithMean restCapMass
      congr 1
      apply sum_congr rfl
      intro n _
      congr 1
      by_cases h : ∃ t ∈ candidates Y, w Y <
        ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
        simp only [remainderCapping, h, if_true, if_false]

/-- Proposition: the complete finite arithmetic transfer.
None of the costs displayed on the right contains an assumed void
lower bound. The dilation set is restricted before applying the core.
-/
theorem recovery_finite (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).empty ≤
      arithCellMean emptyIndicator Y η + outsideMean Y η + 4 / lambda Y ^ 4 +
        badClassMass Y + restCapMass Y + deletionMass Y η := by
  have hmodel := kernel_field_le_retained_mean Y η K hdQ hdP hcover hPU
  have hinnen := retained_arith_mean_le Y η K
  have haussen := full_arith_mean_le Y η
  linarith

#print axioms recovery_finite

end LambertDigits.Arithmetic.Model.PaperArray
