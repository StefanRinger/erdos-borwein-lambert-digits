import LambertDigits.Additive.ActiveArithmeticRates
import LambertDigits.Additive.ColoredPhaseLanding

/-! # The common actual arithmetic good event and its discharged source cost -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal union of the three genuine arithmetic comparison failures. -/
def arithmeticFailure (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  smallSaturationFailure w C' g Y n ∨ largeSquareFailure w C' g Y n ∨ remainderCapFailure w C C' g Y n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the unchanged original AP-source mass of the common arithmetic exception. -/
def arithmeticFailureMass (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y)
    (fun n => if arithmeticFailure w C C' g Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), outside the common exception the exact arithmetic landing event holds at every actual offset. -/
theorem arithmeticGoodAtOffset {w : ℕ → ℕ} {C : ℕ} {C' : ℝ} {g : ℕ} {Y : ℝ} {n t : ℕ}
    (hgood : ¬arithmeticFailure w C C' g Y n) (ht : t ∈ offsets w C' g Y) :
    coloredArithmeticGood w C (cap w Y) (modulus w Y) (primeCutoff w Y) (windowUpper w Y) n t := by
  refine ⟨?_,?_,?_⟩
  · intro p hp hP
    exact smallValuationAtOffset (fun hs => hgood (Or.inl hs)) ht hp hP
  · intro p hp hP
    exact noLargeSquareAtOffset (fun hs => hgood (Or.inr (Or.inl hs))) ht hp hP
  · exact remainderCapAtOffset (fun hr => hgood (Or.inr (Or.inr hr))) ht

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common genuine arithmetic exception has nonnegative AP mass. -/
theorem arithmeticFailureMassNonneg (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    0 ≤ arithmeticFailureMass w C C' g Y := by
  rw [arithmeticFailureMass,← sum_point_mass_mul (modulusPos w Y)]
  exact sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the one common arithmetic exception is bounded by the three proved actual-source masses. -/
theorem arithmeticFailureMassLe (w : ℕ → ℕ) (C : ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    arithmeticFailureMass w C C' g Y ≤ smallSaturationMass w C' g Y +
      largeSquareMass w C' g Y + remainderCapMass w C C' g Y := by
  unfold arithmeticFailureMass smallSaturationMass largeSquareMass remainderCapMass
  simp_rw [← sum_point_mass_mul (modulusPos w Y)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (point_mass_nonneg _ _ n)
  unfold arithmeticFailure
  by_cases hs : smallSaturationFailure w C' g Y n
  <;> by_cases hq : largeSquareFailure w C' g Y n
  <;> by_cases hr : remainderCapFailure w C C' g Y n
  <;> simp only [hs,hq,hr,or_self,or_true,true_or,or_false,false_or,ite_true,ite_false]
  <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact common arithmetic landing exception has vanishing mass under the original AP source. -/
theorem arithmeticFailureMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) {C' : ℝ} (hC' : 0 ≤ C')
    {g : ℕ} (hg : 0 < g) :
    Tendsto (arithmeticFailureMass w C C' g) atTop (𝓝 0) := by
  have hsum := ((smallSaturationMassTendsto hdiv hC' hg).add
    (largeSquareMassTendsto hdiv hC' hg)).add (remainderCapMassTendsto hdiv C hC hC' hg)
  apply squeeze_zero' (Eventually.of_forall (arithmeticFailureMassNonneg w C C' g))
    (Eventually.of_forall (arithmeticFailureMassLe w C C' g))
  simpa only [zero_add] using hsum

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.arithmeticGoodAtOffset
#print axioms LambertDigits.Additive.Active.arithmeticFailureMassTendsto
