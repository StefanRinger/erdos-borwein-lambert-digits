import LambertDigits.Pairs.Arithmetic.PairUpper
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The literal cumulative upper criterion on every real scale -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The existing epsilon-form upper bound is exactly the extended-real
limsup statement of  for the actual original U-classes.
-/
theorem markedCumulativeUpperIffLimsup {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R : ℕ) (hr : 0 < r) :
    d.CumulativeUpper r R ↔
      limsup (fun X : ℝ => ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal) := by
  constructor
  · intro hupper
    have hclasses := d.class_cumulative_limits_of_upper r R hr hupper
    have hsum := tendsto_finset_sum (d.unitClasses r R)
      (fun γ hγ => hclasses γ hγ)
    have hlim : Tendsto (fun X : ℝ => d.totalCumulativePairs r R X / X) atTop
        (𝓝 (d.totalCollisionConstant r R)) := by
      simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCumulativePairs,
        LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCollisionConstant, sum_div] using hsum
    exact (EReal.tendsto_coe.mpr hlim).limsup_eq.le
  · intro hupper ε hε
    have hlt : limsup (fun X : ℝ =>
        ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop <
        ((d.totalCollisionConstant r R + ε : ℝ) : EReal) :=
      hupper.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (eventually_lt_of_limsup_lt hlt).mono
      (fun X hX => (EReal.coe_lt_coe_iff.mp hX).le)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
All four actual marked pair criteria, through every real scale.
The finite U-class family and the positive parts before dilation are
unchanged. No correlation input or independent linear bound occurs.
-/
theorem markedPairCriteria {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R : ℕ) (hr : 0 < r) :
    (Tendsto (d.paperExcess r R) atTop (𝓝 0) ↔
      limsup (fun X : ℝ => ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) ∧
    ((limsup (fun X : ℝ => ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) ↔ d.ClassCumulativeLimits r R) ∧
    (d.ClassCumulativeLimits r R ↔ d.ClassDyadicLimits r R) := by
  have h := d.cor_3_25_pair_equivalences r R hr
  have hupper := markedCumulativeUpperIffLimsup d r R hr
  exact ⟨h.1.trans hupper, hupper.symm.trans h.2.1, h.2.2⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
A total cumulative upper bound alone supplies every actual dyadic
class limit, before any hitting or circle-law transfer.
-/
theorem markedClassDyadicLimitsOfCumulativeUpper {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R : ℕ) (hr : 0 < r)
    (hupper : limsup (fun X : ℝ =>
      ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) :
    d.ClassDyadicLimits r R := by
  have h := markedPairCriteria d r R hr
  exact h.2.2.mp (h.2.1.mp hupper)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The same actual upper bound discharges the complete original Ex_R
premise, with no refinement of marks or normalization change.
-/
theorem markedExcessTendstoOfCumulativeUpper {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R : ℕ) (hr : 0 < r)
    (hupper : limsup (fun X : ℝ =>
      ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) :
    Tendsto (d.paperExcess r R) atTop (𝓝 0) :=
  (markedPairCriteria d r R hr).1.mpr hupper

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.markedCumulativeUpperIffLimsup
#print axioms LambertDigits.Pairs.Arithmetic.markedPairCriteria
#print axioms LambertDigits.Pairs.Arithmetic.markedClassDyadicLimitsOfCumulativeUpper
#print axioms LambertDigits.Pairs.Arithmetic.markedExcessTendstoOfCumulativeUpper
