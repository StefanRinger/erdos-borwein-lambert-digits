import LambertDigits.Foundations.Analytic.PaperLowWeighted
import LambertDigits.NumberFields.Galois.ResonanceMarksMoments

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-low-weighted (Equation C.12), the sum over phase
classes is exactly the joint accepted-pair indicator for reduced labels. -/
theorem reducedLabelPhasePairSum (r R γ : ℕ) (a b : ℤ × ℤ)
    (ha : a.2 % t = a.2) (hb : b.2 % t = b.2) :
    (∑φ∈range t,
      (if d.residueMarkPredicate r R γ φ a then (1:ℂ) else 0) *
      (if d.residueMarkPredicate r R γ φ b then (1:ℂ) else 0)) =
      if acceptedOriginalLabels c t r R γ a b then 1 else 0 := by
  have hca : (d.phaseIndex a.2:ℤ)=a.2 := by rw [d.phaseIndex_cast,ha]
  have hcb : (d.phaseIndex b.2:ℤ)=b.2 := by rw [d.phaseIndex_cast,hb]
  have hpred (v : ℤ × ℤ) (hv : (d.phaseIndex v.2:ℤ)=v.2) (φ : ℕ) :
      d.residueMarkPredicate r R γ φ v ↔
        d.unitClass r R γ v ∧ d.phaseIndex v.2=φ := by
    simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.residueMarkPredicate,
      LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClass]
    constructor
    · rintro ⟨hu,hγ,hφ⟩
      exact ⟨⟨hu,hγ⟩, by exact_mod_cast hv.trans hφ⟩
    · rintro ⟨⟨hu,hγ⟩,hφ⟩
      exact ⟨hu,hγ,hv.symm.trans (by exact_mod_cast hφ)⟩
  have hphase : d.phaseIndex a.2=d.phaseIndex b.2 ↔ a.2=b.2 := by
    constructor
    · intro h
      have hh := congrArg (fun n:ℕ => (n:ℤ)) h
      simpa only [hca,hcb] using hh
    · intro h
      rw [h]
  have haccept : acceptedOriginalLabels c t r R γ a b ↔
      d.unitClass r R γ a ∧ d.unitClass r R γ b ∧ d.phaseIndex a.2=d.phaseIndex b.2 := by
    rw [hphase]
    simp only [acceptedOriginalLabels,LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClass]
    tauto
  simp_rw [haccept,hpred a hca,hpred b hcb]
  by_cases hA : d.unitClass r R γ a
  · by_cases hB : d.unitClass r R γ b
    · simp only [hA,hB,true_and]
      by_cases hp : d.phaseIndex a.2=d.phaseIndex b.2
      · rw [hp]
        simp [d.phaseIndex_lt]
      · rw [if_neg hp]
        apply sum_eq_zero
        intro φ hφ
        by_cases hφa : d.phaseIndex a.2=φ
        · have hφb : d.phaseIndex b.2≠φ := by
            intro hh
            exact hp (hφa.trans hh.symm)
          simp [hφb]
        · simp [hφa]
    · simp [hB]
  · simp [hA]

/-- Paper: eq:res-low-weighted (Equation C.12), F^Q for the actual
printed record, extended periodically to the full integer source. -/
def paperRecordedPhaseTest (r R γ : ℕ) (X : ℝ) (φ : ℕ) (m : ℤ) : ℂ :=
  if d.residueMarkPredicate r R γ φ
    (periodicIntegerLabel (paperCappedLabel d r X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X) m)
  then 1 else 0

/-- Paper: eq:res-low-weighted (Equation C.12), the printed G_Q
is literally the finite sum of products of the actual phase indicators. -/
theorem paperRecordedPairWeightEqPhaseSum (r R γ : ℕ) (X : ℝ) (b : ℤ) (n : ℕ) :
    paperRecordedPairWeight d r R γ X b n =
      ∑φ∈range t, paperRecordedPhaseTest d r R γ X φ (n:ℤ) *
        paperRecordedPhaseTest d r R γ X φ ((n:ℤ)+b) := by
  unfold paperRecordedPairWeight signedPeriodicPairWeight paperRecordedPhaseTest
  symm
  apply reducedLabelPhasePairSum d r R γ
  · exact Int.emod_emod _ _
  · exact Int.emod_emod _ _

/-- Paper: eq:res-low-weighted (Equation C.12), A_Q retains the
original source average of the finite phase-product sum. -/
theorem paperRecordedPairMeanEqPhaseSum (r R γ : ℕ) (X u : ℝ) (b : ℤ) :
    paperRecordedPairMean d r R γ X u b =
      sourcesMean u (fun n => ∑φ∈range t,
        paperRecordedPhaseTest d r R γ X φ (n:ℤ) *
          paperRecordedPhaseTest d r R γ X φ ((n:ℤ)+b)) := by
  unfold paperRecordedPairMean
  congr 1
  funext n
  exact paperRecordedPairWeightEqPhaseSum d r R γ X b n

/-- Paper: eq:res-low-weighted (Equation C.12), every actual
phase indicator has the exact printed integer period Q. -/
theorem paperRecordedPhaseTestPeriodic (r R γ : ℕ) (X : ℝ) (φ : ℕ) :
    Function.Periodic (paperRecordedPhaseTest d r R γ X φ)
      (LambertDigits.Arithmetic.Model.PaperParameter.Q X:ℤ) := by
  intro m
  unfold paperRecordedPhaseTest
  rw [periodicIntegerLabelPeriodic]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.reducedLabelPhasePairSum
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPairWeightEqPhaseSum
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPairMeanEqPhaseSum
#print axioms LambertDigits.Foundations.Analytic.paperRecordedPhaseTestPeriodic
