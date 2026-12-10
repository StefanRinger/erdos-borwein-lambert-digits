import LambertDigits.Foundations.Analytic.CircleWordPositivity
import LambertDigits.Resonance.Natural.Endpoints

/-!
# Full support and positive masses in the original resonant digit laws

The probability measures, sign reflection, cylinders and phase average are
exactly the existing objects. The general Poisson full-support theorem is
reused. The pure model is reached by the proved equality of actual measures.
No arithmetic law of a different coefficient sequence is substituted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open MeasureTheory.Measure
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Digits.Laws LambertDigits.Binary LambertDigits.Resonance.Natural

/-- Paper  lem:res-full-support (Lemma 3.7), full support of each actual
pure measure from eq:res-circle-model (Equation 3.12).
-/
theorem pureCircleOpenPos {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    IsOpenPosMeasure (pureCircleMeasure (r := r) s ψ) := by
  rw [← proxyCircleMeasure_eq_pureCircleMeasure s hc hr ht ψ]
  exact proxyCircleMeasure_isOpenPosMeasure d hc hr ht ψ

/-- Paper  lem:res-full-support (Lemma 3.7), full support of the exact
pure digit law, including a negative original series value.
-/
theorem pureSignedCircleOpenPos {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (α : ℝ) :
    IsOpenPosMeasure
      (signedCircleLaw α (pureModelLaw (r := r) s ψ) : Measure UnitAddCircle) := by
  rw [← proxyLaw_eq_pureModelLaw s hc hr ht ψ]
  exact proxySignedCircleOpenPos d hc hr ht ψ α

/-- Paper  lem:res-full-support (Lemma 3.7), every word under the pure
digit law has positive mass in every phase.
-/
theorem pureSignedWordMassPositive {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (α : ℝ) (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (((signedCircleLaw α (pureModelLaw (r := r) s ψ))
      (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  rw [← proxyLaw_eq_pureModelLaw s hc hr ht ψ]
  exact proxySignedWordMassPositive d hc hr ht ψ α L v hv

/-- Paper  lem:res-full-support (Lemma 3.7), the unrestricted pure-model
word mass is the same positive finite phase average.
-/
theorem pureMeanSignedWordMassPositive {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (α : ℝ) (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (phasePeriod r t),
      (((signedCircleLaw α (pureModelLaw (r := r) s ψ.val))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
        (phasePeriod r t : ℝ) := by
  have hq : 0 < phasePeriod r t := phasePeriod_pos (r := r) ht
  apply div_pos _ (by exact_mod_cast hq)
  apply sum_pos
  · intro ψ _hψ
    exact pureSignedWordMassPositive s hc hr ht ψ.val α L v hv
  · exact ⟨⟨0, hq⟩, mem_univ _⟩

/-- Paper  thm:res-general (Theorem 3.11), the unchanged all-scale
natural conclusion together with positivity of its actual phase and mean
word masses. The validity condition v < B^L is retained explicitly.
-/
def PositiveGeneralNaturalConclusion {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) : Prop :=
  LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d ∧
  (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
    0 < (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
      (proxyCircleLaw (r := r) d ψ))
      (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
  (∀ L v : ℕ, v < (c ^ r) ^ L →
    0 < (∑ ψ : Fin (phasePeriod r t),
      (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
        (proxyCircleLaw (r := r) d ψ.val))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
        (phasePeriod r t : ℝ))

/-- Paper  thm:res-general (Theorem 3.11), model positivity strengthens
any already established original natural conclusion without a new input.
-/
theorem positiveGeneralNaturalConclusion {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hNatural : LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d) :
    PositiveGeneralNaturalConclusion (r := r) d := by
  refine ⟨hNatural, ?_, ?_⟩
  · intro ψ _hψ L v hv
    exact proxySignedWordMassPositive d hc hr ht ψ _ L v hv
  · intro L v hv
    exact proxyMeanSignedWordMassPositive d hc hr ht _ L v hv

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.pureCircleOpenPos
#print axioms LambertDigits.Foundations.Analytic.pureSignedCircleOpenPos
#print axioms LambertDigits.Foundations.Analytic.pureSignedWordMassPositive
#print axioms LambertDigits.Foundations.Analytic.pureMeanSignedWordMassPositive
#print axioms LambertDigits.Foundations.Analytic.positiveGeneralNaturalConclusion
