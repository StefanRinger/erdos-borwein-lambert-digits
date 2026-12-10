import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Applications.Classical.BinaryThinness
import LambertDigits.Applications.Classical.LambertSeriesAdapter

/-! Thin-complement irrationality from the natural binary scale laws. -/

noncomputable section
open Filter MeasureTheory
open LambertDigits.Digits.Laws LambertDigits.Applications.Classical
open scoped Topology Classical

namespace LambertDigits.Applications.Natural

/-- Paper: thm:res-digits (Theorem 3.6(i)), the E(2) circle law through all real scales. -/
theorem erdosBorweinCircleLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) atTop
      (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) := by
  have ht := (LambertDigits.Correlation.Natural.hitting_laws_nat_from_theorem_as hAS).1
  have ht' : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
        (𝓝 (poissonTau elementaryMarkDensity R θ)) := by simpa using ht
  simpa using erdosBorwein_two_scale_circle_limit_on elementaryMarkDensity_spec Set.univ ht'

/-- Paper: thm:res-digits (Theorem 3.6(i)), the Q₂ circle law through all real scales. -/
theorem qTwoCircleLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (scaleCircleEmpirical 2 qTwo) atTop (𝓝 (finiteCirclePush unmarkedCircleLaw)) := by
  have ht := (LambertDigits.Correlation.Natural.hitting_laws_nat_from_theorem_as hAS).2
  have ht' : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
        (𝓝 (poissonMinus R θ)) := by simpa using ht
  simpa using qTwo_scale_circle_limit_on Set.univ ht'

/-- Paper: cor:cothin (Corollary 9.8), the E(2) branch.
-/
theorem erdosBorweinAddThinIrrational (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (c : ℕ → ℤ) (hc : IsThin c) :
    Irrational (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 + lambertSeries 2 c) := by
  have hs : Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
      (𝓝 (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))) := by
    simpa using erdosBorweinCircleLimit hAS
  letI : NeBot (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) := by
    simpa using (inferInstance : NeBot (atTop : Filter ℝ))
  letI : NullSingletonClass
      (binaryCircleLaw (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec)) := by
    change NullSingletonClass (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec)
    infer_instance
  exact irrational_add_thin_of_binary_scale_law
    (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec)
    (tauColumnLaw_integrable_natCast _ _) hs c hc

/-- Paper: cor:cothin (Corollary 9.8), the Q₂ branch.
-/
theorem qTwoAddThinIrrational (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (c : ℕ → ℤ) (hc : IsThin c) :
    Irrational (qTwo + lambertSeries 2 c) := by
  have hs : Tendsto (scaleCircleEmpirical 2 qTwo)
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 (finiteCirclePush unmarkedCircleLaw)) := by
    simpa using qTwoCircleLimit hAS
  letI : NeBot (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) := by
    simpa using (inferInstance : NeBot (atTop : Filter ℝ))
  letI : NullSingletonClass (binaryCircleLaw poissonOne) := by
    change NullSingletonClass unmarkedCircleLaw
    infer_instance
  exact irrational_add_thin_of_binary_scale_law poissonOne
    integrable_poissonOne_natCast hs c hc

/-- Paper: cor:cothin (Corollary 9.8), indicator sequences are thin exactly when their reciprocal sum converges.
-/
theorem setCoefficientsThinIff (A : Set ℕ) :
    IsThin (setCoefficients A) ↔
      Summable (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0) := by
  have heq : (fun a : ℕ => |(setCoefficients A a : ℝ)| / a) =
      (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0) := by
    funext a
    by_cases ha : a ∈ A <;> simp [setCoefficients, ha]
  simp only [IsThin, heq]

/-- Paper: cor:cothin (Corollary 9.8), thin complements.
-/
theorem thinComplementIrrational (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (C : Set ℕ) (hC : Summable (fun a : ℕ => if a ∈ C then (1 : ℝ) / a else 0)) :
    Irrational (erdos257Series Cᶜ) := by
  have hc := (setCoefficientsThinIff C).mpr hC
  rw [erdos257Series, lambertSeries_compl_eq_erdosBorwein_add_neg (by decide : 2 ≤ 2)]
  exact erdosBorweinAddThinIrrational hAS _ hc.neg

/-- Paper: cor:cothin (Corollary 9.8), all three conclusions.
-/
theorem thinComplements (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (∀ c : ℕ → ℤ, IsThin c →
      Irrational (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 + lambertSeries 2 c) ∧
      Irrational (qTwo + lambertSeries 2 c)) ∧
    (∀ C : Set ℕ, Summable (fun a : ℕ => if a ∈ C then (1 : ℝ) / a else 0) →
      Irrational (erdos257Series Cᶜ)) :=
  ⟨fun c hc => ⟨erdosBorweinAddThinIrrational hAS c hc, qTwoAddThinIrrational hAS c hc⟩,
    thinComplementIrrational hAS⟩

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.erdosBorweinCircleLimit

#print axioms LambertDigits.Applications.Natural.qTwoCircleLimit

#print axioms LambertDigits.Applications.Natural.erdosBorweinAddThinIrrational

#print axioms LambertDigits.Applications.Natural.qTwoAddThinIrrational

#print axioms LambertDigits.Applications.Natural.setCoefficientsThinIff

#print axioms LambertDigits.Applications.Natural.thinComplementIrrational

#print axioms LambertDigits.Applications.Natural.thinComplements
