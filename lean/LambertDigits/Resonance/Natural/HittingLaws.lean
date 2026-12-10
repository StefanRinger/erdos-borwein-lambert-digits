import LambertDigits.Resonance.Natural.PrefixProbability
import LambertDigits.Correlation.Natural.Dilation
import LambertDigits.Correlation.Natural.HittingLaws
import LambertDigits.Correlation.Natural.EPSPairsFromAS
import LambertDigits.Correlation.Natural.EPSNaturalDensities
import LambertDigits.Foundations.Canonical.Poisson_Hits.VectorPatterns
import LambertDigits.Foundations.Canonical.Poisson_Hits.VectorTauPatterns

/-! # Complete hitting vectors on every scale and every positive prefix

Each map has its own law; no joint independence between the three maps is asserted.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Resonance.Natural

/-- Paper: thm:binhit (Theorem 3.8), all-scale minus window input.
-/
theorem minusWindows_atTop (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    LambertDigits.Poisson.Hits.hitsMinusOn Set.univ := by
  intro R hR theta
  simpa using LambertDigits.Correlation.Natural.hits_minus_nat_from_excess
    (LambertDigits.Correlation.Natural.excess_minus_from_theorem_as hAS) R hR theta

/-- Paper: thm:binhit (Theorem 3.8), all-scale plus window input.
-/
theorem plusWindows_atTop (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    LambertDigits.Poisson.Hits.hitsPlusOn Set.univ :=
  LambertDigits.Correlation.Natural.EPSDensities.hits_plus_all_scales_of_n2_tendsto
    (LambertDigits.Correlation.Natural.n2_tendsto_from_theorem_as hAS)

/-- Paper: thm:binhit (Theorem 3.8), all-scale marked window input.
-/
theorem tauWindows_atTop (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    LambertDigits.Poisson.Hits.hitsTauOn LambertDigits.Digits.Laws.elementaryMarkDensity Set.univ := by
  intro R hR theta
  simpa using LambertDigits.Correlation.Natural.hits_tau_nat_from_excess
    (LambertDigits.Correlation.Natural.excess_tau_from_theorem_as hAS) R hR theta

/-- Paper: thm:binhit (Theorem 3.8), common unmarked assembly from the
actual complete window law, with no truncation of the hitting counts.
-/
theorem unmarkedHitting_laws {H : ℕ → ℕ}
    (h : LambertDigits.Poisson.Hits.windowPoissonOn H Set.univ)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift H rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift H rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift H rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Filter.principal_univ, inf_top_eq] using
      LambertDigits.Poisson.Hits.patterns_poisson_weak h rho hrho
  · apply prefixVectorDistribution_tendsto_of_characteristics
    intro theta
    rw [LambertDigits.Poisson.Hits.poisson_vector_cf_one]
    simpa only [Filter.principal_univ, inf_top_eq] using
      LambertDigits.Poisson.Hits.window_poisson_integer_valued_shifts h rho hrho theta
  · intro v
    apply naturalFrequency_of_indicator_scales
    have hp := LambertDigits.Poisson.Hits.patterns_poisson_point_mass h rho hrho v
    simp only [Filter.principal_univ, inf_top_eq] at hp
    convert hp using 1
    congr 1
    funext m
    split_ifs <;> rfl

/-- Paper: thm:binhit (Theorem 3.8), the minus map.
-/
theorem binaryHitting_minus (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift
        (fun m => (LambertDigits.Digits.Laws.sourcesMinus m).card) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift
        (fun m => (LambertDigits.Digits.Laws.sourcesMinus m).card) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift
          (fun n => (LambertDigits.Digits.Laws.sourcesMinus n).card) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  unmarkedHitting_laws
    (LambertDigits.Poisson.Hits.minus_window_poisson_from_hits_on (minusWindows_atTop hAS)) rho hrho

/-- Paper: thm:binhit (Theorem 3.8), the plus map.
-/
theorem binaryHitting_plus (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  unmarkedHitting_laws
    (LambertDigits.Poisson.Hits.plus_window_poisson_from_hits_on (plusWindows_atTop hAS)) rho hrho

/-- Paper: thm:binhit (Theorem 3.8), all selected tau heights and actual marks.
-/
theorem binaryHitting_tau (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R : ℕ) (hR : 1 ≤ R) {r : ℕ}
    (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.tauPatternsHits R rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (LambertDigits.Poisson.Hits.tauPatternsIntensity LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR r))) ∧
    Tendsto (prefixVectorDistribution (LambertDigits.Poisson.Hits.tauPatternsHits R rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (LambertDigits.Poisson.Hits.tauPatternsIntensity LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR r))) ∧
    ∀ v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
        (LambertDigits.Poisson.Hits.tauPatternsEvent R rho v)) atTop
        (𝓝 (LambertDigits.Poisson.Hits.tauPatternsMass LambertDigits.Digits.Laws.elementaryMarkDensity R v)) := by
  have hAll := LambertDigits.Poisson.Hits.hits_tau_general_from_hits_tau
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec (tauWindows_atTop hAS)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Filter.principal_univ, inf_top_eq] using
      LambertDigits.Poisson.Hits.tau_patterns_poisson_weak
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec hAll R hR rho hrho
  · apply prefixVectorDistribution_tendsto_of_characteristics
    intro theta
    let theta' := LambertDigits.Poisson.Hits.tauPatternsUnfold R theta
    have ht : LambertDigits.Poisson.Hits.tauPatternsFlat R theta' = theta :=
      LambertDigits.Poisson.Hits.tau_patterns_flat_unfold R theta
    rw [← ht, LambertDigits.Poisson.Hits.poisson_vector_cf_tau_patterns]
    simpa only [LambertDigits.Poisson.Hits.window_vector_test_tau_patterns,
      Filter.principal_univ, inf_top_eq] using hAll R hR r rho hrho theta'
  · intro v
    apply naturalFrequency_of_indicator_scales
    simpa only [Filter.principal_univ, inf_top_eq] using
      LambertDigits.Poisson.Hits.tau_patterns_poisson_point_mass
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec hAll R hR rho hrho v

#print axioms minusWindows_atTop
#print axioms plusWindows_atTop
#print axioms tauWindows_atTop
#print axioms unmarkedHitting_laws
#print axioms binaryHitting_minus
#print axioms binaryHitting_plus
#print axioms binaryHitting_tau

end LambertDigits.Resonance.Natural
