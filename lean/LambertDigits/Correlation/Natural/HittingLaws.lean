import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenMinus
import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenTau
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Sieve.Endpoints

/-! # Hitting characteristic functions at all real scales

The input is the full positive dilation excess before averaging, as defined
in `LambertDigits.Sieve.Shared.excessMinus` and `excessTau`. The already established
arithmetic Jensen route with dilation removal is filter-generic and is applied
to `atTop` here. No scale set of full logarithmic density is chosen or assumed.
-/

noncomputable section
open Filter MeasureTheory LambertDigits.Digits.Laws
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- The unmarked fixed-window tests at every real scale. -/
theorem hits_minus_nat_from_excess
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0)) :
    ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) atTop (𝓝 (poissonMinus R θ)) := by
  intro R hR θ
  have hd := LambertDigits.Poisson.Hits.minus_dilation_error_tendsto
    LambertDigits.Sieve.model_lemma26 LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    le_rfl hEx R (by omega) θ
  have hd' : Tendsto (fun Y => LambertDigits.Probability.dilationError (testMinus R θ)
      (LambertDigits.Arithmetic.Model.PaperParameter.D Y) Y (poissonMinus R θ))
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 0) := by simpa using hd
  simpa using LambertDigits.Poisson.Hits.undilation_on (testMinus R θ)
    (fun m => (norm_testMinus R θ m).le) Set.univ (poissonMinus R θ) hd'

/-- The marked fixed-window tests at every real scale.
Resolution R is fixed before the scale limit. -/
theorem hits_tau_nat_from_excess
    (hEx : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0)) :
    ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop
        (𝓝 (poissonTau elementaryMarkDensity R θ)) := by
  intro R hR θ
  have hd := LambertDigits.Poisson.Hits.tau_dilation_error_tendsto
    LambertDigits.Sieve.model_lemma26 LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    le_rfl R hR (hEx R hR) θ
  have hd' : Tendsto (fun Y => LambertDigits.Probability.dilationError (testTau R θ)
      (LambertDigits.Arithmetic.Model.PaperParameter.D Y) Y (poissonTau elementaryMarkDensity R θ))
      (atTop ⊓ 𝓟 (Set.univ : Set ℝ)) (𝓝 0) := by simpa using hd
  simpa using LambertDigits.Poisson.Hits.undilation_on (testTau R θ)
    (fun m => (norm_testTau R θ m).le) Set.univ
    (poissonTau elementaryMarkDensity R θ) hd'

/-- Both original hitting-test families, without a scale set. -/
theorem hitting_laws_nat_from_excess
    (hMinus : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0))
    (hTau : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0)) :
    (∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop
        (𝓝 (poissonTau elementaryMarkDensity R θ))) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) atTop (𝓝 (poissonMinus R θ))) :=
  ⟨hits_tau_nat_from_excess hTau, hits_minus_nat_from_excess hMinus⟩

/-- The whole admissible scale half-line satisfies the original density condition. -/
theorem all_scales_from_two_log_full : LogFullScaleSet (Set.Ici (2 : ℝ)) := by
  refine ⟨measurableSet_Ici, Set.Subset.rfl, ?_⟩
  have heq (X : ℝ) : Set.Icc (2 : ℝ) X \ Set.Ici 2 = ∅ :=
    Set.sdiff_eq_empty.mpr Set.Icc_subset_Ici_self
  simpa only [heq, Measure.restrict_empty, integral_zero_measure, zero_div] using
    (tendsto_const_nhds (x := (0 : ℝ)) :
      Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))

/-- Compatibility with the original hitting-law types, using the whole
half-line as an explicit witness. No exceptional set is selected. -/
theorem hitting_laws_scales_from_excess
    (hMinus : Tendsto LambertDigits.Sieve.Shared.excessMinus atTop (𝓝 0))
    (hTau : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau elementaryMarkDensity R) atTop (𝓝 0)) :
    hitLawTauScales elementaryMarkDensity ∧ hitLawMinusScales := by
  refine ⟨⟨Set.Ici 2, all_scales_from_two_log_full, ?_⟩,
    ⟨Set.Ici 2, all_scales_from_two_log_full, ?_⟩⟩
  · intro R hR θ
    exact (hits_tau_nat_from_excess hTau R hR θ).mono_left inf_le_left
  · intro R hR θ
    exact (hits_minus_nat_from_excess hMinus R hR θ).mono_left inf_le_left

#print axioms hits_minus_nat_from_excess
#print axioms hits_tau_nat_from_excess
#print axioms hitting_laws_nat_from_excess
#print axioms all_scales_from_two_log_full
#print axioms hitting_laws_scales_from_excess

end LambertDigits.Correlation.Natural
