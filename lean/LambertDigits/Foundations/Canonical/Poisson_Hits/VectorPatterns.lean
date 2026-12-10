import LambertDigits.Poisson.Hits.VectorSelection
import LambertDigits.Poisson.Hits.VectorFrequencies
import LambertDigits.Foundations.Canonical.Poisson_Hits.Endpoints

/-!
# Joint laws of arbitrary fixed unmarked height patterns

Additional export for arbitrary fixed integer height patterns.
The independent Poisson coordinates refer to distinct heights of the
same map. No independence between the plus and minus maps is asserted.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators Topology NNReal

namespace LambertDigits.Poisson.Hits

/-- Joint weak Poisson convergence at every fixed injective integer
height pattern, on exactly the original set of scales. -/
theorem patterns_poisson_weak {H : ℕ → ℕ} {Ys : Set ℝ}
    (h : windowPoissonOn H Ys) {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho) :
    Tendsto (scalesVectorDistribution (countAtShift H rho))
      (atTop ⊓ 𝓟 Ys)
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) := by
  apply scales_vector_distribution_weak _ _ inf_le_left
  intro theta
  rw [poisson_vector_cf_one]
  exact window_poisson_integer_valued_shifts h rho hrho theta

/-- The original 1/Y frequency of each concrete height pattern. -/
theorem patterns_poisson_point_mass {H : ℕ → ℕ} {Ys : Set ℝ}
    (h : windowPoissonOn H Ys) {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if countAtShift H rho m = v then 1 else 0))
      (atTop ⊓ 𝓟 Ys)
      (𝓝 (∏ j, Real.exp (-1) / (Nat.factorial (v j) : ℝ))) := by
  simpa only [NNReal.coe_one, one_pow, mul_one] using
    vector_point_mass_scales_of_weak (countAtShift H rho)
      (fun _ : Fin r => 1) inf_le_left (patterns_poisson_weak h rho hrho) v

/-- Joint logarithmic pattern frequencies at all real endpoints. -/
theorem patterns_poisson_log_density {H : ℕ → ℕ} {Ys : Set ℝ}
    (hYs : LambertDigits.Digits.Laws.LogFullScaleSet Ys) (h : windowPoissonOn H Ys)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) (v : Fin r → ℕ) :
    Tendsto (fun X : ℝ =>
      (∑ m ∈ Icc 1 ⌊X⌋₊,
        if countAtShift H rho m = v then (1 : ℝ) / m else 0) / Real.log X)
      atTop (𝓝 (∏ j, Real.exp (-1) / (Nat.factorial (v j) : ℝ))) := by
  simpa only [NNReal.coe_one, one_pow, mul_one] using
    vector_log_density_of_weak (countAtShift H rho)
      (fun _ : Fin r => 1) hYs (patterns_poisson_weak h rho hrho) v

theorem minus_window_poisson_from_hits_on {Ys : Set ℝ} (h : hitsMinusOn Ys) :
    windowPoissonOn (fun a => (LambertDigits.Digits.Laws.sourcesMinus a).card) Ys := by
  intro R hR theta
  exact h R hR theta

theorem plus_window_poisson_from_hits_on {Ys : Set ℝ} (h : hitsPlusOn Ys) :
    windowPoissonOn LambertDigits.Arithmetic.Model.Hplus Ys := by
  intro R hR theta
  exact h R hR theta

theorem minus_patterns_poisson_from_excess
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (hEx : LambertDigits.Sieve.Shared.hasVanishingMinusExcess) :
    ∃ Ys : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet Ys ∧
      ∀ (r : ℕ) (rho : Fin r → ℤ), Function.Injective rho →
        Tendsto (scalesVectorDistribution
          (countAtShift (fun a => (LambertDigits.Digits.Laws.sourcesMinus a).card) rho))
          (atTop ⊓ 𝓟 Ys)
          (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) := by
  obtain ⟨Ys, hYs, h⟩ :=
    excess_minus_imp_hit_law_minus_scales h26 hV hK hB hP hEx
  exact ⟨Ys, hYs, fun r rho hrho =>
    patterns_poisson_weak (minus_window_poisson_from_hits_on h) rho hrho⟩

/-- The same unmarked theorem for the plus case; its scale set is
inherited separately from `LambertDigits.Sieve.Shared.hasVanishingPlusExcess`.
-/
theorem plus_patterns_poisson_from_excess
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (hEx : LambertDigits.Sieve.Shared.hasVanishingPlusExcess) :
    ∃ Ys : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet Ys ∧
      ∀ (r : ℕ) (rho : Fin r → ℤ), Function.Injective rho →
        Tendsto (scalesVectorDistribution
          (countAtShift LambertDigits.Arithmetic.Model.Hplus rho)) (atTop ⊓ 𝓟 Ys)
          (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) := by
  obtain ⟨Ys, hYs, h⟩ :=
    excess_plus_imp_hit_law_plus_scales h26 hV hK hB hP hEx
  exact ⟨Ys, hYs, fun r rho hrho =>
    patterns_poisson_weak (plus_window_poisson_from_hits_on h) rho hrho⟩

#print axioms patterns_poisson_weak
#print axioms patterns_poisson_point_mass
#print axioms patterns_poisson_log_density
#print axioms minus_patterns_poisson_from_excess
#print axioms plus_patterns_poisson_from_excess

end LambertDigits.Poisson.Hits
