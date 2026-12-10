import LambertDigits.Distribution.FullyActive
import LambertDigits.Additive.PowerUniformLaws

/-! # Closed natural and dyadic laws for the nonlinear omega shift -/
noncomputable section
open Filter Finset LambertDigits.Additive.Model LambertDigits.Additive
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
actual nonlinear count law on every real dyadic scale. Source:
LambertDigits.Additive.powerDyadicAtom.
-/
theorem nonlinearDyadicAtom {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (k : ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  powerDyadicAtom theoremAS_fullyActive ha ha3 k

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
actual nonlinear count law under natural prefix sampling. Source:
LambertDigits.Additive.powerNaturalAtom.
-/
theorem nonlinearNaturalAtom {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (k : ℕ) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) :=
  powerNaturalAtom theoremAS_fullyActive ha ha3 k

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
independent Poisson law for every fixed finite family of distinct integer
shifts, on all dyadic and natural scales, together with its natural atom
probabilities. Source: LambertDigits.Additive.powerJointLaws.
-/
theorem nonlinearJointLaws {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (LambertDigits.Resonance.Natural.prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  powerJointLaws theoremAS_fullyActive ha ha3 rho hrho

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
joint point mass on every real dyadic scale. Source:
LambertDigits.Additive.powerDyadicVectorAtoms.
-/
theorem nonlinearDyadicVectorAtoms {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho) (v : Fin r → ℕ) :
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if LambertDigits.Poisson.Hits.countAtShift (H (powerOmegaShift alpha)) rho m = v then 1 else 0))
      atTop (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  powerDyadicVectorAtoms theoremAS_fullyActive ha ha3 rho hrho v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), one
threshold independent of the multiplicity works for both the natural and
dyadic count laws. Source: LambertDigits.Additive.powerAtomsCommonThreshold.
-/
theorem nonlinearAtomsCommonThreshold {alpha : ℝ}
    (ha : 1/2 < alpha) (ha3 : alpha < 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H (powerOmegaShift alpha) m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |LambertDigits.Digits.Laws.realScaleMean (fun m => if H (powerOmegaShift alpha) m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε :=
  powerAtomsCommonThreshold theoremAS_fullyActive ha ha3 ε hε

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.nonlinearDyadicAtom
#print axioms LambertDigits.Distribution.nonlinearNaturalAtom
#print axioms LambertDigits.Distribution.nonlinearJointLaws
#print axioms LambertDigits.Distribution.nonlinearDyadicVectorAtoms
#print axioms LambertDigits.Distribution.nonlinearAtomsCommonThreshold
