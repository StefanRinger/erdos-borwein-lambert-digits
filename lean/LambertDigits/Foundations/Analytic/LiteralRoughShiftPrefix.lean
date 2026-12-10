import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.DivisibilityPrefix
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WeightedShiftAverage
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WindowPolynomialBounds
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeSupplyScale

/-! literal progression-restricted rough-shift prefixes.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:rough, the existing integer J is exactly the printed floor of tau times log L.
-/
lemma literalPrimeSupplyCount (W L : ℝ) :
    primeSupplyCount W L = ⌊((1 / 200 : ℝ) / (6 * W)) * Real.log L⌋₊ := by
  unfold primeSupplyCount
  congr 1
  ring

/-- Paper: as:rough, the progression mask is exactly the
printed finite restriction, while the actual real scale remains in the final denominator.
-/
lemma roughProgressionPrefixEq (f g : ℕ → ℂ) (Z : Finset ℕ) (c : ℕ → ℂ)
    (h ℓ : ℕ) [NeZero ℓ] (b₀ : ℤ) (Y : ℝ) :
    positivePrefix
      (weightedRoughShiftProfile (progressionSequence f ℓ (b₀ : ZMod ℓ)) g Z c h) ⌊Y⌋₊ =
      ∑ v ∈ (Icc 1 ⌊Y⌋₊).filter (fun v : ℕ => (v : ZMod ℓ) = (b₀ : ZMod ℓ)),
        ∑ z ∈ Z, (c z / (z : ℂ)) * (f v * g (v + h * z)) := by
  rw [positivePrefix_eq_Icc, sum_filter]
  apply sum_congr rfl
  intro v _hv
  by_cases hclass : (v : ZMod ℓ) = (b₀ : ZMod ℓ)
  · simp [weightedRoughShiftProfile, progressionSequence, hclass]
  · simp [weightedRoughShiftProfile, progressionSequence, hclass]

#print axioms literalPrimeSupplyCount
#print axioms roughProgressionPrefixEq
end LambertDigits.Foundations.Analytic
