import LambertDigits.Certificates.E2RationalMasses
import LambertDigits.Certificates.E2TestComparison
import LambertDigits.Certificates.E2PrimeModel
import LambertDigits.Certificates.E2Certificate

/-!
# The first complete numerical certification for E(2)

The circle parameter remains the actual paper law. The finite prime
model supplies only positive lower weights. Its distance from the
actual mark law and the finite leading-column parity are established
separately and combined here with the kernel calculations.

This coarse interval is an established intermediate step toward the sharp
paper value; it is not presented as the required sharp enclosure.
-/

open MeasureTheory ProbabilityTheory

namespace LambertDigits.Certificates

noncomputable section

theorem e2MarkGrid_le_periodic_mass (u : Fin 48) :
    (e2GridWeight e2GridScale 47 e2MarkGrid u : ℝ) ≤
      (periodicMarkLaw 2048).real {u.val} := by
  have h : (e2GridWeight e2GridScale 47 e2MarkGrid u : ℝ) ≤
      (e2LowerMarkMass (Nat.primesLE 2048) 64 u.val : ℝ) := by
    exact_mod_cast e2MarkGrid_lower u
  exact h.trans (e2LowerMarkMass_le_periodicMarkLaw 2048 64 u.val (by decide))

theorem e2ColumnGrid_le_periodic_column_mass (u : Fin 48) :
    (e2GridWeight e2GridScale 47 e2ColumnGrid u : ℝ) ≤
      (LambertDigits.Digits.Laws.compoundPoissonLaw (periodicMarkLaw 2048)).real {u.val} := by
  have h : (e2GridWeight e2GridScale 47 e2ColumnGrid u : ℝ) ≤
      (e2FinitePoissonCoefficient 47 8 expNegOneLower
        (e2GridWeight e2GridScale 47 e2MarkGrid) u.val : ℝ) := by
    exact_mod_cast e2ColumnGrid_lower u
  exact h.trans (e2FinitePoissonCoefficient_le_mass (periodicMarkLaw 2048) 47 8 u.val
    expNegOneLower (e2GridWeight e2GridScale 47 e2MarkGrid)
    (e2GridWeight_nonneg _ _ _) e2MarkGrid_le_periodic_mass expNegOneLower_le)

theorem erdosBorwein_periodic_carryEven_56_lower :
    (27 / 50 : ℝ) ≤ prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.compoundPoissonLaw (periodicMarkLaw 2048)) 56 := by
  have h : (27 / 50 : ℝ) ≤ (e2FiniteCarryEvenCoefficient 47 56
      (e2GridWeight e2GridScale 47 e2ColumnGrid) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) e2CarryEven_lower)
  exact h.trans (e2FiniteCarryEvenCoefficient_le_probability
    (LambertDigits.Digits.Laws.compoundPoissonLaw (periodicMarkLaw 2048)) 47 56
    (e2GridWeight e2GridScale 47 e2ColumnGrid) (e2GridWeight_nonneg _ _ _)
    e2ColumnGrid_le_periodic_column_mass)

theorem erdosBorwein_periodic_carryEven_56_upper :
    prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.compoundPoissonLaw (periodicMarkLaw 2048)) 56 ≤ (3 / 5 : ℝ) := by
  have h : (2 / 5 : ℝ) ≤ (e2FiniteCarryOddCoefficient 47 56
      (e2GridWeight e2GridScale 47 e2ColumnGrid) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) e2CarryOdd_lower)
  have hm := probability_le_one_sub_e2FiniteCarryOddCoefficient
    (LambertDigits.Digits.Laws.compoundPoissonLaw (periodicMarkLaw 2048)) 47 56
    (e2GridWeight e2GridScale 47 e2ColumnGrid) (e2GridWeight_nonneg _ _ _)
    e2ColumnGrid_le_periodic_column_mass
  linarith only [h, hm]

theorem erdosBorwein_carryEven_56_coarse_interval :
    (3281 / 6400 : ℝ) ≤ prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 ∧
    prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 ≤ (803 / 1280 : ℝ) := by
  have herr := abs_le.mp
    (erdosBorwein_periodic_carryEven_error (K := 2048) (by decide) 56)
  have hl := erdosBorwein_periodic_carryEven_56_lower
  have hu := erdosBorwein_periodic_carryEven_56_upper
  constructor <;> linarith only [herr.1, herr.2, hl, hu]

/-- First unconditional numerical interval; the sharp paper interval remains separate. -/
theorem erdosBorwein_zero_probability_coarse_interval :
    (501 / 1000 : ℝ) ≤ pZeroErdosBorwein ∧ pZeroErdosBorwein ≤ (52 / 100 : ℝ) := by
  have hcarry := erdosBorwein_carryEven_56_coarse_interval
  constructor
  · apply erdosBorwein_lower_of_carryEven_56
    linarith only [hcarry.1]
  · apply erdosBorwein_upper_of_carryEven_56
    linarith only [hcarry.2]

theorem erdosBorwein_zero_probability_gt_half : (1 / 2 : ℝ) < pZeroErdosBorwein := by
  linarith only [erdosBorwein_zero_probability_coarse_interval.1]

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.erdosBorwein_carryEven_56_coarse_interval
#print axioms LambertDigits.Certificates.erdosBorwein_carryEven_56_coarse_interval
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_coarse_interval
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_coarse_interval
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_gt_half
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_gt_half
