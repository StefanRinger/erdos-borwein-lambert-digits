import LambertDigits.Foundations.Analytic.PaperPaddingResidueMoments
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.TruncatedPadding

/-! the original 400 log L cutoff for the actual truncated padding supply.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, the actual truncated tilted padding degree has the exact L^-100 tail.
-/
theorem eventuallyPaperPaddingDegreeTail :
    ∀ᶠ L : ℝ in atTop,
      (paddingAvailableLaw (truncatedPaddingSupply L)
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).probability
          (fun a => 400 * Real.log L < booleanCount a) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [truncatedPadding_mean_bounds, eventually_ge_atTop (1 : ℝ)] with L hM hL
  let Q := truncatedPaddingSupply L
  have hQ : ∀ p ∈ Q, 2 ≤ p := fun _ hp => (truncatedPaddingSupply_prime hp).two_le
  have hq0 (p : Q) : 0 ≤ 5 / ((p.val : ℝ) + 4) := by positivity
  have hq1 (p : Q) : 5 / ((p.val : ℝ) + 4) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast hQ p p.property
    linarith
  have hb := independent_boolean_tail (fun p : Q => 5 / ((p.val : ℝ) + 4)) hq0 hq1
    1 (4 * Real.log L) (400 * Real.log L) (by norm_num) hM.1
  change (paddingAvailableLaw Q hQ).probability _ ≤ _
  calc
    _ ≤ Real.exp ((Real.exp 1 - 1) * (4 * Real.log L) - 1 * (400 * Real.log L)) := hb
    _ ≤ Real.exp (-100 * Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
      nlinarith [Real.exp_one_lt_three]
    _ = L ^ (-100 : ℝ) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
      congr 1
      ring

/-- Paper: as:deletion, the same exact degree tail in the original weighted residue law.
-/
theorem eventuallyPaperPaddingResidueDegreeTail :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (n : ℤ)
      (hQB : ∀ p ∈ truncatedPaddingSupply L, p ≤ B),
      (FiniteLaw.independent (fun p : truncatedPaddingSupply L =>
        uniformResidueLaw B p.val (truncatedPaddingSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            paddingTiltWeight _ (paddingResidueAvailable _ B n z) *
              if 400 * Real.log L < booleanCount (paddingResidueAvailable _ B n z)
              then 1 else 0) / paddingTiltNormalizer (truncatedPaddingSupply L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [eventuallyPaperPaddingDegreeTail] with L hL
  intro B n hQB
  rw [padding_residue_tilt (truncatedPaddingSupply L) B
    (fun _ hp => (truncatedPaddingSupply_prime hp).two_le) hQB n
    (fun a => if 400 * Real.log L < booleanCount a then 1 else 0)]
  exact hL

/-- Paper: as:deletion, the actual integer-lift padding cutoff retains the exact L^-100 cost.
-/
theorem eventuallyPaperActualPaddingDegreeTail :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (site : ℤ)
      (hQB : ∀ p ∈ truncatedPaddingSupply L, p ≤ B)
      (N : (truncatedPaddingSupply L → Fin B) → ℤ),
      (∀ z (p : truncatedPaddingSupply L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : truncatedPaddingSupply L =>
        uniformResidueLaw B p.val (truncatedPaddingSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            (actualPaddingVertex (truncatedPaddingSupply L) (N z)) ^ 2 *
              if ¬actualPaddingDegreeCut (truncatedPaddingSupply L) L (N z) then 1 else 0) /
                paddingTiltNormalizer (truncatedPaddingSupply L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [eventuallyPaperPaddingResidueDegreeTail] with L hL
  intro B site hQB N hN
  have he (z : truncatedPaddingSupply L → Fin B) :
      (actualPaddingVertex (truncatedPaddingSupply L) (N z)) ^ 2 *
          (if ¬actualPaddingDegreeCut (truncatedPaddingSupply L) L (N z) then 1 else 0) =
        paddingTiltWeight _ (paddingResidueAvailable _ B site z) *
          (if 400 * Real.log L < booleanCount (paddingResidueAvailable _ B site z)
            then 1 else 0) := by
    rw [actualPaddingVertex_sq, actualPaddingWeight_lift _ B site z (N z) (hN z)]
    simp only [actualPaddingDegreeCut, actualPaddingDegree_lift _ B site z (N z) (hN z), not_le]
  simp_rw [he]
  exact hL B site hQB

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperPaddingDegreeTail
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperPaddingResidueDegreeTail
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperActualPaddingDegreeTail
