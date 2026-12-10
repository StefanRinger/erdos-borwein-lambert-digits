import LambertDigits.Profiles.Adaptive.SampleEvents
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! # Small exponential moments on the unchanged finite source

Jensen interpolation and the elementary quadratic product bound require
no independence between the two arithmetic remainder terms.
-/
noncomputable section
open Finset Real
open LambertDigits.Averages
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 3.
Jensen interpolation for the actual normalized sample weights.
-/
theorem sampleRpowMeanLe {ι : Type*} (S : Sample ι) (X : ι → ℝ)
    (hX : ∀ i ∈ S.s, 0 ≤ X i) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    S.mean (fun i => (X i) ^ p) ≤ (S.mean X) ^ p := by
  simpa only [Sample.mean, smul_eq_mul] using
    (Real.concaveOn_rpow hp hp1).le_map_sum S.w_nonneg S.sum_w hX

/-- Paper: prop:bounded (Proposition F.33), Step 3.
A proved fixed exponential moment controls every smaller exponent.
-/
theorem sampleExponentialInterpolation {ι : Type*} (S : Sample ι) (X : ι → ℝ)
    {b q D : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hqb : q ≤ b)
    (hD : S.mean (fun i => exp (b * X i)) ≤ exp D) :
    S.mean (fun i => exp (q * X i)) ≤ exp (D * (q / b)) := by
  have hp : 0 ≤ q / b := div_nonneg hq hb.le
  have hp1 : q / b ≤ 1 := (div_le_one hb).mpr hqb
  have hj := sampleRpowMeanLe S (fun i => exp (b * X i))
    (fun _ _ => (exp_pos _).le) hp hp1
  have hle := hj.trans (rpow_le_rpow
    (S.mean_nonneg _ (fun _ _ => (exp_pos _).le)) hD hp)
  have he (i : ι) : exp (b * X i) ^ (q / b) = exp (q * X i) := by
    rw [← exp_mul]
    congr 1
    field_simp [hb.ne']
  simpa only [he, ← exp_mul] using hle

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The two exponential remainder terms are bounded on their original joint
source, using the pointwise quadratic product inequality.
-/
theorem sampleExponentialOfSumBound {ι : Type*} (S : Sample ι)
    (R A E : ι → ℝ) {q d : ℝ} (hq : 0 ≤ q)
    (hR : ∀ i ∈ S.s, R i ≤ A i + d + E i) :
    S.mean (fun i => exp (q * R i)) ≤
      (exp (q * d) / 2) *
        (S.mean (fun i => exp ((2 * q) * A i)) +
          S.mean (fun i => exp ((2 * q) * E i))) := by
  have hdbl (x : ℝ) : exp ((2 * q) * x) = exp (q * x) ^ 2 := by
    rw [pow_two, ← exp_add]
    congr 1
    ring
  calc
    _ ≤ S.mean (fun i => (exp (q * d) / 2) *
        (exp ((2 * q) * A i) + exp ((2 * q) * E i))) := by
      apply S.mean_mono
      intro i hi
      have hfirst := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR i hi) hq)
      have he : exp (q * (A i + d + E i)) =
          exp (q * d) * (exp (q * A i) * exp (q * E i)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      rw [he] at hfirst
      apply hfirst.trans
      rw [hdbl, hdbl]
      have hquad := sq_nonneg (exp (q * A i) - exp (q * E i))
      have hprod : exp (q * A i) * exp (q * E i) ≤
          (exp (q * A i) ^ 2 + exp (q * E i) ^ 2) / 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod (exp_pos (q * d)).le
      convert! hmul using 1 <;> ring
    _ = _ := by rw [S.mean_const_mul, S.mean_add]

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sampleRpowMeanLe
#print axioms LambertDigits.Profiles.Adaptive.sampleExponentialInterpolation
#print axioms LambertDigits.Profiles.Adaptive.sampleExponentialOfSumBound
