import LambertDigits.Profiles.Adaptive.TruncatedCounterMoment
import LambertDigits.Profiles.Adaptive.SmallExponentMoment

/-! # The common-event moment without an independence assumption -/
noncomputable section
open Finset Real
open LambertDigits.Averages
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The profile majorant on the genuine good event is controlled by one
truncated counter moment and one actual remainder moment.
-/
theorem sampleGoodExponentialMoment {ι : Type*} (S : Sample ι) (G : ι → Prop)
    (Z R : ι → ℕ) (Φ : ι → ℝ) {C q μ d a : ℝ} (hC : 0 ≤ C)
    (hZ : ∀ i ∈ S.s, G i → |(Z i : ℝ) - μ| ≤ a)
    (hΦ : ∀ i ∈ S.s, G i →
      Φ i ≤ C * exp (q * (|(Z i : ℝ) - μ| + d + (R i : ℝ)))) :
    S.mean (fun i => if G i then Φ i else 0) ≤
      (C * exp (q * d) / 2) *
        (S.mean (fun i => truncatedCenteredExponential μ (2 * q) a (Z i)) +
          S.mean (fun i => exp ((2 * q) * (R i : ℝ)))) := by
  have hdbl (x : ℝ) : exp ((2 * q) * x) = exp (q * x) ^ 2 := by
    rw [pow_two, ← exp_add]
    congr 1
    ring
  have hpoint : ∀ i ∈ S.s,
      (if G i then Φ i else 0) ≤
        (C * exp (q * d) / 2) *
          (truncatedCenteredExponential μ (2 * q) a (Z i) + exp ((2 * q) * (R i : ℝ))) := by
    intro i hi
    by_cases hG : G i
    · rw [if_pos hG, truncatedCenteredExponential, if_pos (hZ i hi hG)]
      apply (hΦ i hi hG).trans
      have he : exp (q * (|(Z i : ℝ) - μ| + d + (R i : ℝ))) =
          exp (q * d) * (exp (q * |(Z i : ℝ) - μ|) * exp (q * (R i : ℝ))) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      rw [he, hdbl, hdbl]
      have hquad := sq_nonneg (exp (q * |(Z i : ℝ) - μ|) - exp (q * (R i : ℝ)))
      have hprod : exp (q * |(Z i : ℝ) - μ|) * exp (q * (R i : ℝ)) ≤
          (exp (q * |(Z i : ℝ) - μ|) ^ 2 + exp (q * (R i : ℝ)) ^ 2) / 2 := by nlinarith
      have h := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg hC (exp_pos (q * d)).le)
      convert! h using 1 <;> ring
    · rw [if_neg hG]
      have htest : 0 ≤ truncatedCenteredExponential μ (2 * q) a (Z i) := by
        unfold truncatedCenteredExponential
        split_ifs <;> positivity
      positivity
  apply (S.mean_mono hpoint).trans_eq
  rw [S.mean_const_mul, S.mean_add]

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sampleGoodExponentialMoment
