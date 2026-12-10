import LambertDigits.Rates.SignedEntropyTransfer
import LambertDigits.Rates.ArithmeticMembers
import LambertDigits.Rates.TailProbability
import LambertDigits.Normality.Divergence.Growth

/-!
# Actual optimized arithmetic entropy budget

This transfers the original encoded arithmetic source to the genuine
canonical digits. Every term is an explicit observable or finite loss.
-/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ} {d : LambertDigits.Normality.Divergence.MStarDataDiv a} (C : ModelData d)

def entropyBudget (B Y : ℕ) : ℝ :=
  logb 2 B * (C.coverageDeficit B Y + C.remainderCost B Y + log 2 / C.capacity B Y +
    C.meanTV Y + averageAPBadProbability (C.tailEvent Y) (C.scale Y) (C.Q Y) +
      (C.Q Y : ℝ) / C.scale Y + 2 * (C.D Y : ℝ) / C.scale Y) +
        (logb 2 3 + 3) / C.L Y

/-- The actual coefficient identity, reference atoms and common tail
produce a finite quantitative bound on the actual mean digit entropy. -/
theorem mean_entropy_le_budget {B : ℕ} (hB : 2 ≤ B)
    (h : HasOptimizedParameters C B) (hcoeff : C.CoefficientIdentity)
    (hatom : C.LocalAtoms (by omega : 0 < B))
    (htail : ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s, ¬C.tailEvent Y s n →
        ∀ r : C.Dilation Y,
          |signedSeriesFarTail d.coeff B (ceilIndex r n) (C.J Y)| < 1 / (B : ℝ) ^ C.L Y) :
    ∀ᶠ Y in atTop,
      meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
        B (C.L Y) (C.D Y) Y ≤ entropyBudget C B Y := by
  filter_upwards [hcoeff,hatom,htail,two_Q_le_N_eventually d,
    d.wordLengthNat_tendsto.eventually_gt_atTop 0, eventually_ge_atTop (2 : ℕ)]
    with Y hc ha ht hN hell hY
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hell' : 0 < C.L Y := by simpa only [h.L_eq] using hell
  have hN' : 2 * C.Q Y ≤ C.scale Y := by simpa only [h.Q_eq,scale_eq_optimized C h] using hN
  have hmodel := C.actual_deficit_le_budget hB hell' hD hQ hN' hc ha
  have hsum : Summable (fun n : ℕ => (d.coeff n : ℝ) / (B : ℝ)^n) :=
    LambertDigits.Normality.Divergence.summableSignedSeries hB ⟨d,fun _ _ => rfl⟩
  have hreal := meanDyadicLetterDeficit_le_signedTruncation hB hell' hD hY hQ hN'
    d.coeff hsum (C.J Y) (C.tailEvent Y) ht
  have hm := mul_le_mul_of_nonneg_left hmodel (digit_entropy_pos hB).le
  unfold entropyBudget
  change meanDyadicLetterDeficit _ B (C.L Y) (C.D Y) Y ≤ _ at hreal
  dsimp only [ModelData.scale] at *
  linarith

end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.mean_entropy_le_budget
