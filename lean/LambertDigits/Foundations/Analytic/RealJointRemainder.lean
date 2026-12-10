import LambertDigits.Foundations.Analytic.RealRemainderConclusion

/-! the actual averaged joint remainder entropy as a real-scale
function. The function uses the unchanged original sample whenever
N >= 2Q; it is set to zero outside that eventually valid domain.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the actual averaged joint remainder
entropy in bits; zero extension is used only outside the admissible source domain. -/
def realJointRemainderEntropyBits {a : ℕ} (d : MStarDataDiv a) (N : ℝ)
    (D : ℕ) (P : Finset ℕ) (T : Finset ℤ) : ℝ :=
  if hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N then
    (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).H
        (Pisot.signedPaperRemainderField d D P (LambertDigits.Foundations.Entropy.frameworkModulus D) T s.val) / log 2) /
      (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ)
  else 0

/-- Paper: lem:Frest (Lemma F.3), the real-scale entropy function equals the original source entropy on every admissible scale. -/
theorem realJointRemainderEntropyBitsEq {a : ℕ} (d : MStarDataDiv a)
    (N : ℝ) (D : ℕ) (P : Finset ℕ) (T : Finset ℤ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N) :
    realJointRemainderEntropyBits d N D P T =
      (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
        (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).H
          (Pisot.signedPaperRemainderField d D P (LambertDigits.Foundations.Entropy.frameworkModulus D) T s.val) / log 2) /
        (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) := by
  rw [realJointRemainderEntropyBits, dif_pos hN]

/-- Paper: lem:Frest (Lemma F.3), the actual averaged joint entropy is nonnegative. -/
theorem realJointRemainderEntropyBitsNonneg {a : ℕ} (d : MStarDataDiv a)
    (N : ℝ) (D : ℕ) (P : Finset ℕ) (T : Finset ℤ) :
    0 ≤ realJointRemainderEntropyBits d N D P T := by
  unfold realJointRemainderEntropyBits
  split_ifs with hN
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro s _
    exact div_nonneg (Sample.H_nonneg _ _) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact le_rfl

/-- Paper: lem:Frest (Lemma F.3), the exact displayed finite conclusion also bounds the genuine joint entropy function. -/
theorem realJointRemainderEntropyBitsLe {a D : ℕ} {N nu C4 Ccap : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (h : RealRemainderEntropyAt d N D P hN nu C4 Ccap)
    (T : Finset ℤ) (hT : ∀ t ∈ T, |(t : ℝ)| ≤ sqrt N) :
    realJointRemainderEntropyBits d N D P T ≤
      (T.card : ℝ) * (C4 * log nu * octaveDivisorDensity D (LambertDigits.Foundations.Entropy.frameworkModulus D) +
        Ccap / log (D : ℝ)) := by
  rw [realJointRemainderEntropyBitsEq d N D P T hN]
  exact (h T hT).2.trans_eq (by ring)

end LambertDigits.Foundations.Analytic
