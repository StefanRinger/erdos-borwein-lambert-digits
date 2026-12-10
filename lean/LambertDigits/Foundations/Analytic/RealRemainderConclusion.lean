import LambertDigits.Foundations.Analytic.RealRemainderFinite
import LambertDigits.Foundations.Analytic.RealOutsideStatistics
import LambertDigits.Foundations.Analytic.RealActiveCutoff
import LambertDigits.Normality.Divergence.Pisot.Parameters

/-! an explicit conclusion predicate for
both statements of the corresponding statement on the unchanged real source. The finite adapter
uses only the actual five-part the corresponding statement conclusion, plus elementary numerical
scale inequalities. No entropy conclusion is named as an assumption.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the two literal entropy conclusions
for one unchanged real arithmetic frame, measured in bits. -/
def RealRemainderEntropyAt {a : ℕ} (d : MStarDataDiv a) (N : ℝ)
    (D : ℕ) (P : Finset ℕ) (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (nu C4 Ccap : ℝ) : Prop :=
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let hQ := LambertDigits.Foundations.Entropy.framework_modulus_pos D
  ∀ T : Finset ℤ, (∀ t ∈ T, |(t : ℝ)| ≤ sqrt N) →
    let bound := C4 * log nu * (T.card : ℝ) * octaveDivisorDensity D Q +
      Ccap * (T.card : ℝ) / log (D : ℝ)
    ((∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) / log 2) / Q ≤ bound) ∧
    ((∑ s : Fin Q,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainderField d D P Q T s.val) / log 2) / Q ≤ bound)

/-- Paper: lem:Frest (Lemma F.3), original signed arguments are at least two at every large real source. -/
theorem realSignedSqrtArgumentAtLeastTwo {N : ℝ} {Q n : ℕ}
    (hN : 4 ≤ N) (s : Fin Q) (hn : n ∈ probe N Q s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ sqrt N) : 2 ≤ (n : ℤ) + t := by
  have hnlo : N < (n : ℝ) := LambertDigits.Sieve.sample_source_gt_scale hn
  have hs : sqrt N ≤ N - 2 := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have htlo := (abs_le.mp ht).1
  have hh : (2 : ℝ) ≤ (n : ℝ) + (t : ℝ) := by linarith
  exact_mod_cast hh

/-- Paper: lem:Frest (Lemma F.3), averaging the actual joint field requires no independence. -/
theorem realMeanJointReadEntropyLeCoordinates {a Q D : ℕ} {N : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (T : Finset ℤ) :
    (∑ s : Fin Q,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainderField d D P Q T s.val) / log 2) / Q ≤
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) / log 2) / Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  apply sum_le_sum
  intro s _
  have h := div_le_div_of_nonneg_right (realSignedReadJointEntropyLeSum (D := D) d P hQ hN T s)
    (log_pos (by norm_num : (1 : ℝ) < 2)).le
  simpa only [sum_div] using h

/-- Paper: lem:Frest (Lemma F.3), the actual finite the corresponding statement statistics
close the entire remainder estimate at the same real source.
-/
theorem realRemainderEntropyAtOfOutside {a D : ℕ} {N nu C : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (hNlarge : 4 ≤ N) (hD : 2 ≤ D) (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N (LambertDigits.Foundations.Entropy.frameworkModulus D) D ⌊3 * N⌋₊ ≤ 1)
    (hsmall : realSmallResidualMomentBound N (LambertDigits.Foundations.Entropy.frameworkModulus D) ⌊3 * N⌋₊ ≤ 2)
    (b : ℤ) (hOutside : RealOutsideStatisticsAt (D := D) d P
      (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN nu C b) :
    RealRemainderEntropyAt d N D P hN nu
      (realRemainderLogConstant d C) realRemainderCapConstant := by
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  have hQ : 0 < Q := LambertDigits.Foundations.Entropy.framework_modulus_pos D
  intro T hT
  have hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q := by
    intro r hr
    change r ∣ LambertDigits.Foundations.Entropy.frameworkModulus D
    rw [Pisot.framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2
  have hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p := by
    intro p hp
    change D ≤ p ^ (LambertDigits.Foundations.Entropy.frameworkModulus D).factorization p
    rw [Pisot.framework_modulus_eq_dilation_crt_modulus]
    exact (dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1
      (mem_smallPrimeWindow.mp hp).2).le
  have hnt : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t :=
    fun s t ht n hn => realSignedSqrtArgumentAtLeastTwo hNlarge s hn t (hT t ht)
  have hX : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s,
      signedArithmeticValue n t ≤ ⌊3 * N⌋₊ := by
    intro s t ht n hn
    have hb := (realSignedSqrtArgumentBounds (by linarith : 1 ≤ N) s hn t (hT t ht)).2
    exact (Nat.le_floor_iff (by linarith : 0 ≤ 3 * N)).mpr hb
  have hV : ∀ s : Fin Q, ∀ t ∈ T, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideActiveCount) ≤
      log (5 * nu + C) + 3 * log 2 := by
    intro s t ht
    have h := (hOutside s t (hT t ht)).2.1
    have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hh := (div_le_iff₀ hlog2).mp h
    have he : (log (5 * nu + C) / log 2 + 3) * log 2 =
        log (5 * nu + C) + 3 * log 2 := by
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    rw [he] at hh
    exact hh
  have hpoint := realMeanSignedReadEntropyBitsLe d P hQ hN hD
    (realFrameModulusPrimeSupport D) hS hread hcut hC hnu hlognu
    hrepeated hsmall T hnt hX hV
  exact ⟨hpoint, (realMeanJointReadEntropyLeCoordinates d P hQ hN T).trans hpoint⟩

end LambertDigits.Foundations.Analytic
