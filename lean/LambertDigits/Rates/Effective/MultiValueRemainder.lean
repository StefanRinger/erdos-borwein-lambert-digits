import LambertDigits.Rates.Effective.MultiValueRemainderBudget
import LambertDigits.Rates.Effective.MultiValueStatistics
import LambertDigits.Foundations.Analytic.RealRemainderConclusion
import LambertDigits.Foundations.Analytic.RealEntropyBoundary
import LambertDigits.Foundations.Analytic.RealScaleGrowth

/-! # The complete real-scale remainder estimate for several active values -/

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence
open LambertDigits.MultiValue.Model.Exponential
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Effective.MultiValueReal

/-- `lem:Frest` (the corresponding statement), the two literal entropy conclusions
for one unchanged real arithmetic frame, measured in bits.
-/
def RealRemainderEntropyAt {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (N : ℝ)
    (D : ℕ) (P : Fin rank → Finset ℕ) (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (nu C4 Ccap : ℝ) : Prop :=
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let hQ := LambertDigits.Foundations.Entropy.framework_modulus_pos D
  ∀ T : Finset ℤ, (∀ t ∈ T, |(t : ℝ)| ≤ sqrt N) →
    let bound := C4 * log nu * (T.card : ℝ) * octaveDivisorDensity D Q +
      Ccap * (T.card : ℝ) / log (D : ℝ)
    ((∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) / log 2) / Q ≤ bound) ∧
    ((∑ s : Fin Q,
      (realAPSample N Q s hQ hN).H (signedPaperRemainderField d D P Q T s.val) / log 2) / Q ≤ bound)

/-- `lem:Frest` (the corresponding statement), averaging the actual joint field requires no independence.
-/
theorem realMeanJointReadEntropyLeCoordinates {rank Q D : ℕ} {a : Fin rank → ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (T : Finset ℤ) :
    (∑ s : Fin Q,
      (realAPSample N Q s hQ hN).H (signedPaperRemainderField d D P Q T s.val) / log 2) / Q ≤
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) / log 2) / Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  apply sum_le_sum
  intro s _
  have h := div_le_div_of_nonneg_right (realSignedReadJointEntropyLeSum (D := D) d P hQ hN T s)
    (log_pos (by norm_num : (1 : ℝ) < 2)).le
  simpa only [sum_div] using h

/-- `lem:Frest` (the corresponding statement), the actual finite the corresponding statement statistics
close the entire remainder estimate at the same real source.
-/
theorem realRemainderEntropyAtOfOutside {rank D : ℕ} {a : Fin rank → ℕ} {N nu C : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (hNlarge : 4 ≤ N) (hD : 2 ≤ D) (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N (LambertDigits.Foundations.Entropy.frameworkModulus D) D ⌊3 * N⌋₊ ≤ 1)
    (hsmall : realSmallResidualMomentBound N (LambertDigits.Foundations.Entropy.frameworkModulus D) ⌊3 * N⌋₊ ≤ 2)
    (center : Fin rank → ℤ)
    (hOutside : ∀ b : Fin rank, MultiValueRealOutsideStatisticsAt (D := D) d b P
      (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN nu C (center b)) :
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
  have hV : ∀ s : Fin Q, ∀ t ∈ T, ∀ b : Fin rank, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤
      log (5 * nu + C) + 3 * log 2 := by
    intro s t ht b
    have h := (hOutside b s t (hT t ht)).2.1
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

/-- `lem:Frest` (the corresponding statement), both actual remainder entropy bounds
at every sufficiently large real multiplicative output scale.
-/
theorem realActiveRemainderEntropy {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a) :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y,
      RealRemainderEntropyAt d (d.activeSampleSize Y) (d.activeDilation Y)
        (d.classWindowPrimes Y) hN (d.activeNu Y) C4 Ccap := by
  obtain ⟨C, hC, hOutside⟩ := multiValue_real_omitted_prime_statistics
  obtain ⟨hC4, hCcap⟩ := realRemainderConstantsPos d hC
  refine ⟨realRemainderLogConstant d C, realRemainderCapConstant, hC4, hCcap, ?_⟩
  have hQ := realActiveFrameModulusLeRpow d.majorantModel (1 / 4) (by norm_num)
  have hrep := realRepeatedMomentTendstoZero d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.activeDilation
    d.majorantModel.activeSampleSize_tendsto hQ d.majorantModel.activeDilation_tendsto
  have hsmall := realSmallMomentTendstoOne d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.majorantModel.activeSampleSize_tendsto hQ
  filter_upwards [hOutside d, d.majorantModel.activeSampleSize_tendsto.eventually_ge_atTop 4,
    d.majorantModel.activeDilation_tendsto.eventually_ge_atTop 2,
    d.majorantModel.activeDilation_tendsto.eventually_ge_atTop (d.S₀.sup id),
    d.majorantModel.activeNu_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp d.majorantModel.activeNu_tendsto).eventually_ge_atTop 1,
    hrep.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hsmall.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
      with Y hOut hNlarge hD hS hnu hlognu hrepeated hsmallY
  obtain ⟨hN, hOut⟩ := hOut
  refine ⟨hN, realRemainderEntropyAtOfOutside d (d.classWindowPrimes Y)
    hN hNlarge hD ?_ hC hnu hlognu hrepeated hsmallY (multiValueRealVarianceCenter d Y) hOut⟩
  exact fun p hp => (Finset.le_sup (f := id) hp).trans hS

#print axioms realMeanJointReadEntropyLeCoordinates
#print axioms realRemainderEntropyAtOfOutside
#print axioms realActiveRemainderEntropy

end LambertDigits.Rates.Effective.MultiValueReal
