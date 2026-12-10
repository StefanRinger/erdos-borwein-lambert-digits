import LambertDigits.Rates.Effective.MultiValueTail
import LambertDigits.Rates.Effective.MultiValueStatistics
import LambertDigits.Rates.Effective.MultiValueRemainderLimit

/-! # Literal auxiliary bounds for several active values
-/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits

/-- `lem:tail` (the corresponding statement), the literal common absolute
tail bound `1 / nu` for the multi-value class, at all sufficiently large real
scales. The complement gives every strict signed tail bound simultaneously.
-/
theorem multi_value_real_common_tail
    {r B : ℕ} {a : Fin r → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∀ᶠ Y : ℝ in atTop,
      let D := d.activeDilation Y
      let ell := ⌊d.activeScale Y ^ (2 : ℕ)⌋₊
      let H := ⌈4 * d.activeScale Y / (d.tailExponent * log (B : ℝ))⌉₊
      let E := realCommonAbsoluteTailEvent (fun k => (g k : ℝ)) B D ell H
      realAverageAPBadProbability (d.activeSampleSize Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus D) (fun _ n => E n) ≤ 1 / d.activeNu Y ∧
      ∀ n : ℕ, ¬ E n → ∀ e ∈ Ioc (D / 2) D,
        |signedSeriesFarTail g B (ceilIndex e n) (ell + H)| <
          1 / (B : ℝ) ^ ell :=
  LambertDigits.Rates.Effective.multiValue_real_common_tail d hB hg

#print axioms multi_value_real_common_tail

/-- `lem:rest`, `lem:var` (the corresponding statement), all five
literal omitted-prime estimates for every class on the actual real source.
The constant is uniform in the datum and the nearest-integer class center
is independent of the residue and signed offset.
-/
theorem multi_value_real_omitted_prime_statistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rank : ℕ} {a : Fin rank → ℕ}
      (d : LambertDigits.MultiValue.Model.MultiValueData a), ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤
        d.activeSampleSize Y,
      ∀ b : Fin rank,
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)),
      ∀ t : ℤ, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y) →
        let S := realAPSample (d.activeSampleSize Y)
          (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) s
          (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN
        let V := LambertDigits.Rates.Effective.multiValueOutsideObservable d b (d.activeDilation Y)
          (d.classWindowPrimes Y) t
        let center := LambertDigits.Rates.Effective.multiValueRealVarianceCenter d Y b
        S.expectation (fun n => (V n : ℝ)) ≤ 5 * d.activeNu Y + C ∧
        S.H V / log 2 ≤ log (5 * d.activeNu Y + C) / log 2 + 3 ∧
        sourceVariance S V ≤ 10 * d.activeNu Y + C ∧
        S.expectation (fun n => ((V n : ℝ) - (center : ℝ)) ^ 2) ≤
          10 * d.activeNu Y + C ∧
        (center : ℝ) ≤ 6 * d.activeNu Y :=
  LambertDigits.Rates.Effective.multiValue_real_omitted_prime_statistics

#print axioms multi_value_real_omitted_prime_statistics

/-- `lem:Frest` (the corresponding statement), both the displayed
sum of marginal remainder entropies and the actual joint entropy satisfy
the printed bound for every finite signed read set, at every sufficiently
large real scale. The record includes all class labels and capped valuations.
-/
theorem multi_value_real_remainder_entropy
    {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a) :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤
        d.activeSampleSize Y,
      let D := d.activeDilation Y
      let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
      let hQ := LambertDigits.Foundations.Entropy.framework_modulus_pos D
      ∀ T : Finset ℤ, (∀ t ∈ T, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y)) →
        let bound := C4 * log (d.activeNu Y) * (T.card : ℝ) *
          octaveDivisorDensity D Q + Ccap * (T.card : ℝ) / log (D : ℝ)
        ((∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
          (realAPSample (d.activeSampleSize Y) Q s hQ hN).H
            (LambertDigits.Rates.Effective.MultiValueReal.signedPaperRemainder d D
              (d.classWindowPrimes Y) Q s.val t) / log 2) / Q ≤ bound) ∧
        ((∑ s : Fin Q,
          (realAPSample (d.activeSampleSize Y) Q s hQ hN).H
            (LambertDigits.Rates.Effective.MultiValueReal.signedPaperRemainderField d D
              (d.classWindowPrimes Y) Q T s.val) / log 2) / Q ≤ bound) :=
  LambertDigits.Rates.Effective.MultiValueReal.realActiveRemainderEntropy d

/-- `lem:Frest` (the corresponding statement), the genuine mean
joint remainder entropy is little-o of every positive capacity whose fixed
multiple bounds the number of signed offsets. In particular use `M * ell`.
The printed scalar divisor-density rates are discharged by the common scales.
-/
theorem multi_value_real_joint_remainder_little_o
    {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop,
      ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop,
      ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ =>
      LambertDigits.Rates.Effective.MultiValueReal.realJointRemainderEntropyBits d (d.activeSampleSize Y)
        (d.activeDilation Y) (d.classWindowPrimes Y) (T Y) / capacity Y) atTop (𝓝 0) :=
  LambertDigits.Rates.Effective.MultiValueReal.realActiveJointRemainderLittleO d T capacity
    hOffsets hCapacity hCard

#print axioms multi_value_real_remainder_entropy
#print axioms multi_value_real_joint_remainder_little_o

end LambertDigits
