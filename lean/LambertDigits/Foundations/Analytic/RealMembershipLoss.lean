import LambertDigits.Foundations.Analytic.RealActiveStatistics
import LambertDigits.Foundations.Analytic.RealAPRecordEntropy
import LambertDigits.Foundations.Analytic.RealEntropyBoundary
import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Normality.Divergence.Exponential.PaperMembershipLoss

/-! the actual repeated-prime and
common-center events on the original real source. The final bound has
the literal 2/D plus (10 nu+C)/L0^2 constants used in Lemma.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.PaperVariance
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), the true large-square event
is bounded by the genuine repeated-prime excess on a real AP.
-/
theorem realAPLargeSquareMassLe {a Q D X : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s : Fin Q) (t : ℤ) (P : Finset ℕ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      if ∃ p : ℕ, p.Prime ∧ D < p ∧ p ^ 2 ∣ signedArithmeticValue n t
      then (1 : ℝ) else 0) ≤ realRepeatedMomentBound N Q D X := by
  apply le_trans _ (realAPRepeatedRecordMean d hQ hN hD hmod s t P hnt hX)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ ((realAPSample N Q s hQ hN).w_nonneg n hn)
  have hn0 : 0 < signedArithmeticValue n t := by
    have hc := signed_arithmetic_value_cast (hnt n hn).le
    have hp := hnt n hn
    omega
  exact large_square_indicator_le_excess d D P hn0

/-- Paper: lem:coverage (Lemma F.18), the arithmetic boundary is
small relative to 1/D on the actual real scale, uniformly in the source.
-/
theorem realRepeatedMomentLeTwoDivEventually {α : Type*} {l : Filter α}
    (N : α → ℝ) (Q D : α → ℕ) (hN : Tendsto N l atTop)
    (hD : Tendsto D l atTop)
    (hQpow : ∀ᶠ x in l, (Q x : ℝ) ≤ N x ^ (1 / 8 : ℝ))
    (hDpow : ∀ᶠ x in l, (D x : ℝ) ≤ N x ^ (1 / 8 : ℝ)) :
    ∀ᶠ x in l,
      realRepeatedMomentBound (N x) (Q x) (D x) ⌊3 * N x⌋₊ ≤ 2 / (D x : ℝ) := by
  have hprod : ∀ᶠ x in l, ((D x * Q x : ℕ) : ℝ) ≤ N x ^ (1 / 4 : ℝ) := by
    filter_upwards [hQpow, hDpow, hN.eventually_gt_atTop 0] with x hQx hDx hx
    rw [Nat.cast_mul]
    calc
      _ ≤ N x ^ (1 / 8 : ℝ) * N x ^ (1 / 8 : ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hx]; norm_num
  have hbound := realPrimePowerBoundaryTendstoZero N (fun x => D x * Q x) hN hprod
  filter_upwards [hbound.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hD.eventually_ge_atTop 1] with x hb hd
  have hDr : (0 : ℝ) < D x := by exact_mod_cast (show 0 < D x by omega)
  have herr : 4 * (Q x : ℝ) * (Nat.sqrt ⌊3 * N x⌋₊ : ℝ) *
      (Nat.log 2 ⌊3 * N x⌋₊ : ℝ) / N x ≤ 1 / (D x : ℝ) := by
    apply (le_div_iff₀ hDr).mpr
    convert hb using 1 <;> push_cast <;> ring
  unfold realRepeatedMomentBound
  calc
    _ ≤ 1 / (D x : ℝ) + 1 / (D x : ℝ) := add_le_add le_rfl herr
    _ = _ := by ring

/-- Paper: lem:coverage (Lemma F.18), the genuine membership failure
is bounded by the large-square probability plus the common-center tail.
No independence between these two events is asserted.
-/
theorem realMembershipBadMassLe {a Q D : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (s : Fin Q) (t b : ℤ) (L0 : ℕ) (hL0 : 0 < L0) (A B : ℝ)
    (hsquare : (realAPSample N Q s hQ hN).expectation (fun n =>
      if ∃ p : ℕ, p.Prime ∧ D < p ∧ p ^ 2 ∣ signedArithmeticValue n t
      then (1 : ℝ) else 0) ≤ A)
    (hmoment : (realAPSample N Q s hQ hN).expectation (fun n =>
      ((outsideObservable d D P t n : ℝ) - (b : ℝ)) ^ 2) ≤ B) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      if paperMembershipBad d D P b L0 (signedArithmeticValue n t)
      then (1 : ℝ) else 0) ≤ A + B / (L0 : ℝ) ^ 2 := by
  let S := realAPSample N Q s hQ hN
  let rep (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ D < p ∧
    p ^ 2 ∣ signedArithmeticValue n t
  let dev (n : ℕ) : Prop := (L0 : ℝ) < |(outsideObservable d D P t n : ℝ) - (b : ℝ)|
  have hbad (n : ℕ) : paperMembershipBad d D P b L0
      (signedArithmeticValue n t) ↔ rep n ∨ dev n := by
    dsimp [paperMembershipBad, rep, dev, paperRestRecord, outsideObservable]
    rw [int_deviation_iff_real]
  have hpoint (n : ℕ) :
      (if paperMembershipBad d D P b L0 (signedArithmeticValue n t)
      then (1 : ℝ) else 0) ≤ (if rep n then 1 else 0) + (if dev n then 1 else 0) := by
    by_cases hr : rep n <;> by_cases hd : dev n <;> simp [hbad, hr, hd]
  have he := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation _ at he
  have hadd : S.expectation (fun n => (if rep n then (1 : ℝ) else 0) +
      (if dev n then 1 else 0)) = S.expectation (fun n => if rep n then (1 : ℝ) else 0) +
      S.expectation (fun n => if dev n then (1 : ℝ) else 0) := by
    simp only [Sample.expectation, mul_add, sum_add_distrib]
  rw [hadd] at he
  apply he.trans
  apply add_le_add hsquare
  exact (real_centered_tail_le S (fun n => (outsideObservable d D P t n : ℝ))
    (b : ℝ) (by exact_mod_cast hL0 : (0 : ℝ) < L0)).trans
      (div_le_div_of_nonneg_right hmoment (sq_nonneg _))

/-- Paper: lem:coverage (Lemma F.18), one absolute constant controls
the true original-source membership failure over every real active scale.
The threshold precedes all residues, physical signed offsets and reserve lengths.
-/
theorem realActiveMembershipBadBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a), ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y,
      ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)),
      ∀ t : ℤ, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y) → ∀ L0 : ℕ, 0 < L0 →
      (realAPSample (d.activeSampleSize Y) (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) s
        (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN).expectation (fun n =>
          if paperMembershipBad d (d.activeDilation Y) (d.activeWindowPrimes Y)
            (realActiveVarianceCenter d Y) L0 (signedArithmeticValue n t)
          then (1 : ℝ) else 0) ≤
        2 / (d.activeDilation Y : ℝ) + (10 * d.activeNu Y + C) / (L0 : ℝ) ^ 2 := by
  obtain ⟨C, hC, hstats⟩ := realActiveOmittedPrimeStatistics
  refine ⟨C, hC, ?_⟩
  intro a d
  have hrep := realRepeatedMomentLeTwoDivEventually d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.activeDilation
    d.activeSampleSize_tendsto d.activeDilation_tendsto
    (realActiveFrameModulusLeRpow d _ (by norm_num))
    (realActiveDilationLeRpow d _ (by norm_num))
  filter_upwards [hstats d, hrep, d.activeSampleSize_tendsto.eventually_ge_atTop 1,
    d.activeDilation_tendsto.eventually_ge_atTop 1] with Y hs hr hNY hDY
  obtain ⟨hN, hs⟩ := hs
  refine ⟨hN, ?_⟩
  intro s t ht L0 hL0
  have hb (n : ℕ) (hn : n ∈ probe (d.activeSampleSize Y)
      (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) s) :=
    realSignedSqrtArgumentBounds hNY s hn t ht
  have hsq := (realAPLargeSquareMassLe d
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN (by omega)
    (realFrameModulusPrimeSupport (d.activeDilation Y)) s t (d.activeWindowPrimes Y)
    (fun n hn => (hb n hn).1) (fun n hn => Nat.le_floor (hb n hn).2)).trans hr
  exact realMembershipBadMassLe d (d.activeWindowPrimes Y)
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN s t (realActiveVarianceCenter d Y)
    L0 hL0 _ _ hsq (hs s t ht).2.2.2.1

end LambertDigits.Foundations.Analytic
