import LambertDigits.Foundations.Analytic.OutsideStatistics
import LambertDigits.Foundations.Analytic.OutsideUniformCenter
import LambertDigits.Normality.Divergence.Exponential.VarianceCenter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.VarianceScales
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-!
Both literal scale cases of F.2.
In the active main statement, C is quantified before all data.
The active case uses A(Y)=2+the sum of active prime reciprocals;
the additive case uses exactly loglogY and all primes. None of these
quantities depends on eta_0 or B, so these free framework parameters
are not restricted to a particular chosen tail exponent.
All imported scale and variance modules already exist in the project.
-/

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the vanishing pair boundary
also certifies that every original residue class has positive size. -/
theorem apAdmissibleFromVarianceBoundary {N Q C : ℕ}
    (hN : 0 < N) (hC : 1 ≤ C)
    (hboundary : 24 * (Q : ℝ) * (C : ℝ) ^ 2 / N ≤ 1) :
    2 * Q ≤ N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hnum := (div_le_one hNr).mp hboundary
  have hC2 : (1 : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hC2
    (show (0 : ℝ) ≤ 24 * (Q : ℝ) by positivity)
  have hlow : 2 * (Q : ℝ) ≤ N := by
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  exact_mod_cast hlow

/-- Paper: lem:rest, lem:var (Lemma F.2), all five literal bounds at
the actual active scale, with an absolute constant before every active datum and a datum-dependent
threshold before every residue and every integer shift in the full
square-root interval. The fixed rounded center
is independent of both choices. No active-density constant is assumed. -/
theorem activeOmittedPrimeStatistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℕ in atTop,
      ∃ hN : 2 * ActiveParameters.Q d Y ≤ ActiveParameters.N d Y,
      OutsideStatisticsAt (D := ActiveParameters.D d Y) d
        (LambertDigits.Resonance.ZeroBlocks.activePrimeWindow d.P₀
          (ActiveParameters.w d Y) (ActiveParameters.z d Y))
        (ActiveParameters.Q_pos d Y) hN (ActiveParameters.nu d Y) C
        (ActiveParameters.vbar d Y) := by
  obtain ⟨C₀, hC₀, hmean⟩ := activeOutsideCenterUniform
  refine ⟨2 * C₀ + 30, by positivity, ?_⟩
  intro a d
  filter_upwards [hmean d,
    ActiveParameters.varianceCut_size_eventually d,
    (ActiveParameters.varianceBoundary_tendsto_zero d).eventually_le_const
      (by norm_num : (0 : ℝ) < 1),
    (ActiveParameters.nu_tendsto d).eventually_ge_atTop (C₀ + 1),
    (ActiveParameters.N_tendsto d).eventually_gt_atTop 0,
    (ActiveParameters.varianceCut_tendsto d).eventually_ge_atTop 1]
    with Y hσ hsize hboundary hν hNpos hcut
  have hN0 : 0 < ActiveParameters.N d Y := by exact_mod_cast hNpos
  have hN : 2 * ActiveParameters.Q d Y ≤ ActiveParameters.N d Y :=
    apAdmissibleFromVarianceBoundary hN0 hcut hboundary
  refine ⟨hN, ?_⟩
  intro s t ht
  have hcard : ((ActiveParameters.variancePrimes d Y).card : ℝ) ≤
      ActiveParameters.varianceCut d Y := by
    exact_mod_cast ActiveParameters.variancePrimes_card_le d Y
  have herr : 24 * (ActiveParameters.Q d Y : ℝ) *
      ((ActiveParameters.variancePrimes d Y).card : ℝ) ^ 2 /
        ActiveParameters.N d Y ≤ 1 := by
    apply le_trans _ hboundary
    unfold ActiveParameters.varianceBoundary
    gcongr
  exact outsideStatisticsFinite d _ (ActiveParameters.Q_pos d Y) hN
    (ActiveParameters.Q_prime_support d Y) hsize
    (ActiveParameters.nu d Y) C₀ hC₀ hν hσ herr s t ht

/-- The auxiliary datum contributes only its active set, which is exactly
all primes. Its local factors never occur in the corresponding statement's outside observable.
-/
def additivePrimeCountData : MStarDataDiv 2 :=
  MStarDataDiv.ofMertens LambertDigits.Resonance.ZeroBlocks.tauData.toStar

/-- Paper: lem:rest, lem:var (Lemma F.2), the additive adapter keeps
every prime active without introducing any coefficient-class hypothesis. -/
theorem additivePrimeCountDataActive (p : ℕ) :
    p ∈ additivePrimeCountData.P₀ ↔ p.Prime := Iff.rfl

/-- Paper: lem:rest, lem:var (Lemma F.2), the literal additive scale
is loglogY, rather than the nearby active reciprocal-prime scale. -/
theorem additiveScaleLiteral (Y : ℕ) :
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.lambda Y =
      log (log (Y : ℝ)) := rfl

/-- Paper: lem:rest, lem:var (Lemma F.2), all five bounds for the
additive full-prime frame. This contains no hypothesis on a chosen additive
coefficient function, eta_0, or B: none enters these observables or scales. -/
theorem additiveOmittedPrimeStatistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ hN : 2 * LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q Y ≤
        LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.N Y,
      OutsideStatisticsAt
        (D := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.D Y)
        additivePrimeCountData
        (LambertDigits.Resonance.ZeroBlocks.activePrimeWindow additivePrimeCountData.P₀
          (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.w Y)
          (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.z Y))
        (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q_pos Y) hN
        (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.nu Y) C
        (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.vbar
          LambertDigits.Resonance.ZeroBlocks.tauData.toStar Y) := by
  let d := LambertDigits.Resonance.ZeroBlocks.tauData.toStar
  obtain ⟨C₀, hC₀, hmean⟩ :=
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.sigma_le_eventually d
  refine ⟨2 * C₀ + 30, by positivity, ?_⟩
  filter_upwards [hmean,
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.varianceCut_size_eventually,
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.varianceBoundary_tendsto_zero.eventually_le_const
      (by norm_num : (0 : ℝ) < 1),
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.nu_tendsto.eventually_ge_atTop (C₀ + 1),
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.N_tendsto.eventually_gt_atTop 0,
    LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.varianceCut_tendsto.eventually_ge_atTop 1]
    with Y hσ hsize hboundary hν hNpos hcut
  have hN0 : 0 < LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.N Y := by
    exact_mod_cast hNpos
  have hN : 2 * LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q Y ≤
      LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.N Y :=
    apAdmissibleFromVarianceBoundary hN0 hcut hboundary
  refine ⟨hN, ?_⟩
  intro s t ht
  have hcard : ((LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.variancePrimes d Y).card : ℝ) ≤
      LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.varianceCut Y := by
    exact_mod_cast LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.variancePrimes_card_le d Y
  have herr : 24 * (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q Y : ℝ) *
      ((LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.variancePrimes d Y).card : ℝ) ^ 2 /
        LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.N Y ≤ 1 := by
    apply le_trans _ hboundary
    unfold LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.varianceBoundary
    gcongr
  exact outsideStatisticsFinite additivePrimeCountData _
    (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q_pos Y) hN
    (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.Q_prime_support Y) hsize
    (LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.nu Y) C₀ hC₀ hν hσ herr s t ht

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.apAdmissibleFromVarianceBoundary
#print axioms LambertDigits.Foundations.Analytic.activeOmittedPrimeStatistics
#print axioms LambertDigits.Foundations.Analytic.additivePrimeCountDataActive
#print axioms LambertDigits.Foundations.Analytic.additiveScaleLiteral
#print axioms LambertDigits.Foundations.Analytic.additiveOmittedPrimeStatistics
