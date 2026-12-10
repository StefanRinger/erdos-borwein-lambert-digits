import LambertDigits.Foundations.Analytic.RealCubeRootCut
import LambertDigits.Normality.Divergence.ActiveScales
import LambertDigits.Normality.Divergence.Exponential.PaperVariance
import LambertDigits.Pisot.Transfer.ActiveModelRates

/-! real active cutoff. The actual active scale, original real N,
actual active prime window, and literal frame modulus occur throughout.
Only the finite cube-root prime cutoff is represented by a Nat floor.
-/
noncomputable section
open Finset Filter Real
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), actual omitted active
primes up to the literal cube root of the real sample size. -/
def realActiveVariancePrimes {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) : Finset ℕ :=
  truncatedOutsidePrimes d (d.activeDilation Y) (d.activeWindowPrimes Y)
    (realVarianceCut (d.activeSampleSize Y))

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual common reciprocal
mean is fixed before the source residue and signed offset. -/
def realActiveVarianceMean {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) : ℝ :=
  outsideMean d (d.activeDilation Y) (d.activeWindowPrimes Y)
    (realVarianceCut (d.activeSampleSize Y))

/-- Paper: lem:rest, lem:var (Lemma F.2), the same actual common
center is rounded exactly as in the paper. -/
def realActiveVarianceCenter {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) : ℤ :=
  roundedCenter (realActiveVarianceMean d Y)

/-- Paper: lem:rest, lem:var (Lemma F.2), every actual modulus prime
lies below D; the modulus is `frameworkModulus D`, not the larger majorant.
-/
theorem realFrameModulusPrimeSupport (D : ℕ) :
    ∀ p ∈ (LambertDigits.Foundations.Entropy.frameworkModulus D).factorization.support, p ≤ D := by
  intro p hp
  have hpF : p ∈ (LambertDigits.Foundations.Entropy.frameworkModulus D).primeFactors := by
    simpa only [Nat.support_factorization] using hp
  have hpP := Nat.prime_of_mem_primeFactors hpF
  have hpdvd := Nat.dvd_of_mem_primeFactors hpF
  by_contra hle
  exact ((Nat.Prime.coprime_iff_not_dvd hpP).mp
    (LambertDigits.Pisot.Transfer.prime_coprime_framework_modulus hpP (Nat.lt_of_not_ge hle))) hpdvd

/-- Paper: lem:rest, lem:var (Lemma F.2), every real active frame
has all arithmetic progression classes nonempty eventually. -/
theorem realActiveSampleAdmissible {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y := by
  filter_upwards [LambertDigits.Pisot.Transfer.eventually_four_active_modulus_le
    d.activeIndicator_divergence] with Y hY
  have hQ : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) := Nat.cast_nonneg _
  change 4 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y at hY
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the finite omitted set
has at most as many primes as its unchanged cube-root cutoff. -/
theorem realActiveVariancePrimesCard {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    (realActiveVariancePrimes d Y).card ≤ realVarianceCut (d.activeSampleSize Y) := by
  have hsub : realActiveVariancePrimes d Y ⊆ Ioc 0 (realVarianceCut (d.activeSampleSize Y)) := by
    intro p hp
    obtain ⟨hprime, _hD, hC, _⟩ :=
      (mem_truncatedOutsidePrimes d (d.activeDilation Y) (d.activeWindowPrimes Y)
        (realVarianceCut (d.activeSampleSize Y)) p).mp hp
    exact mem_Ioc.mpr ⟨hprime.pos, hC⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub

/-- Paper: lem:rest, lem:var (Lemma F.2), four prime divisors above
the true cube-root cutoff cannot fit into any of the real source reads. -/
theorem realActiveVarianceCutSize {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      3 * d.activeSampleSize Y <
        ((realVarianceCut (d.activeSampleSize Y) + 1 : ℕ) : ℝ) ^ 4 :=
  d.activeSampleSize_tendsto.eventually realVarianceCutSizeEventually

/-- Paper: lem:rest, lem:var (Lemma F.2), the genuine real AP
pair-count boundary vanishes with the literal frame modulus. -/
theorem realActiveVarianceBoundaryTendsto {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ =>
      24 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) *
        (realVarianceCut (d.activeSampleSize Y) : ℝ) ^ 2 / d.activeSampleSize Y)
      atTop (𝓝 0) := by
  apply realVarianceCutBoundaryTendsto d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.activeSampleSize_tendsto
  exact LambertDigits.Pisot.Transfer.eventually_active_modulus_le d.activeIndicator_divergence

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual prime-set
boundary is at most one eventually, with every real scale retained. -/
theorem realActiveVariancePrimeBoundary {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      24 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) *
        (realActiveVariancePrimes d Y).card ^ 2 / d.activeSampleSize Y ≤ 1 := by
  filter_upwards [(realActiveVarianceBoundaryTendsto d).eventually_le_const
      (by norm_num : (0 : ℝ) < 1),
    d.activeSampleSize_tendsto.eventually_gt_atTop 0] with Y hbound hN
  apply le_trans _ hbound
  have hcard : ((realActiveVariancePrimes d Y).card : ℝ) ≤
      realVarianceCut (d.activeSampleSize Y) := by
    exact_mod_cast realActiveVariancePrimesCard d Y
  gcongr

end LambertDigits.Foundations.Analytic
