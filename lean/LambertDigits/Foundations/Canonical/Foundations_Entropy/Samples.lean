import LambertDigits.Foundations.Entropy.FrameworkData
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel
import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropyFramework

/-!
# The actual finite position samples

This module identifies the countable mass used in the framework with
the finite sample entropy already checked. The position comparisons
therefore concern the actual sample rather than a replacement model.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

/-- A finite weighted sample as a mass on the entire source space. -/
def samplesMass {ι : Type*} (S : LambertDigits.Averages.Sample ι) (i : ι) : ℝ :=
  if i ∈ S.s then S.w i else 0

theorem samples_mass_nonneg {ι : Type*} (S : LambertDigits.Averages.Sample ι) (i : ι) :
    0 ≤ samplesMass S i := by
  by_cases hi : i ∈ S.s
  · simpa [samplesMass, hi] using S.w_nonneg i hi
  · simp [samplesMass, hi]

theorem samples_mass_has_sum {ι : Type*} (S : LambertDigits.Averages.Sample ι) :
    HasSum (samplesMass S) 1 := by
  have hs : Summable (samplesMass S) :=
    summable_of_ne_finset_zero (s := S.s) (by intro i hi; simp [samplesMass, hi])
  have ht : (∑' i, samplesMass S i) = 1 := by
    rw [tsum_eq_sum (s := S.s)]
    · simpa only [samplesMass, sum_ite_mem, Finset.inter_self] using S.sum_w
    · intro i hi
      simp [samplesMass, hi]
  exact ht ▸ hs.hasSum

theorem image_mass_sample {ι α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) (a : α) :
    imageMass (samplesMass S) X a = S.law X a := by
  unfold imageMass LambertDigits.Averages.Sample.law
  rw [tsum_eq_sum (s := S.s), sum_filter]
  · apply sum_congr rfl
    intro i hi
    simp [samplesMass, hi]
  · intro i hi
    simp [samplesMass, hi]

/-- Exact entropy identity; both sides are in bits. -/
theorem discrete_entropy_bit_sample {ι α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) :
    discreteEntropyBit (samplesMass S) X = S.H X := by
  unfold discreteEntropyBit LambertDigits.Averages.Sample.H
  simp_rw [image_mass_sample]
  congr 1
  rw [tsum_eq_sum (s := S.s.image X)]
  · apply sum_congr rfl
    intro a _
    simp only [negMulLog]
  · intro a ha
    have hzero : S.law X a = 0 := by
      unfold LambertDigits.Averages.Sample.law
      apply sum_eq_zero
      intro i hi
      have hi' := mem_filter.mp hi
      exact (ha (hi'.2 ▸ mem_image_of_mem X hi'.1)).elim
    simp [hzero]

theorem uniform_mass_eq_sample (S : Finset ℕ) (hS : S.Nonempty) :
    uniformMass S = samplesMass (LambertDigits.Averages.Sample.uniformOn S hS) := by
  funext n
  simp only [uniformMass, samplesMass, LambertDigits.Averages.Sample.uniformOn, one_div]

theorem uniform_mass_nonneg (S : Finset ℕ) (n : ℕ) :
    0 ≤ uniformMass S n := by
  unfold uniformMass
  split_ifs <;> positivity

theorem uniform_mass_has_sum (S : Finset ℕ) (hS : S.Nonempty) :
    HasSum (uniformMass S) 1 := by
  rw [uniform_mass_eq_sample S hS]
  exact samples_mass_has_sum _

theorem image_mass_uniform (S : Finset ℕ) (hS : S.Nonempty)
    {α : Type*} [DecidableEq α] (X : ℕ → α) (a : α) :
    imageMass (uniformMass S) X a =
      ((S.filter fun n => X n = a).card : ℝ) / (S.card : ℝ) := by
  rw [uniform_mass_eq_sample S hS, image_mass_sample,
    LambertDigits.Averages.Sample.law_uniformOn]

theorem empirical_names_entropy_eq_sample (a : ℕ → ℕ) (r : ℕ) (Y : ℝ)
    (hY : (positions Y).Nonempty) :
    empiricalNamesEntropy a r Y =
      (LambertDigits.Averages.Sample.uniformOn (positions Y) hY).H (name a r) := by
  unfold empiricalNamesEntropy
  rw [uniform_mass_eq_sample _ hY, discrete_entropy_bit_sample]

/-- The original dyadic sample and the new literal sample are the same mass. -/
theorem uniform_mass_eq_dyadic_sample (Y : ℝ) (hY : 1 ≤ Y) :
    uniformMass (positions Y) = samplesMass (LambertDigits.Averages.dyadicSample Y hY) := by
  funext n
  simp [uniformMass, samplesMass, positions, LambertDigits.Averages.dyadicSample,
    LambertDigits.Averages.Sample.ofWeights, LambertDigits.Averages.dyadicSet, one_div]

theorem empirical_names_entropy_eq_dyadic_sample (a : ℕ → ℕ) (r : ℕ) (Y : ℝ)
    (hY : 1 ≤ Y) :
    empiricalNamesEntropy a r Y = (LambertDigits.Averages.dyadicSample Y hY).H (name a r) := by
  unfold empiricalNamesEntropy
  rw [uniform_mass_eq_dyadic_sample Y hY, discrete_entropy_bit_sample]

/-- Observing after a pushforward gives exactly the same distribution.
This transports the actual source of the coupled model. -/
theorem image_mass_concatenation {Ω α β : Type*} {p : Ω → ℝ}
    (hs : Summable p) (X : Ω → α) (f : α → β) (b : β) :
    imageMass p (fun ω => f (X ω)) b = imageMass (imageMass p X) f b := by
  simp only [image_mass_eq_weighted_pushforward]
  change LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass p {ω | f (X ω) = b} =
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p X) {a | f a = b}
  rw [LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_pushforward hs]
  rfl

#print axioms discrete_entropy_bit_sample

end LambertDigits.Foundations.Entropy
