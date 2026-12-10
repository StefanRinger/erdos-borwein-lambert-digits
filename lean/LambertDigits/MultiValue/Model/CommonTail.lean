import LambertDigits.MultiValue.Model.Parameters
import LambertDigits.Normality.Divergence.CommonTail

/-!
# The actual common signed tail for several values

The positive one-value majorant preserves all scales and dominates each
actual signed far tail. The common exceptional event is therefore a
subset of the original one-value event on exactly the same arithmetic source.
This transfers the complete existing common-tail theorem without copying
its moment, Markov, residue-source, or geometric arguments.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model

/-- every actual signed far tail is dominated by
the positive one-value majorant, with unchanged indices and denominator.
-/
theorem abs_signedSeriesFarTail_le_majorant {r B : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (n J : ℕ) :
    |signedSeriesFarTail g B n J| ≤
      |signedSeriesFarTail d.majorantModel.coeff B n J| := by
  have hs := LambertDigits.Normality.Divergence.summableSignedSeries hB
    (show LambertDigits.Normality.Divergence.IsMStarDiv d.upperValue d.majorantModel.coeff from
      ⟨d.majorantModel, fun _ _ => rfl⟩)
  have ht := (summable_nat_add_iff J).mpr
    (summable_signedSeriesTail_terms hB hs n)
  have hmajor : Summable (fun q : ℕ =>
      (d.majorantModel.coeff (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)) := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ht
  have hbound (q : ℕ) :
      ‖(g (n + J + q + 1) : ℝ) / (B : ℝ) ^ (J + q + 1)‖ ≤
        (d.majorantModel.coeff (n + J + q + 1) : ℝ) /
          (B : ℝ) ^ (J + q + 1) := by
    have hpow : 0 ≤ (B : ℝ) ^ (J + q + 1) := pow_nonneg (Nat.cast_nonneg B) _
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg hpow, hg _ (by omega)]
    exact div_le_div_of_nonneg_right
      (d.abs_coeff_cast_le_majorant_coeff _) (pow_nonneg (Nat.cast_nonneg B) _)
  have h := (hmajor.of_norm_bounded hbound).hasSum.norm_le_of_bounded
    hmajor.hasSum hbound
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_abs_self _)

/-- the literal common event for the actual signed
series and all dilations in the retained block.
-/
def actualCommonTailEvent {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) (B : ℕ) (g : ℕ → ℤ) (Y _s n : ℕ) : Prop :=
  ∃ e : ↥(Ioc (d.dilationNat Y / 2) (d.dilationNat Y)),
    1 / (B : ℝ) ^ d.wordLengthNat Y ≤
      |signedSeriesFarTail g B (ceilIndex e n) (d.truncationLengthNat B Y)|

/-- the actual common signed-tail probability
vanishes on the original arithmetic-progression source.
-/
theorem activeCommonTailBound {r B : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (fun Y : ℕ => averageAPBadProbability
      (actualCommonTailEvent d B g Y) (d.activeSampleSizeNat Y) (d.modulusNat Y))
      atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y : ℕ => averageAPBadProbability
      (actualCommonTailEvent d B d.majorantModel.coeff Y)
      (d.activeSampleSizeNat Y) (d.modulusNat Y)) atTop (𝓝 0) :=
    LambertDigits.Normality.Divergence.activeCommonTailInput d.majorantModel hB
      d.majorantModel.coeff (fun _ _ => rfl)
  apply squeeze_zero' ?_ ?_ hmajor
  · exact Eventually.of_forall (fun Y => by
      unfold averageAPBadProbability LambertDigits.Digits.Foundation.Resonant.apMean
      positivity)
  · filter_upwards [d.majorantModel.eventually_two_modulusNat_le_sampleSize]
      with Y hN
    rw [LambertDigits.Normality.Divergence.averageAPBadProbability_eq_sourceMass (d.modulusNat_pos Y) hN,
      LambertDigits.Normality.Divergence.averageAPBadProbability_eq_sourceMass (d.modulusNat_pos Y) hN]
    apply sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      simp only [mem_filter] at hω ⊢
      obtain ⟨hω, e, he⟩ := hω
      exact ⟨hω, e, he.trans (abs_signedSeriesFarTail_le_majorant d hB hg
        (ceilIndex e ω.2) (d.truncationLengthNat B Y))⟩
    · intro ω _ _
      change 0 ≤ (1 / (d.modulusNat Y : ℝ)) *
        (1 / ((LambertDigits.Digits.Foundation.Resonant.apClass
          (d.activeSampleSizeNat Y) (d.modulusNat Y) ω.1).card : ℝ))
      positivity

end LambertDigits.MultiValue.Model
