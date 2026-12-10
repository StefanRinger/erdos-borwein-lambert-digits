import LambertDigits.Profiles.Adaptive.WindowSample
import LambertDigits.Profiles.Adaptive.OmittedPrimes
import LambertDigits.Profiles.Adaptive.SampleEvents

/-! # Actual exponential moments on the shifted window source -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

theorem prefixMomentUnderPointMasses {ι : Type*}
    (S : Sample ι) (m : ι → ℤ) (X : ℕ) (hX : 0 < X)
    (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ))
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (C : ℝ)
    (hprefix : (∑ n ∈ Ioc 0 X, F n) ≤ (X : ℝ) * C) :
    S.mean (fun i => F (m i).natAbs) ≤ A * C := by
  have hmean : (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean
      (fun k => F k.natAbs) ≤ C := by
    rw [intervalMeanEqSumDiv X hX, sumNatAbsInterval F X]
    apply (div_le_iff₀ (by exact_mod_cast hX : (0 : ℝ) < X)).mpr
    simpa only [mul_comm] using hprefix
  exact (meanUnderPointMasses S m X hX A hA hm hmass
    (fun k => F k.natAbs) (fun k _ => hF _)).trans
      (mul_le_mul_of_nonneg_left hmean hA)

namespace Window
open LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:window (Lemma F.31(c)), the omitted-prime exponential
moment on the literal source, with no independent remainder assumption.
-/
theorem omittedExponentialMomentOnSource {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y) (j : Offset (offsets B Y)) :
    (sourceSample Y hY).mean (fun n => (3 / 2 : ℝ) ^
      restrictedPrimeCount (omittedPrimes Y : Set ℕ) (n + j.val)) ≤
      10 * exp (omittedPrimeMass Y / 2 + 9) := by
  obtain ⟨hX, hm, hmass⟩ := shiftedSourcePointMasses hY hK j
  simpa only [Int.natAbs_natCast] using
    prefixMomentUnderPointMasses (sourceSample Y hY)
      (fun n => ((n + j.val : ℕ) : ℤ)) ⌊5 * Y⌋₊ hX 10 (by norm_num)
      hm (fun k _ => hmass k)
      (fun n => (3 / 2 : ℝ) ^ restrictedPrimeCount (omittedPrimes Y : Set ℕ) n)
      (by intros; positivity) (exp (omittedPrimeMass Y / 2 + 9))
      (omittedPrimeExponentialMoment Y ⌊5 * Y⌋₊)

/-- Paper: lem:window (Lemma F.31(c)), the repeated-prime exponential
moment on exactly the same shifted integer.
-/
theorem excessExponentialMomentOnSource {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (hK : (length B Y : ℝ) ≤ Y) (j : Offset (offsets B Y)) :
    (sourceSample Y hY).mean (fun n => (3 / 2 : ℝ) ^ omegaExcess (n + j.val)) ≤
      10 * exp 9 := by
  obtain ⟨hX, hm, hmass⟩ := shiftedSourcePointMasses hY hK j
  simpa only [Int.natAbs_natCast] using
    prefixMomentUnderPointMasses (sourceSample Y hY)
      (fun n => ((n + j.val : ℕ) : ℤ)) ⌊5 * Y⌋₊ hX 10 (by norm_num)
      hm (fun k _ => hmass k) (fun n => (3 / 2 : ℝ) ^ omegaExcess n)
      (by intros; positivity) (exp 9) (omegaExcessExponentialMoment ⌊5 * Y⌋₊)

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.prefixMomentUnderPointMasses
#print axioms LambertDigits.Profiles.Adaptive.Window.omittedExponentialMomentOnSource
#print axioms LambertDigits.Profiles.Adaptive.Window.excessExponentialMomentOnSource
