import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AClosedFinite
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AEB4ArithmeticConstants

/-!
# The complete finite 512-zero certificate for the actual EB4 series

After raw sieve counts and literal prime-atom/prime-sum hypotheses are
inserted, all finite probability, buffer, AP and arithmetic calculations
are discharged.  Only explicit vanishing terms remain in the conclusion.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.EB4

noncomputable def actualDensity : ℝ :=
  (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) - Real.exp (-768) -
    aFixedError 1536 2048 relativeSieveAllowance 768 32768 ((2 : ℝ) ^ (2 * 10) / 4) -
    error5 - error6

theorem actualDensity_gt : (3 : ℝ) / 4 ^ 512 < actualDensity := eb4_512_raw_budget_gap

noncomputable def actualResidual (J T z heightCap : ℕ) (cut atom rem : ℝ) : ℝ :=
  aResidualError 1536 2048 768 ((2 : ℝ) ^ (2 * 10) / 4)
    ((J : ℝ) ^ 2 * (∑ p ∈ middleWindow T z, (p : ℝ)⁻¹ ^ 2))
    (((1388 + heightCap : ℕ) : ℝ) * atom)
    (fun s => ((J : ℝ) * ⌊cut⌋₊) ^ s * rem)

theorem eb4_512_finite_bound (e : ℕ → ℕ) (N Q J T z heightCap : ℕ)
    (cut η atom rem : ℝ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hJ : J ≤ N) (hJT : J ≤ T) (hTz : T ≤ z) (hmodulus : SmallPrimeModulus T e Q)
    (hη : 0 ≤ η) (hcut : 0 < cut) (hatom0 : 0 ≤ atom) (hrem : 0 ≤ rem)
    (hheight : (((range Q).filter (fun a =>
      ¬aHeightGood (fun v => v + 1) e 2 T J heightCap a)).card : ℝ) / Q ≤ 1 / 131072)
    (hatom : ∀ s : ℕ, bernoulliAtom (middleWindow T z) s ≤ atom)
    (hμ : primeReciprocalSum z (3 * N) ≤ Real.log 1769472 + 1)
    (hRankin : primeRankinExponent T z η cut ≤ -192 * (Real.log 192 - 11 / 10))
    (hraw : ∀ a ∈ range Q, ∀ s ≤ 3072,
      (aAPData N Q a hQ hN J T z (2 * J) cut hJT).RawExactPatternEstimate
        s relativeSieveAllowance rem) :
    actualDensity - actualResidual J T z heightCap cut atom rem - (Q : ℝ) / N -
      aRegularityError N J T e - aFarBadMass (fun v => v + 1) 2 2 512 N J ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 4 512
        (seriesValue (profileProduct (fun v => v + 1)) 4) n = 0 then 1 else 0) := by
  have hmass : (32593 / 32768 : ℝ) ≤
      1 - (((3 / 2 : ℝ) + 344) / 2 + 2) / 32768 -
        (((range Q).filter (fun a => ¬aHeightGood (fun v => v + 1) e 2 T J heightCap a)).card : ℝ) / Q := by
    linarith
  have hg := a_closed_eb4_dyadic_from_raw e 512 10 344 344 (2 * J) J 1536 2048 heightCap
    cut η relativeSieveAllowance rem atom 768 32768 (32593 / 32768) N Q T z hQ hN
    (by norm_num) hJ hJT hTz le_rfl hmodulus hη hcut relativeSieveAllowance_nonneg hrem hatom0
    (by norm_num) (by norm_num) (by norm_num) hmass hatom (by norm_num)
    (by simpa only [Nat.reduceMul, show max (3072 : ℕ) 2048 = 3072 from rfl] using hraw)
  have he := aFiniteError_le_fixed_add_residual (middleWindow T z) J 2 2 10 1536 2048
    cut relativeSieveAllowance rem (((1388 + heightCap : ℕ) : ℝ) * atom) 768 32768
    relativeSieveAllowance_nonneg (by norm_num)
  have ha := actual_arithmetic_error_le hμ hRankin
  have hmain : (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) ≤
      (32593 / 32768 : ℝ) * Real.exp (-((512 + 10 : ℕ) + 1 + ((3 / 2 : ℝ) + 344) / 2) /
        (32593 / 32768)) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
  have hwidth : 2 * (512 + 10) + heightCap + 344 = 1388 + heightCap := by omega
  rw [hwidth] at hg
  change _ ≤ _ + actualResidual J T z heightCap cut atom rem at he
  unfold actualDensity
  linarith

end LambertDigits.Digits.Foundation.Resonant.EB4
