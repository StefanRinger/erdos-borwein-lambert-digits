import LambertDigits.Profiles.Adaptive.WindowTailMean
import LambertDigits.Normality.Divergence.ForwardTail

/-! # The actual signed profile tail on the common-window source -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.Window

/-- Paper: lem:window (Lemma F.31(d)), the actual signed tail after index H.
-/
def profileTail (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) (m H : ℕ) : ℝ :=
  LambertDigits.Normality.Divergence.natTail
    (fun j => (ψ (f (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1)) H

/-- Paper: lem:window (Lemma F.31(d)), the actual absolute tail expectation.
-/
def profileTailMean (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) (Y : ℝ) (H : ℕ) : ℝ :=
  sourceAverage Y (fun m => |profileTail B f ψ m H|)

/-- Paper: lem:window (Lemma F.31(d)), absolute convergence at every starting index.
-/
theorem profileTailSeriesSummable {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) (m : ℕ) :
    Summable (fun j : ℕ => (ψ (f (m + j + 1)) : ℝ) / (B : ℝ) ^ (j + 1)) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h := LambertDigits.Normality.Divergence.summable_fractional_shifted_linear
    (η := (1 : ℝ)) hB1 (by norm_num)
    (u := fun n => ψ (f n))
    (fun n hn => by
      simpa only [Real.rpow_one] using profileCoefficientLinearBound hf hC hψ hn.ne') m
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, Real.rpow_one, abs_div,
    abs_of_pos (pow_pos (lt_trans zero_lt_one hB1) _)] using h

/-- Paper: lem:window (Lemma F.31(d)), exact identification with the printed
series over j>H, with no change of the starting index.
-/
theorem profileTailEqualsSeries {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) (m H : ℕ) :
    profileTail B f ψ m H =
      ∑' j : ℕ, (ψ (f (m + (H + 1 + j))) : ℝ) / (B : ℝ) ^ (H + 1 + j) := by
  rw [profileTail, LambertDigits.Normality.Divergence.natTail_eq_shift (profileTailSeriesSummable hf hC hψ hB m)]
  apply tsum_congr
  intro j
  have he : j + H + 1 = H + 1 + j := by omega
  have hm : m + (j + H) + 1 = m + (H + 1 + j) := by omega
  rw [he, hm]

/-- Paper: lem:window (Lemma F.31(d)), the mean signed tail is bounded by the
existing geometric mean-tail theorem with exponent eta=1.
-/
theorem profileTailMeanBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hY : 2 ≤ Y) (H : ℕ) :
    profileTailMean B f ψ Y H ≤
      ((10 * C * factorCountMeanConstant) * (log (10 * Y)) ^ 2) / (B : ℝ) ^ H +
        LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) 1 C ⌊2 * Y⌋₊ := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) < B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  let A : ℝ := (10 * C * factorCountMeanConstant) * (log (10 * Y)) ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    have := factorCountMeanConstantPos.le
    positivity
  have hw : ∀ m ∈ source Y, 0 ≤ 1 / ((source Y).card : ℝ) := by
    intro m _
    positivity
  have hsum : (∑ _m ∈ source Y, 1 / ((source Y).card : ℝ)) ≤ 1 :=
    (sourceWeightsSum hY).le
  have hlinear : ∀ n : ℕ, 0 < n → |(ψ (f n) : ℝ)| ^ (1 : ℝ) ≤ C * (n : ℝ) := by
    intro n hn
    simpa only [Real.rpow_one] using profileCoefficientLinearBound hf hC hψ hn.ne'
  have hmoment : ∀ j : ℕ, j < ⌊2 * Y⌋₊ →
      (∑ m ∈ source Y, (1 / ((source Y).card : ℝ)) *
        |(ψ (f (m + j + 1)) : ℝ)| ^ (1 : ℝ)) ≤ A := by
    intro j hj
    have hh := shiftedProfileMeanBound hf hC hψ hY (j + 1) (by omega)
    rw [sourceAverageEqWeighted] at hh
    simpa only [Real.rpow_one, Nat.add_assoc] using hh
  have hmain := LambertDigits.Normality.Divergence.weighted_scaledForwardTail_moment_le
    (source Y) (fun _m => 1 / ((source Y).card : ℝ)) hw hsum
    (η := (1 : ℝ)) hB1 (by norm_num) (by norm_num) hC hA
    (fun n => ψ (f n)) hlinear id
    (K := ⌊2 * Y⌋₊) (r := 0)
    (fun m hm => (mem_Ioc.mp hm).2) hmoment (by simp) H
  have habsolute : profileTailMean B f ψ Y H ≤
      ∑ m ∈ source Y, (1 / ((source Y).card : ℝ)) *
        LambertDigits.Normality.Divergence.scaledForwardTail (fun n => ψ (f n)) (B : ℝ) m 0 H := by
    rw [profileTailMean, sourceAverageEqWeighted]
    apply sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (hw m hm)
    simpa only [profileTail, LambertDigits.Normality.Divergence.scaledForwardTail, pow_zero, one_mul,
      zero_add, Real.rpow_one, abs_div, abs_of_pos (pow_pos hB0 _)] using
      LambertDigits.Normality.Divergence.abs_natTail_le (profileTailSeriesSummable hf hC hψ hB m) H
  have hinv : (B : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hB2
  have hden : 0 < 1 - (B : ℝ)⁻¹ := by linarith
  have hfrac : A * ((B : ℝ)⁻¹) ^ (H + 1) / (1 - (B : ℝ)⁻¹) ≤
      A / (B : ℝ) ^ H := by
    apply (div_le_iff₀ hden).mpr
    have hp : 0 ≤ A * ((B : ℝ)⁻¹) ^ H := by positivity
    have h := mul_le_mul_of_nonneg_left (show (B : ℝ)⁻¹ ≤ 1 - (B : ℝ)⁻¹ by linarith) hp
    simpa only [pow_succ, div_eq_mul_inv, inv_pow, mul_assoc] using h
  have hmain' : (∑ m ∈ source Y, (1 / ((source Y).card : ℝ)) *
        LambertDigits.Normality.Divergence.scaledForwardTail (fun n => ψ (f n)) (B : ℝ) m 0 H) ≤
      A * ((B : ℝ)⁻¹) ^ (H + 1) / (1 - (B : ℝ)⁻¹) +
      LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) 1 C ⌊2 * Y⌋₊ := by
    simpa only [Real.rpow_one, id_eq] using hmain
  exact (habsolute.trans hmain').trans (add_le_add hfrac le_rfl)

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.profileTailSeriesSummable
#print axioms LambertDigits.Profiles.Adaptive.Window.profileTailEqualsSeries
#print axioms LambertDigits.Profiles.Adaptive.Window.profileTailMeanBound
