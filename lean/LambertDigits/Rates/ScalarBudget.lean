import LambertDigits.Rates.ArithmeticEntropy
import LambertDigits.Rates.BasicRates
import LambertDigits.Rates.GainQuantitative
import LambertDigits.Rates.CoverageRate
import LambertDigits.Rates.AtomClosure

/-! # Assembly of the actual optimized scalar entropy budget -/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

/-- The selected datum, with the exact geometric atom constant. -/
def optimizedData (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ) (K κ : ℝ) : ModelData d :=
  selectedData d B
    (atomTheta d κ (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
    (logRatio a B) (vbar d) (L0 d K) (atomK d K κ) (reserveThreshold d (logRatio a B))

theorem optimizedData_parameters (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (B : ℕ) (K κ : ℝ) : HasOptimizedParameters (optimizedData d B K κ) B :=
  selectedData_parameters _ _ _ _ _ _ _ _

theorem optimizedData_meanTV_le_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (K κ : ℝ) :
    ∀ᶠ Y in atTop, (optimizedData d B K κ).meanTV Y ≤ 4 / lambda d Y ^ 4 := by
  filter_upwards [selectedData_model_bound d hB
    (atomTheta d κ (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
    (logRatio a B) (vbar d) (L0 d K) (atomK d K κ) (reserveThreshold d (logRatio a B))] with Y hb
  change (∑ s ∈ range (Q d Y),
    countableTV (apLaw ((optimizedData d B K κ).counts Y) (N d Y) (Q d Y) s)
      ((optimizedData d B K κ).reference Y)) / (Q d Y : ℝ) ≤ _
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Q_pos d Y))).2
  calc
    _ ≤ ∑ _s ∈ range (Q d Y), (4 / lambda d Y ^ 4 : ℝ) := by
      apply sum_le_sum
      intro s hs
      exact hb ⟨s, mem_range.mp hs⟩
    _ = _ := by simp; ring

theorem optimizedData_flag_le_inverse_ell (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (K κ : ℝ) (Y : ℕ) :
    log 2 / (optimizedData d B K κ).capacity B Y ≤
      (log 2 / log B) * (1 / (ell d Y : ℝ)) := by
  have hB0 : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have he : 0 < (ell d Y : ℝ) := (d.activeScale_pos (Y : ℝ)).trans_le (lambda_le_ell d Y)
  have hc : (1 : ℝ) ≤ ((Ioc (D d Y / 2) (D d Y)).card : ℝ) := by
    have hd := D_pos d Y
    have hcard : 1 ≤ (Ioc (D d Y / 2) (D d Y)).card := by rw [Nat.card_Ioc]; omega
    exact_mod_cast hcard
  change log 2 / (((Ioc (D d Y / 2) (D d Y)).card : ℝ) * ell d Y * log B) ≤ _
  calc
    _ ≤ log 2 / ((ell d Y : ℝ) * log B) :=
      div_le_div_of_nonneg_left (log_pos one_lt_two).le (mul_pos he hB0) (by
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_pos he hB0).le)
    _ = _ := by ring

/-- All remaining actual finite terms fit the same scalar budget once
coverage and remainder entropy have their proved bounds. -/
theorem entropyBudget_le_budget_of_bounds (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (K κ : ℝ) {Cc Cr : ℝ} (hCc : 0 ≤ Cc) (hCr : 0 ≤ Cr)
    (hcover : ∀ᶠ Y in atTop, (optimizedData d B K κ).coverageDeficit B Y ≤ Cc * budgetWeight (nu d Y))
    (hrest : ∀ᶠ Y in atTop, (optimizedData d B K κ).remainderCost B Y ≤ Cr * budgetWeight (nu d Y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop,
      entropyBudget (optimizedData d B K κ) B Y ≤ C * budgetWeight (nu d Y) := by
  let C := logb 2 B * (Cc + Cr + log 2 / log B + 9) + (logb 2 3 + 3)
  have hB0 : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hb := digit_entropy_pos hB
  have hlog3 : 0 < logb 2 (3 : ℝ) := logb_pos (by norm_num) (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hcover,hrest,optimizedData_meanTV_le_eventually d hB K κ,
    tailEvent_probability_le_inv_nu d hB, arithmetic_small_errors_le_budget d]
      with Y hc hr hm ht hs
  have hm' := hm.trans hs.1
  have ht' := ht.trans hs.2.1
  have hf := (optimizedData_flag_le_inverse_ell d hB K κ Y).trans
    (mul_le_mul_of_nonneg_left hs.2.2.1 (by positivity : 0 ≤ log 2 / log B))
  have hbnd : (Q d Y : ℝ) / (N d Y : ℝ) + 2 * (D d Y : ℝ) / (N d Y : ℝ) ≤
      4 * budgetWeight (nu d Y) := by
    have hq : 0 ≤ (Q d Y : ℝ) / (N d Y : ℝ) := by positivity
    have hh := hs.2.2.2.1
    rw [add_div] at hh
    rw [mul_div_assoc]
    linarith
  have hflag := mul_le_mul_of_nonneg_left hs.2.2.1
    (by positivity : 0 ≤ logb 2 (3 : ℝ) + 3)
  unfold entropyBudget
  change logb 2 B * ((optimizedData d B K κ).coverageDeficit B Y +
    (optimizedData d B K κ).remainderCost B Y + log 2 / (optimizedData d B K κ).capacity B Y +
    (optimizedData d B K κ).meanTV Y +
    averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) +
    (Q d Y : ℝ)/(N d Y : ℝ) + 2*(D d Y : ℝ)/(N d Y : ℝ)) +
    (logb 2 3+3)/(ell d Y : ℝ) ≤ _
  have hsumb : (optimizedData d B K κ).coverageDeficit B Y +
    (optimizedData d B K κ).remainderCost B Y + log 2 / (optimizedData d B K κ).capacity B Y +
    (optimizedData d B K κ).meanTV Y +
    averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) +
    (Q d Y : ℝ)/(N d Y : ℝ) + 2*(D d Y : ℝ)/(N d Y : ℝ) ≤
      (Cc + Cr + log 2 / log B + 9) * budgetWeight (nu d Y) := by linarith
  have hmain := mul_le_mul_of_nonneg_left hsumb hb.le
  have hflag' : (logb 2 3+3)/(ell d Y : ℝ) ≤
      (logb 2 3+3)*budgetWeight (nu d Y) := by simpa only [mul_one_div] using hflag
  dsimp only [C]
  nlinarith

#print axioms optimizedData_meanTV_le_eventually
#print axioms entropyBudget_le_budget_of_bounds
end LambertDigits.Rates.Arithmetic
