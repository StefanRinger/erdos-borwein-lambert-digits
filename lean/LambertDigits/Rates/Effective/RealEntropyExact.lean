import LambertDigits.Rates.RealEntropyRate
import LambertDigits.Rates.Effective.EntropyEndpointsExact

/-! # The exact entropy rate at every real scale

`thm:rate`, `eq:rate-deficit`.
Active mass and the entire short-word range are invariant under flooring.
-/
namespace LambertDigits.Rates.Effective.Arithmetic
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Averages LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

/-- The entropy endpoint at natural scales extends to every real scale
with the same active mass and a fixed additive coefficient. -/
theorem real_entropy_rate_of_nat_entropy_rate_exact (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (seq : ℕ→ℕ) {B : ℕ} (hB : 2≤B) (hseq : ∀ n,seq n<B) {C : ℝ}
    (hnat : ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r → 2*r≤ell d Y →
      entropyDeficit seq B r Y ≤ C*entropyRate (nu d Y)) :
    ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0<r → 2*r≤optimizedWordLength d Y →
      entropyDeficit seq B r Y ≤
        (C+2/(log 2*logb 2 (B:ℝ))+1)*entropyRate (activeNu d Y) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ)≤budgetWeight (nu d n) := by
    filter_upwards [wordBoundary_le_budget_eventually d,d.wordLengthNat_tendsto.eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℕ)] with n hb hell hn
    have hl : (1:ℝ)≤ell d n := by exact_mod_cast hell
    exact (div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)).trans hb
  filter_upwards [tendsto_nat_floor_atTop.eventually hnat,
    tendsto_nat_floor_atTop.eventually hsmall,eventually_ge_atTop (2:ℝ),
    (activeNu_tendsto d).eventually_ge_atTop 1,
    (budgetWeight_tendsto_zero.comp (activeNu_tendsto d)).eventually_le_const
      (by norm_num : (0:ℝ)<1)] with Y hnat hsmall hY hnu hW1
  change 1/(⌊Y⌋₊:ℝ)≤budgetWeight (activeNu d (⌊Y⌋₊:ℝ)) at hsmall
  rw [activeNu_natFloor] at hsmall
  change budgetWeight (activeNu d Y)≤1 at hW1
  have hW0 := budgetWeight_nonneg hnu
  have hr : 1/(⌊Y⌋₊:ℝ)≤entropyRate (activeNu d Y) := by
    apply hsmall.trans
    rw [entropyRate_eq_budget_root hnu]
    exact self_le_rpow_of_le_one hW0 hW1 (by norm_num)
  have hs : sqrt (1/(⌊Y⌋₊:ℝ))≤entropyRate (activeNu d Y) := by
    rw [entropyRate_eq_sqrt hnu]
    exact sqrt_le_sqrt hsmall
  have hc : 0≤2/(log 2*logb 2 (B:ℝ)) := by
    have hh := digit_entropy_pos hB
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    positivity
  intro r hrr hfit
  have hfitNat : 2*r≤ell d ⌊Y⌋₊ := by rw [ell_natFloor]; exact hfit
  have hn := hnat r hrr hfitNat
  change entropyDeficit seq B r (⌊Y⌋₊:ℝ)≤C*entropyRate (activeNu d (⌊Y⌋₊:ℝ)) at hn
  rw [activeNu_natFloor] at hn
  have he := entropyDeficit_natFloor_le seq hB hseq hrr hY
  have hm := mul_le_mul_of_nonneg_left hs hc
  nlinarith

/-- `thm:rate`, `eq:rate-deficit`, optimized, at every real scale with all arithmetic inputs discharged.
-/
theorem real_digit_entropy_rate_exact (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2≤B) (hind : MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0<r → 2*r≤optimizedWordLength d Y →
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries d.coeff B)) B r Y ≤
        C*entropyRate (activeNu d Y) := by
  obtain ⟨C,hC,hnat⟩ := nat_digit_entropy_rate_exact d hB hind
  have hh := digit_entropy_pos hB
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C+2/(log 2*logb 2 (B:ℝ))+1,by positivity,?_⟩
  exact real_entropy_rate_of_nat_entropy_rate_exact d _ hB
    (fun n=>LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt (by omega : 0<B) _ n) hnat

#print axioms real_digit_entropy_rate_exact
end
end LambertDigits.Rates.Effective.Arithmetic
