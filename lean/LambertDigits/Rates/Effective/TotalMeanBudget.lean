import LambertDigits.Rates.Effective.CoverageMass
import LambertDigits.Rates.Effective.CoverageSmallErrors
import LambertDigits.Rates.Effective.RemainderRate
import LambertDigits.Rates.Effective.TailThreshold
import LambertDigits.Rates.Effective.AtomScale

/-! # The complete explicit mean entropy budget

`thm:rate`. All five finite
conditions, the actual remainder and common tail are assembled at
one literal mass threshold. Every later scale satisfies the same bound.
-/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- One literal mass threshold for the complete numerical source budget. -/
def sourceBudgetMassThreshold (d : MStarDataDiv a) (B : ℕ) (K κ : ℝ) : ℝ :=
  max (coverageMassThreshold d B K κ)
    (max (remainderMassThreshold d B) (tailMassThreshold d B))

/-- The complete explicit coefficient of the mean digit entropy budget. -/
def explicitMeanBudgetConstant (a B : ℕ) (K κ : ℝ) : ℝ :=
  logb 2 B * (explicitCoverageConstant a B K κ +
    explicitRemainderConstant / logb 2 B + log 2 / log B + 9) + (logb 2 3 + 3)

/-- Positivity of the literal mean entropy coefficient. -/
theorem explicitMeanBudgetConstant_pos (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) : 0 < explicitMeanBudgetConstant a B K κ := by
  have hb := digit_entropy_pos hB
  have hB0 : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog3 : 0 < logb 2 (3 : ℝ) := logb_pos (by norm_num) (by norm_num)
  have hC := explicitCoverageConstant_pos d hB hK hκ
  have hR := explicitRemainderConstant_pos
  unfold explicitMeanBudgetConstant
  positivity

/-- The actual complete-count error at every scale above the arithmetic threshold. -/
theorem optimizedData_meanTV_le_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (K κ : ℝ) (Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    (optimizedData d B K κ).meanTV Y ≤ 4 / lambda d Y^4 := by
  change (∑ s ∈ range (Q d Y),
    countableTV (apLaw ((optimizedData d B K κ).counts Y) (N d Y) (Q d Y) s)
      ((optimizedData d B K κ).reference Y)) / (Q d Y : ℝ) ≤ _
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Q_pos d Y))).mpr
  calc
    _ ≤ ∑ _s ∈ range (Q d Y), (4 / lambda d Y^4 : ℝ) := by
      apply sum_le_sum
      intro s hs
      exact count_model_bound_of_mass d hB Y hmass ⟨s, mem_range.mp hs⟩
    _ = _ := by simp; ring

/-- Every numerical term of the true source budget fits the same explicit rate. -/
theorem entropyBudget_le_budget_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * logRatio a B)) * K)
    (Y : ℕ) (hmass : sourceBudgetMassThreshold d B K κ ≤ lambda d Y) :
    entropyBudget (optimizedData d B K κ) B Y ≤
      explicitMeanBudgetConstant a B K κ * budgetWeight (nu d Y) := by
  have hcoverage : coverageMassThreshold d B K κ ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hrest : remainderMassThreshold d B ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have htail : tailMassThreshold d B ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have harith : arithmeticMassThreshold d B ≤ lambda d Y := (le_max_left _ _).trans hcoverage
  have hc := optimizedData_coverage_rate_of_mass d hB hK hκ hlarge Y hcoverage
  have hr := selectedData_remainder_rate_of_mass d hB
    (atomTheta d κ (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
    (logRatio a B) (vbar d) (L0 d K) (atomK d K κ) (reserveThreshold d (logRatio a B)) Y hrest
  have hm := optimizedData_meanTV_le_of_mass d hB K κ Y harith
  have ht := tailEvent_probability_of_mass d hB Y htail
  have hs := arithmetic_small_errors_le_budget_of_mass d B Y harith
  have hB0 : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hb := digit_entropy_pos hB
  have hlog3 : 0 < logb 2 (3 : ℝ) := logb_pos (by norm_num) (by norm_num)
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
    (Q d Y : ℝ) / (N d Y : ℝ) + 2 * (D d Y : ℝ) / (N d Y : ℝ)) +
    (logb 2 3 + 3) / (ell d Y : ℝ) ≤ _
  change (optimizedData d B K κ).remainderCost B Y ≤
    (explicitRemainderConstant / logb 2 B) * budgetWeight (nu d Y) at hr
  have hsumb : (optimizedData d B K κ).coverageDeficit B Y +
      (optimizedData d B K κ).remainderCost B Y + log 2 / (optimizedData d B K κ).capacity B Y +
      (optimizedData d B K κ).meanTV Y +
      averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) +
      (Q d Y : ℝ) / (N d Y : ℝ) + 2 * (D d Y : ℝ) / (N d Y : ℝ) ≤
    (explicitCoverageConstant a B K κ + explicitRemainderConstant / logb 2 B +
      log 2 / log B + 9) * budgetWeight (nu d Y) := by linarith
  have hmain := mul_le_mul_of_nonneg_left hsumb hb.le
  have hflag' : (logb 2 3 + 3) / (ell d Y : ℝ) ≤
      (logb 2 3 + 3) * budgetWeight (nu d Y) := by simpa only [mul_one_div] using hflag
  unfold explicitMeanBudgetConstant
  nlinarith

/-- The actual infinite signed series has the finite entropy bound as
soon as its original coefficient identity and finite local atoms hold. -/
theorem mean_entropy_le_budget_at {d : MStarDataDiv a} (C : ModelData d)
    {B : ℕ} (hB : 2 ≤ B) (h : HasOptimizedParameters C B) (Y : ℕ)
    (hcoeff : coefficientIdentityAt C Y)
    (hatom : ∀ s ∈ range (C.Q Y), ∀ w : C.Remainder Y s,
      ∀ word : JointWordAlphabet B (C.L Y) (C.D Y), ∀ e : C.PivotRecord Y,
        weightedEventMass (C.reference Y)
          {x | C.code (by omega : 0 < B) Y s w x = word ∧ C.pivotCounts Y s w x = e} ≤
            weightedEventMass (C.reference Y) {x | C.pivotCounts Y s w x = e} * exp (-C.score Y e))
    (htail : ∀ s ∈ range (C.Q Y), ∀ n ∈ apClass (C.scale Y) (C.Q Y) s,
      ¬C.tailEvent Y s n → ∀ r : C.Dilation Y,
        |signedSeriesFarTail d.coeff B (ceilIndex r n) (C.J Y)| < 1 / (B : ℝ)^C.L Y)
    (hN : 2 * Q d Y ≤ N d Y) (hell : 0 < ell d Y) (hY : 2 ≤ Y) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
      B (C.L Y) (C.D Y) Y ≤ entropyBudget C B Y := by
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hell' : 0 < C.L Y := by simpa only [h.L_eq] using hell
  have hN' : 2 * C.Q Y ≤ C.scale Y := by simpa only [h.Q_eq, scale_eq_optimized C h] using hN
  have hmodel := C.actual_deficit_le_budget hB hell' hD hQ hN' hcoeff hatom
  have hsum : Summable (fun n : ℕ => (d.coeff n : ℝ) / (B : ℝ)^n) :=
    LambertDigits.Normality.Divergence.summableSignedSeries hB ⟨d, fun _ _ => rfl⟩
  have hreal := meanDyadicLetterDeficit_le_signedTruncation hB hell' hD hY hQ hN'
    d.coeff hsum (C.J Y) (C.tailEvent Y) htail
  have hm := mul_le_mul_of_nonneg_left hmodel (digit_entropy_pos hB).le
  unfold entropyBudget
  change meanDyadicLetterDeficit _ B (C.L Y) (C.D Y) Y ≤ _ at hreal
  dsimp only [ModelData.scale] at *
  linarith

/-- `thm:rate`: one explicit mass threshold for every Q1--Q5 test,
the common tail, and the complete finite mean digit entropy estimate.
-/
def totalMeanMassThreshold (d : MStarDataDiv a) (B : ℕ) (K κ c0 : ℝ) : ℝ :=
  max (sourceBudgetMassThreshold d B K κ) (atomMassThreshold d B K κ c0)

/-- `thm:rate`: the genuine mean digit entropy deficit of the
infinite series has its explicit rate at every larger active mass.
-/
theorem optimizedData_mean_entropy_rate_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {K κ c0 : ℝ} (hK : 1 ≤ K) (hκ : 2 ≤ κ) (hc0 : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → c0 * (q : ℝ)^(-κ) ≤ |logRatio a B - (p : ℝ)/q|)
    (hlarge : 6 ≤ (centralPoissonConstant / (4 * logRatio a B)) * K)
    (Y : ℕ) (hmass : totalMeanMassThreshold d B K κ c0 ≤ lambda d Y) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
      B (ell d Y) (D d Y) Y ≤ explicitMeanBudgetConstant a B K κ * budgetWeight (nu d Y) := by
  have hbudget : sourceBudgetMassThreshold d B K κ ≤ lambda d Y := (le_max_left _ _).trans hmass
  have hatom : atomMassThreshold d B K κ c0 ≤ lambda d Y := (le_max_right _ _).trans hmass
  have harith := atom_arithmetic_threshold d B K κ c0 Y hatom
  have hC := optimizedData_coefficient_identity_of_mass d B K κ Y harith
  have hA := optimizedData_local_atom_of_mass d hB hK hκ hc0 htype Y hatom
  have hY := (lambda_large_scale d Y (mass_ge_4096 d B Y harith)).1
  have hell := word_length_ge_two d Y
  have hmean := mean_entropy_le_budget_at (optimizedData d B K κ) hB
    (optimizedData_parameters d B K κ) Y hC (fun s _ w word e => hA s w word e)
    (fun s hs n hn hgood r => tailEvent_good d B Y n hgood r)
    (two_modulus_le_sample d B Y harith) (by omega) (by omega)
  exact hmean.trans (entropyBudget_le_budget_of_mass d hB (by linarith) (by linarith)
    hlarge Y hbudget)

/-- The canonical explicit mean coefficient uses the literal bottom-band multiplier. -/
def rateMeanBudgetConstant (a B : ℕ) (κ : ℝ) : ℝ :=
  explicitMeanBudgetConstant a B (rateBottomConstant a B) κ

/-- The canonical explicit mass threshold, using only the supplied local data
and finite-type constants. -/
def rateMeanMassThreshold (d : MStarDataDiv a) (B : ℕ) (κ c0 : ℝ) : ℝ :=
  totalMeanMassThreshold d B (rateBottomConstant a B) κ c0

/-- `thm:rate`: closed quantitative mean entropy with no auxiliary
bottom-band parameter and no unproved finite-scale hypothesis.
-/
theorem mean_entropy_rate_of_mass (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) {κ c0 : ℝ} (hκ : 2 ≤ κ) (hc0 : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → c0 * (q : ℝ)^(-κ) ≤ |logRatio a B - (p : ℝ)/q|)
    (Y : ℕ) (hmass : rateMeanMassThreshold d B κ c0 ≤ lambda d Y) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
      B (ell d Y) (D d Y) Y ≤ rateMeanBudgetConstant a B κ * budgetWeight (nu d Y) :=
  optimizedData_mean_entropy_rate_of_mass d hB (le_max_left _ _) hκ hc0 htype
    (rateBottomConstant_large d hB) Y hmass

#print axioms explicitMeanBudgetConstant_pos
#print axioms optimizedData_meanTV_le_of_mass
#print axioms entropyBudget_le_budget_of_mass
#print axioms mean_entropy_le_budget_at
#print axioms optimizedData_mean_entropy_rate_of_mass
#print axioms mean_entropy_rate_of_mass
end LambertDigits.Rates.Effective
