import LambertDigits.Profiles.Adaptive.WindowTailGrowth
import LambertDigits.Profiles.Adaptive.WindowSource
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Defs

/-! # The actual shifted coefficient mean on the common-window source -/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive.Window

/-- Paper: lem:window (Lemma F.31), the expectation on the literal uniform P_Y.
-/
def sourceAverage (Y : ℝ) (F : ℕ → ℝ) : ℝ :=
  (∑ m ∈ source Y, F m) / ((source Y).card : ℝ)

/-- Paper: lem:window (Lemma F.31), reuse of the exact dyadic cardinal bound.
-/
theorem sourceCardLowerBound {Y : ℝ} (hY : 1 ≤ Y) :
    Y - 1 ≤ ((source Y).card : ℝ) :=
  LambertDigits.Averages.dyadicSet_card_ge hY

/-- Paper: lem:window (Lemma F.31), every source index is positive.
-/
theorem sourceIndexPositive {Y : ℝ} {m : ℕ} (hm : m ∈ source Y) : 1 ≤ m :=
  LambertDigits.Averages.one_le_of_mem_dyadicSet hm

/-- Paper: lem:window (Lemma F.31), every source index is at most 2Y.
-/
theorem sourceIndexUpperBound {Y : ℝ} (hY : 0 ≤ Y) {m : ℕ}
    (hm : m ∈ source Y) : (m : ℝ) ≤ 2 * Y :=
  LambertDigits.Averages.dyadicSet_le hY hm

/-- Paper: lem:window (Lemma F.31), exact finite-source normalization.
-/
theorem sourceWeightsSum {Y : ℝ} (hY : 2 ≤ Y) :
    (∑ _m ∈ source Y, 1 / ((source Y).card : ℝ)) = 1 := by
  have hc : (0 : ℝ) < (source Y).card := by
    have h := sourceCardLowerBound (show 1 ≤ Y by linarith)
    linarith
  simp only [sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']

/-- Paper: lem:window (Lemma F.31), exact average as a weighted sum.
-/
theorem sourceAverageEqWeighted (Y : ℝ) (F : ℕ → ℝ) :
    sourceAverage Y F =
      ∑ m ∈ source Y, (1 / ((source Y).card : ℝ)) * F m := by
  unfold sourceAverage
  rw [sum_div]
  apply sum_congr rfl
  intro m _
  ring

/-- Paper: lem:window (Lemma F.31(d)), the complete shifted exponential mean.
The shift may vary with Y all the way up to floor(2Y).
-/
theorem shiftedFactorCountMeanBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {Y : ℝ} (hY : 2 ≤ Y) (j : ℕ) (hj : j ≤ ⌊2 * Y⌋₊) :
    sourceAverage Y (fun m => (2 : ℝ) ^ f (m + j)) ≤
      10 * factorCountMeanConstant * (log (10 * Y)) ^ 2 := by
  let X : ℕ := ⌊5 * Y⌋₊
  have hY0 : 0 < Y := by linarith
  have hhalf : Y / 2 ≤ ((source Y).card : ℝ) := by
    have h := sourceCardLowerBound (show 1 ≤ Y by linarith)
    linarith
  have hc : (0 : ℝ) < (source Y).card := lt_of_lt_of_le (by positivity) hhalf
  have hX1 : 1 ≤ X := Nat.le_floor (by norm_num only [Nat.cast_one]; linarith)
  have hXup : (X : ℝ) ≤ 5 * Y := Nat.floor_le (by positivity)
  have hjr : (j : ℝ) ≤ 2 * Y :=
    (by exact_mod_cast hj : (j : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hinj : ∀ a ∈ source Y, ∀ b ∈ source Y, a + j = b + j → a = b := by
    intro a _ b _ hab
    omega
  have hsub : (source Y).image (fun m => m + j) ⊆ Ioc 0 X := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    refine mem_Ioc.mpr ⟨by have := sourceIndexPositive hm; omega, ?_⟩
    apply Nat.le_floor
    have hmup := sourceIndexUpperBound hY0.le hm
    push_cast
    linarith
  have hsum : (∑ m ∈ source Y, (2 : ℝ) ^ f (m + j)) ≤
      factorCountMeanConstant * X * (log (2 * (X : ℝ))) ^ 2 := by
    calc
      _ = ∑ n ∈ (source Y).image (fun m => m + j), (2 : ℝ) ^ f n :=
        (sum_image hinj).symm
      _ ≤ ∑ n ∈ Ioc 0 X, (2 : ℝ) ^ f n :=
        sum_le_sum_of_subset_of_nonneg hsub (by intro n _ _; positivity)
      _ ≤ _ := hf.prefixExponentialMomentBound X hX1
  have hlog0 : 0 ≤ log (2 * (X : ℝ)) := log_nonneg (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    linarith)
  have hlog : log (2 * (X : ℝ)) ≤ log (10 * Y) :=
    log_le_log (by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      linarith) (by linarith)
  have hlogsq := pow_le_pow_left₀ hlog0 hlog 2
  have hratio : (X : ℝ) / ((source Y).card : ℝ) ≤ 10 :=
    (div_le_iff₀ hc).mpr (by linarith)
  have hC := factorCountMeanConstantPos.le
  calc
    _ ≤ (factorCountMeanConstant * X * (log (2 * (X : ℝ))) ^ 2) /
        ((source Y).card : ℝ) := div_le_div_of_nonneg_right hsum hc.le
    _ = (factorCountMeanConstant * ((X : ℝ) / ((source Y).card : ℝ))) *
        (log (2 * (X : ℝ))) ^ 2 := by ring
    _ ≤ (factorCountMeanConstant * 10) * (log (10 * Y)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio hC) hlogsq (sq_nonneg _)
        (by positivity)
    _ = _ := by ring

/-- Paper: lem:window (Lemma F.31(d)), the actual shifted profile coefficient mean.
-/
theorem shiftedProfileMeanBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {Y : ℝ} (hY : 2 ≤ Y) (j : ℕ) (hj : j ≤ ⌊2 * Y⌋₊) :
    sourceAverage Y (fun m => |(ψ (f (m + j)) : ℝ)|) ≤
      (10 * C * factorCountMeanConstant) * (log (10 * Y)) ^ 2 := by
  calc
    _ ≤ sourceAverage Y (fun m => C * (2 : ℝ) ^ f (m + j)) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun m _ => hψ (f (m + j)))
    _ = C * sourceAverage Y (fun m => (2 : ℝ) ^ f (m + j)) := by
      unfold sourceAverage
      rw [← mul_sum]
      ring
    _ ≤ C * (10 * factorCountMeanConstant * (log (10 * Y)) ^ 2) :=
      mul_le_mul_of_nonneg_left (shiftedFactorCountMeanBound hf hY j hj) hC
    _ = _ := by ring

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.sourceCardLowerBound
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceIndexPositive
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceIndexUpperBound
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceWeightsSum
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceAverageEqWeighted
#print axioms LambertDigits.Profiles.Adaptive.Window.shiftedFactorCountMeanBound
#print axioms LambertDigits.Profiles.Adaptive.Window.shiftedProfileMeanBound
