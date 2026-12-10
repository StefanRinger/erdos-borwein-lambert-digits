import LambertDigits.Primes.ShortSums.LandauDerivative

/-! # Nonnegative zero sum and a distinguished zero pole -/

noncomputable section
open Complex Metric Set Filter Function
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

theorem zeros_summand_nonneg {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0)
    (hleft : ∀ a ∈ ball 0 r, f a = 0 → a.re ≤ 0) (a : ℂ) :
    0 ≤ (MeromorphicOn.divisor f (ball 0 r) a : ℝ) * zerosContribution r a := by
  by_cases had : MeromorphicOn.divisor f (ball 0 r) a = 0
  · simp [had]
  have hadom := (MeromorphicOn.divisor f (ball 0 r)).supportWithinDomain had
  have hane : a ≠ 0 := (divisor_ne_zero_away_zero hf hr h0 had).symm
  have har : ‖a‖ < r := by simpa only [mem_ball, dist_zero_right] using hadom
  have hapos : 0 ≤ zerosContribution r a :=
    zeros_contribution_nonneg hane har (hleft a hadom (divisor_support_zero hf had))
  have hdpos : 0 ≤ (MeromorphicOn.divisor f (ball 0 r) a : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono ball_subset_closedBall) a
  exact mul_nonneg hdpos hapos

theorem zeros_sum_nonneg {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0)
    (hleft : ∀ a ∈ ball 0 r, f a = 0 → a.re ≤ 0) :
    0 ≤ ∑ a ∈ hf.meromorphicOn.divisor_ball_support_finite.toFinset,
      (MeromorphicOn.divisor f (ball 0 r) a : ℝ) * zerosContribution r a :=
  Finset.sum_nonneg (fun a _ => zeros_summand_nonneg hf hr h0 hleft a)

theorem zeros_sum_ge_pole {f : ℂ → ℂ} {r d : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) (h0 : f 0 ≠ 0)
    (hleft : ∀ a ∈ ball 0 r, f a = 0 → a.re ≤ 0)
    (hd : 0 < d) (hdr : d < r) (hfd : f (-(d : ℂ)) = 0) :
    1 / d - d / r ^ (2 : ℕ) ≤
      ∑ a ∈ hf.meromorphicOn.divisor_ball_support_finite.toFinset,
        (MeromorphicOn.divisor f (ball 0 r) a : ℝ) * zerosContribution r a := by
  have hadom : -(d : ℂ) ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd] using hdr
  have hdiv := divisor_pos_at_zero hf hr h0 hadom hfd
  have hmem : -(d : ℂ) ∈ hf.meromorphicOn.divisor_ball_support_finite.toFinset := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support] using hdiv.ne'
  have hi : (1 : ℤ) ≤ MeromorphicOn.divisor f (ball 0 r) (-(d : ℂ)) := hdiv
  have hw : (1 : ℝ) ≤ (MeromorphicOn.divisor f (ball 0 r) (-(d : ℂ)) : ℝ) := by
    exact_mod_cast hi
  have ha0 : (-(d : ℂ)) ≠ 0 := by simp [hd.ne']
  have haNorm : ‖-(d : ℂ)‖ < r := by simpa only [mem_ball, dist_zero_right] using hadom
  have hcontrib := zeros_contribution_nonneg ha0 haNorm (by simpa using hd.le)
  calc
    1 / d - d / r ^ (2 : ℕ) = zerosContribution r (-(d : ℂ)) :=
      (zeros_contribution_neg_real hr hd).symm
    _ ≤ (MeromorphicOn.divisor f (ball 0 r) (-(d : ℂ)) : ℝ) *
        zerosContribution r (-(d : ℂ)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hcontrib
    _ ≤ _ := Finset.single_le_sum (fun a _ => zeros_summand_nonneg hf hr h0 hleft a) hmem

#print axioms zeros_sum_nonneg
#print axioms zeros_sum_ge_pole

end LambertDigits.Primes.ShortSums
