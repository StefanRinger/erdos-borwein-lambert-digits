import LambertDigits.Divisors.ProgressionTail
import LambertDigits.Divisors.ProgressionApproximation
import LambertDigits.Divisors.ProgressionWeighted

/-! # Whole divisor-tail moments along arithmetic progressions

`prop:badic` and the right-return argument: first remove the upper
divisor cutoff at fixed progression modulus, then sum the forward
geometric weights. The final upper bound has no modulus factor.
-/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors
set_option backward.isDefEq.respectTransparency false

/-- A shifted positive progression has a genuine whole-tail moment
mean bounded by its shift times the original uniform tail control. -/
theorem progression_tail_mean_tendsto {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    (k : ℕ) {Q i : ℕ} (hQ : 0 < Q) (hi : 0 < i) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ (i : ℝ)*t k ∧
      Tendsto (fun T : ℕ =>
        (∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+i))^α)/(T : ℝ))
        atTop (𝓝 L) := by
  obtain ⟨L,hL,hLb,herr⟩ := tendsto_le_of_uniform_approximations
    (fun T : ℕ =>
      (∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+i))^α)/(T : ℝ))
    (fun H T : ℕ =>
      (∑ n ∈ range T, progressionFiniteMoment c α k H Q i (n+1))/(T : ℝ))
    (fun H => progressionFiniteMean c α k H Q i)
    (fun H => ((Q : ℝ)+i)*t H) k
    (by simpa only [mul_zero] using ht.const_mul ((Q : ℝ)+i))
    (fun H hH => progression_finite_mean_tendsto c hα.le k H hQ i)
    (fun H hH T => progression_cutoff_mean_error hα.le hα1 hmean hH hQ i T)
    ((i : ℝ)*t k)
    (fun H hH => progressionFiniteMean_le c α k H hQ hi hα.le hmean)
  refine ⟨L,?_,hLb,hL⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  exact Eventually.of_forall (fun T => div_nonneg
    (sum_nonneg (fun n hn => Real.rpow_nonneg (positiveDivisorTail_nonneg c k _) α))
    (Nat.cast_nonneg T))

/-- The complete forward-tail moment has a limiting progression mean
bounded by a constant depending only on the base and moment exponent. -/
theorem forwardTailMoment_progression_tendsto {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    (k : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ V : ℝ, 0 ≤ V ∧ V ≤ forwardMomentConstant B α*t k ∧
      Tendsto (fun T : ℕ =>
        (∑ n ∈ range T, forwardTailMoment B c α k (Q*(n+1)))/(T : ℝ))
        atTop (𝓝 V) := by
  choose L hL0 hLb hlim using
    (fun i : ℕ => progression_tail_mean_tendsto hα hα1 ht hmean k hQ
      (Nat.succ_pos i))
  apply forwardTailMoment_mean_tendsto_of_components hB hα hmean k Q L hL0 hLb hlim
  intro T i
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc]
    using progression_tail_prefix_le hmean hQ (i+1) k T

/-- The same mean statement in positive-prefix notation. -/
theorem forwardTailMoment_progression_Icc_tendsto {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    (k : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ V : ℝ, 0 ≤ V ∧ V ≤ forwardMomentConstant B α*t k ∧
      Tendsto (fun T : ℕ =>
        (∑ n ∈ Icc 1 T, forwardTailMoment B c α k (Q*n))/(T : ℝ))
        atTop (𝓝 V) := by
  simpa only [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one] using
    forwardTailMoment_progression_tendsto hB hα hα1 ht hmean k hQ

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.progression_tail_mean_tendsto
#print axioms LambertDigits.Divisors.forwardTailMoment_progression_tendsto
#print axioms LambertDigits.Divisors.forwardTailMoment_progression_Icc_tendsto
