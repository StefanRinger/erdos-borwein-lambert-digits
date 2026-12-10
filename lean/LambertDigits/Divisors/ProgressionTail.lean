import LambertDigits.Divisors.ProgressionFinite
import LambertDigits.Divisors.ProgressionPeriodic

/-! # Uniform approximation of divisor moments on a progression

`prop:badic`: the finite conditional means have a bound independent
of the progression modulus. A separate prefix estimate removes the
upper divisor cutoff, while keeping the whole tail inside its power.
-/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors
set_option backward.isDefEq.respectTransparency false

/-- Positive affine samples are an injective subset of a full prefix. -/
theorem sum_affine_range_le_prefix (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {Q : ℕ} (hQ : 0 < Q) (i T : ℕ) :
    (∑ n ∈ range T, f (Q*(n+1)+i)) ≤ ∑ n ∈ Icc 1 (Q*T+i), f n := by
  apply sum_le_sum_of_injOn (fun n => Q*(n+1)+i)
  · intro a ha b hb hab
    have he : a+1=b+1 := Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel hab)
    omega
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    have hnT : n+1 ≤ T := by have := mem_range.mp hn; omega
    have hp : 0 < Q*(n+1) := Nat.mul_pos hQ (by omega)
    exact mem_Icc.mpr ⟨by omega,
      Nat.add_le_add_right (Nat.mul_le_mul_left Q hnT) i⟩
  · intro n hn
    exact le_rfl
  · intro n hn _
    exact hf n

/-- All positive progression prefixes have a uniform moment bound.
Its modulus dependence disappears only after the finite-period limit. -/
theorem progression_tail_prefix_le {c : ℕ → ℤ} {α : ℝ} {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    {Q : ℕ} (hQ : 0 < Q) (i R T : ℕ) :
    (∑ n ∈ range T, (positiveDivisorTail c R (Q*(n+1)+i))^α) / (T : ℝ)
      ≤ ((Q : ℝ)+i)*t R := by
  have ht := moment_control_nonneg hmean R
  by_cases hT : T=0
  · subst T
    simp only [range_zero, sum_empty, Nat.cast_zero, div_zero]
    positivity
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hT)
    have hTpos : (0 : ℝ) < T := by linarith
    apply (div_le_iff₀ hTpos).mpr
    calc
      _ ≤ ∑ n ∈ Icc 1 (Q*T+i), (positiveDivisorTail c R n)^α :=
        sum_affine_range_le_prefix _
          (fun n => Real.rpow_nonneg (positiveDivisorTail_nonneg c R n) α) hQ i T
      _ ≤ t R*((Q*T+i : ℕ) : ℝ) := hmean R (Q*T+i)
      _ ≤ ((Q : ℝ)+i)*t R*(T : ℝ) := by
        push_cast
        nlinarith [mul_nonneg ht (Nat.cast_nonneg i),
          mul_le_mul_of_nonneg_left hT1 (mul_nonneg ht (Nat.cast_nonneg i))]

/-- Uniform mean error of the finite upper cutoff. -/
theorem progression_cutoff_mean_error {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      (positiveDivisorTail c R n)^α) ≤ t R*(N : ℝ))
    {k H Q : ℕ} (hkH : k ≤ H) (hQ : 0 < Q) (i T : ℕ) :
    |(∑ n ∈ range T, (positiveDivisorTail c k (Q*(n+1)+i))^α)/(T : ℝ) -
      (∑ n ∈ range T, progressionFiniteMoment c α k H Q i (n+1))/(T : ℝ)|
      ≤ ((Q : ℝ)+i)*t H := by
  rw [← sub_div, ← sum_sub_distrib, abs_div]
  simp only [abs_of_nonneg (show (0 : ℝ) ≤ T from Nat.cast_nonneg T)]
  apply le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg T))
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun n hn =>
    progressionFiniteMoment_error c hα hα1 hkH hQ i (n+1)
      (by have hp : 0 < Q*(n+1) := Nat.mul_pos hQ (by omega); omega))) (Nat.cast_nonneg T))
  exact progression_tail_prefix_le hmean hQ i H T

/-- A fixed finite divisor tail is uniformly bounded. -/
theorem progressionFiniteMoment_bound (c : ℕ → ℤ) {α : ℝ} (hα : 0 ≤ α)
    (k H Q i n : ℕ) :
    progressionFiniteMoment c α k H Q i n ≤
      (∑ a ∈ Ioc k H, |(c a : ℝ)|)^α := by
  apply Real.rpow_le_rpow (residueTail_nonneg _ _ _ _ _) _ hα
  unfold residueTail
  apply sum_le_sum
  intro a ha
  split_ifs <;> simp only [le_refl, abs_nonneg]

/-- Each finite upper divisor cutoff has its literal period mean as
the limit of the actual positive progression prefixes. -/
theorem progression_finite_mean_tendsto (c : ℕ → ℤ) {α : ℝ} (hα : 0 ≤ α)
    (k H : ℕ) {Q : ℕ} (hQ : 0 < Q) (i : ℕ) :
    Tendsto (fun T : ℕ =>
      (∑ n ∈ range T, progressionFiniteMoment c α k H Q i (n+1))/(T : ℝ))
      atTop (𝓝 (progressionFiniteMean c α k H Q i)) := by
  apply periodic_cesaro_succ_tendsto (progressionMomentPeriod_pos hQ H)
    (progressionFiniteMoment c α k H Q i)
    (progressionFiniteMoment_periodic c α k H Q i)
    (Real.rpow_nonneg (sum_nonneg (fun a ha => abs_nonneg (c a : ℝ))) α)
    (progressionFiniteMoment_nonneg c α k H Q i)
    (progressionFiniteMoment_bound c hα k H Q i)

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.sum_affine_range_le_prefix
#print axioms LambertDigits.Divisors.progression_tail_prefix_le
#print axioms LambertDigits.Divisors.progression_cutoff_mean_error
#print axioms LambertDigits.Divisors.progressionFiniteMoment_bound
#print axioms LambertDigits.Divisors.progression_finite_mean_tendsto
