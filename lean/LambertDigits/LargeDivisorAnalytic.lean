import LambertDigits.Divisors.DivisorTransfer
import LambertDigits.Divisors.FiniteField
import LambertDigits.Divisors.UniformMoment
import LambertDigits.Divisors.MomentClosure

/-! # Analytic conclusions of the large-divisor moment theorem

The statements below expose the actual Lambert value and the actual
periodically twisted divisor series. The moment condition is available
both through a vanishing uniform control and through the literal
supremum over real positive prefixes. The finite-support implication is
included; the converse field-membership implication is assembled in the
separate arithmetic rigidity theorem.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Divisors
open scoped BigOperators

namespace LambertDigits

/-- `thm:pisot-large-divisors`: absolute convergence, mean periodic
approximation, nonnormality, invariance of normality under addition, and
the finite-support field implication under the whole-tail moment.
-/
theorem large_divisor_analytic {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) :
    Summable (fun a : ℕ+ => |(c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)|) ∧
      MeanPeriodicApproximation
        (torusPowerOrbit β (lambertValue β c) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (lambertValue β c) ∧
      (∀ x : ℝ, IsBetaNormal β (x + lambertValue β c) ↔ IsBetaNormal β x) ∧
      ((Function.support c).Finite →
        lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) := by
  obtain ⟨C, hC, e, hbound⟩ := coefficient_polynomial_bound hα hc
  obtain ⟨hperiodic, hnon, hadd⟩ := lambertValue_moment_transfer hβ hα hα1 hc
  exact ⟨summable_abs_lambertValue_terms hβ.1 hbound,
    hperiodic, hnon, hadd, lambertValue_mem_of_finite_support β⟩

/-- `thm:pisot-large-divisors`: the analytic conclusions with
exactly the printed real-prefix supremum moment condition.
-/
theorem large_divisor_analytic_uniform {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α) :
    Summable (fun a : ℕ+ => |(c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)|) ∧
      MeanPeriodicApproximation
        (torusPowerOrbit β (lambertValue β c) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (lambertValue β c) ∧
      (∀ x : ℝ, IsBetaNormal β (x + lambertValue β c) ↔ IsBetaNormal β x) ∧
      ((Function.support c).Finite →
        lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  large_divisor_analytic hβ hα hα1 ((hasUniformTailMoment_iff c α).mp hc)

/-- `thm:pisot-large-divisors`: every periodic integer twist
has all the analytic conclusions. No unit nonvanishing or support
coprimality is required for these directions.
-/
theorem large_divisor_twisted_analytic {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ)) :
    Summable (fun n : ℕ =>
      |((χ (n+1 : ℕ) * fullDivisorSum c (n+1) : ℤ) : ℝ) / β ^ (n+1)|) ∧
      MeanPeriodicApproximation (torusPowerOrbit β
        (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ∧
      (∀ x : ℝ,
        IsBetaNormal β (x + betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ↔
          IsBetaNormal β x) ∧
      ((Function.support c).Finite →
        betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
          IntermediateField.adjoin ℚ ({β} : Set ℝ)) := by
  obtain ⟨J, hJ, hboundχ⟩ :=
    LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  obtain ⟨C, hC, e, hboundc⟩ := divisor_polynomial_bound hα hc
  have hbound (n : ℕ) (hn : 0 < n) :
      |((χ (n : ℤ) * fullDivisorSum c n : ℤ) : ℝ)| ≤
        (J*C) * (n : ℝ) ^ e := by
    rw [Int.cast_mul, abs_mul]
    exact (mul_le_mul (hboundχ n) (hboundc n hn) (abs_nonneg _) hJ.le).trans_eq
      (by ring)
  have hs := (LambertDigits.Normality.Divergence.summable_betaSeries_of_polynomial_bound hβ.1 hbound).norm
  obtain ⟨hperiodic, hnon, hadd⟩ := twisted_moment_transfer hβ hα hα1 hc χ d hd hχ
  refine ⟨?_, hperiodic, hnon, hadd, ?_⟩
  · simpa only [Real.norm_eq_abs] using hs
  · intro hfinite
    exact twisted_betaSeries_mem_of_finite_support hβ.1 hfinite χ d hd hχ

/-- `thm:pisot-large-divisors`: the complete twisted analytic
conclusions under the literal supremum moment printed in the paper.
-/
theorem large_divisor_twisted_analytic_uniform {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasUniformTailMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ)) :
    Summable (fun n : ℕ =>
      |((χ (n+1 : ℕ) * fullDivisorSum c (n+1) : ℤ) : ℝ) / β ^ (n+1)|) ∧
      MeanPeriodicApproximation (torusPowerOrbit β
        (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ∧
      (∀ x : ℝ,
        IsBetaNormal β (x + betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ↔
          IsBetaNormal β x) ∧
      ((Function.support c).Finite →
        betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
          IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  large_divisor_twisted_analytic hβ hα hα1
    ((hasUniformTailMoment_iff c α).mp hc) χ d hd hχ

/-- `thm:pisot-large-divisors`: the finite-support field
direction holds without any moment assumption.
-/
alias large_divisor_finite_mem := LambertDigits.Divisors.lambertValue_mem_of_finite_support

/-- `thm:pisot-large-divisors`: the twisted finite-support
field direction also holds without any moment assumption.
-/
alias large_divisor_twisted_finite_mem :=
  LambertDigits.Divisors.twisted_betaSeries_mem_of_finite_support

/-- `thm:pisot-large-divisors` and `cor:thin`: the thin case
is the exponent-one special case of the same analytic theorem.
-/
theorem thin_lambert_analytic {β : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hc : LambertDigits.Applications.Classical.IsThin c) :
    Summable (fun a : ℕ+ => |(c (a : ℕ) : ℝ) / (β ^ (a : ℕ) - 1)|) ∧
      MeanPeriodicApproximation
        (torusPowerOrbit β (lambertValue β c) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (lambertValue β c) ∧
      (∀ x : ℝ, IsBetaNormal β (x + lambertValue β c) ↔ IsBetaNormal β x) ∧
      ((Function.support c).Finite →
        lambertValue β c ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  large_divisor_analytic hβ (by norm_num) le_rfl (hasLargeDivisorMoment_of_isThin hc)

end LambertDigits

#print axioms LambertDigits.large_divisor_analytic
#print axioms LambertDigits.large_divisor_analytic_uniform
#print axioms LambertDigits.large_divisor_twisted_analytic
#print axioms LambertDigits.large_divisor_twisted_analytic_uniform
#print axioms LambertDigits.large_divisor_finite_mem
#print axioms LambertDigits.large_divisor_twisted_finite_mem
#print axioms LambertDigits.thin_lambert_analytic
