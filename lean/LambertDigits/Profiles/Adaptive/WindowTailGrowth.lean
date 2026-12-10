import LambertDigits.Profiles.Adaptive.Definitions
import LambertDigits.Profiles.Adaptive.OmegaExcessMoment
import LambertDigits.Normality.Divergence.OmegaMean

/-! # The common arithmetic growth and mean bounds for the window tail

The elementary prime-power comparison uses the omega-tail estimate
without a profile-framework hypothesis.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: lem:window (Lemma F.31(d)), the elementary arithmetic majorant.
-/
theorem twoPowFactorCountLeIndex {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  have hsum : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [hsum, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod₀ (fun p _ => Nat.zero_le _)
      intro p hp
      exact Nat.pow_le_pow_left ((Nat.mem_primeFactors_of_ne_zero hn).mp hp).1.two_le _
    _ = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn

/-- Paper: lem:window (Lemma F.31(d)), common to both factor counters.
-/
theorem IsFactorCount.twoPowLeIndex {f : ℕ → ℕ} (hf : IsFactorCount f)
    {n : ℕ} (hn : n ≠ 0) : (2 : ℝ) ^ f n ≤ (n : ℝ) := by
  have hpow : 2 ^ f n ≤ n := by
    rcases hf with rfl | rfl
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (distinctFactorsLeFactors n)).trans (twoPowFactorCountLeIndex hn)
    · exact twoPowFactorCountLeIndex hn
  exact_mod_cast hpow

/-- Paper: lem:window (Lemma F.31(d)), with the unused zeroth coefficient free.
-/
theorem profileCoefficientLinearBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {n : ℕ} (hn : n ≠ 0) : |(ψ (f n) : ℝ)| ≤ C * (n : ℝ) :=
  (hψ (f n)).trans (mul_le_mul_of_nonneg_left (hf.twoPowLeIndex hn) hC)

def factorCountMeanConstant : ℝ :=
  Classical.choose LambertDigits.Normality.Divergence.twoPowOmegaNatMeanBound

/-- Paper: lem:window (Lemma F.31(d)), positivity of the existing mean constant.
-/
theorem factorCountMeanConstantPos : 0 < factorCountMeanConstant :=
  (Classical.choose_spec LambertDigits.Normality.Divergence.twoPowOmegaNatMeanBound).1

/-- Paper: lem:window (Lemma F.31(d)), the common full prefix mean.
-/
theorem IsFactorCount.prefixExponentialMomentBound {f : ℕ → ℕ}
    (hf : IsFactorCount f) (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 X, (2 : ℝ) ^ f n) ≤
      factorCountMeanConstant * X * (Real.log (2 * (X : ℝ))) ^ 2 := by
  have hpoint (n : ℕ) : (2 : ℝ) ^ f n ≤
      (2 : ℝ) ^ ArithmeticFunction.cardFactors n := by
    rcases hf with rfl | rfl
    · exact pow_le_pow_right₀ (by norm_num) (distinctFactorsLeFactors n)
    · exact le_rfl
  exact (sum_le_sum (fun n _ => hpoint n)).trans
    ((Classical.choose_spec LambertDigits.Normality.Divergence.twoPowOmegaNatMeanBound).2 X hX)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.twoPowFactorCountLeIndex
#print axioms LambertDigits.Profiles.Adaptive.IsFactorCount.twoPowLeIndex
#print axioms LambertDigits.Profiles.Adaptive.profileCoefficientLinearBound
#print axioms LambertDigits.Profiles.Adaptive.factorCountMeanConstantPos
#print axioms LambertDigits.Profiles.Adaptive.IsFactorCount.prefixExponentialMomentBound
