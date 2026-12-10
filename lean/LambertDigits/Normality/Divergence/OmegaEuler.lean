import LambertDigits.Normality.Divergence.OmegaConvolution
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem omegaConvolutionWeight_succ_div_two_pow (v : ℕ) :
    omegaConvolutionWeight (v + 1) / (2 : ℝ) ^ (v + 1) = 1 / 2 := by
  rw [omegaConvolutionWeight_succ, pow_succ]
  have hpow : (2 : ℝ) ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaTwoLocalFactor (V : ℕ) :
    (∑ v ∈ range (V + 1), omegaConvolutionWeight v / (2 : ℝ) ^ v) =
      1 + (V : ℝ) / 2 := by
  rw [sum_range_succ']
  simp only [omegaConvolutionWeight_succ_div_two_pow,
    omegaConvolutionWeight_zero, pow_zero, div_one, sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def omegaTwoFactor (N : ℕ) : ℝ := 1 + (Nat.log 2 N : ℝ) / 2

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaTwoFactor_nonneg (N : ℕ) : 0 ≤ omegaTwoFactor N := by
  unfold omegaTwoFactor
  positivity

/-- Paper: lem:active-mean (Lemma F.4), the truncated local factor at two. -/
theorem truncatedOmegaTwoLocalFactor_le (N E : ℕ) :
    (∑ v ∈ range (E + 1), truncatedOmegaWeight N 2 v / (2 : ℝ) ^ v) ≤
      omegaTwoFactor N := by
  have hrewrite :
      (∑ v ∈ range (E + 1), truncatedOmegaWeight N 2 v / (2 : ℝ) ^ v) =
      ∑ v ∈ (range (E + 1)).filter (fun v => v ≤ Nat.log 2 N),
        omegaConvolutionWeight v / (2 : ℝ) ^ v := by
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : Nat.log 2 N < v
    · simp [truncatedOmegaWeight, hv, not_le.mpr hv]
    · simp [truncatedOmegaWeight, hv, Nat.le_of_not_gt hv]
  rw [hrewrite]
  calc
    _ ≤ ∑ v ∈ range (Nat.log 2 N + 1),
        omegaConvolutionWeight v / (2 : ℝ) ^ v := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hv).2)
      · intro v _ _
        exact div_nonneg (omegaConvolutionWeight_nonneg v) (by positivity)
    _ = _ := omegaTwoLocalFactor _

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaOddLocalFactor_le (p : ℕ) (hp : 3 ≤ p) (E : ℕ) :
    (∑ v ∈ range (E + 1), omegaConvolutionWeight v / (p : ℝ) ^ v) ≤
      1 + 1 / ((p : ℝ) - 2) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : (2 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
  have hr1 : (2 : ℝ) / p < 1 := (div_lt_one hp0).mpr hp2
  have hterm (v : ℕ) :
      omegaConvolutionWeight (v + 1) / (p : ℝ) ^ (v + 1) =
        (1 / (p : ℝ)) * ((2 : ℝ) / p) ^ v := by
    rw [omegaConvolutionWeight_succ, pow_succ, div_pow]
    field_simp [hp0.ne']
    <;> ring
  rw [sum_range_succ']
  simp only [omegaConvolutionWeight_zero, pow_zero, div_one]
  simp_rw [hterm]
  rw [← mul_sum]
  calc
    _ ≤ (1 / (p : ℝ)) * (1 / (1 - 2 / (p : ℝ))) + 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (finiteGeometric_le hr0 hr1 E)
          (show 0 ≤ (1 : ℝ) / p by positivity)) le_rfl
    _ = _ := by
      have hden : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / p := by
        field_simp [hp0.ne']
        <;> ring
      rw [hden]
      field_simp [hp0.ne', (sub_pos.mpr hp2).ne']
      <;> ring

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaOddFactor_le_exp (p : ℕ) (hp : 3 ≤ p) :
    1 + 1 / ((p : ℝ) - 2) ≤
      Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : 0 < (p : ℝ) - 2 := by linarith
  have hdiff : 1 / ((p : ℝ) - 2) =
      1 / (p : ℝ) + 2 / ((p : ℝ) * (p - 2)) := by
    field_simp [hp0.ne', hp2.ne']
    <;> ring
  have hrest : 2 / ((p : ℝ) * (p - 2)) ≤ 6 / (p : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos hp0 hp2) (sq_pos_of_pos hp0)).mpr
    have hpp : 3 * (p : ℝ) ≤ (p : ℝ) * p :=
      mul_le_mul_of_nonneg_right hp3 hp0.le
    nlinarith
  have hlinear : 1 / ((p : ℝ) - 2) ≤
      1 / (p : ℝ) + 6 / (p : ℝ) ^ 2 := by
    rw [hdiff]
    exact add_le_add le_rfl hrest
  have he := Real.add_one_le_exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)
  linarith

/-- Paper: lem:active-mean (Lemma F.4), primewise Euler bound with the
    unique nonsummable local factor separated explicitly. -/
theorem truncatedOmegaLocalFactor_le (N p E : ℕ) (hp : p.Prime) :
    (∑ v ∈ range (E + 1), truncatedOmegaWeight N p v / (p : ℝ) ^ v) ≤
      (if p = 2 then omegaTwoFactor N else 1) *
        Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := by
  by_cases hp2 : p = 2
  · subst p
    change (∑ v ∈ range (E + 1), truncatedOmegaWeight N 2 v / (2 : ℝ) ^ v) ≤
      omegaTwoFactor N * Real.exp (1 / (2 : ℝ) + 6 / (2 : ℝ) ^ 2)
    have he : 1 ≤ Real.exp (1 / (2 : ℝ) + 6 / (2 : ℝ) ^ 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    exact (truncatedOmegaTwoLocalFactor_le N E).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left he (omegaTwoFactor_nonneg N))
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    simp only [if_neg hp2, one_mul]
    simpa only [truncatedOmegaWeight, hp2, false_and, if_false] using
      (omegaOddLocalFactor_le p hp3 E).trans (omegaOddFactor_le_exp p hp3)

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.omegaConvolutionWeight_succ_div_two_pow
#print axioms LambertDigits.Normality.Divergence.omegaConvolutionWeight_succ_div_two_pow
#check LambertDigits.Normality.Divergence.omegaTwoLocalFactor
#print axioms LambertDigits.Normality.Divergence.omegaTwoLocalFactor
#check LambertDigits.Normality.Divergence.omegaTwoFactor_nonneg
#print axioms LambertDigits.Normality.Divergence.omegaTwoFactor_nonneg
#check LambertDigits.Normality.Divergence.truncatedOmegaTwoLocalFactor_le
#print axioms LambertDigits.Normality.Divergence.truncatedOmegaTwoLocalFactor_le
#check LambertDigits.Normality.Divergence.omegaOddLocalFactor_le
#print axioms LambertDigits.Normality.Divergence.omegaOddLocalFactor_le
#check LambertDigits.Normality.Divergence.omegaOddFactor_le_exp
#print axioms LambertDigits.Normality.Divergence.omegaOddFactor_le_exp
#check LambertDigits.Normality.Divergence.truncatedOmegaLocalFactor_le
#print axioms LambertDigits.Normality.Divergence.truncatedOmegaLocalFactor_le
