import LambertDigits.Divisors.FieldFilterMean
import LambertDigits.Divisors.Moments

/-! # The finite integral relation for genuine twisted divisor cutoffs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the actual periodic twisted cutoff
has the explicit common period d times the factorial of its divisor cutoff.
-/
theorem twistedDivisorCutoff_periodic (c : ℕ → ℤ) (χ : ℤ → ℤ)
    {d : ℕ} (hχ : Function.Periodic χ (d : ℤ)) (R : ℕ) :
    Function.Periodic (fun z => χ z * periodicDivisorCutoff c (R+1) z)
      ((d * (R+1).factorial : ℕ) : ℤ) := by
  have hχR : Function.Periodic χ ((d * (R+1).factorial : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, mul_comm] using hχ.nat_mul ((R+1).factorial)
  have huR : Function.Periodic (periodicDivisorCutoff c (R+1))
      ((d * (R+1).factorial : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul] using (periodicDivisorCutoff_periodic c (R+1)).nat_mul d
  intro z
  dsimp only
  rw [hχR, huR]

/-- `eq:pisot-trace-filter`: field membership of the genuine
periodically twisted series gives one positive integer denominator and
one uniform bound for all finite cutoff residue means. The divisor-tail
control is the supplied original one, with cutoff R+1 throughout.
-/
theorem twisted_divisor_field_filter_means {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (t : ℕ → ℝ)
    (htail : ∀ R N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t R * N)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ))
    (hx : betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℕ, letI : NeZero (d * (R+1).factorial) :=
        ⟨(Nat.mul_pos hd (Nat.factorial_pos _)).ne'⟩
        LambertDigits.Thin.finiteMean univ
          (fun z : ZMod (d * (R+1).factorial) =>
            ‖((q : ℝ) * periodicTraceFilter hβ
              (fun n => χ n * periodicDivisorCutoff c (R+1) n)
              (z.val : ℤ) : UnitAddCircle)‖) ≤ C * t (R+1) := by
  obtain ⟨K, hK, hχbound⟩ :=
    LambertDigits.Normality.Divergence.Converse.periodic_integer_bounded χ hd hχ
  obtain ⟨B, hB, e, hbound⟩ := divisor_polynomial_bound hα hc
  have hpoly (n : ℕ) (hn : 0 < n) :
      |((χ (n : ℤ) * fullDivisorSum c n : ℤ) : ℝ)| ≤
        (K*B) * (n : ℝ) ^ e := by
    rw [Int.cast_mul, abs_mul]
    exact (mul_le_mul (hχbound n) (hbound n hn) (abs_nonneg _) hK.le).trans_eq (by ring)
  have hs := LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound hβ.1 hpoly
  have hperiod (R : ℕ) : 0 < d * (R+1).factorial ∧
      Function.Periodic (fun n => χ n * periodicDivisorCutoff c (R+1) n)
        ((d * (R+1).factorial : ℕ) : ℤ) :=
    ⟨Nat.mul_pos hd (Nat.factorial_pos _), twistedDivisorCutoff_periodic c χ hχ R⟩
  have hm (R N : ℕ) :
      (∑ n ∈ Icc 1 N,
        |((χ (n : ℤ) * fullDivisorSum c n -
          χ (n : ℤ) * periodicDivisorCutoff c (R+1) (n : ℤ) : ℤ) : ℝ)| ^ α) ≤
        (K ^ α * t (R+1)) * N := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, K ^ α * (positiveDivisorTail c (R+1) n) ^ α := by
        apply sum_le_sum
        intro n hn
        have hn0 : 0 < n := (mem_Icc.mp hn).1
        rw [← mul_sub, Int.cast_mul, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (abs_nonneg _) (hχbound n) hα.le)
          (Real.rpow_le_rpow (abs_nonneg _)
            (abs_cutoff_error_le c (by omega : 1 ≤ R+1) hn0) hα.le)
          (Real.rpow_nonneg (abs_nonneg _) α) (Real.rpow_nonneg hK.le α)
      _ = K ^ α * ∑ n ∈ Icc 1 N, (positiveDivisorTail c (R+1) n) ^ α := by rw [mul_sum]
      _ ≤ K ^ α * (t (R+1) * N) :=
        mul_le_mul_of_nonneg_left (htail (R+1) N) (Real.rpow_nonneg hK.le α)
      _ = _ := by ring
  obtain ⟨q, hq, C, hC, hmeans⟩ := field_periodicTraceFilter_means hβ
    (fun n => χ (n : ℤ) * fullDivisorSum c n) hs hx hα hα1
    (fun R n => χ n * periodicDivisorCutoff c (R+1) n)
    (fun R => d * (R+1).factorial) hperiod (fun R => K ^ α * t (R+1)) hm
  refine ⟨q, hq, C * K ^ α, mul_nonneg hC (Real.rpow_nonneg hK.le α), ?_⟩
  intro R
  simpa only [mul_assoc] using hmeans R

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.twistedDivisorCutoff_periodic
#print axioms LambertDigits.Divisors.twisted_divisor_field_filter_means
