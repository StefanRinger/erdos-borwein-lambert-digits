import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.SquareDivisors
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.ValuationMean
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.OddSquareSum
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite arithmetic mean bound for the binary cost of the divisor function

The proof changes the order of two finite sums over positive integers. The
odd square divisors are cut off at `Nat.sqrt N` before the one-prime estimate
is applied, so the additive error is charged at most `Nat.sqrt N` times.
No convergence theorem or independence assumption enters this module.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

open Finset

lemma oddSquareRoot_divisors_eq_filter (N n : ℕ) (hn : n ∈ Ioc 0 N) :
    (oddSquareRoot n).divisors =
      ((Ioc 0 (Nat.sqrt N)).filter Odd).filter (fun d => d ^ 2 ∣ n) := by
  classical
  obtain ⟨hnpos, hnle⟩ := Finset.mem_Ioc.mp hn
  ext d
  constructor
  · intro hd
    obtain ⟨hodd, hdvd⟩ :=
      (mem_oddSquareRoot_divisors_iff (Nat.ne_of_gt hnpos)).mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hodd⟩, hdvd⟩
    exact Finset.mem_Ioc.mpr ⟨oddSquareDivisor_pos hd,
      (oddSquareDivisor_le_sqrt hd).trans (Nat.sqrt_le_sqrt hnle)⟩
  · intro hd
    obtain ⟨hdI, hdvd⟩ := Finset.mem_filter.mp hd
    exact (mem_oddSquareRoot_divisors_iff (Nat.ne_of_gt hnpos)).mpr
      ⟨(Finset.mem_filter.mp hdI).2, hdvd⟩

/-- The finite square-divisor rearrangement, before any real estimate. -/
theorem sum_bitSum_tau_le_oddSquare_sum (N : ℕ) :
    (∑ n ∈ Ioc 0 N, bitSum (tau n)) ≤
      ∑ d ∈ (Ioc 0 (Nat.sqrt N)).filter Odd,
        ∑ m ∈ Ioc 0 (N / d ^ 2), h m := by
  classical
  calc
    (∑ n ∈ Ioc 0 N, bitSum (tau n))
        ≤ ∑ n ∈ Ioc 0 N, h n * (oddSquareRoot n).divisors.card :=
      Finset.sum_le_sum fun n _ => bitSum_tau_le_h_mul_card_oddSquareRoot n
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ (oddSquareRoot n).divisors, h n := by
      apply Finset.sum_congr rfl
      intro n _
      simp [Nat.mul_comm]
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ (Ioc 0 (Nat.sqrt N)).filter Odd,
        if d ^ 2 ∣ n then h n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [oddSquareRoot_divisors_eq_filter N n hn, Finset.sum_filter]
    _ = ∑ d ∈ (Ioc 0 (Nat.sqrt N)).filter Odd,
        ∑ n ∈ Ioc 0 N, if d ^ 2 ∣ n then h n else 0 := Finset.sum_comm
    _ = ∑ d ∈ (Ioc 0 (Nat.sqrt N)).filter Odd,
        ∑ m ∈ Ioc 0 (N / d ^ 2), h m := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdI, hodd⟩ := Finset.mem_filter.mp hd
      have hdpos := (Finset.mem_Ioc.mp hdI).1
      rw [← Finset.sum_filter,
        sum_multiples_Ioc N (d ^ 2) (pow_pos hdpos 2) h]
      exact Finset.sum_congr rfl fun m _ => h_odd_square_mul hodd m

/-- An unconditional finite bound with explicit rational leading coefficient. -/
theorem sum_bitSum_tau_le (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (bitSum (tau n) : ℝ)) ≤
      (54557 / 36864 : ℝ) * N + 20 * Nat.sqrt N := by
  classical
  let D := (Ioc 0 (Nat.sqrt N)).filter Odd
  have hfinite : (∑ n ∈ Ioc 0 N, (bitSum (tau n) : ℝ)) ≤
      ∑ d ∈ D, ∑ m ∈ Ioc 0 (N / d ^ 2), (h m : ℝ) := by
    exact_mod_cast sum_bitSum_tau_le_oddSquare_sum N
  have hcardNat : D.card ≤ Nat.sqrt N := by
    calc
      D.card ≤ (Ioc 0 (Nat.sqrt N)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.sqrt N := by simp
  have hcard : (D.card : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hcardNat
  have hrecip : (∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 89 / 72 :=
    sum_odd_inv_sq_le (Nat.sqrt N)
  calc
    (∑ n ∈ Ioc 0 N, (bitSum (tau n) : ℝ))
        ≤ ∑ d ∈ D, ∑ m ∈ Ioc 0 (N / d ^ 2), (h m : ℝ) := hfinite
    _ ≤ ∑ d ∈ D, ((613 / 512 : ℝ) * (N : ℝ) / (d : ℝ) ^ 2 + 20) := by
      apply Finset.sum_le_sum
      intro d _
      have hdiv : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
        simpa only [Nat.cast_pow] using
          (Nat.cast_div_le (m := N) (n := d ^ 2) :
            ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((d ^ 2 : ℕ) : ℝ))
      calc
        (∑ m ∈ Ioc 0 (N / d ^ 2), (h m : ℝ))
            ≤ (613 / 512 : ℝ) * (N / d ^ 2 : ℕ) + 20 := sum_h_le _
        _ ≤ (613 / 512 : ℝ) * (N : ℝ) / (d : ℝ) ^ 2 + 20 := by
          rw [mul_div_assoc]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 613 / 512))
            (le_refl 20)
    _ = (613 / 512 : ℝ) * N * (∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2) +
        20 * (D.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun d _ => by ring
      · simp [nsmul_eq_mul, mul_comm]
    _ ≤ (613 / 512 : ℝ) * N * (89 / 72) + 20 * Nat.sqrt N := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hrecip (by positivity))
        (mul_le_mul_of_nonneg_left hcard (by norm_num))
    _ = (54557 / 36864 : ℝ) * N + 20 * Nat.sqrt N := by ring

theorem binary_cost_mean_coefficient_lt_three_halves :
    (54557 / 36864 : ℝ) < 3 / 2 := by norm_num

theorem binary_cost_mean_coefficient_lt_thirty_seven_twenty_fifths :
    (54557 / 36864 : ℝ) < 37 / 25 := by norm_num

end LambertDigits.Digits.Foundation.BinaryObstruction
