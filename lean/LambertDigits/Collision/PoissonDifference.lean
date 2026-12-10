import LambertDigits.Collision.FrequencyRates
import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Second moment and tail of the actual Poisson difference

The parameter µ is the actual mean of
the prime window. Both Poisson coordinates use the full support ℕ×ℕ,
without truncation or a normal approximation. The orientation is
J=Z_b−Z_0, hence m−n for (n,m).
-/

noncomputable section
open Filter Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- The first moment from the established exact Poisson recursion. -/
theorem poisson_first_moment_has_sum (μ : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonMass μ n) μ := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one, poisson_mass_succ_mul]
  simpa only [mul_one] using (poisson_mass_has_sum μ).mul_left μ

/-- The second raw moment, including µ=0. -/
theorem poisson_second_moment_has_sum (μ : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ (2 : ℕ) * poissonMass μ n) (μ ^ (2 : ℕ) + μ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
  have hh := ((poisson_first_moment_has_sum μ).add (poisson_mass_has_sum μ)).mul_left μ
  convert! hh using 1
  · funext n
    have hr := poisson_mass_succ_mul μ n
    calc
      (n + 1 : ℝ) ^ (2 : ℕ) * poissonMass μ (n + 1) =
          (n + 1 : ℝ) * ((n + 1 : ℝ) * poissonMass μ (n + 1)) := by ring
      _ = (n + 1 : ℝ) * (μ * poissonMass μ n) := by rw [hr]
      _ = _ := by ring
  · ring

/-- The actual joint product mass of the coordinates (Z_0,Z_b). -/
def poissonPairMass (μ : ℝ) (nm : ℕ × ℕ) : ℝ :=
  poissonMass μ nm.1 * poissonMass μ nm.2

/-- The real representation of the same integer difference Z_b−Z_0. -/
def poissonDifference (nm : ℕ × ℕ) : ℝ := (nm.2 : ℝ) - (nm.1 : ℝ)

theorem poisson_pair_mass_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (nm : ℕ × ℕ) :
    0 ≤ poissonPairMass μ nm :=
  mul_nonneg (poisson_mass_nonneg hμ _) (poisson_mass_nonneg hμ _)

private theorem poisson_product_hasSum {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (fun nm : ℕ × ℕ => f nm.1 * g nm.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)

theorem poisson_pair_mass_has_sum {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (poissonPairMass μ) 1 := by
  change HasSum (fun nm : ℕ × ℕ => poissonMass μ nm.1 * poissonMass μ nm.2) 1
  simpa only [mul_one] using poisson_product_hasSum (poisson_mass_has_sum μ)
    (poisson_mass_has_sum μ) (poisson_mass_nonneg hμ) (poisson_mass_nonneg hμ)

/-- The cross terms are actual products of the two independent masses.
The exact variance of the difference is 2µ. -/
theorem poisson_difference_second_moment_has_sum {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (fun nm : ℕ × ℕ => poissonPairMass μ nm * poissonDifference nm ^ (2 : ℕ))
      (2 * μ) := by
  have hp0 := poisson_mass_nonneg hμ
  have h1 := poisson_first_moment_has_sum μ
  have h2 := poisson_second_moment_has_sum μ
  have hn0 (n : ℕ) : 0 ≤ (n : ℝ) * poissonMass μ n := mul_nonneg (Nat.cast_nonneg _) (hp0 _)
  have hnn0 (n : ℕ) : 0 ≤ (n : ℝ) ^ (2 : ℕ) * poissonMass μ n :=
    mul_nonneg (sq_nonneg _) (hp0 _)
  have ha := poisson_product_hasSum h2 (poisson_mass_has_sum μ) hnn0 hp0
  have hb := poisson_product_hasSum (poisson_mass_has_sum μ) h2 hp0 hnn0
  have hc := poisson_product_hasSum h1 h1 hn0 hn0
  convert! (ha.add hb).sub (hc.mul_left 2) using 1
  · funext nm
    simp only [poissonPairMass, poissonDifference]
    ring
  · ring

/-- The actual tail event, without an additional distributional assumption. -/
def poissonDifferenceTail (μ h : ℝ) : ℝ :=
  ∑' nm : ℕ × ℕ, if h < |poissonDifference nm| then poissonPairMass μ nm else 0

theorem poisson_difference_tail_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (h : ℝ) :
    0 ≤ poissonDifferenceTail μ h := by
  apply tsum_nonneg
  intro nm
  split_ifs
  · exact poisson_pair_mass_nonneg hμ nm
  · exact le_rfl

/-- Chebyshev is derived directly from the summable quadratic series. -/
theorem poisson_difference_tail_le {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h) :
    poissonDifferenceTail μ h ≤ 2 * μ / h ^ (2 : ℕ) := by
  have hs : Summable (fun nm : ℕ × ℕ =>
      if h < |poissonDifference nm| then poissonPairMass μ nm else 0) := by
    apply Summable.of_nonneg_of_le _ _ (poisson_pair_mass_has_sum hμ).summable
    · intro nm
      split_ifs
      · exact poisson_pair_mass_nonneg hμ nm
      · exact le_rfl
    · intro nm
      split_ifs
      · exact le_rfl
      · exact poisson_pair_mass_nonneg hμ nm
  have hmoment := (poisson_difference_second_moment_has_sum hμ).div_const (h ^ (2 : ℕ))
  have hpoint (nm : ℕ × ℕ) :
      (if h < |poissonDifference nm| then poissonPairMass μ nm else 0) ≤
        (poissonPairMass μ nm * poissonDifference nm ^ (2 : ℕ)) / h ^ (2 : ℕ) := by
    by_cases hnm : h < |poissonDifference nm|
    · rw [if_pos hnm]
      apply (le_div_iff₀ (pow_pos hh 2)).mpr
      have hsq : h ^ (2 : ℕ) ≤ poissonDifference nm ^ (2 : ℕ) := by
        nlinarith [sq_abs (poissonDifference nm)]
      exact mul_le_mul_of_nonneg_left hsq (poisson_pair_mass_nonneg hμ nm)
    · rw [if_neg hnm]
      exact div_nonneg (mul_nonneg (poisson_pair_mass_nonneg hμ nm) (sq_nonneg _))
        (sq_nonneg _)
  exact (hs.tsum_le_tsum hpoint hmoment.summable).trans_eq hmoment.tsum_eq

/-- The threshold H/2 used in the kernel grid. -/
theorem poisson_difference_tail_half_le {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h) :
    poissonDifferenceTail μ (h / 2) ≤ 8 * μ / h ^ (2 : ℕ) := by
  convert poisson_difference_tail_le hμ (half_pos hh) using 1 <;> ring

#print axioms poisson_first_moment_has_sum
#print axioms poisson_second_moment_has_sum
#print axioms poisson_pair_mass_has_sum
#print axioms poisson_difference_second_moment_has_sum
#print axioms poisson_difference_tail_le
#print axioms poisson_difference_tail_half_le

end LambertDigits.Collision
