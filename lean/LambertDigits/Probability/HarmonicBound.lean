import LambertDigits.Probability.Foundations
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Fin.Rev

/-! The harmonic prefix sum of permutation sources is sublinear. -/
noncomputable section
open scoped BigOperators Classical Topology
open Finset Filter
namespace LambertDigits.Probability

/-- The ordering follows the still unread permutation values. -/
def harmonicSum (q : ℕ) : ℝ :=
  ∑ i : Fin q, 1 / ((q - i.val : ℕ) : ℝ)

theorem harmonic_sum_nonneg (q : ℕ) : 0 ≤ harmonicSum q := by
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Exact reversal of the finite sum, without an asymptotic convention. -/
theorem harmonic_sum_eq_range (q : ℕ) :
    harmonicSum q = ∑ i ∈ Finset.range q, 1 / ((i : ℝ) + 1) := by
  have hi (i : Fin q) : (Fin.rev i).val + 1 = q - i.val := by
    simp only [Fin.val_rev]
    omega
  calc
    harmonicSum q = ∑ i : Fin q, 1 / (((Fin.rev i).val : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hi i]
      simp
    _ = ∑ i : Fin q, 1 / ((i.val : ℝ) + 1) :=
      Fin.rev_bijective.sum_comp (fun i : Fin q => 1 / ((i.val : ℝ) + 1))
    _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / ((i : ℝ) + 1)) q

/-- H_q/q tends to zero: the Cesàro average of a sequence tending to zero. -/
theorem harmonic_sum_div_zero :
    Tendsto (fun q : ℕ => harmonicSum q / (q : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro
  simpa only [harmonic_sum_eq_range, div_eq_mul_inv, mul_comm] using h

/-- q*H_q in q² cells has the same vanishing normalized value. -/
theorem harmonic_square_sum_div_zero :
    Tendsto (fun q : ℕ => (q : ℝ) * harmonicSum q / (q * q : ℕ)) atTop (𝓝 0) := by
  apply harmonic_sum_div_zero.congr
  intro q
  by_cases hq : q = 0
  · subst q
    simp
  · have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp

#print axioms harmonic_sum_div_zero
end LambertDigits.Probability
