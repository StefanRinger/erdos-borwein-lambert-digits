import LambertDigits.Arithmetic.Model.PoissonAtom

/-! # The exponential moment and a one-sided Poisson bound

Direct summation of the exponential series. The theorem is used for
central sources in Proposition and requires no new import.
-/

noncomputable section
open Filter
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model
open PaperParameter

set_option backward.isDefEq.respectTransparency false

theorem poisson_two_pow_hasSum (mu : ℝ) :
    HasSum (fun n : ℕ => poissonMass mu n * (2 : ℝ) ^ n) (Real.exp mu) := by
  have h : HasSum (fun n : ℕ => (2 * mu) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * mu)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * mu)
  have hm := h.mul_left (Real.exp (-mu))
  have he : Real.exp (-mu) * Real.exp (2 * mu) = Real.exp mu := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  apply hm.congr
  intro S
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only
  unfold poissonMass
  rw [mul_pow]
  ring

theorem poisson_tail_le {mu : ℝ} (hmu : 0 ≤ mu) (cut : ℕ) :
    (∑' j : ℕ, if cut < j then poissonMass mu j else 0) ≤
      Real.exp mu / (2 : ℝ) ^ cut := by
  have hs : Summable (fun j : ℕ => if cut < j then poissonMass mu j else 0) := by
    apply Summable.of_nonneg_of_le _ _ (poisson_mass_has_sum mu).summable
    · intro j
      split_ifs <;> simp_all only [le_refl, poisson_mass_nonneg hmu]
    · intro j
      split_ifs <;> simp_all only [le_refl, poisson_mass_nonneg hmu]
  have he := (poisson_two_pow_hasSum mu).div_const ((2 : ℝ) ^ cut)
  have hb (j : ℕ) : (if cut < j then poissonMass mu j else 0) ≤
      (poissonMass mu j * (2 : ℝ) ^ j) / (2 : ℝ) ^ cut := by
    by_cases hj : cut < j
    · rw [if_pos hj]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ cut)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le)
        (poisson_mass_nonneg hmu j)
    · rw [if_neg hj]
      exact div_nonneg (mul_nonneg (poisson_mass_nonneg hmu j) (by positivity))
        (by positivity)
  exact (hs.tsum_le_tsum hb he.summable).trans_eq he.tsum_eq

#print axioms poisson_tail_le

end LambertDigits.Arithmetic.Model
