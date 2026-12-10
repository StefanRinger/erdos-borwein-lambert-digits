

import LambertDigits.Applications.Extensions.LucasWindows
import LambertDigits.Applications.Extensions.LucasIntegerBase
import LambertDigits.Applications.Extensions.LucasQuadraticBoundary

/-!
# The exact partialSum-sum and conjugate-window calculation

This kernel keeps the integral coefficient sequence arbitrary. The two
finite evaluations and the tail identity use its actual values, with the
same indices as the full greedy digit sequence.
-/

noncomputable section
open Filter Finset Polynomial LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois.PositiveQuadratic

def partialSum (u : ℕ → ℤ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range m, (u (n + 1) : ℝ) / β ^ (n + 1)

def prefixPolynomial (u : ℕ → ℤ) (k : ℤ) (m : ℕ) : Polynomial ℤ :=
  X ^ (m - 1) * ∑ n ∈ range m, C (u (n + 1)) * (C k - X) ^ (n + 1)

theorem partial_nonneg {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 ≤ partialSum u β m := by
  exact sum_nonneg (fun n _ => div_nonneg
    (by exact_mod_cast hu (n + 1)) (pow_pos hβ _).le)

theorem partial_le_series {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ : ℝ} (hβ : 0 < β)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (m : ℕ) : partialSum u β m ≤ ξ := by
  exact sum_le_hasSum (range m) (fun n _ => div_nonneg
    (by exact_mod_cast hu (n + 1)) (pow_pos hβ _).le) hs

theorem partial_tail_eq_forward {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ : ℝ} (hβ0 : β ≠ 0)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (m : ℕ) :
    β ^ m * (ξ - partialSum u β m) = ∑' j : ℕ, lucasForward u β⁻¹ m j := by
  have heq := hs.summable.sum_add_tsum_nat_add m
  rw [hs.tsum_eq] at heq
  have htail : ξ - partialSum u β m =
      ∑' j : ℕ, (u (j + m + 1) : ℝ) / β ^ (j + m + 1) := by
    change partialSum u β m + _ = _ at heq
    linarith
  rw [htail, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [lucasForward, abs_of_nonneg (by exact_mod_cast hu (m + j + 1)), inv_pow]
  rw [show j + m + 1 = m + (j + 1) by omega, pow_add]
  simp only [Nat.add_assoc]
  field_simp

theorem partial_tail_lt {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ : ℝ} (hβ0 : 0 < β)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (m : ℕ) (hw : lucasWindow u β⁻¹ m < 1) :
    ξ - partialSum u β m < 1 / β ^ m := by
  apply (lt_div_iff₀ (pow_pos hβ0 m)).mpr
  have hback : 0 ≤ ∑' j : ℕ, lucasBackward u β⁻¹ m j := by
    apply tsum_nonneg
    intro j
    dsimp only [lucasBackward]
    split_ifs <;> positivity
  have htail := partial_tail_eq_forward hu (ne_of_gt hβ0) hs m
  dsimp only [lucasWindow] at hw
  nlinarith

theorem prefixPolynomial_eval {u : ℕ → ℤ} {β : ℝ} {k : ℤ}
    (hconj : (k : ℝ) - β = β⁻¹) (m : ℕ) :
    aeval β (prefixPolynomial u k m) = β ^ (m - 1) * partialSum u β m := by
  simp only [prefixPolynomial, map_mul, map_pow, map_sum,
    aeval_X, aeval_C, map_sub, algebraMap_int_eq, Int.coe_castRingHom, hconj, inv_pow, div_eq_mul_inv, partialSum]

theorem prefixPolynomial_conjugate {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β : ℝ} {k : ℤ} (hβ0 : β ≠ 0) (hconj : (k : ℝ) - β = β⁻¹)
    {m : ℕ} (hm : 1 ≤ m) :
    aeval β⁻¹ (prefixPolynomial u k m) =
      β * ∑' j : ℕ, lucasBackward u β⁻¹ m j := by
  have hconj' : (k : ℝ) - β⁻¹ = β := by linarith
  simp only [prefixPolynomial, map_mul, map_pow, map_sum,
    aeval_X, aeval_C, map_sub, algebraMap_int_eq, Int.coe_castRingHom, hconj', lucasBackward_tsum, mul_sum]
  apply sum_bij (fun n _ => m - (n + 1))
  · intro n hn
    simp only [mem_range] at *
    omega
  · intro n hn r hr heq
    simp only [mem_range] at *
    omega
  · intro j hj
    refine ⟨m - (j + 1), ?_, ?_⟩ <;> simp only [mem_range] at * <;> omega
  · intro n hn
    have hn' : n + 1 ≤ m := by have := mem_range.mp hn; omega
    have heq : m - (m - (n + 1)) = n + 1 := by omega
    rw [heq, abs_of_nonneg (by exact_mod_cast hu (n + 1))]
    have hp : (β⁻¹) ^ (m - 1) * β ^ (n + 1) =
        β * (β⁻¹) ^ (m - (n + 1)) := by
      simp only [inv_pow]
      field_simp
      rw [← pow_add, Nat.add_sub_of_le hn', ← pow_succ, Nat.sub_add_cancel hm]
    calc
      (β⁻¹) ^ (m - 1) * ((u (n + 1) : ℝ) * β ^ (n + 1)) =
          (u (n + 1) : ℝ) * ((β⁻¹) ^ (m - 1) * β ^ (n + 1)) := by ring
      _ = (u (n + 1) : ℝ) * (β * (β⁻¹) ^ (m - (n + 1))) := by rw [hp]
      _ = _ := by ring

/-- The exact paper threshold forces the actual zero-based digit m-1 to vanish. -/
theorem digit_zero_of_window {u : ℕ → ℤ} (hu : ∀ n, 0 ≤ u n)
    {β ξ : ℝ} {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) ξ)
    (hξ : ξ < 1) {m : ℕ} (hm : 1 ≤ m) (hw : lucasWindow u β⁻¹ m < 1) :
    greedyDigit β ξ (m - 1) = 0 := by
  have hβ0 : 0 < β := by linarith
  have hp0 := partial_nonneg hu hβ0 m
  have hple := partial_le_series hu hβ0 hs m
  have hpartial : partialSum u β m ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0, hple.trans_lt hξ⟩
  have hback0 : 0 ≤ ∑' j : ℕ, lucasBackward u β⁻¹ m j := by
    apply tsum_nonneg
    intro j
    dsimp only [lucasBackward]
    split_ifs <;> positivity
  have hfor0 : 0 ≤ ∑' j : ℕ, lucasForward u β⁻¹ m j := by
    exact tsum_nonneg (fun j => mul_nonneg (abs_nonneg _)
      (pow_nonneg (inv_nonneg.mpr hβ0.le) _))
  have hback1 : (∑' j : ℕ, lucasBackward u β⁻¹ m j) < 1 := by
    unfold lucasWindow at hw
    linarith
  have heval := prefixPolynomial_eval (u := u) hconj m
  have hother := prefixPolynomial_conjugate hu (ne_of_gt hβ0) hconj hm
  have hP0 : 0 ≤ aeval β (prefixPolynomial u k m) := by
    rw [heval]
    exact mul_nonneg (pow_pos hβ0 _).le hp0
  have hP'0 : 0 ≤ aeval β⁻¹ (prefixPolynomial u k m) := by
    rw [hother]
    exact mul_nonneg hβ0.le hback0
  have hP'1 : aeval β⁻¹ (prefixPolynomial u k m) < β := by
    rw [hother]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hback1 hβ0
  have hdiv : aeval β (prefixPolynomial u k m) / β ^ (m - 1) = partialSum u β m := by
    rw [heval]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt hβ0))
  have hterm := polynomial_greedy_terminates hβ2 hconj (prefixPolynomial u k m)
    hP0 hP'0 hP'1 (m - 1) (by rw [hdiv]; exact hpartial.2)
  rw [hdiv] at hterm
  have hzero := zero_digit_of_terminating_prefix hβ2 hconj hpartial
    (sub_nonneg.mpr hple) (m - 1) hterm
    (by simpa only [Nat.sub_add_cancel hm] using partial_tail_lt hu hβ0 hs m hw)
  simpa only [add_sub_cancel] using hzero

end LambertDigits.NumberFields.Galois.PositiveQuadratic

#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.prefixPolynomial_conjugate
#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.digit_zero_of_window
