

import LambertDigits.Applications.Extensions.LucasPolynomial
import LambertDigits.Applications.Extensions.LucasFoundations

/-! # Literal positive-norm Lucas partial sums and their two embeddings -/

noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

def lucasPartial (β : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range m, (LambertDigits.NumberFields.Quadratic.h (n + 1) : ℝ) / β ^ (n + 1)

theorem lucasPlus_series_mem_Ico {k : ℤ} (hk : 3 ≤ k) :
    LambertDigits.Pisot.Transfer.quadraticVSeries k 1 ∈ Set.Ico (0 : ℝ) 1 := by
  let β := LambertDigits.Pisot.Transfer.quadraticBeta k 1
  have hβ : 1 < β := LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk)
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  constructor
  · rw [← (lucasPlus_hasSum hk).tsum_eq]
    exact tsum_nonneg (fun n => div_nonneg
      (by exact_mod_cast LambertDigits.NumberFields.Quadratic.h_nonneg (n + 1)) (pow_pos hβ0 _).le)
  · rw [lucasPlus_series_eq_h hk, ← LambertDigits.NumberFields.Quadratic.tsum_plusKernel_eq_h hβ]
    have hs : Summable (fun n : ℕ+ => (1 : ℝ) /
        (β ^ (n : ℕ) + (β ^ (n : ℕ))⁻¹)) :=
      (LambertDigits.NumberFields.Quadratic.summable_chi4_lambert_product hβ).prod.congr
        (fun n => LambertDigits.NumberFields.Quadratic.chi4_lambert_row hβ n)
    have hqn : ‖β⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ0.le)]
      exact inv_lt_one_of_one_lt₀ hβ
    have hg : Summable (fun n : ℕ+ => (1 : ℝ) / β ^ (n : ℕ)) := by
      simpa only [one_div, inv_pow, Function.comp_def] using
        (summable_geometric_of_norm_lt_one hqn).comp_injective
          (show Function.Injective (fun n : ℕ+ => (n : ℕ)) from PNat.coe_injective)
    have hle : (∑' n : ℕ+, (1 : ℝ) /
        (β ^ (n : ℕ) + (β ^ (n : ℕ))⁻¹)) ≤
          ∑' n : ℕ+, (1 : ℝ) / β ^ (n : ℕ) := by
      apply hs.tsum_le_tsum _ hg
      intro n
      exact one_div_le_one_div_of_le (pow_pos hβ0 _)
        (le_add_of_nonneg_right (inv_nonneg.mpr (pow_pos hβ0 _).le))
    apply hle.trans_lt
    rw [LambertDigits.Pisot.Transfer.tsum_inv_pow_pnat hβ]
    exact (div_lt_one (by linarith : 0 < β - 1)).mpr
      (by have := lucasPlus_beta_gt_two hk; change 2 < β at this; linarith)

theorem lucasPartial_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    0 ≤ lucasPartial β m := by
  exact sum_nonneg (fun n _ => div_nonneg
    (by exact_mod_cast LambertDigits.NumberFields.Quadratic.h_nonneg (n + 1)) (pow_pos hβ _).le)

theorem lucasPartial_le_series {k : ℤ} (hk : 3 ≤ k) (m : ℕ) :
    lucasPartial (LambertDigits.Pisot.Transfer.quadraticBeta k 1) m ≤ LambertDigits.Pisot.Transfer.quadraticVSeries k 1 := by
  have hβ0 : 0 < LambertDigits.Pisot.Transfer.quadraticBeta k 1 :=
    lt_trans zero_lt_one (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))
  exact sum_le_hasSum (range m) (fun n _ => div_nonneg
    (by exact_mod_cast LambertDigits.NumberFields.Quadratic.h_nonneg (n + 1)) (pow_pos hβ0 _).le)
    (lucasPlus_hasSum hk)

theorem lucasPartial_mem_Ico {k : ℤ} (hk : 3 ≤ k) (m : ℕ) :
    lucasPartial (LambertDigits.Pisot.Transfer.quadraticBeta k 1) m ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨lucasPartial_nonneg
    (lt_trans zero_lt_one (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))) m,
    (lucasPartial_le_series hk m).trans_lt (lucasPlus_series_mem_Ico hk).2⟩

theorem lucasPartial_tail_eq_forward {k : ℤ} (hk : 3 ≤ k) (m : ℕ) :
    LambertDigits.Pisot.Transfer.quadraticBeta k 1 ^ m *
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1 - lucasPartial (LambertDigits.Pisot.Transfer.quadraticBeta k 1) m) =
        ∑' j : ℕ, lucasForward LambertDigits.NumberFields.Quadratic.h (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ m j :=
  PositiveQuadratic.partial_tail_eq_forward LambertDigits.NumberFields.Quadratic.h_nonneg
    (ne_of_gt (lt_trans zero_lt_one (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))))
    (lucasPlus_hasSum hk) m

theorem lucasPartial_tail_lt {k : ℤ} (hk : 3 ≤ k) (m : ℕ)
    (hw : lucasWindow LambertDigits.NumberFields.Quadratic.h (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ m < 1) :
    LambertDigits.Pisot.Transfer.quadraticVSeries k 1 - lucasPartial (LambertDigits.Pisot.Transfer.quadraticBeta k 1) m <
      1 / LambertDigits.Pisot.Transfer.quadraticBeta k 1 ^ m :=
  PositiveQuadratic.partial_tail_lt LambertDigits.NumberFields.Quadratic.h_nonneg
    (lt_trans zero_lt_one (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk)))
    (lucasPlus_hasSum hk) m hw

/-- The literal integral prefix polynomial, retaining the original h-coefficients. -/
def lucasPrefixPolynomial (k : ℤ) (m : ℕ) : Polynomial ℤ :=
  PositiveQuadratic.prefixPolynomial LambertDigits.NumberFields.Quadratic.h k m

theorem lucasPrefixPolynomial_eval {k : ℤ} (hk : 3 ≤ k) (m : ℕ) :
    aeval (LambertDigits.Pisot.Transfer.quadraticBeta k 1) (lucasPrefixPolynomial k m) =
      LambertDigits.Pisot.Transfer.quadraticBeta k 1 ^ (m - 1) *
        lucasPartial (LambertDigits.Pisot.Transfer.quadraticBeta k 1) m :=
  PositiveQuadratic.prefixPolynomial_eval (lucasPlus_conjugate hk) m

theorem lucasPrefixPolynomial_conjugate {k : ℤ} (hk : 3 ≤ k)
    {m : ℕ} (hm : 1 ≤ m) :
    aeval (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ (lucasPrefixPolynomial k m) =
      LambertDigits.Pisot.Transfer.quadraticBeta k 1 *
        ∑' j : ℕ, lucasBackward LambertDigits.NumberFields.Quadratic.h (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ m j :=
  PositiveQuadratic.prefixPolynomial_conjugate LambertDigits.NumberFields.Quadratic.h_nonneg
    (ne_of_gt (lt_trans zero_lt_one (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))))
    (lucasPlus_conjugate hk) hm

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.lucasPlus_series_mem_Ico
#print axioms LambertDigits.NumberFields.Galois.lucasPartial_tail_lt
#print axioms LambertDigits.NumberFields.Galois.lucasPrefixPolynomial_conjugate
