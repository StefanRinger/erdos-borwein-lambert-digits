
import LambertDigits.Applications.Extensions.MinusKernel

/-!
# Binet kernels and absolute convergence for the negative quadratic sign

The pointwise identities keep the initial conditions of `quadraticU` and
`quadraticV`.  Their parity is opposite: even U-indices use the minus kernel,
whereas even V-indices use the plus kernel.  Absolute convergence follows
from the already proved summability of the positive minus kernel.
-/

noncomputable section

namespace LambertDigits.NumberFields.Quadratic

open LambertDigits.Pisot.Transfer

theorem quadratic_conjugate_pow_negative {k : ℤ} (hk : 1 ≤ k) (n : ℕ) :
    ((k : ℝ) - quadraticBeta k (-1)) ^ n =
      if Even n then (quadraticBeta k (-1) ^ n)⁻¹
      else -(quadraticBeta k (-1) ^ n)⁻¹ := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hc : (k : ℝ) - quadraticBeta k (-1) = -(quadraticBeta k (-1))⁻¹ := by
    simpa [div_eq_mul_inv] using quadratic_conjugate_eq_div
      (one_lt_quadraticBeta hp) (quadraticBeta_root hp)
  rw [hc]
  split_ifs with he
  · rw [he.neg_pow, inv_pow]
  · rw [(Nat.not_even_iff_odd.mp he).neg_pow, inv_pow]

theorem quadraticU_reciprocal_negative {k : ℤ} (hk : 1 ≤ k) (n : ℕ) :
    (1 : ℝ) / (quadraticU k (-1) n : ℝ) =
      Real.sqrt (quadraticDiscriminant k (-1)) *
        (if Even n then
          1 / (quadraticBeta k (-1) ^ n - (quadraticBeta k (-1) ^ n)⁻¹)
        else
          1 / (quadraticBeta k (-1) ^ n + (quadraticBeta k (-1) ^ n)⁻¹)) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  rw [quadraticU_binet hp, quadratic_conjugate_pow_negative hk]
  split_ifs <;>
    simp only [sub_neg_eq_add, div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]

theorem quadraticV_reciprocal_negative {k : ℤ} (hk : 1 ≤ k) (n : ℕ) :
    (1 : ℝ) / (quadraticV k (-1) n : ℝ) =
      if Even n then
        1 / (quadraticBeta k (-1) ^ n + (quadraticBeta k (-1) ^ n)⁻¹)
      else
        1 / (quadraticBeta k (-1) ^ n - (quadraticBeta k (-1) ^ n)⁻¹) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  rw [quadraticV_binet (quadraticBeta_root hp), quadratic_conjugate_pow_negative hk]
  split_ifs <;> simp only [sub_eq_add_neg]

theorem reciprocal_plusKernel_le_minusKernel {x : ℝ} (hx : 1 < x) :
    (1 : ℝ) / (x + x⁻¹) ≤ 1 / (x - x⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hi0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem summable_plusKernel {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ+ => (1 : ℝ) /
      (β ^ (n : ℕ) + (β ^ (n : ℕ))⁻¹)) := by
  apply (summable_minusKernel hβ).of_norm_bounded
  intro n
  have hx : 1 < β ^ (n : ℕ) := one_lt_pow₀ hβ n.pos.ne'
  have hx0 : 0 ≤ β ^ (n : ℕ) := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg
    (one_div_nonneg.mpr (add_nonneg hx0 (inv_nonneg.mpr hx0)))]
  exact reciprocal_plusKernel_le_minusKernel hx

theorem summable_quadraticU_negative {k : ℤ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (quadraticU k (-1) (n : ℕ) : ℝ)) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta hp
  apply ((summable_minusKernel hβ).mul_left
    (Real.sqrt (quadraticDiscriminant k (-1)))).of_norm_bounded
  intro n
  have hU : 0 ≤ (quadraticU k (-1) (n : ℕ) : ℝ) := by
    exact_mod_cast (quadraticU_pos hp n.pos).le
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hU),
    quadraticU_reciprocal_negative hk]
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left
      (reciprocal_plusKernel_le_minusKernel (one_lt_pow₀ hβ n.pos.ne'))
      (Real.sqrt_nonneg _)

theorem summable_quadraticV_negative {k : ℤ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (quadraticV k (-1) (n : ℕ) : ℝ)) := by
  have hp : QuadraticParameters k (-1) := Or.inl ⟨rfl, hk⟩
  have hβ := one_lt_quadraticBeta hp
  apply (summable_minusKernel hβ).of_norm_bounded
  intro n
  have hV : 0 ≤ (quadraticV k (-1) (n : ℕ) : ℝ) := by
    exact_mod_cast (quadraticV_pos hp n.pos).le
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hV),
    quadraticV_reciprocal_negative hk]
  split_ifs
  · exact reciprocal_plusKernel_le_minusKernel (one_lt_pow₀ hβ n.pos.ne')
  · exact le_rfl

theorem summable_abs_quadraticU_negative {k : ℤ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ => |(1 : ℝ) / (quadraticU k (-1) (n : ℕ) : ℝ)|) := by
  apply (summable_quadraticU_negative hk).congr
  intro n
  have hU : 0 ≤ (quadraticU k (-1) (n : ℕ) : ℝ) := by
    exact_mod_cast (quadraticU_pos (Or.inl ⟨rfl, hk⟩) n.pos).le
  exact (abs_of_nonneg (one_div_nonneg.mpr hU)).symm

theorem summable_abs_quadraticV_negative {k : ℤ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ => |(1 : ℝ) / (quadraticV k (-1) (n : ℕ) : ℝ)|) := by
  apply (summable_quadraticV_negative hk).congr
  intro n
  have hV : 0 ≤ (quadraticV k (-1) (n : ℕ) : ℝ) := by
    exact_mod_cast (quadraticV_pos (Or.inl ⟨rfl, hk⟩) n.pos).le
  exact (abs_of_nonneg (one_div_nonneg.mpr hV)).symm

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.quadraticU_reciprocal_negative
#print axioms LambertDigits.NumberFields.Quadratic.quadraticV_reciprocal_negative
#print axioms LambertDigits.NumberFields.Quadratic.summable_abs_quadraticU_negative
#print axioms LambertDigits.NumberFields.Quadratic.summable_abs_quadraticV_negative
