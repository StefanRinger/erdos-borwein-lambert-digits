import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

/-! # An explicit lower bound from the field norm -/

open NumberField
open scoped NumberField

namespace LambertDigits.Pisot.Rates.Effective

/-- A nonzero integral element cannot be too small at any one embedding
if all its conjugates have a common upper bound. -/
theorem norm_lower {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : IsIntegral ℤ α) (hne : α ≠ 0) (σ : K →+* ℂ)
    {N : ℕ} (hN : Module.finrank ℚ K ≤ N)
    {U : ℝ} (hU : 1 ≤ U) (hb : ∀ τ : K →+* ℂ, ‖τ α‖ ≤ U) :
    1 / U ^ N ≤ ‖σ α‖ := by
  let a : 𝓞 K := ⟨α,hα⟩
  have ha : a ≠ 0 := fun h => hne (congrArg (fun x : 𝓞 K => (x : K)) h)
  have hn : 1 ≤ ‖Algebra.norm ℚ α‖ := by
    change 1 ≤ ‖Algebra.norm ℚ (a : K)‖
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Algebra.coe_norm_int, ← Int.cast_one,
      Rat.cast_intCast, ← Int.cast_abs, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  have hu : house α ≤ U := by
    rw [house_eq_sup']
    obtain ⟨τ,_,heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun τ : K →+* ℂ => ‖τ α‖₊)
    rw [heq]
    exact hb τ
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hU) N)).mpr
  apply (hn.trans (norm_norm_le_norm_mul_house_pow α σ)).trans
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (house_nonneg α) hu _).trans
      (pow_le_pow_right₀ hU ((Nat.sub_le _ _).trans hN))) (norm_nonneg _)

end LambertDigits.Pisot.Rates.Effective
