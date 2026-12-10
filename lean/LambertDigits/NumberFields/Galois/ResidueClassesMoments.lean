import LambertDigits.NumberFields.Galois.ResonanceResidueClassTargets
import LambertDigits.Certificates.PureExcessCellMean

/-! # The quadratic main term of the full residue-class marking -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.ResidueClassTargets

theorem target_congruence_iff (r t L n₀ z : ℕ) (a : Fin L) :
    Nat.ModEq t (r * a.val) (r * n₀ + z) ↔
      Int.ModEq (t : ℤ) z ((r : ℤ) * a.val - (r : ℤ) * n₀) := by
  rw [Nat.modEq_iff_dvd, Int.modEq_iff_dvd]
  push_cast
  have he : (r : ℤ) * a.val - (r : ℤ) * n₀ - z =
      -((r : ℤ) * n₀ + z - (r : ℤ) * a.val) := by ring
  rw [he, dvd_neg]

theorem target_square_sum_one_error {A B : ℕ} (hAB : A ≤ B)
    {t : ℕ} (ht : 0 < t) (r L n₀ : ℕ) (a : Fin L) :
    |(∑ z ∈ Ioc A B, (target r t L n₀ z a) ^ 2) -
      ((B : ℝ) - A) / t * ((t : ℝ) / (r * L)) ^ 2| ≤
      (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2 := by
  have he : ∀ z : ℕ, (target r t L n₀ z a) ^ 2 =
      if Int.ModEq (t : ℤ) z ((r : ℤ) * a.val - (r : ℤ) * n₀)
      then ((t : ℝ) / (r * L)) ^ 2 else 0 := by
    intro z
    simp only [target, target_congruence_iff]
    split_ifs <;> simp
  simp_rw [he]
  have hc := LambertDigits.Certificates.congruence_filter_Ioc_error ht hAB
    ((r : ℤ) * a.val - (r : ℤ) * n₀)
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sub_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ((t : ℝ) / (r * L)))]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Averaging physical phases avoids any extra coprimality restriction on r,t. -/
theorem target_square_sum_error {A B r t L : ℕ}
    (hAB : A ≤ B) (hr : 0 < r) (ht : 0 < t) (hL : 0 < L) (n₀ : ℕ) :
    |(∑ z ∈ Ioc A B, ∑ a : Fin L, (target r t L n₀ z a) ^ 2) -
      ((B : ℝ) - A) * ((t : ℝ) / ((r : ℝ) ^ 2 * L))| ≤
      (L : ℝ) * (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hmain : (∑ _a : Fin L,
      ((B : ℝ) - A) / t * ((t : ℝ) / (r * L)) ^ 2) =
      ((B : ℝ) - A) * ((t : ℝ) / ((r : ℝ) ^ 2 * L)) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
  rw [sum_comm, ← hmain, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Fin L, (2 * (t : ℝ)) * ((t : ℝ) / (r * L)) ^ 2 :=
      sum_le_sum (fun a _ => target_square_sum_one_error hAB ht r L n₀ a)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

#print axioms target_square_sum_error
end LambertDigits.NumberFields.Galois.ResidueClassTargets
