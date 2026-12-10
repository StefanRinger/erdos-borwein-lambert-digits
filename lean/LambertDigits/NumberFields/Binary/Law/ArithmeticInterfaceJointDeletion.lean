import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointArithmetic
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowDeletion

/-! # Deletion costs of the joint U-vector filtered by support -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def deletionWindowError (r C R : ℕ) (Y η : ℝ) (W : ℕ)
    (Psi : (Fin (W * ((c^r)^R)) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ PartiallyActiveWindow.windows r C ((c^r)^R) W Y η,
    ‖Psi (fun j => ReadField.hits (keptPath d r C R Y η (goodClass C Y) s n) (v j)) -
      Psi (fun j => ReadField.hits (fullPath d r C R Y η s n) (v j))‖) /
    (PartiallyActiveWindow.windows r C ((c^r)^R) W Y η).card

theorem deletionWindowError_le (r C R : ℕ) (hr : 0 < r) (Y η : ℝ)
    (W : ℕ) (hW : 0 < W) (hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η)
    (hwide : 2 * W ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (W * ((c^r)^R)) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    deletionWindowError d r C R Y η W Psi s n ≤
      2 * (if ¬goodClass C Y s then 1 else 0) +
        4 * W * deletionSum C Y η s / LambertDigits.Additive.Model.TameParameters.J C Y η := by
  let V := windowFamily (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) W
  have hJC : LambertDigits.Additive.Model.TameParameters.J C Y η ≤ cellCount r C Y η := by
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.le_mul_of_pos_left _ hr
  have hd0 : (1 / 2 : ℝ) * cellCount r C Y η ≤ (V.card : ℝ) :=
    window_family_density _ _ _ _ hW hwide
  have hd : (1 / 2 : ℝ) * LambertDigits.Additive.Model.TameParameters.J C Y η ≤ (V.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hJC) (by norm_num)).trans hd0
  have hJr : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by exact_mod_cast hJ
  have hV : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) hd
  have hdel := deletionSum_nonneg C Y η s
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have hsum : (∑ i : Fin (k C Y),
        ((fullPath d r C R Y η s n i \ keptPath d r C R Y η (goodClass C Y) s n i).card : ℝ)) ≤
        deletionSum C Y η s := by
      rw [← deletion_sum_eq_on_good_class C Y η s hs]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      exact sum_le_sum fun i _ => by
        exact_mod_cast (fullPath_difference_le d r C R Y η (goodClass C Y) s n i)
    have hsub : ∀ i, keptPath d r C R Y η (goodClass C Y) s n i ⊆ fullPath d r C R Y η s n i := by
      intro i
      unfold keptPath
      split_ifs <;> simp
    have ht := marked_window_deletion_cost (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) W ((c^r)^R) (k C Y) hW
      (PartiallyActiveUField.modulus_pos d r R)
      (keptPath d r C R Y η (goodClass C Y) s n) (fullPath d r C R Y η s n)
      hsub Psi 1 (by norm_num) hPsi
    simp only [mul_one] at ht
    have hb : deletionWindowError d r C R Y η W Psi s n ≤
        2 * W * deletionSum C Y η s / V.card := ht.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) (Nat.cast_nonneg _))
    apply hb.trans
    apply (div_le_div_iff₀ hV hJr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 4 * (W : ℝ) * deletionSum C Y η s)]
  · have ht := window_test_deviation_mean_le_two
      (PartiallyActiveWindow.windows r C ((c^r)^R) W Y η)
      (ReadField.hits (keptPath d r C R Y η (goodClass C Y) s n))
      (ReadField.hits (fullPath d r C R Y η s n)) Psi hPsi
    simp only [hs, not_false_eq_true, if_true, mul_one]
    exact ht.trans (le_add_of_nonneg_right (by positivity))

def deletionMean (r C R : ℕ) (Y η : ℝ) (W : ℕ)
    (Psi : (Fin (W * ((c^r)^R)) → ℕ) → ℂ) : ℝ :=
  PartiallyActiveEmptyField.sampleMean Y (deletionWindowError d r C R Y η W Psi)

theorem deletionMean_le (r C R : ℕ) (hr : 0 < r) (Y η : ℝ)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) (W : ℕ) (hW : 0 < W)
    (hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η)
    (hwide : 2 * W ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (W * ((c^r)^R)) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    deletionMean d r C R Y η W Psi ≤ 2 * badClassMass C Y + 4 * W * deletionMass C Y η := by
  apply (PartiallyActiveEmptyField.sampleMean_mono Y
    (fun s n _ => deletionWindowError_le d r C R hr Y η W hW hJ hwide Psi hPsi s n)).trans_eq
  rw [PartiallyActiveEmptyField.sampleMean_class Y hN]
  simp only [mul_add, sum_add_distrib, LambertDigits.Additive.Model.TameModel.badClassMass,
    LambertDigits.Additive.Model.TameModel.deletionMass, div_eq_mul_inv, mul_sum, sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
