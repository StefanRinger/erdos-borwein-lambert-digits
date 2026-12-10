import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowArithmetic
import LambertDigits.NumberFields.Binary.Law.ResonanceWindowSchema
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyMean
import LambertDigits.NumberFields.Binary.Law.ResonanceMarksField
import LambertDigits.NumberFields.Binary.Law.ResonanceCollisionModel
import LambertDigits.Poisson.Hits.WindowTauDeletion

/-! # Joint window reconstruction with the existing incidence costs -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def deletionWindowError (r C : ℕ) (Y η : ℝ) {G : ℕ}
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (R : ℕ) (Psi : (Fin (R * G) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ PartiallyActiveWindow.windows r C G R Y η,
    ‖Psi (fun j => ReadField.hits (keptPath d r C Y η (goodClass C Y) label s n) (v j)) -
      Psi (fun j => ReadField.hits (fullPath d r C Y η label s n) (v j))‖) /
    (PartiallyActiveWindow.windows r C G R Y η).card

theorem deletionWindowError_nonneg (r C : ℕ) (Y η : ℝ) {G : ℕ}
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (R : ℕ) (Psi : (Fin (R * G) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) :
    0 ≤ deletionWindowError d r C Y η label R Psi s n := by
  unfold deletionWindowError
  positivity

theorem deletionWindowError_le (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    {G : ℕ} (hG : 0 < G)
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (R * G) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) :
    deletionWindowError d r C Y η label R Psi s n ≤
      2 * (if ¬goodClass C Y s then 1 else 0) +
        4 * R * deletionSum C Y η s / LambertDigits.Additive.Model.TameParameters.J C Y η := by
  let V := windowFamily (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y) R
  have hJC : LambertDigits.Additive.Model.TameParameters.J C Y η ≤ cellCount r C Y η := by
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.le_mul_of_pos_left _ hr
  have hd0 : (1 / 2 : ℝ) * cellCount r C Y η ≤ (V.card : ℝ) :=
    window_family_density _ _ _ _ hR hwide
  have hd : (1 / 2 : ℝ) * LambertDigits.Additive.Model.TameParameters.J C Y η ≤ (V.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hJC) (by norm_num)).trans hd0
  have hJr : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by exact_mod_cast hJ
  have hV : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) hd
  have hdel := deletionSum_nonneg C Y η s
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, mul_zero, zero_add]
    have hsum : (∑ i : Fin (k C Y),
        ((fullPath d r C Y η label s n i \
          keptPath d r C Y η (goodClass C Y) label s n i).card : ℝ)) ≤
        deletionSum C Y η s := by
      rw [← deletion_sum_eq_on_good_class C Y η s hs]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      apply sum_le_sum
      intro i hi
      exact_mod_cast fullPath_difference_le d r C Y η (goodClass C Y) label s n i
    have ht := marked_window_deletion_cost (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R G (k C Y) hR hG
      (keptPath d r C Y η (goodClass C Y) label s n) (fullPath d r C Y η label s n)
      (keptPath_subset_fullPath d r C Y η (goodClass C Y) label s n) Psi 1 (by norm_num) hPsi
    simp only [mul_one] at ht
    have hb : deletionWindowError d r C Y η label R Psi s n ≤
        2 * R * deletionSum C Y η s / V.card := by
      apply ht.trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity)) (Nat.cast_nonneg _)
    apply hb.trans
    apply (div_le_div_iff₀ hV hJr).mpr
    have hm := mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 4 * (R : ℝ) * deletionSum C Y η s)
    nlinarith
  · simp only [hs, not_false_eq_true, if_true, mul_one]
    have ht := window_test_deviation_mean_le_two (PartiallyActiveWindow.windows r C G R Y η)
      (ReadField.hits (keptPath d r C Y η (goodClass C Y) label s n))
      (ReadField.hits (fullPath d r C Y η label s n)) Psi hPsi
    have hnon : 0 ≤ 4 * (R : ℝ) * deletionSum C Y η s /
        LambertDigits.Additive.Model.TameParameters.J C Y η := by positivity
    exact ht.trans (by linarith)

def deletionMean (r C : ℕ) (Y η : ℝ) {G : ℕ}
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (R : ℕ) (Psi : (Fin (R * G) → ℕ) → ℂ) : ℝ :=
  PartiallyActiveEmptyField.sampleMean Y (deletionWindowError d r C Y η label R Psi)

theorem deletionMean_le (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) {G : ℕ} (hG : 0 < G)
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < LambertDigits.Additive.Model.TameParameters.J C Y η)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (R * G) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1) :
    deletionMean d r C Y η label R Psi ≤
      2 * badClassMass C Y + 4 * R * deletionMass C Y η := by
  have hh := PartiallyActiveEmptyField.sampleMean_mono Y
    (fun s n _ => deletionWindowError_le d r C hr Y η hG label R hR hJ hwide Psi hPsi s n)
  change deletionMean d r C Y η label R Psi ≤ _ at hh
  apply hh.trans_eq
  rw [PartiallyActiveEmptyField.sampleMean_class Y hN]
  simp only [mul_add, sum_add_distrib, LambertDigits.Additive.Model.TameModel.badClassMass,
    LambertDigits.Additive.Model.TameModel.deletionMass, div_eq_mul_inv,
    mul_sum, sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
