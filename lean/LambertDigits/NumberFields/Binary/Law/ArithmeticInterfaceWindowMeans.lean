import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowExterior

/-! # Absolute joint window transfer under the original weights -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def restorationError (r C L : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (R : ℕ) (theta : Fin (R * L) → ℝ) : ℝ :=
  ∑ s, initialWeight Y s *
    ((∑ v ∈ PartiallyActiveWindow.windows r C L R Y η,
      ‖(LambertDigits.Probability.Coupling.toCore F).windowChar s v theta -
        fullWindowChar d r C L Y η s v theta‖) /
      (PartiallyActiveWindow.windows r C L R Y η).card)

theorem restorationError_nonneg (r C L : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (R : ℕ) (theta : Fin (R * L) → ℝ) : 0 ≤ restorationError d r C L Y η F R theta := by
  apply sum_nonneg
  intro s hs
  exact mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem window_mean_swap {W N : Type*}
    (V : Finset W) (T : Finset N) (p : N → ℝ) (f : N → W → ℝ) :
    (∑ w ∈ V, ∑ n ∈ T, p n * f n w) / V.card =
      ∑ n ∈ T, p n * ((∑ w ∈ V, f n w) / V.card) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum, mul_div_assoc]

theorem fullWindowChar_difference_le (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * L)) (theta : Fin R → ℝ) :
    ‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
        (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))).windowChar s v theta -
      fullWindowChar d r C L Y η s v theta‖ ≤
      2 * (4 / lambda Y ^ 4 +
        (∑ n ∈ classSample Y s, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
        ∑ n ∈ classSample Y s, sampleWeight Y s n * (if squareError C Y n then 1 else 0)) +
      (∑ n ∈ classSample Y s, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j => ReadField.hits (keptPath d r C Y η (goodClass C Y)
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n) (v j)) -
          windowVectorTest theta (fun j => ReadField.hits (fullPath d r C Y η
            (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n) (v j))‖) +
      ∑ n ∈ classSample Y s, sampleWeight Y s n *
        ‖windowVectorTest theta (fun j => ReadField.hits (fullPath d r C Y η
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n) (v j)) -
          windowVectorTest theta (fun j => fullCellCount d r C L Y η n (v j))‖ := by
  let label := PartiallyActiveMarkField.residueClassesLabel r C L hL Y η
  let A := (LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η
    (goodClass C Y) K label)).windowChar s v theta
  let B := keptWindowChar d r C Y η (goodClass C Y) label s v theta
  let D := ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => ReadField.hits (fullPath d r C Y η label s n) (v j))
  let E := fullWindowChar d r C L Y η s v theta
  have h1 := window_char_coupling_le d r C Y η K label hdQ hPU hS s v theta
  have h2 := norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j => ReadField.hits
      (keptPath d r C Y η (goodClass C Y) label s n) (v j)))
    (fun n => windowVectorTest theta (fun j => ReadField.hits
      (fullPath d r C Y η label s n) (v j)))
  have h3 := norm_sum_mul_sub_sum_mul_le (classSample Y s) (sampleWeight Y s)
    (fun n _ => sample_weight_nonneg Y s n)
    (fun n => windowVectorTest theta (fun j => ReadField.hits
      (fullPath d r C Y η label s n) (v j)))
    (fun n => windowVectorTest theta (fun j => fullCellCount d r C L Y η n (v j)))
  change ‖A - B‖ ≤ _ at h1
  change ‖B - D‖ ≤ _ at h2
  change ‖D - E‖ ≤ _ at h3
  change ‖A - E‖ ≤ _
  have ht1 := norm_sub_le_norm_sub_add_norm_sub A B D
  have ht2 := norm_sub_le_norm_sub_add_norm_sub A D E
  dsimp only [label] at h1 h2 h3
  linarith

theorem restorationError_transfer (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) (R : ℕ)
    (hV : 0 < (PartiallyActiveWindow.windows r C L R Y η).card) (theta : Fin (R * L) → ℝ) :
    restorationError d r C L Y η
      (PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
        (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)) R theta ≤
      2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) +
        deletionMean d r C Y η (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)
          R (windowVectorTest theta) + outsideMean d r C L hL Y η R (windowVectorTest theta) := by
  let V := PartiallyActiveWindow.windows r C L R Y η
  let label := PartiallyActiveMarkField.residueClassesLabel r C L hL Y η
  let bad s := 2 * (4 / lambda Y ^ 4 +
    (∑ n ∈ classSample Y s, sampleWeight Y s n * (if remainderCapping C Y n then 1 else 0)) +
    ∑ n ∈ classSample Y s, sampleWeight Y s n * (if squareError C Y n then 1 else 0))
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs (s : Fin (Q Y)) :
      ((∑ v ∈ V, ‖(LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η
        (goodClass C Y) K label)).windowChar s v theta -
        fullWindowChar d r C L Y η s v theta‖) / V.card) ≤ bad s +
      (∑ n ∈ classSample Y s, sampleWeight Y s n *
        deletionWindowError d r C Y η label R (windowVectorTest theta) s n) +
      ∑ n ∈ classSample Y s, sampleWeight Y s n *
        outsideWindowError d r C L hL Y η R (windowVectorTest theta) s n := by
    have hh := div_le_div_of_nonneg_right (sum_le_sum fun v (_hv : v ∈ V) =>
      fullWindowChar_difference_le d r C L hL Y η K hdQ hPU hS s v theta)
        (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
    simp only [sum_add_distrib, add_div] at hh
    rw [window_mean_swap, window_mean_swap] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hVne,
      deletionWindowError, outsideWindowError, V, label, bad] using hh
  have hrst : PartiallyActiveEmptyField.sampleMean Y (fun _ n =>
      if remainderCapping C Y n then (1 : ℝ) else 0) = restCapMass C Y := by
    rw [PartiallyActiveEmptyField.sampleMean_source]
    unfold LambertDigits.Additive.Model.TameModel.restCapMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.remainderCapping
    split_ifs <;> rfl
  have hsq : PartiallyActiveEmptyField.sampleMean Y (fun _ n =>
      if squareError C Y n then (1 : ℝ) else 0) = squareMass C Y := by
    rw [PartiallyActiveEmptyField.sampleMean_source]
    unfold LambertDigits.Additive.Model.TameModel.squareMass
    apply sum_congr rfl
    intro n hn
    congr 1
    unfold LambertDigits.Additive.Model.TameModel.squareError
    split_ifs <;> rfl
  have hbad : (∑ s, initialWeight Y s * bad s) =
      2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) := by
    unfold bad
    simp_rw [mul_add, sum_add_distrib]
    rw [← sum_mul, initial_weight_sum, one_mul]
    rw [← hrst, ← hsq]
    unfold PartiallyActiveEmptyField.sampleMean
    simp only [mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hh := sum_le_sum (s := univ) (fun s _ => mul_le_mul_of_nonneg_left (hs s) (initial_weight_nonneg Y s))
  change restorationError d r C L Y η _ R theta ≤ _ at hh
  simp only [mul_add, sum_add_distrib] at hh
  rw [hbad] at hh
  exact hh

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
