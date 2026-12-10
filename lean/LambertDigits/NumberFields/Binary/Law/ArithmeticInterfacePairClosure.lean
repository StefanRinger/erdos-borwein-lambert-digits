import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfacePairRates

/-! # Actual pair transfer at all scales for every positive slope -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_Ptwo_transfer_J (r C R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    (field d r C R γ Y η (goodClass C Y) K).Ptwo / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
      pairFactor C η Y * d.collisionMean r R γ η Y + pairError d C η Y := by
  have hIr : (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hh := mul_le_mul_of_nonneg_right
    (field_Ptwo_transfer_normalized d r C R γ hr hC Y η K hI hN hdQ hPU hS)
    (show (0 : ℝ) ≤ (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η by positivity)
  calc
    _ = ((field d r C R γ Y η (goodClass C Y) K).Ptwo /
        LambertDigits.Additive.Model.TameParameters.I C Y η) *
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hIr]
    _ ≤ _ := hh
    _ = _ := by unfold pairFactor pairError; ring

/-- The coefficient of collisionMean is retained exactly; no boundedness
of this arithmetic statistic is assumed in replacing it by an additive error. -/
theorem field_Ptwo_transfer_eventually (r C R γ : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      (field d r C R γ Y η (goodClass C Y) K).Ptwo / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        pairFactor C η Y * d.collisionMean r R γ η Y + pairError d C η Y := by
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    eventually_four_Q_le_N, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper,
    P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)]
      with Y hm hN hlam hnu hPU hP
  intro K
  have hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η := by
    apply Nat.mul_pos (M_pos Y hη (by linarith : η ≤ 1))
    unfold LambertDigits.Additive.Model.TameParameters.LPrime
    omega
  have hdQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (by nlinarith [D_pos Y]))
  exact field_Ptwo_transfer_J d r C R γ hr hC Y η K hI hN hdQ hPU
    (fun p hp => (Finset.le_sup (f := id) hp).trans hP)

theorem actual_pair_transfer (r C R γ : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (pairFactor C η) atTop (𝓝 2) ∧
    Tendsto (pairError d C η) atTop (𝓝 0) ∧
    (∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      (field d r C R γ Y η (goodClass C Y) K).Ptwo / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        pairFactor C η Y * d.collisionMean r R γ η Y + pairError d C η Y) := by
  have hCpos : 0 < C := by
    have hh : (1 : ℝ) ≤ C := d.one_le_C.trans hC
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh)
  exact ⟨pairFactor_tendsto C hη hηhalf, pairError_tendsto d C hCpos hη hηhalf,
    field_Ptwo_transfer_eventually d r C R γ hr hC η hη hηhalf⟩

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
