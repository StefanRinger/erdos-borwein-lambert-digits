import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowMeans
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.NumberFields.Binary.Law.ResonanceWindowFamily

/-! # Vanishing absolute reconstruction error for the full vectors -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def restorationMajorant (r C R : ℕ) (η Y : ℝ) : ℝ :=
  2 * (4 / lambda Y ^ 4 + restCapMass C Y + squareMass C Y) +
    2 * badClassMass C Y + 4 * R * deletionMass C Y η +
    4 * R * PartiallyActiveEmptyField.outerMean d r C Y η

theorem restorationMajorant_tendsto (r C R : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (restorationMajorant d r C R η) atTop (𝓝 0) := by
  have hq : Tendsto (fun Y : ℝ => 4 / lambda Y ^ 4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 4
  have hh := (((hq.add (restCapMass_tendsto C)).add (squareMass_tendsto C)).const_mul 2).add
    ((badClassMass_tendsto C).const_mul 2)
  have hh' := hh.add ((deletionMass_tendsto C η hη (by linarith)).const_mul (4 * (R : ℝ)))
  unfold restorationMajorant
  simpa only [mul_zero, zero_add] using
    hh'.add ((PartiallyActiveEmptyField.outer_mean_tendsto_half d r C hC hC1 η hη hηhalf).const_mul (4 * (R : ℝ)))

theorem restorationError_eventually_le (r C L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (R : ℕ) (hR : 0 < R) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      ∀ theta : Fin (R * L) → ℝ,
      restorationError d r C L Y η
        (PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)) R theta ≤
        restorationMajorant d r C R η Y := by
  filter_upwards [LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    PartiallyActiveWindow.physical_window_width r C hr R, eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    fixedPeriod_dvd_quotient_eventually L hL, eventually_p_le_window_upper,
    P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)]
    with Y hmargin hwide hN hlam hnu hperiod hPU hS
  intro K theta
  have hJ := LambertDigits.Additive.Model.TameParameters.J_pos C Y hη (by linarith) hmargin
  have hJphys : 0 < cellCount r C Y η := by
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.mul_pos hr hJ
  have hdQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (by nlinarith [D_pos Y]))
  have hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y := by
    intro a ha
    simpa only [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (hdQ a ha)).mp
      (hperiod a (dilations_pos ha) (dilations_le ha))
  have hV : 0 < (PartiallyActiveWindow.windows r C L R Y η).card := by
    unfold PartiallyActiveWindow.windows
    rw [card_marked_window_family _ _ _ _ _ hL]
    have hd : (1 / 2 : ℝ) * cellCount r C Y η ≤
        ((windowFamily (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
          (r * ell Y) R).card : ℝ) := window_family_density _ _ _ _ hR hwide
    have hpos : (0 : ℝ) < cellCount r C Y η := by exact_mod_cast hJphys
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * cellCount r C Y η) hd)
  have ht := restorationError_transfer d r C L hL Y η K hdQ hPU
    (fun p hp => (Finset.le_sup (f := id) hp).trans hS) R hV theta
  have hd := deletionMean_le d r C hr Y η
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) hL
    (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) R hR hJ hwide
    (windowVectorTest theta) (fun _ => (norm_window_vector_test _ _).le)
  have ho := outsideMean_le d r C L hr hL hU Y η R hR hJphys hwide
    (windowVectorTest theta) (fun _ => (norm_window_vector_test _ _).le) hdQ hdQL
  unfold restorationMajorant
  linarith

/-- The whole restoration is uniform in scale-dependent Fourier vectors. -/
theorem restorationError_tendsto (r C L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => restorationError d r C L Y η (F Y) R (theta Y)) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => restorationError_nonneg d r C L Y η (F Y) R _)
    _ ((restorationMajorant_tendsto d r C R hC hC1 η hη hηhalf).mono_left hl)
  filter_upwards [hmodel,
    (restorationError_eventually_le d r C L hr hL hU η hη hηhalf R hR).filter_mono hl]
    with Y hF hbound
  obtain ⟨K, hK⟩ := hF
  rw [hK]
  exact hbound K (theta Y)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
