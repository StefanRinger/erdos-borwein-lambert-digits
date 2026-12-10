

import LambertDigits.NumberFields.Galois.ResonanceEmptyModel
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceExteriorRates
import LambertDigits.Additive.Model.TameExceptionRates

/-! # Theorem,(iii): full empty heights without a correlation import

The model lower bound is transferred to the original dyadic counter
through the actual source coupling, source marks, deletion, right
exterior sources, and the unchanged undilation.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def restorationError (r C : ℕ) (η Y : ℝ) : ℝ :=
  outerMean d r C Y η + badClassMass C Y + deletionMass C Y η +
    restCapMass C Y + squareMass C Y + 4 / lambda Y ^ 4

theorem restorationError_tendsto (r C : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    Tendsto (restorationError d r C η) atTop (𝓝 0) := by
  have hq : Tendsto (fun Y : ℝ => 4 / lambda Y ^ 4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 4
  change Tendsto (fun Y => outerMean d r C Y η + badClassMass C Y + deletionMass C Y η +
    restCapMass C Y + squareMass C Y + 4 / lambda Y ^ 4) atTop (𝓝 0)
  simpa only [zero_add] using
    (((((outerMean_tendsto d r C hC hC1 η hη0 hη1).add (badClassMass_tendsto C)).add
      (deletionMass_tendsto C η hη0 (by linarith))).add (restCapMass_tendsto C)).add
        (squareMass_tendsto C)).add hq

theorem emptyIndicator_dyadicMean (r : ℕ) (Y : ℝ) :
    dyadicMean (emptyIndicator d r) Y = (dyadicCount (d.EmptyHeight r) Y : ℝ) / Y := by
  unfold dyadicMean intervalSum emptyIndicator dyadicCount
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem actual_void_eventually (r C : ℕ) (hr : 0 < r)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (-d.supportDensity) - ε - 4 * η ≤ dyadicMean (emptyIndicator d r) Y := by
  have hC' : d.C ≤ (C : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d.initialExponent]
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hηone : η ≤ 1 := by linarith
  obtain ⟨YK, hYK, hK⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  have hmodel := model_void_eventually d r C hr hC' hη0 hηhalf (ε / 2) (by linarith)
  have herr : Tendsto (fun Y : ℝ => restorationError d r C η Y + 3 / Y +
      positionsTransferError Y) atTop (𝓝 0) := by
    have hthree : Tendsto (fun Y : ℝ => 3 / Y) atTop (𝓝 0) := tendsto_id.const_div_atTop 3
    simpa only [zero_add] using
      ((restorationError_tendsto d r C hC hC1 η hη0 hη1).add hthree).add
        positions_transfer_error_tendsto
  filter_upwards [hmodel, herr.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    eventually_ge_atTop YK, eventually_gt_atTop (0 : ℝ),
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C, eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper, P_tendsto.eventually_ge_atTop (d.factors.S₀.sup id)]
    with Y hm he hY hY0 hmargin hN hlam hnu hPU hP
  let K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s :=
    fun s => Classical.choice (hK Y hY s)
  have hdQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (by nlinarith [D_pos Y]))
  have hrestore := restoration_finite d r C hr Y η
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) K hdQ hPU
    (fun p hp => (Finset.le_sup (f := id) hp).trans hP)
  have hposition := arith_cell_mean_le_dyadic_mean (emptyIndicator d r) C
    (fun n => by unfold emptyIndicator; split_ifs <;> norm_num)
    (fun n => by unfold emptyIndicator; split_ifs <;> norm_num)
    hY0 hη0 hηone hmargin
  have hlow := hm (goodClass C Y) K
  unfold restorationError at he
  linarith

end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The full dyadic lower bound for the literal integer heights, for every
positive active density; no TT/SW/Khale or additional proposition input. -/
theorem dyadic_empty_sites_partially_active (r : ℕ) (hr : 1 ≤ r) :
    d.dyadicEmptySitesLowerBound r := by
  intro ε hε
  let C : ℕ := ⌈(d.initialExponent : ℝ) + d.C⌉₊ + 1
  have hC1 : 1 ≤ C := by dsimp [C]; omega
  have hC : (d.initialExponent : ℝ) + d.C ≤ C := by
    have hh := Nat.le_ceil ((d.initialExponent : ℝ) + d.C)
    dsimp only [C]
    push_cast
    linarith
  let η : ℝ := min (ε / 16) (1 / 8)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 4 := (min_le_right _ _).trans (by norm_num)
  have hηε : 4 * η ≤ ε / 4 := by have := min_le_left (ε / 16) (1 / 8 : ℝ); dsimp [η]; linarith
  have hh := PartiallyActiveEmptyField.actual_void_eventually d r C (by omega) hC hC1 η hη0 hη1
    (ε / 2) (by positivity)
  have hbound : ∀ᶠ Y : ℝ in atTop,
      (Real.exp (-d.supportDensity) - ε) * Y ≤ (dyadicCount (d.EmptyHeight r) Y : ℝ) := by
    filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    rw [PartiallyActiveEmptyField.emptyIndicator_dyadicMean] at hY
    have hb : Real.exp (-d.supportDensity) - ε ≤
        (dyadicCount (d.EmptyHeight r) Y : ℝ) / Y := by linarith
    exact (le_div_iff₀ hY0).mp hb
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hbound
  exact ⟨max 1 Y₀, le_max_left _ _, fun Y hY => hY₀ Y ((le_max_right _ _).trans hY)⟩

theorem natural_empty_sites_partially_active (r : ℕ) (hr : 1 ≤ r) :
    d.naturalEmptySitesLowerBound r :=
  d.natural_empty_sites_of_dyadic r (d.dyadic_empty_sites_partially_active r hr)

#print axioms dyadic_empty_sites_partially_active
#print axioms natural_empty_sites_partially_active
end LambertDigits.NumberFields.Galois.PartiallyActiveData
