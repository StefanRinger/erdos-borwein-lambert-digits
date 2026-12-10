import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ResonanceUWindowData
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointPairTransfer
import LambertDigits.NumberFields.Binary.Law.ResonanceUMoments
import LambertDigits.NumberFields.Galois.ResonanceWindowNormalization
import LambertDigits.Poisson.Hits.WindowRates

/-! # Joint original U-windows solely from the paper excess

A single source field carries all original residue classes. Its
target rates are the actual class densities; no type cutoff or
finer excess condition remains in the assumptions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem finite_windows_of_paperExcess {r : ℕ} (hr : 0 < r)
    (C R : ℕ) (hR : 0 < R) (hC : d.C ≤ (C : ℝ)) (htC : 2 * (t * DataSourceModel.bound d) ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        F Y = field d r C R Y (1 / 2) (goodClass C Y) K)
    (W : ℕ) (hW : 0 < W) (θ : ℝ → Fin (W * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (LambertDigits.Probability.Coupling.toCore (F Y))
      (fun _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y (1 / 2))
      (limitTarget d r C R Y (1 / 2)) (θ Y)) l (𝓝 0) := by
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hη1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hG := modulus_pos d r R
  have hdata := kernel_data_eventually d r C R hr hC (1 / 2) le_rfl hl F hmodel
  have hrates := WindowKernel.rates_of_budget d C (1 / 2) hη le_rfl hl F
    (hdata.mono fun _ h => h.2.2.2.2)
  have hfirst := first_moment d hr C R hC htC hη le_rfl hl F hmodel
  have hsecond := square_moment d hr C R hη hη1 hl F hmodel
  have hdifference : Tendsto (fun Y => ((F Y).fTarget (limitTarget d r C R Y (1 / 2)) -
      (F Y).qTarget (limitTarget d r C R Y (1 / 2))) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2)) l (𝓝 0) := by
    simpa only [sub_self, sub_div] using hfirst.sub hsecond
  have hpair := positive_pair_excess_of_paperExcess d r C R hr hR hC hl hex F hmodel
    (fun Y => limitTarget d r C R Y (1 / 2)) hsecond
  have hwidth := schema_eventually d r C R hr (1 / 2) W hW hl F hmodel
  apply LambertDigits.Poisson.Hits.window_error_tendsto_moments
    (I := fun Y => LambertDigits.Additive.Model.TameParameters.I C Y (1 / 2))
    (c := degree d C) (mStar := mStar)
    l (fun Y => LambertDigits.Probability.Coupling.toCore (F Y))
    (fun Y => arrayMultiplicity C Y (1 / 2) (goodClass C Y))
    ((t : ℝ) / r + 1) W ((1 / 2 : ℝ) / (((c ^ r) ^ R : ℕ) : ℝ))
    (1 / ((r : ℝ) * (((c ^ r) ^ R : ℕ) : ℝ)))
    (Nat.mul_pos hW hG) (by positivity) (by exact_mod_cast hW)
    (div_pos (by norm_num) (by exact_mod_cast hG))
    (fun Y _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y (1 / 2))
    (fun Y => limitTarget d r C R Y (1 / 2))
    (DataSourceModel.eta d) θ
  · exact hdata.mono fun _ h => LambertDigits.Probability.Coupling.geometry_to_core h.1
  · filter_upwards [(LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl]
      with Y hm
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.mul_pos (Nat.mul_pos hr (LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm)) hG
  · exact hdata.mono fun _ h => h.2.1
  · exact hdata.mono fun _ h => h.2.2.1
  · exact hdata.mono fun _ h => h.2.2.2.1
  · exact hwidth
  · exact Eventually.of_forall fun Y s a => (limitTarget_bounds d r C R Y (1 / 2) s a).1
  · exact Eventually.of_forall fun Y s a =>
      ((limitTarget_bounds d r C R Y (1 / 2) s a).2).trans (by linarith)
  · exact PartiallyActiveWindow.I_cell_ratio r C ((c ^ r) ^ R) hη hη1 hl
  · simpa only [LambertDigits.Probability.Coupling.to_core_Kbar,
      LambertDigits.NumberFields.Galois.PartiallyActiveField.cellCount, LambertDigits.NumberFields.Binary.Law.PartiallyActiveField.cellCount] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hrates.1)
  · simpa only [LambertDigits.Probability.Coupling.to_core_S2_star,
      LambertDigits.NumberFields.Galois.PartiallyActiveField.cellCount, LambertDigits.NumberFields.Binary.Law.PartiallyActiveField.cellCount] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hrates.2)
  · simpa only [LambertDigits.Probability.Coupling.to_core_Flambda, LambertDigits.Probability.Coupling.to_core_Qlambda,
      LambertDigits.NumberFields.Galois.PartiallyActiveField.cellCount, LambertDigits.NumberFields.Binary.Law.PartiallyActiveField.cellCount] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hdifference)
  · simpa only [LambertDigits.Probability.Coupling.to_core_P2, LambertDigits.Probability.Coupling.to_core_Qlambda,
      LambertDigits.NumberFields.Galois.PartiallyActiveField.cellCount, LambertDigits.NumberFields.Binary.Law.PartiallyActiveField.cellCount] using
      (PartiallyActiveWindow.tendsto_max_div_cells hr hG hpair)

theorem model_windows_of_paperExcess {r : ℕ} (hr : 0 < r)
    (C R : ℕ) (hR : 0 < R) (hC : d.C ≤ (C : ℝ)) (htC : 2 * (t * DataSourceModel.bound d) ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (W : ℕ) (hW : 0 < W) (θ : ℝ → Fin (W * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily
      (LambertDigits.Probability.Coupling.toCore (modelFamily d r C R Y (1 / 2)))
      (fun _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y (1 / 2))
      (limitTarget d r C R Y (1 / 2)) (θ Y)) l (𝓝 0) :=
  finite_windows_of_paperExcess d hr C R hR hC htC hl hex _
    ((modelFamily_eventually d r C R (1 / 2)).filter_mono hl) W hW θ

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUField
