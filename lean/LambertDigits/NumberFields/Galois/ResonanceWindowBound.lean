import LambertDigits.NumberFields.Galois.ResonanceWindowFamily
import LambertDigits.NumberFields.Galois.ResonanceWindowNormalization
import LambertDigits.NumberFields.Galois.ResonanceResidueClassesFirstMoment
import LambertDigits.NumberFields.Galois.ResonanceResidueClassesMoments
import LambertDigits.Poisson.Hits.WindowRates

/-! # The joint finite window law from the actual pair excess -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The analytic input is the positive excess of the one joint marked
field. The first and second target moments are proved inside this adapter.
The separate kernel inputs are supplied by the actual budget estimates. -/
theorem window_limit_of_kernel_inputs {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (C : ℕ) (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (hgeo : ∀ᶠ Y in l, Geometry (F Y) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (degree d C Y) (mStar Y) (arrayMultiplicity C Y η (goodClass C Y)))
    (heta0 : ∀ᶠ Y in l, 0 < ActiveSourceModel.eta d.factors.P₀ Y)
    (heta6 : ∀ᶠ Y in l, ActiveSourceModel.eta d.factors.P₀ Y ≤ Real.exp (-6))
    (href : ∀ᶠ Y in l, ∀ s i a, (F Y).referenceHitMass s i a ≤
      ActiveSourceModel.eta d.factors.P₀ Y)
    (hK : Tendsto (fun Y => (degree d C Y : ℝ) * (F Y).Kbar /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0))
    (hS2 : Tendsto (fun Y => (F Y).s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (mStar Y) (ActiveSourceModel.eta d.factors.P₀ Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0))
    (hpair : Tendsto (fun Y => max 0 (((F Y).Ptwo -
      (F Y).qTarget (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (LambertDigits.Probability.Coupling.toCore (F Y))
      (fun _ => windows r C L R Y η) (ResidueClassField.target (t := t) r C L Y η) (θ Y))
        l (𝓝 0) := by
  have hη1 : η ≤ 1 := by linarith
  have hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s = initialWeight Y s := by
    filter_upwards [hmodel] with Y hY
    obtain ⟨K, hFY⟩ := hY
    rw [hFY]
    intro s
    rfl
  have hfirst := ResidueClassField.first_moment d hr hL htL hdiv C hC htC hη hηhalf hl F hmodel
  have hsecond := ResidueClassField.square_moment hr d.one_le_t hL C hη hη1 hl F hπ
  have hdifference : Tendsto (fun Y => ((F Y).fTarget
      (ResidueClassField.target (t := t) r C L Y η) -
      (F Y).qTarget (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0) := by
    simpa only [sub_self, sub_div] using hfirst.sub hsecond
  have hwidth := schema_eventually d r C hr hL η R hR hl
    (fun Y => PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) F hmodel
  apply LambertDigits.Poisson.Hits.window_error_tendsto_moments
    (I := fun Y => LambertDigits.Additive.Model.TameParameters.I C Y η)
    (c := degree d C) (mStar := mStar)
    l (fun Y => LambertDigits.Probability.Coupling.toCore (F Y))
    (fun Y => arrayMultiplicity C Y η (goodClass C Y))
    ((t : ℝ) / (r * L) + 1) R ((1 / 2 : ℝ) / L) (1 / ((r : ℝ) * L))
    (Nat.mul_pos hR hL) (by positivity) (by exact_mod_cast hR)
    (div_pos (by norm_num) (by exact_mod_cast hL))
    (fun Y _ => windows r C L R Y η) (fun Y => ResidueClassField.target (t := t) r C L Y η)
    (ActiveSourceModel.eta d.factors.P₀) θ
  · filter_upwards [hgeo] with Y hY
    exact LambertDigits.Probability.Coupling.geometry_to_core hY
  · filter_upwards [(LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl] with Y hm
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.mul_pos (Nat.mul_pos hr (LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm)) hL
  · exact heta0
  · exact heta6
  · filter_upwards [href] with Y hY
    exact hY
  · exact hwidth
  · exact Eventually.of_forall (fun Y s a => (ResidueClassField.target_bounds r C L Y η s a).1)
  · exact Eventually.of_forall (fun Y s a =>
      ((ResidueClassField.target_bounds r C L Y η s a).2).trans (by linarith))
  · exact I_cell_ratio r C L hη hη1 hl
  · simpa only [LambertDigits.Probability.Coupling.to_core_Kbar] using (tendsto_div_cells (r := r) (C := C) (G := L) hK)
  · simpa only [LambertDigits.Probability.Coupling.to_core_S2_star] using (tendsto_div_cells (r := r) (C := C) (G := L) hS2)
  · simpa only [LambertDigits.Probability.Coupling.to_core_Flambda, LambertDigits.Probability.Coupling.to_core_Qlambda] using
      (tendsto_div_cells (r := r) (C := C) (G := L) hdifference)
  · simpa only [LambertDigits.Probability.Coupling.to_core_P2, LambertDigits.Probability.Coupling.to_core_Qlambda] using
      (tendsto_max_div_cells hr hL hpair)

#print axioms window_limit_of_kernel_inputs
end LambertDigits.NumberFields.Galois.PartiallyActiveWindow
