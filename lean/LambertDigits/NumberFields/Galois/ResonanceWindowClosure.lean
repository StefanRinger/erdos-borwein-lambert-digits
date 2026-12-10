import LambertDigits.NumberFields.Galois.ResonanceWindowBound
import LambertDigits.NumberFields.Galois.WindowKernelRates

/-! # Finite joint window import with only genuine P2 input -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem finite_marked_window_error_tendsto {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (C : ℕ) (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (hpair : Tendsto (fun Y => max 0 (((F Y).Ptwo -
      (F Y).qTarget (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (LambertDigits.Probability.Coupling.toCore (F Y))
      (fun _ => windows r C L R Y η) (ResidueClassField.target (t := t) r C L Y η) (θ Y))
        l (𝓝 0) := by
  have hg := WindowKernel.marked_geometry_reference d r C L hr hC η hηhalf hl
    (fun Y => PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) F hmodel
  have hrate := WindowKernel.marked_rates d r C L η hη hηhalf hl
    (fun Y => PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) F hmodel
  exact window_limit_of_kernel_inputs d hr hL htL hdiv C hC htC hη hηhalf hl F hmodel
    (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2.1)
    (hg.mono fun _ h => h.2.2.1) (hg.mono fun _ h => h.2.2.2)
    hrate.1 hrate.2 hpair R hR θ

theorem modelFamily_window_error_tendsto {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n) (C : ℕ) (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (hpair : Tendsto (fun Y => max 0
      (((modelFamily d r C Y η (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).Ptwo -
        (modelFamily d r C Y η (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).qTarget
          (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (θ : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily
      (LambertDigits.Probability.Coupling.toCore (modelFamily d r C Y η
        (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)))
      (fun _ => windows r C L R Y η) (ResidueClassField.target (t := t) r C L Y η) (θ Y))
        l (𝓝 0) :=
  finite_marked_window_error_tendsto d hr hL htL hdiv C hC htC hη hηhalf hl _
    ((modelFamily_eventually d r C η
      (fun Y => PartiallyActiveMarkField.residueClassesLabel r C L hL Y η)).filter_mono hl)
    hpair R hR θ

#print axioms finite_marked_window_error_tendsto
#print axioms modelFamily_window_error_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveWindow
