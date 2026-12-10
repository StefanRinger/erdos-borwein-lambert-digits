

import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceWindowRestorationRates
import LambertDigits.NumberFields.Galois.ResonanceWindowClosure
import LambertDigits.Partial.ActiveLowProxy

/-! # Actual joint FinL windows from the established model kernel -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def targetKernel (r C L : ℕ) (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * L)) (theta : Fin R → ℝ) : ℂ :=
  Complex.exp (∑ j, (ResidueClassField.target (t := t) r C L Y η s (v j) : ℂ) *
    (Complex.exp (Complex.I * (theta j : ℂ)) - 1))

/-- Absolute error before the initial-class and window averages. -/
def sourceError (r C L : ℕ) (Y η : ℝ) (R : ℕ) (theta : Fin (R * L) → ℝ) : ℝ :=
  ∑ s, initialWeight Y s *
    ((∑ v ∈ PartiallyActiveWindow.windows r C L R Y η,
      ‖fullWindowChar d r C L Y η s v theta - targetKernel (t := t) r C L Y η s v theta‖) /
      (PartiallyActiveWindow.windows r C L R Y η).card)

theorem sourceError_nonneg (r C L : ℕ) (Y η : ℝ) (R : ℕ) (theta : Fin (R * L) → ℝ) :
    0 ≤ sourceError d r C L Y η R theta := by
  exact sum_nonneg fun s hs => mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem sourceError_le (r C L : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hπ : ∀ s, F.π s = initialWeight Y s) (R : ℕ) (theta : Fin (R * L) → ℝ) :
    sourceError d r C L Y η R theta ≤ restorationError d r C L Y η F R theta +
      windowErrorFamily (LambertDigits.Probability.Coupling.toCore F) (fun _ => PartiallyActiveWindow.windows r C L R Y η)
        (ResidueClassField.target (t := t) r C L Y η) theta := by
  unfold sourceError restorationError windowErrorFamily
  simp only [LambertDigits.Probability.Coupling.to_core_pi, hπ]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  rw [← mul_add, ← add_div, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v hv
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (fullWindowChar d r C L Y η s v theta)
    ((LambertDigits.Probability.Coupling.toCore F).windowChar s v theta)
    (targetKernel (t := t) r C L Y η s v theta)
  rw [norm_sub_rev (fullWindowChar d r C L Y η s v theta)
    ((LambertDigits.Probability.Coupling.toCore F).windowChar s v theta)] at hh
  exact hh

theorem sourceError_tendsto_of_kernel (r C L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin (R * L) → ℝ)
    (hkernel : Tendsto (fun Y => windowErrorFamily (LambertDigits.Probability.Coupling.toCore (F Y))
      (fun _ => PartiallyActiveWindow.windows r C L R Y η)
      (ResidueClassField.target (t := t) r C L Y η) (theta Y)) l (𝓝 0)) :
    Tendsto (fun Y => sourceError d r C L Y η R (theta Y)) l (𝓝 0) := by
  have hrst := restorationError_tendsto d r C L hr hL hU hC hC1 hη hηhalf hl F hmodel R hR theta
  apply squeeze_zero' (Eventually.of_forall fun Y => sourceError_nonneg d r C L Y η R _)
    _ (by simpa only [zero_add] using hrst.add hkernel)
  filter_upwards [hmodel] with Y hF
  obtain ⟨K, hK⟩ := hF
  apply sourceError_le d r C L Y η (F Y) _ R (theta Y)
  intro s
  rw [hK]
  rfl

/-- The only remaining analytic input is the actual common-field P2 excess;
all source restoration is proved, simultaneously in every Fourier vector. -/
theorem actual_joint_windows_tendsto {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (hdiv : ∀ n : ℕ, t ∣ d.exponent n)
    (hU : ∀ q : ℕ, 0 < q → d.unitMark q ≠ 0)
    (C : ℕ) (hC : (d.initialExponent : ℝ) + d.C ≤ C) (htC : 2 * t ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (hpair : Tendsto (fun Y => max 0 (((F Y).Ptwo -
      (F Y).qTarget (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => sourceError d r C L Y η R (theta Y)) l (𝓝 0) := by
  have hC' : d.C ≤ (C : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d.initialExponent]
  have hC1 : 1 ≤ C := by have ht := d.one_le_t; omega
  exact sourceError_tendsto_of_kernel d r C L hr hL hU hC hC1 hη hηhalf hl F hmodel R hR theta
    (PartiallyActiveWindow.finite_marked_window_error_tendsto d hr hL htL hdiv C hC' htC
      hη (by linarith) hl F hmodel hpair R hR theta)

/-- The active proxy needs no support or exponent-divisibility assumption. -/
theorem active_joint_windows_tendsto {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (C : ℕ) (htC : 2 * t ≤ C)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y η * L) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveMarkField.field d.activeOmegaData r C Y η (goodClass C Y) K
          (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η))
    (hpair : Tendsto (fun Y => max 0 (((F Y).Ptwo -
      (F Y).qTarget (ResidueClassField.target (t := t) r C L Y η)) /
        LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin (R * L) → ℝ) :
    Tendsto (fun Y => sourceError d.activeOmegaData r C L Y η R (theta Y)) l (𝓝 0) := by
  apply actual_joint_windows_tendsto d.activeOmegaData hr hL htL
    (fun n => by rw [d.active_omega_data_exponent]; exact dvd_mul_right _ _)
    (fun q _ => by simp) C _ htC hη hηhalf hl F hmodel hpair R hR theta
  have ht : t ≤ C := by omega
  simpa only [PartiallyActiveData.initialExponent, PartiallyActiveData.activeOmegaData,
    PartiallyActiveData.activeOmegaFactors, sum_empty, Nat.cast_zero, zero_add] using
      (show (t : ℝ) ≤ C by exact_mod_cast ht)

#print axioms sourceError_le
#print axioms sourceError_tendsto_of_kernel
#print axioms actual_joint_windows_tendsto
#print axioms active_joint_windows_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
