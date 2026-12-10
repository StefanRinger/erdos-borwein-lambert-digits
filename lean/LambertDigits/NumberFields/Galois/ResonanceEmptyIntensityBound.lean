import LambertDigits.NumberFields.Galois.ResonanceEmptyIntensity

/-! # Uniform upper intensity bound δ+o(1), without an additional distribution assumption -/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem field_b_eventually_le_density (r C : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        (field d r C Y η good K).b ≤ d.supportDensity + ε := by
  have hratio : Tendsto (fun Y =>
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
        (d.supportDensity + ε / 2)) atTop (𝓝 (d.supportDensity + ε / 2)) := by
    simpa only [one_mul] using
      (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη0 hη1).mul_const (d.supportDensity + ε / 2)
  filter_upwards [d.initialClippedSupportMean_uniform r (ε / 2) (by positivity),
    hratio.eventually (ge_mem_nhds (by linarith : d.supportDensity + ε / 2 < d.supportDensity + ε)),
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hmean hratioY hlam hnu
  intro good K
  apply (field_b_le_density_error d r C Y η (ε / 2) ?_ ?_ good K).trans hratioY
  · intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  · intro a ha j
    have hh := (abs_lt.mp (hmean a (dilations_pos ha) (dilations_le ha) j)).2
    linarith

#print axioms field_b_eventually_le_density
end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
