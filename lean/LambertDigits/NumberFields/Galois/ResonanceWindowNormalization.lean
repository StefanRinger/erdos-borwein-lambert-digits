import LambertDigits.NumberFields.Galois.ResonanceCollisionModel

/-! # Exact normalization of the joint physical mark cells -/
noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveField

theorem cellCount_cast (r C G : ℕ) (Y η : ℝ) :
    ((cellCount r C Y η * G : ℕ) : ℝ) =
      (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) * ((r : ℝ) * G) := by
  rw [PartiallyActiveClassField.physical_cellCount]
  push_cast
  ring

theorem div_cellCount (r C G : ℕ) (Y η a : ℝ) :
    a / (cellCount r C Y η * G : ℕ) =
      (a / LambertDigits.Additive.Model.TameParameters.J C Y η) / ((r : ℝ) * G) := by
  rw [cellCount_cast, div_mul_eq_div_div]

theorem max_zero_div {a b : ℝ} (hb : 0 < b) : max 0 (a / b) = max 0 a / b := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right (div_nonneg ha hb.le), max_eq_right ha]
  · have ha' : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg ha' hb.le), max_eq_left ha', zero_div]

theorem I_cell_ratio (r C G : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y => (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      (cellCount r C Y η * G : ℕ)) l (𝓝 (1 / ((r : ℝ) * G))) := by
  simp_rw [div_cellCount]
  exact ((LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).mono_left hl).div_const _

theorem tendsto_div_cells {r C G : ℕ} {η : ℝ} {l : Filter ℝ}
    {f : ℝ → ℝ} (h : Tendsto (fun Y => f Y /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 0)) :
    Tendsto (fun Y => f Y / (cellCount r C Y η * G : ℕ)) l (𝓝 0) := by
  simp_rw [div_cellCount]
  simpa only [zero_div] using h.div_const ((r : ℝ) * G)

theorem tendsto_max_div_cells {r C G : ℕ} (hr : 0 < r) (hG : 0 < G)
    {η : ℝ} {l : Filter ℝ} {f : ℝ → ℝ}
    (h : Tendsto (fun Y => max 0 (f Y /
      LambertDigits.Additive.Model.TameParameters.J C Y η)) l (𝓝 0)) :
    Tendsto (fun Y => max 0 (f Y / (cellCount r C Y η * G : ℕ))) l (𝓝 0) := by
  have hp : (0 : ℝ) < (r : ℝ) * G :=
    mul_pos (by exact_mod_cast hr) (by exact_mod_cast hG)
  simp_rw [div_cellCount, max_zero_div hp]
  simpa only [zero_div] using h.div_const ((r : ℝ) * G)

#print axioms I_cell_ratio
#print axioms tendsto_max_div_cells
end LambertDigits.NumberFields.Galois.PartiallyActiveWindow
