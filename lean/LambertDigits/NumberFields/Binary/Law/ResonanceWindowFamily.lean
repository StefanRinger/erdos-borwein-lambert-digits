import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceWindowSchema

/-! # Total joint mark fields before and after the coupling threshold -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def nullField (J k : ℕ) (Y : ℝ) : ReadField (Fin (Q Y)) J k where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by intro s i z hz; simp only [mem_singleton] at hz; simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

def modelFamily (r C : ℕ) {G : ℕ} (Y η : ℝ)
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) then
    PartiallyActiveMarkField.field d r C Y η (goodClass C Y) (Classical.choice h) label
  else nullField _ _ Y

theorem modelFamily_pi (r C : ℕ) {G : ℕ} (Y η : ℝ)
    (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) : (modelFamily d r C Y η label).π s = initialWeight Y s := by
  unfold modelFamily
  split <;> rfl

theorem modelFamily_eventually (r C : ℕ) {G : ℕ} (η : ℝ)
    (label : ∀ Y, Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
        modelFamily d r C Y η (label Y) =
          PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K (label Y) := by
  obtain ⟨Y₀, _, hY₀⟩ := DataSourceModel.coupling_threshold d C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [modelFamily, dif_pos h]⟩

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindow
