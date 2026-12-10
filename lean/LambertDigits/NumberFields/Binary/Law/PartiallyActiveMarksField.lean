import LambertDigits.NumberFields.Galois.MarkedLists
import LambertDigits.NumberFields.Binary.Law.ResonanceField

/-! # A joint actual field of all finite source marks -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarkField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def data (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    ListData (Fin (Q Y)) (cellCount r C Y η) (k C Y) where
  π := initialDistribution Y
  P := fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X
  q := fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q
  A := sourceList d r C Y η good
  admissible := sourceAlphabet d r C Y η good
  mem := sourceList_mem d r C Y η good
  ll := fun s => DataSourceModel.budget_data_raw_ac d (K s) _

def field (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y) :=
  ((data d r C Y η good K).marked label).field

theorem field_geometry (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2) (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    Geometry (field d r C Y η good K label) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) :=
  (data d r C Y η good K).marked_geometry label
    (PartiallyActiveField.field_geometry d r C hr hC Y η hη hS hdQ good K)

theorem field_atom (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (hμ : 2 ≤ DataSourceModel.mean d Y) :
    ∀ s i a, (field d r C Y η good K label).referenceHitMass s i a ≤
      2 / Real.sqrt (DataSourceModel.mean d Y) := by
  let A := (data d r C Y η good K).marked label
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    A.field A.P A.q A.A A.projection
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (DataSourceModel.budgetData d (K s) _)).1
  · exact A.ll
  · apply (data d r C Y η good K).marked_one_read label
    intro s i a y y' hy hy'
    exact sourceList_one_read d r C Y η good s i hy hy'
  · positivity
  · intro s i y
    exact DataSourceModel.budget_data_q_atom_le d (K s) _ hμ i y

theorem field_budget_density (r C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    (field d r C Y η good K label).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) := by
  let A := (data d r C Y η good K).marked label
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    A.field (fun s => DataSourceModel.budgetData d (K s)
      (fun i => read C Y η good s i.val)) A.A A.projection A.ll
    (fun s i => read C Y η good s i.val)
    (fun s i => ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val)
    (fun s i hi => LambertDigits.Additive.Model.TameModel.read_has_divisor C Y η hη good s hi) (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y)
    (fun s => DataSourceModel.budget_data_w_support d (K s) _)
    (fun s => DataSourceModel.budget_data_w_unread d (K s) _)
  intro i
  have hmod : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun a ha =>
    hdQ a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
  calc
    _ = ∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ *
        (if ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only [A, data, ListData.marked, ListData.field,
        readFieldFromDiscreteLaws, initialDistribution, initialWeight]
      split_ifs <;> rfl
    _ ≤ divisorDensity (D Y) := (fin_mean_divisor_support (Q_pos Y) hmod i.val).le

/-- The complete source residue, fixed before the prime count is read. -/
def residueClassesLabel (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (a : Fin (cellCount r C Y η)) : Fin L :=
  let dz := ((cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y)).symm a).val
  ⟨((s.val + i.val) / dz.1) % L, Nat.mod_lt _ hL⟩

#print axioms field_geometry
#print axioms field_atom
#print axioms field_budget_density
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveMarkField
