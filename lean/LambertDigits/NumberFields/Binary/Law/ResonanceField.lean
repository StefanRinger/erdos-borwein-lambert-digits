import LambertDigits.NumberFields.Binary.Law.ResonanceGeometry
import LambertDigits.NumberFields.Binary.Law.DataSourceModel
import LambertDigits.Additive.Model.TameKernelBudget

/-!
# The actual reading field of partially active pure data

This construction replaces only the original model height and prime window.
The original class probabilities, the general list and entropy providers,
and the deletion rules are retained concretely.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Additive.Model.TameModel

variable {c t : ℕ} (d : PartiallyActiveData c t)

def cellCount (r C : ℕ) (Y η : ℝ) : ℕ :=
  (words Y η).card * (r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)

def kappa (Y : ℝ) (s : Fin (Q Y)) (a v : ℕ) : ℕ :=
  d.exponent (smallPartial Y s v / a)

def sourceList (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) : Finset (Fin (cellCount r C Y η)) :=
  PureLists.list r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (kappa d Y s)
    (retained Y good s) i.val y

def sourceAlphabet (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) : Finset (Finset (Fin (cellCount r C Y η))) :=
  PureLists.alphabet r (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (kappa d Y s)
    (retained Y good s) i.val

theorem sourceList_mem (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    sourceList d r C Y η good s i y ∈ sourceAlphabet d r C Y η good s i :=
  PureLists.list_mem_alphabet _ _ _ _ _ _ _ _ _ _ _

theorem sourceList_one_read (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) {a : Fin (cellCount r C Y η)} {y y' : ℕ}
    (hy : a ∈ sourceList d r C Y η good s i y)
    (hy' : a ∈ sourceList d r C Y η good s i y') : y = y' :=
  PureLists.list_one_read_per_cell (by have := d.one_le_t; omega)
    (fun a ha => dilations_pos ha) hy hy'

def field (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (sourceAlphabet d r C Y η good)
    (sourceList_mem d r C Y η good)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _)

theorem field_projection (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    isListProjection (field d r C Y η good K)
      (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
      (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
      (sourceList d r C Y η good) :=
  read_field_from_discrete_laws_is_list_projection (initialDistribution Y)
    _ _ _ _ (sourceList_mem d r C Y η good)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _)

theorem field_geometry (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    Geometry (field d r C Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) := by
  apply d.geometry_partially_active_array hr hC
    (fun _ ha => dilations_pos ha) (fun _ ha => dilations_le ha)
    (dilations_subset_half (D Y) hη) hS Fin.val good (smallPartial Y)
    (fun s v => (small_partial_pos Y s v).ne')
    (fun s a ha v hav => dvd_small_partial Y s a v
      (hdQ a (dilations_pos ha) (dilations_le ha)) hav)
  intro s i
  rfl

theorem field_atom (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hμ : 2 ≤ DataSourceModel.mean d Y) :
    ∀ s i a, (field d r C Y η good K).referenceHitMass s i a ≤
      2 / Real.sqrt (DataSourceModel.mean d Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (field_projection d r C Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (DataSourceModel.budgetData d (K s) _)).1
  · intro s
    exact DataSourceModel.budget_data_raw_ac d (K s) _
  · exact sourceList_one_read d r C Y η good
  · positivity
  · intro s i y
    exact DataSourceModel.budget_data_q_atom_le d (K s) _ hμ i y

/-- The entropy only pays for sites carrying a possible original incidence. -/
theorem field_budget_density (r C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C Y η good K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val))
    (sourceList d r C Y η good) (field_projection d r C Y η good K)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _)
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
      dsimp only [field, readFieldFromDiscreteLaws, initialDistribution, initialWeight]
      split_ifs <;> rfl
    _ ≤ divisorDensity (D Y) := (fin_mean_divisor_support (Q_pos Y) hmod i.val).le

#print axioms field_geometry
#print axioms field_atom
#print axioms field_budget_density

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
