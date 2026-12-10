import LambertDigits.NumberFields.Galois.ResonanceFilter
import LambertDigits.NumberFields.Galois.ResonanceEmptyAtom
import LambertDigits.NumberFields.Galois.ResonanceEmptyDensity

/-!
# The actual empty-cell field on integer heights

The cells are (word, height), with height ceil(z/r). The filter chosen
before reading removes exactly the sources with U(A/a)=0. The coupling,
initial weights, and entropy costs are the original ones. The reference
atom bound contains the required factor r.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Additive.Model.TameModel

variable {c t : ℕ} (d : PartiallyActiveData c t)

def sourceList (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    Finset (Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :=
  EmptyLists.list r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (PartiallyActiveField.kappa d Y s)
    (retained Y good s) i.val y

def sourceAlphabet (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) :
    Finset (Finset (Fin (LambertDigits.Additive.Model.TameParameters.J C Y η))) :=
  EmptyLists.alphabet r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (PartiallyActiveField.kappa d Y s)
    (retained Y good s) i.val

theorem sourceList_mem (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    sourceList d r C Y η good s i y ∈ sourceAlphabet d r C Y η good s i :=
  (EmptyLists.mem_alphabet_iff (by have := d.one_le_t; omega)).mpr ⟨y, rfl⟩

def wholeCell (C : ℕ) (Y η : ℝ)
    (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) : ℕ × ℕ :=
  ((cellsEncoding (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)).symm a).val

def keepSupport (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) : Prop :=
  d.unitMark (smallPartial Y s i.val / (wholeCell C Y η a).1) ≠ 0

def rawField (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (sourceAlphabet d r C Y η good)
    (sourceList_mem d r C Y η good)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _)

def field (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y) :=
  ListFilter.field (initialDistribution Y)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (sourceAlphabet d r C Y η good)
    (sourceList_mem d r C Y η good)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _) (keepSupport d C Y η)

theorem field_pi (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C Y η good K).π = initialWeight Y := rfl

theorem field_projection (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    isListProjection (field d r C Y η good K)
      (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
      (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
      (ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η)) :=
  ListFilter.projection _ _ _ _ _ (sourceList_mem d r C Y η good)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _) _

theorem rawField_geometry (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    Geometry (rawField d r C Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y + r) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) := by
  have hgeo := PartiallyActiveField.field_geometry d r C hr hC Y η hη hS hdQ good K
  apply EmptyLists.geometry_of_split hr (by have := d.one_le_t; omega)
    (fun _ ha => dilations_pos ha) Fin.val
    (PartiallyActiveField.kappa d Y) (retained Y good)
    (fun s v => d.largeExponent (D Y) (smallPartial Y s v))
    (fun s a v => d.smallExponent (D Y) (smallPartial Y s v / a)) _ _
    (fun _ _ => rfl) (fun _ _ => le_rfl) hgeo.sum hgeo.single
  · intro s a ha v hv hav
    exact d.exponent_div_split (small_partial_pos Y s v).ne' (dilations_pos ha)
      (dvd_small_partial Y s a v (hdQ a (dilations_pos ha) (dilations_le ha)) hav)
      (dilations_le ha) hS
  · intro s a ha v hv hav
    have hh := d.smallExponent_div_le (small_partial_pos Y s v).ne'
      (dvd_small_partial Y s a v (hdQ a (dilations_pos ha) (dilations_le ha)) hav) hS
    have hmul : d.C * (smallOmega (D Y) (smallPartial Y s v) : ℝ) ≤
        (C : ℝ) * smallBudget Y :=
      mul_le_mul hC (by exact_mod_cast hv.2.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast hh.trans (add_le_add le_rfl hmul)

theorem field_geometry (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    Geometry (field d r C Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y + r) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) :=
  ListFilter.geometry (rawField d r C Y η good K) _
    (rawField_geometry d r C hr hC Y η hη hS hdQ good K)
    (keepSupport d C Y η) (fun _ _ => rfl)

theorem field_atom (r C : ℕ) (hr : 0 < r) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hμ : 2 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C Y η good K).referenceHitMass s i a ≤
      (r : ℝ) * (2 / Real.sqrt (ActiveSourceModel.mean d.factors.P₀ Y)) := by
  have hm := (LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
    (ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η))
    (field_projection d r C Y η good K)
    (fun s => (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (ActiveSourceModel.budgetData (K s) _)).1)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _)).2
  intro s i a
  rw [hm]
  by_cases ha : keepSupport d C Y η s i a
  · simp only [ListFilter.list, Finset.mem_filter, ha, and_true]
    exact EmptyLists.list_reference_sum_le hr (by have := d.one_le_t; omega)
      (fun _ ha => dilations_pos ha) _ _ _ _ _ _ _ _ (by positivity)
      (fun y => ActiveSourceModel.budget_data_q_atom_le (K s) _ _
        (poisson_mass_le_two_div_sqrt hμ) i y) a
  · simp only [ListFilter.list, Finset.mem_filter, ha, and_false, if_false, tsum_zero]
    positivity

theorem field_budget_density (r C : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C Y η good K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (w Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val))
    (ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η))
    (field_projection d r C Y η good K)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _)
    (fun s i => read C Y η good s i.val)
    (fun s i => ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val)
    (fun s i hi => LambertDigits.Additive.Model.TameModel.read_has_divisor C Y η hη good s hi) (w Y)
    (fun s => ActiveSourceModel.budget_data_w_support (K s) _)
    (fun s => ActiveSourceModel.budget_data_w_unread (K s) _)
  intro i
  have hmod : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun a ha =>
    hdQ a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
  calc
    _ = ∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ *
        (if ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only [field, ListFilter.field, readFieldFromDiscreteLaws,
        initialDistribution, initialWeight]
      split_ifs <;> rfl
    _ ≤ divisorDensity (D Y) := (fin_mean_divisor_support (Q_pos Y) hmod i.val).le

#print axioms field_geometry
#print axioms field_atom
#print axioms field_budget_density

end LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
