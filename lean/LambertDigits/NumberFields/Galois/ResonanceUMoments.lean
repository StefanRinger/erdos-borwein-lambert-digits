import LambertDigits.NumberFields.Galois.ResonanceUSingleMoments
import LambertDigits.NumberFields.Galois.ResonanceWindowFamily

/-! # Joint actual U-moments without a type cut

Marginalization serves only to evaluate an already joint field. At no
point is the source distribution replaced by a product.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveUField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Additive.Model.TameModel PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem limitTarget_bounds (r C R : ℕ) (Y η : ℝ) (s) (a) :
    0 ≤ limitTarget d r C R Y η s a ∧ limitTarget d r C R Y η s a ≤ (t:ℝ)/r :=
  PartiallyActiveClassField.limitTarget_bounds d _ _ _ _ _ _ _ _

theorem limit_f_target_sum (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C R Y η good K).fTarget (limitTarget d r C R Y η) =
      ∑ γ : Fin ((c^r)^R),
        (PartiallyActiveClassField.field d r C R γ.val Y η good K).fTarget
          (PartiallyActiveClassField.limitTarget d r C R γ.val Y η) := by
  have hh := (PartiallyActiveMarkField.data d r C Y η good K).joint_f_target_sum
    (keepSupport d r C Y η) (residueLabel d r C R Y η)
    (fun s (γ : Fin ((c^r)^R)) b => PartiallyActiveClassField.limitTarget d r C R γ.val Y η s b)
  simp only [classSlice_field_eq] at hh
  convert hh using 1
  rfl

theorem limit_q_target_sum (r C R : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C R Y η good K).qTarget (limitTarget d r C R Y η) =
      ∑ γ : Fin ((c^r)^R),
        (PartiallyActiveClassField.field d r C R γ.val Y η good K).qTarget
          (PartiallyActiveClassField.limitTarget d r C R γ.val Y η) := by
  have hh := (PartiallyActiveMarkField.data d r C Y η good K).joint_q_target_sum
    (keepSupport d r C Y η) (residueLabel d r C R Y η)
    (fun s (γ : Fin ((c^r)^R)) b => PartiallyActiveClassField.limitTarget d r C R γ.val Y η s b)
  simp only [classSlice_field_eq] at hh
  convert hh using 1
  rfl

def sliceFamily (r C R : ℕ) (η : ℝ)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (γ : Fin ((c^r)^R)) (Y : ℝ) :
    ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y) :=
  if h : ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y = field d r C R Y η (goodClass C Y) K then
    PartiallyActiveClassField.field d r C R γ.val Y η (goodClass C Y) (Classical.choose h)
  else PartiallyActiveWindow.nullField _ _ Y

theorem joint_slices_eventually (r C R : ℕ) (η : ℝ) {l : Filter ℝ}
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y = field d r C R Y η (goodClass C Y) K ∧
      ∀ γ : Fin ((c^r)^R), sliceFamily d r C R η F γ Y =
        PartiallyActiveClassField.field d r C R γ.val Y η (goodClass C Y) K := by
  filter_upwards [hmodel] with Y h
  exact ⟨Classical.choose h, Classical.choose_spec h, fun γ => by
    simp only [sliceFamily, dif_pos h]⟩

theorem first_moment {r : ℕ} (hr : 0<r) (C R : ℕ)
    (hC : d.C≤(C:ℝ)) (htC : 2*t≤C) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2)
    {l : Filter ℝ} (hl : l≤atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).fTarget (limitTarget d r C R Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l
        (𝓝 (2*∑ γ : Fin ((c^r)^R),d.collisionConstant r R γ.val)) := by
  have hslices := joint_slices_eventually d r C R η F hmodel
  have hclass (γ : Fin ((c^r)^R)) :=
    PartiallyActiveClassField.limit_first_moment d hr C R γ.val hC htC hη hηhalf hl
      (sliceFamily d r C R η F γ) (by
        filter_upwards [hslices] with Y hY
        obtain ⟨K,hK,hs⟩ := hY
        exact ⟨K,hs γ⟩)
  have hh := tendsto_finsetSum univ (fun γ _ => hclass γ)
  rw [← mul_sum] at hh
  apply hh.congr'
  filter_upwards [hslices] with Y hY
  obtain ⟨K,hK,hs⟩ := hY
  rw [hK, limit_f_target_sum, sum_div]
  exact sum_congr rfl (fun γ _ => by rw [hs γ])

theorem square_moment {r : ℕ} (hr : 0<r) (C R : ℕ)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) {l : Filter ℝ} (hl : l≤atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η*((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).qTarget (limitTarget d r C R Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l
        (𝓝 (2*∑ γ : Fin ((c^r)^R),d.collisionConstant r R γ.val)) := by
  have hslices := joint_slices_eventually d r C R η F hmodel
  have hclass (γ : Fin ((c^r)^R)) :=
    PartiallyActiveClassField.limit_square_moment d hr C R γ.val hη hη1 hl
      (sliceFamily d r C R η F γ) (by
        filter_upwards [hslices] with Y hY
        obtain ⟨K,hK,hs⟩ := hY
        rw [hs γ]
        exact fun _ => rfl)
  have hh := tendsto_finsetSum univ (fun γ _ => hclass γ)
  rw [← mul_sum] at hh
  apply hh.congr'
  filter_upwards [hslices] with Y hY
  obtain ⟨K,hK,hs⟩ := hY
  rw [hK, limit_q_target_sum, sum_div]
  exact sum_congr rfl (fun γ _ => by rw [hs γ])

#print axioms limit_f_target_sum
#print axioms limit_q_target_sum
#print axioms first_moment
#print axioms square_moment
end LambertDigits.NumberFields.Galois.PartiallyActiveUField
