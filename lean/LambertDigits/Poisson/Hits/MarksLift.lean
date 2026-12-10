import LambertDigits.Poisson.Hits.WindowMarks

/-! # Encoding fixed source marks in the type Fin(J·G) -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

/-- The mark of a cell is chosen before reading. -/
def marksCellLift {J G : ℕ} (label : Fin J → Fin G) (a : Fin J) : Fin (J * G) :=
  finProdFinEquiv (a, label a)

@[simp] theorem marks_projection_lift {J G : ℕ} (label : Fin J → Fin G) (a : Fin J) :
    marksCellProjection (marksCellLift label a) = a := by
  simp [marksCellLift, marksCellProjection]

theorem marks_cell_lift_injective {J G : ℕ} (label : Fin J → Fin G) :
    Function.Injective (marksCellLift label) := by
  intro a b h
  simpa only [marks_projection_lift] using congrArg marksCellProjection h

/-- The marked list alphabet, without additional hits. -/
def marksListLift {J G : ℕ} (label : Fin J → Fin G) (z : Finset (Fin J)) :
    Finset (Fin (J * G)) := z.image (marksCellLift label)

@[simp] theorem marks_list_projection_lift {J G : ℕ}
    (label : Fin J → Fin G) (z : Finset (Fin J)) :
    marksListProjection (marksListLift label z) = z := by
  simp [marksListProjection, marksListLift, image_image, Function.comp_def]

@[simp] theorem card_marks_list_lift {J G : ℕ} (label : Fin J → Fin G)
    (z : Finset (Fin J)) : (marksListLift label z).card = z.card := by
  exact card_image_of_injective _ (marks_cell_lift_injective label)

@[simp] theorem marks_list_lift_empty {J G : ℕ} (label : Fin J → Fin G) :
    marksListLift label ∅ = ∅ := by simp [marksListLift]

theorem marks_list_lift_projection_mem {J G : ℕ} {label : Fin J → Fin G}
    {z : Finset (Fin J)} {a : Fin (J * G)} (ha : a ∈ marksListLift label z) :
    marksCellProjection a ∈ z := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  simpa only [marks_projection_lift] using hb

theorem marks_list_lift_proj_inj_on {J G : ℕ} (label : Fin J → Fin G)
    (z : Finset (Fin J)) :
    Set.InjOn marksCellProjection (marksListLift label z : Set (Fin (J * G))) := by
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  simp only [marks_projection_lift] at hab
  exact congrArg (marksCellLift label) hab

/-- Marks may differ between distinct sources. -/
theorem marks_list_lift_inter_le {J G : ℕ} (label label' : Fin J → Fin G)
    (z z' : Finset (Fin J)) :
    (marksListLift label z ∩ marksListLift label' z').card ≤ (z ∩ z').card := by
  apply card_le_card_of_injOn marksCellProjection
  · intro a ha
    exact mem_inter.mpr ⟨marks_list_lift_projection_mem (mem_inter.mp ha).1,
      marks_list_lift_projection_mem (mem_inter.mp ha).2⟩
  · intro a ha b hb hab
    exact marks_list_lift_proj_inj_on label z (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab

#print axioms marks_list_lift_inter_le

end LambertDigits.Poisson.Hits
