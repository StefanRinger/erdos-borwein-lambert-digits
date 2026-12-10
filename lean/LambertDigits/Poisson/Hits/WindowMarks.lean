import LambertDigits.Probability.Data
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Simultaneous windows of all marks

An unmarked cell a is refined to `(a,γ)`. For each of its R heights,
a window contains all G marks. Its length is R·G; the window density
is divided by G, while overlap is unchanged.

For the hypothetical single-hit property, it suffices that forgetting
the mark sends every admissible marked list to an admissible height
list, and that this projection is injective on each individual list.
Both conditions concern all hypothetical reading values, not just
actually realized paths.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

def marksCellProjection {J G : ℕ} (a : Fin (J * G)) : Fin J :=
  (finProdFinEquiv.symm a).1

def marksListProjection {J G : ℕ} (z : Finset (Fin (J * G))) : Finset (Fin J) :=
  z.image marksCellProjection

/-- All marks are included at each of the prescribed heights. -/
def windowWithMarks {J R G : ℕ} (w : Fin R → Fin J) : Fin (R * G) → Fin (J * G) :=
  fun j => finProdFinEquiv (w (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)

@[simp] theorem window_with_marks_pair {J R G : ℕ} (w : Fin R → Fin J)
    (j : Fin R) (gamma : Fin G) :
    windowWithMarks w (finProdFinEquiv (j, gamma)) = finProdFinEquiv (w j, gamma) := by
  simp [windowWithMarks]

@[simp] theorem marks_projection_window {J R G : ℕ} (w : Fin R → Fin J)
    (j : Fin (R * G)) :
    marksCellProjection (windowWithMarks w j) = w (finProdFinEquiv.symm j).1 := by
  simp [marksCellProjection, windowWithMarks]

theorem window_with_marks_distinct {J R G : ℕ} {w : Fin R → Fin J}
    (hw : Function.Injective w) : Function.Injective (windowWithMarks (G := G) w) := by
  intro j j' h
  have hp := finProdFinEquiv.injective h
  have hi : (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j').1 :=
    hw (congrArg Prod.fst hp)
  have hg : (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm j').2 :=
    congrArg (fun a : Fin J × Fin G => a.2) hp
  exact finProdFinEquiv.symm.injective (Prod.ext hi hg)

theorem window_with_marks_injective {J R G : ℕ} (hG : 0 < G) :
    Function.Injective (windowWithMarks (J := J) (R := R) (G := G)) := by
  intro w w' h
  funext j
  have he := congrFun h (finProdFinEquiv (j, (⟨0, hG⟩ : Fin G)))
  have hp := congrArg marksCellProjection he
  simpa only [marks_projection_window, Equiv.symm_apply_apply] using hp

theorem window_with_marks_contains {J R G : ℕ} (w : Fin R → Fin J)
    (a : Fin (J * G)) :
    (∃ j, windowWithMarks w j = a) ↔ ∃ j, w j = marksCellProjection a := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(finProdFinEquiv.symm j).1, by
      simpa only [marks_projection_window] using congrArg marksCellProjection hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨finProdFinEquiv (j, (finProdFinEquiv.symm a).2), ?_⟩
    rw [window_with_marks_pair, hj]
    exact finProdFinEquiv.apply_symm_apply a

theorem window_with_marks_overlap {J R G : ℕ} (hG : 0 < G)
    (V : Finset (Fin R → Fin J)) (a : Fin (J * G)) :
    ((V.image (windowWithMarks (G := G))).filter fun w => ∃ j, w j = a).card =
      (V.filter fun w => ∃ j, w j = marksCellProjection a).card := by
  rw [filter_image]
  simp_rw [window_with_marks_contains]
  exact card_image_of_injective _ (window_with_marks_injective hG)

/-- Lifting changes neither the window count nor any initial class. -/
def windowSchemeWithMarks {S : Type*} [Fintype S] {J k R G : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (Fmark : LambertDigits.Probability.ReadField S (J * G) k)
    {kappa bw : ℝ} (W : LambertDigits.Probability.WindowScheme F R kappa bw) (hG : 0 < G)
    (hzul : ∀ s i z, z ∈ Fmark.admissible s i → marksListProjection z ∈ F.admissible s i)
    (hinj : ∀ s i z, z ∈ Fmark.admissible s i → Set.InjOn marksCellProjection (z : Set (Fin (J * G)))) :
    LambertDigits.Probability.WindowScheme Fmark (R * G) (kappa / G) bw where
  window := fun s => (W.window s).image (windowWithMarks (G := G))
  distinct := by
    intro s w hw
    obtain ⟨w0, hw0, rfl⟩ := mem_image.mp hw
    exact window_with_marks_distinct (W.distinct s w0 hw0)
  density := by
    intro s
    rw [card_image_of_injective _ (window_with_marks_injective hG)]
    have hG0 : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
    have he : (kappa / (G : ℝ)) * (J * G : ℕ) = kappa * (J : ℝ) := by
      rw [Nat.cast_mul]
      field_simp
    rw [he]
    exact W.density s
  overlap := by
    intro s a
    rw [window_with_marks_overlap hG]
    exact W.overlap s (marksCellProjection a)
  singleHits := by
    intro s i z hz w hw
    obtain ⟨w0, hw0, rfl⟩ := mem_image.mp hw
    have hbase := W.singleHits s i (marksListProjection z) (hzul s i z hz) w0 hw0
    apply card_le_one.mpr
    intro j hj j' hj'
    have hjz := (mem_filter.mp hj).2
    have hjz' := (mem_filter.mp hj').2
    have hp : (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j').1 := by
      apply card_le_one.mp hbase
      · exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
          ⟨windowWithMarks w0 j, hjz, marks_projection_window w0 j⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
          ⟨windowWithMarks w0 j', hjz', marks_projection_window w0 j'⟩⟩
    have hc : windowWithMarks w0 j = windowWithMarks w0 j' := by
      apply hinj s i z hz hjz hjz'
      simpa only [marks_projection_window] using congrArg w0 hp
    exact window_with_marks_distinct (W.distinct s w0 hw0) hc

#print axioms window_with_marks_overlap
#print axioms windowSchemeWithMarks

end LambertDigits.Poisson.Hits
