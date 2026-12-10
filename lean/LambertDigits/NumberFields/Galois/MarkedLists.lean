import LambertDigits.Arithmetic.Model.ListProjection
import LambertDigits.Poisson.Hits.MarksLift

/-!
# A small joint adapter for predetermined finite marks

The original discrete laws remain the same. A single list projection
produces all marks simultaneously; in particular, no independence
between different classes is assumed.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois

structure ListData (S : Type) [Fintype S] (J k : ℕ) where
  π : DiscreteDistribution S
  P : S → DiscreteDistribution (Fin k → ℕ)
  q : S → Fin k → DiscreteDistribution ℕ
  A : S → Fin k → ℕ → Finset (Fin J)
  admissible : S → Fin k → Finset (Finset (Fin J))
  mem : ∀ s i y, A s i y ∈ admissible s i
  ll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0

namespace ListData
variable {S : Type} [Fintype S] {J k G : ℕ} (D : ListData S J k)

def field : ReadField S J k :=
  readFieldFromDiscreteLaws D.π D.P D.q D.A D.admissible D.mem D.ll

theorem projection : isListProjection D.field D.P D.q D.A :=
  read_field_from_discrete_laws_is_list_projection D.π D.P D.q D.A D.admissible D.mem D.ll

def marked (label : S → Fin k → Fin J → Fin G) : ListData S (J * G) k where
  π := D.π
  P := D.P
  q := D.q
  A := fun s i y => marksListLift (label s i) (D.A s i y)
  admissible := fun s i => (D.admissible s i).image (marksListLift (label s i))
  mem := fun s i y => mem_image.mpr ⟨_, D.mem s i y, rfl⟩
  ll := D.ll

theorem marked_geometry (label : S → Fin k → Fin J → Fin G)
    {I c mStar : ℕ} {m : S → Fin k → ℕ} (h : Geometry D.field I c mStar m) :
    Geometry (D.marked label).field I c mStar m := by
  constructor
  · intro s i z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    rw [card_marks_list_lift]
    exact h.list s i z' hz'
  · exact h.sum
  · exact h.single
  · intro s i j hij z hz z' hz'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hz'
    exact (marks_list_lift_inter_le _ _ _ _).trans (h.codegree s i j hij v hv v' hv')
  · exact h.c_pos

theorem marked_one_read (label : S → Fin k → Fin J → Fin G)
    (h : ∀ s i (a : Fin J) (y y' : ℕ), a ∈ D.A s i y → a ∈ D.A s i y' → y = y') :
    ∀ s i (a : Fin (J * G)) (y y' : ℕ),
      a ∈ (D.marked label).A s i y → a ∈ (D.marked label).A s i y' → y = y' := by
  intro s i a y y' hy hy'
  exact h s i (marksCellProjection a) y y'
    (marks_list_lift_projection_mem hy) (marks_list_lift_projection_mem hy')

theorem marked_alphabet_projection (label : S → Fin k → Fin J → Fin G)
    (s : S) (i : Fin k) (z : Finset (Fin (J * G)))
    (hz : z ∈ (D.marked label).field.admissible s i) :
    marksListProjection z ∈ D.field.admissible s i := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  simpa only [marks_list_projection_lift, field, readFieldFromDiscreteLaws] using hv

theorem marked_alphabet_injOn (label : S → Fin k → Fin J → Fin G)
    (s : S) (i : Fin k) (z : Finset (Fin (J * G)))
    (hz : z ∈ (D.marked label).field.admissible s i) :
    Set.InjOn marksCellProjection (z : Set (Fin (J * G))) := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  exact marks_list_lift_proj_inj_on _ _

/-- Full labels separate pairs only when their actual pre-read marks agree. -/
theorem marked_pair_intersection (label : S → Fin k → Fin J → Fin G)
    (s : S) (i j : Fin k) (y y' : ℕ) :
    ((D.marked label).A s i y ∩ (D.marked label).A s j y').card =
      ((D.A s i y ∩ D.A s j y').filter (fun a => label s i a = label s j a)).card := by
  let T := (D.A s i y ∩ D.A s j y').filter (fun a => label s i a = label s j a)
  have he : (D.marked label).A s i y ∩ (D.marked label).A s j y' =
      T.image (marksCellLift (label s i)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := mem_image.mp (mem_inter.mp ha).1
      obtain ⟨b', hb', hb'a⟩ := mem_image.mp (mem_inter.mp ha).2
      have hbb : b = b' := by
        have := congrArg marksCellProjection (hba.trans hb'a.symm)
        simpa only [marks_projection_lift] using this
      subst b'
      have hlabel : label s i b = label s j b := by
        exact congrArg Prod.snd (finProdFinEquiv.injective (hba.trans hb'a.symm))
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_inter.mpr ⟨hb, hb'⟩, hlabel⟩, hba⟩
    · intro ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨⟨hi, hj⟩, hlabel⟩ := (mem_filter.mp hb).imp_left mem_inter.mp
      refine mem_inter.mpr ⟨mem_image.mpr ⟨b, hi, rfl⟩, mem_image.mpr ⟨b, hj, ?_⟩⟩
      simp only [marksCellLift, hlabel]
  rw [he, card_image_of_injective _ (marks_cell_lift_injective _)]

#print axioms marked_geometry
#print axioms marked_one_read
#print axioms marked_pair_intersection
end ListData
end LambertDigits.NumberFields.Galois
