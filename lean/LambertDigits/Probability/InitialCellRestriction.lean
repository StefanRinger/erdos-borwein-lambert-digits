import LambertDigits.Probability.InitialMeasurable
import LambertDigits.Probability.CellRestriction

/-!
# Measurable cell restrictions fixed in advance

The initial variable may range over any measurable space. A coordinatewise
measurable cell family of constant cardinality is reindexed using the
existing canonical embedding. The new path and reference weights are
the actual image weights.

The new field's conditional rates use its projected list filtration.
Equality with the original compensators is not asserted.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Finset
namespace LambertDigits.Probability

/-- The finite encoding of a measurable cell family with fixed cardinality. -/
theorem cell_family_measurable {Ω : Type*} [MeasurableSpace Ω] {J j : ℕ}
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) :
    Measurable (fun s => (⟨T s, hcard s⟩ : {U : targetList J // U.card = j})) := by
  have ht : Measurable T := measurable_finset_iff.mpr
    (fun a => measurableSet_setOfPred.mp (hT a))
  exact ht.subtype_mk

/-- The existing canonical reindexing is coordinatewise measurable. -/
theorem cell_embedding_measurable {Ω : Type*} [MeasurableSpace Ω] {J j : ℕ}
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (a : Fin j) :
    Measurable (fun s => cellEmbedding T hcard s a) := by
  have hf : Measurable (fun U : {U : targetList J // U.card = j} =>
      ((Finset.equivFinOfCardEq U.property).symm a).val) := measurable_of_finite _
  have h := hf.comp (cell_family_measurable T hcard hT)
  have he : (fun s => cellEmbedding T hcard s a) =
      (fun s => ((Finset.equivFinOfCardEq (hcard s)).symm a).val) := by
    funext s
    rfl
  rw [he]
  exact h

/-- The pullback of each fixed list is a measurable finite list variable. -/
theorem cells_list_measurable {Ω : Type*} [MeasurableSpace Ω] {J j : ℕ}
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (z : targetList J) :
    Measurable (fun s => cellsList (cellEmbedding T hcard s) z) := by
  apply measurable_finset_iff.mpr
  intro a
  simpa only [Function.comp_def, mem_cells_list] using
    (measurable_of_finite (fun b : Fin J => b ∈ z)).comp
      (cell_embedding_measurable T hcard hT a)

/-- The pullback of a complete fixed path is measurable. -/
theorem cells_path_measurable {Ω : Type*} [MeasurableSpace Ω] {J j k : ℕ}
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) (x : path J k) :
    Measurable (fun s => coordinates_image
      (fun _ => cellsList (cellEmbedding T hcard s)) x) :=
  Measurable.of_eval (fun i => cells_list_measurable T hcard hT (x i))

/-- Finite image weights remain measurable under a measurably varying map. -/
theorem image_weight_measurable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Ω → α → ℝ) (hP : ∀ x, Measurable (fun s => P s x))
    (f : Ω → α → β) (hf : ∀ x, Measurable (fun s => f s x)) (y : β) :
    Measurable (fun s => imageWeight (P s) (f s) y) := by
  unfold imageWeight
  exact Finset.measurable_sum _ (fun x _ =>
    Measurable.ite ((hf x).eq_const y).setOf (hP x) measurable_const)

namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J j k : ℕ}
    (F : MeasurableReadField Ω J k)
    (T : Ω → targetList J) (hcard : ∀ s, (T s).card = j)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s})

/-- The actual cell projection with the new cell count j, common to every s. -/
def cellRestriction : MeasurableReadField Ω j k where
  field := fun s => (F.field s).cellRestriction
    (fun _ : Unit => cellEmbedding T hcard s)
  pMeasurable := by
    intro y
    exact image_weight_measurable (fun s => (F.field s).P ()) F.pMeasurable
      (fun s => coordinates_image (fun _ => cellsList (cellEmbedding T hcard s)))
      (cells_path_measurable T hcard hT)
      y
  qMeasurable := by
    intro i z
    exact image_weight_measurable (fun s => (F.field s).q () i) (F.qMeasurable i)
      (fun s => cellsList (cellEmbedding T hcard s))
      (cells_list_measurable T hcard hT) z

@[simp] theorem cell_restriction_field (s : Ω) :
    (F.cellRestriction T hcard hT).field s =
      (F.field s).cellRestriction (fun _ : Unit => cellEmbedding T hcard s) := rfl

/-- The original KL budget decreases in each initial fiber. -/
theorem cell_restriction_k_le (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).K () ≤ (F.field s).K () :=
  (F.field s).cell_restriction_k_le (fun _ => cellEmbedding T hcard s) ()

/-- The reconditioned square sum decreases in each initial fiber. -/
theorem cell_restriction_s2_at_le (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).s2At () ≤ (F.field s).s2At () :=
  (F.field s).cell_restriction_s2_at_le (fun _ => cellEmbedding T hcard s) ()

theorem cell_restriction_s2_le (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).S2 ≤ (F.field s).S2 :=
  (F.field s).cell_restriction_s2_le (fun _ => cellEmbedding T hcard s)

/-- The sharper pointwise bound by the originally selected cells. -/
theorem cell_restriction_s2_at_partial_le (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).s2At () ≤
      ∑ a ∈ T s, ∑ i : Fin k, expectation ((F.field s).P ()) (fun x =>
        (conditionalExpectation ((F.field s).P ()) i.val
          (fun y => hits y i a) x)^2) := by
  have h := (F.field s).cell_restriction_s2_at_partial_le
    (fun _ => cellEmbedding T hcard s) ()
  apply h.trans_eq
  exact sum_cell_embedding T hcard s (fun a => ∑ i : Fin k,
    expectation ((F.field s).P ()) (fun x =>
      (conditionalExpectation ((F.field s).P ()) i.val (fun y => hits y i a) x)^2))

/-- Each count-vector statistic is preserved as the selected original statistic. -/
theorem cell_restriction_counter_law (s : Ω) (h : (Fin j → ℝ) → ℝ) :
    expectation (((F.cellRestriction T hcard hT).field s).P ()) (fun y => h (N y)) =
      expectation ((F.field s).P ())
        (fun x => h (fun a => N x (cellEmbedding T hcard s a))) :=
  (F.field s).cell_restriction_counter_law
    (fun _ => cellEmbedding T hcard s) () h

/-- The hypothetical geometry transfers fiberwise with unchanged bounds. -/
theorem cell_restriction_geometry {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s)) (s : Ω) :
    Geometry ((F.cellRestriction T hcard hT).field s) I c mStar (fun _ => m s) :=
  (F.field s).cell_restriction_geometry (fun _ => cellEmbedding T hcard s) (G s)

/-- Reference hit masses agree with the selected original masses. -/
theorem cell_restriction_reference_hits (s : Ω) (i : Fin k) (a : Fin j) :
    ((F.cellRestriction T hcard hT).field s).referenceHits () i a =
      (F.field s).referenceHits () i (cellEmbedding T hcard s a) :=
  (F.field s).cell_restriction_reference_hits
    (fun _ => cellEmbedding T hcard s) () i a

theorem cell_restriction_small_reference {η : ℝ}
    (hq : ∀ s, (F.field s).smallReference η) (s : Ω) :
    ((F.cellRestriction T hcard hT).field s).smallReference η :=
  (F.field s).cell_restriction_small_reference
    (fun _ => cellEmbedding T hcard s) (hq s)

#print axioms cellRestriction
#print axioms cell_restriction_k_le
#print axioms cell_restriction_s2_at_partial_le
#print axioms cell_restriction_counter_law
#print axioms cell_restriction_geometry

end MeasurableReadField
end LambertDigits.Probability
