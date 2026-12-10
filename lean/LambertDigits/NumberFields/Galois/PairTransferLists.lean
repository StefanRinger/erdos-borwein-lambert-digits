import LambertDigits.NumberFields.Galois.PartiallyActiveMarksField
import LambertDigits.NumberFields.Galois.ResonanceCouplingMean
import LambertDigits.Arithmetic.Model.PairReadLength

/-!
# Sharp pair envelope of the actual joint list field

The envelope is LPrime times the number of source incidences and holds
for all values being read, including outside a coupling event. Arbitrary
predetermined finite marks preserve this envelope. Every expectation
remains an expectation under the original joint source coupling.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
set_option backward.isDefEq.respectTransparency false

namespace PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem source_path_hits_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) (a : Fin (cellCount r C Y η)) :
    ReadField.hits (fun i => sourceList d r C Y η good s i (y i)) a ≤
      LambertDigits.Additive.Model.TameParameters.LPrime C Y := by
  let z := (cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y)).symm a
  have hz := (mem_product.mp z.property).1
  apply hits_le_read_length_of_sources _ a (dilations_pos hz)
  intro i hi
  have hraw := (mem_encode_list_iff _ a).mp hi
  obtain ⟨_, _, _, _, j, hj1, hjL, hji, _⟩ := PureLists.mem_rawList_iff.mp hraw
  exact ⟨j, hj1, hjL, hji⟩

theorem sourcePath_card_sum_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    (∑ i, (sourceList d r C Y η good s i (y i)).card) ≤
      LambertDigits.Additive.Model.TameParameters.I C Y η := by
  calc
    _ ≤ ∑ i : Fin (k C Y), listsMultiplicity (words Y η)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (retained Y good s) i.val := by
      apply sum_le_sum
      intro i hi
      change (LambertDigits.Certificates.PureDirectLists.list r 1 (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (kappa d Y s)
        (retained Y good s) i.val (t * y i)).card ≤ _
      rw [LambertDigits.Certificates.PureDirectLists.card_list]
      exact LambertDigits.Certificates.PureDirectLists.card_rawList_le _ _ _ _ _ _ _ _ _ _ _
    _ ≤ _ := by
      simpa only [Fin.sum_univ_eq_sum_range, LambertDigits.Additive.Model.TameParameters.I, M] using sum_lists_multiplicity_le
        (words Y η) (range (k C Y)) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val (retained Y good s)

theorem sourcePath_pair_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    pairStatistic (fun i => sourceList d r C Y η good s i (y i)) ≤
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η :=
  pair_statistic_le_of_hits_and_card_sum _
    (source_path_hits_le d r C Y η good s y) (sourcePath_card_sum_le d r C Y η good s y)

end PartiallyActiveField

namespace PartiallyActiveMarkField
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def readLists (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) (i : Fin (k C Y)) :
    Finset (Fin (cellCount r C Y η * G)) :=
  marksListLift (label s i) (sourceList d r C Y η good s i (y i))

theorem readLists_pair_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    pairStatistic (readLists d r C Y η good label s y) ≤
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y : ℝ) * LambertDigits.Additive.Model.TameParameters.I C Y η := by
  apply pair_statistic_le_of_hits_and_card_sum
  · intro a
    calc
      ReadField.hits (readLists d r C Y η good label s y) a ≤
          ReadField.hits (fun i => sourceList d r C Y η good s i (y i))
            (marksCellProjection a) := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,
          marks_list_lift_projection_mem (mem_filter.mp hi).2⟩
      _ ≤ _ := source_path_hits_le d r C Y η good s y _
  · simpa only [readLists, card_marks_list_lift] using
      sourcePath_card_sum_le d r C Y η good s y

def coupledPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y)) (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ)) :
    Fin (k C Y) → Finset (Fin (cellCount r C Y η * G)) :=
  readLists d r C Y η good label s
    (ActiveSourceModel.readPath (P₀ := d.factors.P₀)
      (fun i => read C Y η good s i.val) nz)

theorem field_expectation (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (s : Fin (Q Y))
    (f : (Fin (k C Y) → Finset (Fin (cellCount r C Y η * G))) → ℝ) :
    (field d r C Y η good K label).expectation s f =
      (K s).law.mean (fun nz => f (coupledPath d r C Y η good label s nz)) := by
  exact ActiveSourceModel.read_mean (K s)
    (fun i => read C Y η good s i.val) (readLists d r C Y η good label s) f

theorem field_Ptwo_eq (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G) :
    (field d r C Y η good K label).Ptwo =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => pairStatistic (coupledPath d r C Y η good label s nz)) := by
  rw [ReadField.ptwo_eq_weighted]
  apply sum_congr rfl
  intro s hs
  change initialWeight Y s * (field d r C Y η good K label).expectation s pairStatistic = _
  rw [field_expectation]

end PartiallyActiveMarkField
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveField.sourcePath_pair_le
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveMarkField.readLists_pair_le
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveMarkField.field_Ptwo_eq
