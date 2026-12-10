import LambertDigits.MultiValue.Model.Exponential.ConcreteMantissas
import LambertDigits.MultiValue.Model.Exponential.SelectionParameters
import LambertDigits.MultiValue.Model.Exponential.FullCardSource
import LambertDigits.MultiValue.Model.Exponential.RealCoverageInvariant

/-! # The complete card protocol and its actual selected pivot record

The raw protocol records the
full card multiset and all excluded source coordinates. Typicality,
activity and the number of selected cards depend on that complete
protocol. They do not depend on an invented scalar projection.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def actualFullCard (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (x : C.Source Y) (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
    MultiCard P.pivot :=
  cardOfCounts P.pivot (siteOffset P.angle (P.center P.pivot) (u.val : ℕ))
    (fun b => x (C.site Y s c.1 u.val, b))

def actualTypicalMembers (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (x : C.Source Y) (c : C.ActualCell Y P) : Finset (C.ActualCellSites Y s w P c) :=
  univ.filter (fun u => IsTypicalCard P.theta (C.mean Y) P.L0 P.H
    (C.actualFullCard Y s w P x c u))

def actualCellPivotCount (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (x : C.Source Y) (c : C.ActualCell Y P) : ℕ :=
  realCellPivotCount (C.actualTypicalMembers Y s w P x c)
    (fun u => cardSize P.theta P.center (C.actualFullCard Y s w P x c u))
    ((P.H : ℤ) * (c.2 : ℤ)) P.H P.gap P.L0 P.blocks P.threshold

def actualRowPivotCount (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (x : C.Source Y) (r : C.Dilation Y) : ℕ :=
  ∑ c : ↥(C.actualCellNumbers Y P), C.actualCellPivotCount Y s w P x (r, c)

/-- The actual selected count fits the model's finite pivot alphabet. -/
theorem actualRowPivotCount_le (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (r : C.Dilation Y) :
    C.actualRowPivotCount Y s w P x r ≤ C.J Y := by
  by_cases hH : 0 < P.H
  · have hdisj : (C.actualCellNumbers Y P : Set ℤ).PairwiseDisjoint
        (C.actualCellMembers Y s w P r) := by
      intro c hc c' hc' hne
      exact (C.actualCellWindow_disjoint Y P hH hne).mono (filter_subset _ _) (filter_subset _ _)
    calc
      _ ≤ ∑ c : ↥(C.actualCellNumbers Y P),
          (C.actualCellMembers Y s w P r c).card := by
        apply sum_le_sum
        intro c hc
        exact (realCellPivotCount_le_card _ _ _ _ _ _ _ _ P.gap_pos.le (Nat.cast_nonneg _)).trans
          ((card_le_univ _).trans_eq (by simp))
      _ = ∑ c ∈ C.actualCellNumbers Y P,
          (C.actualCellMembers Y s w P r c).card :=
        sum_coe_sort (C.actualCellNumbers Y P) (fun c => (C.actualCellMembers Y s w P r c).card)
      _ = ((C.actualCellNumbers Y P).biUnion (C.actualCellMembers Y s w P r)).card :=
        (card_biUnion hdisj).symm
      _ ≤ Fintype.card ↥(Ioc 0 (C.J Y)) := card_le_univ _
      _ = C.J Y := by simp
  · have hzero : P.H = 0 := by omega
    have hemp : C.actualCellNumbers Y P = ∅ := by
      simp [actualCellNumbers, paperCellNumbers, hzero]
    haveI : IsEmpty ↥(C.actualCellNumbers Y P) := ⟨fun c => by
      have hm : c.val ∈ (∅ : Finset ℤ) :=
        (congrArg (fun S : Finset ℤ => c.val ∈ S) hemp).mp c.property
      simpa using hm⟩
    simp [actualRowPivotCount]

def actualPivotCounts (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (x : C.Source Y) : C.PivotRecord Y :=
  fun r => ⟨C.actualRowPivotCount Y s w P x r,
    Nat.lt_succ_of_le (C.actualRowPivotCount_le Y s w P x r)⟩

def actualRawProtocol (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank) :=
  fullCardProtocol (pivot := P.pivot) (C.ActualCellSites Y s w P)
    (C.actualCellLocation Y s w P) (fun _ u => siteOffset P.angle (P.center P.pivot) (u.val : ℕ))

theorem actualRawProtocol_card_multisets (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (x : C.Source Y) :
    (C.actualRawProtocol Y s w P x).1 =
      fun c => valueMultiset (C.actualFullCard Y s w P x c) := rfl

/-- the actual pivot record is a function of the
full protocol, so the exact countable-source disintegration applies.
-/
theorem actualPivotCounts_eq_of_rawProtocol (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) {x y : C.Source Y}
    (he : C.actualRawProtocol Y s w P x = C.actualRawProtocol Y s w P y) :
    C.actualPivotCounts Y s w P x = C.actualPivotCounts Y s w P y := by
  have hm := congrArg Prod.fst he
  rw [C.actualRawProtocol_card_multisets, C.actualRawProtocol_card_multisets] at hm
  funext r
  apply Fin.ext
  change C.actualRowPivotCount Y s w P x r = C.actualRowPivotCount Y s w P y r
  apply sum_congr rfl
  intro c hc
  exact realCellPivotCount_eq_of_valueMultiset_eq _ _ (congrFun hm (r, c)) _ _ _ _ _ _ _ _

#print axioms actualRowPivotCount_le
#print axioms actualPivotCounts_eq_of_rawProtocol

end LambertDigits.MultiValue.Model.Exponential.ModelData
