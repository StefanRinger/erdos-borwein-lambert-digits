import LambertDigits.MultiValue.Model.Exponential.FullCardCoverage
import LambertDigits.MultiValue.Model.Exponential.ConcretePivots
import LambertDigits.MultiValue.Model.Exponential.RowCoupling

/-! # Coverage of the actual arithmetic members and selected full cards

the same cell members, complete source, typical
cards and real-size selection are used here and in the local-atom proof.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

/-- Restricting to the subtype of actual arithmetic members changes no
full-card bottom occupancy or reserve qualification. -/
theorem cardActivePivotCount_subtype {ι Card Bottom : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq Bottom]
    (M : Finset ι) (q : ι → Card) (I : Finset Bottom)
    (bottom : Bottom → Set Card) (reserve : Set Card) (threshold : ℝ) :
    cardActivePivotCount (univ : Finset ↥M) (fun u => q u.val) I bottom reserve threshold =
      cardActivePivotCount M q I bottom reserve threshold := by
  have hr : (cardReserveSites (univ : Finset ↥M) (fun u => q u.val) reserve).card =
      (cardReserveSites M q reserve).card := by
    apply card_bij (fun u _ => u.val)
    · intro u hu
      exact mem_filter.mpr ⟨u.property, (mem_filter.mp hu).2⟩
    · intro u _ v _ h
      exact Subtype.ext h
    · intro u hu
      exact ⟨⟨u, (mem_filter.mp hu).1⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩
  have ho : cardOccupiedBottoms (univ : Finset ↥M) (fun u => q u.val) I bottom =
      cardOccupiedBottoms M q I bottom := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi, u, _, hu⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, u.val, u.property, hu⟩
    · intro hi
      obtain ⟨hi, u, huM, hu⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, ⟨u, huM⟩, mem_univ _, hu⟩
  unfold cardActivePivotCount
  rw [hr, ho]

theorem realCellPivotCount_typical_subtype {ι Card : Type*}
    [Fintype ι] [DecidableEq ι] (M : Finset ι) (q : ι → Card)
    (typical : Card → Prop) (size : Card → ℝ)
    (b H k L : ℝ) (blocks : ℕ) (threshold : ℝ) :
    realCellPivotCount ((univ : Finset ↥M).filter (fun u => typical (q u.val)))
        (fun u => size (q u.val)) b H k L blocks threshold =
      realCellPivotCount (M.filter (fun u => typical (q u)))
        (fun u => size (q u)) b H k L blocks threshold := by
  rw [← cardActivePivotCount_eq_realCellPivotCount,
    ← cardActivePivotCount_eq_realCellPivotCount]
  exact cardActivePivotCount_subtype M q _ _ _ _

namespace ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- The pivot count from the concrete protocol equals the full-card
row selection used in the literal coupled coverage estimate. -/
theorem actualCellPivotCount_eq_row (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters rank) (x : C.Source Y) (c : C.ActualCell Y P) :
    C.actualCellPivotCount Y s w P x c =
      realCellPivotCount ((C.actualCellMembers Y s w P c.1 c.2).filter (fun u =>
          IsTypicalCard P.theta (C.mean Y) P.L0 P.H
            (poissonModelCards (cellModelCard P (fun j : ↥(Ioc 0 (C.J Y)) => (j : ℕ)))
              (C.rowSource Y s c.1 x) u)))
        (fun u => cardSize P.theta P.center
          (poissonModelCards (cellModelCard P (fun j : ↥(Ioc 0 (C.J Y)) => (j : ℕ)))
            (C.rowSource Y s c.1 x) u))
        (gridCellLower P.H c.2) P.H P.gap P.L0 P.blocks P.threshold := by
  have h := realCellPivotCount_typical_subtype
    (C.actualCellMembers Y s w P c.1 c.2)
    (fun u => cardOfCounts P.pivot (siteOffset P.angle (P.center P.pivot) (u : ℕ))
      (fun b => x (C.site Y s c.1 u, b)))
    (IsTypicalCard (pivot := P.pivot) P.theta (C.mean Y) P.L0 P.H)
    (cardSize (pivot := P.pivot) P.theta P.center)
    (gridCellLower P.H c.2) P.H P.gap P.L0 P.blocks P.threshold
  unfold actualCellPivotCount
  simp only [Int.cast_natCast]
  exact h

/-- the full quantitative cell estimate under
the actual arithmetic/reference coupling, with adaptive pivot sequence.
The mask premise is precisely the original arithmetic nonmembership
event and is discharged in the separate membership estimate.
-/
theorem actual_cell_coverage_eventually (P : ℕ → SelectionParameters rank)
    (varianceConstant : ℝ) (hvarianceConstant : 0 ≤ varianceConstant)
    (hmean : Tendsto (fun Y => C.mean Y (P Y).pivot) atTop atTop) :
    ∀ᶠ Y in atTop, ∀ s : ℕ, 0 < C.Q Y → 2 * C.Q Y ≤ C.scale Y →
      1 ≤ (P Y).H → 1 ≤ (P Y).L0 →
      ((P Y).H : ℝ) ^ 2 ≤ C.mean Y (P Y).pivot →
      C.mean Y (P Y).pivot ≤ 2 * ((P Y).H : ℝ) ^ 2 →
      goodShiftConstant varianceConstant ≤ (P Y).L0 →
      (∑ b : NonPivot (P Y).pivot, (P Y).theta b ^ 2 * C.mean Y b) ≤
        varianceConstant * C.mean Y (P Y).pivot →
      ∀ c : C.ActualCell Y (P Y), ∀ pout : ℝ, 0 < (P Y).threshold →
      4 * (P Y).threshold ≤
        ((C.actualCellBase Y s (P Y) c.1 c.2).card : ℝ) * fullCardLocalConstant varianceConstant →
      (∀ j ∈ C.actualCellBase Y s (P Y) c.1 c.2,
        weightedEventMass (C.coupling Y s)
          {z | ¬C.PaperMember Y s (C.remainder Y s z.1) (P Y).center (P Y).L0 c.1 j} ≤ pout) →
      ((P Y).blocks : ℝ) *
          (1 - Real.exp (-(((C.actualCellBase Y s (P Y) c.1 c.2).card : ℝ) *
            (fullCardLocalConstant varianceConstant * (P Y).L0 / (P Y).H))) -
            4 / (((C.actualCellBase Y s (P Y) c.1 c.2).card : ℝ) *
              fullCardLocalConstant varianceConstant)) -
        (1 + ((P Y).blocks : ℝ) / (P Y).threshold) *
          ((C.actualCellBase Y s (P Y) c.1 c.2).card : ℝ) * pout ≤
        ∑' z : ℕ × C.Source Y, C.coupling Y s z *
          (C.actualCellPivotCount Y s (C.remainder Y s z.1) (P Y) z.2 c : ℝ) := by
  filter_upwards [hmean.eventually
    (full_card_coverage_uniform_eventually (rank := rank) varianceConstant hvarianceConstant)]
    with Y hcover
  intro s hQ hN hH hL0 hHsq hμH hL hvariance c pout hthreshold hreserveSize hmask
  have hcell : ∀ j ∈ C.actualCellBase Y s (P Y) c.1 c.2,
      InMultiCell (pivot := (P Y).pivot) (P Y).theta (C.mean Y) (P Y).center
        (P Y).angle (gridCellLower (P Y).H c.2) (P Y).H (j : ℕ) := by
    intro j hj
    exact (C.mem_actualCellWindow Y (P Y) c.2 j).mp (mem_filter.mp hj).1
  have hmask' : ∀ j ∈ C.actualCellBase Y s (P Y) c.1 c.2,
      weightedEventMass (C.coupling Y s)
        {z | j ∉ C.actualCellMembers Y s (C.remainder Y s z.1) (P Y) c.1 c.2} ≤ pout := by
    intro j hj
    have hwin := (mem_filter.mp hj).1
    have he : {z : ℕ × C.Source Y |
        j ∉ C.actualCellMembers Y s (C.remainder Y s z.1) (P Y) c.1 c.2} =
        {z | ¬C.PaperMember Y s (C.remainder Y s z.1) (P Y).center (P Y).L0 c.1 j} := by
      ext z
      simp only [actualCellMembers, mem_filter, hwin, true_and, Set.mem_setOf_eq]
    rw [he]
    exact hmask j hj
  have hh := hcover (ℕ × C.Source Y) ↥(Ioc 0 (C.J Y)) (C.mean Y) (P Y)
    (gridCellLower (P Y).H c.2) (fun j : ↥(Ioc 0 (C.J Y)) => (j : ℕ))
    (C.actualCellBase Y s (P Y) c.1 c.2) (C.mean_nonneg Y) rfl
    hH hL0 hHsq hμH hL hvariance hcell (C.coupling Y s)
    (C.coupling_nonneg Y s hQ hN) (C.coupling_hasSum Y s hQ hN)
    (fun z => C.rowSource Y s c.1 z.2) (C.coupling_row_marginal Y s hQ hN c.1)
    (fun z => C.actualCellMembers Y s (C.remainder Y s z.1) (P Y) c.1 c.2)
    pout hthreshold hreserveSize hmask'
  simpa only [C.actualCellPivotCount_eq_row] using hh

#print axioms actualCellPivotCount_eq_row
#print axioms actual_cell_coverage_eventually

end ModelData
end LambertDigits.MultiValue.Model.Exponential
