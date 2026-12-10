import LambertDigits.Normality.Divergence.Exponential.ConcreteMantissas
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcretePivots

/-! Data-specific pivot definitions; class-free multiset/count facts are reused. -/
namespace LambertDigits.Normality.Divergence.Exponential
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

def actualCellHeight (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (x : C.Source Y) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) : ℤ :=
  (x (C.site Y s c.1 u.val) : ℤ) - siteOffset angle vbar (u.val : ℕ)

def actualCellPivotCount (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (c : C.ActualCell Y angle) : ℕ :=
  paperCellPivotCount (univ : Finset (C.ActualCellSites Y s w angle vbar L0 c))
    (C.actualCellHeight Y s w angle vbar L0 x c)
    ((poissonCellHeight (C.mean Y) : ℤ) * c.2) (poissonCellHeight (C.mean Y)) k L0 τ

def actualRowPivotCount (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (r : C.Dilation Y) : ℕ :=
  ∑ c : ↥(C.actualCellNumbers Y angle),
    C.actualCellPivotCount Y s w angle vbar L0 k τ x (r, c)

/-- Paper: X:atom, exact finite pivot counts on the actual member cells.
-/
theorem actualRowPivotCount_le (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (r : C.Dilation Y) :
    C.actualRowPivotCount Y s w angle vbar L0 k τ x r ≤ C.J Y := by
  by_cases hH : 0 < poissonCellHeight (C.mean Y)
  · have hdisj : (C.actualCellNumbers Y angle : Set ℤ).PairwiseDisjoint
        (C.actualCellMembers Y s w angle vbar L0 r) := by
      intro c hc c' hc' hne
      exact (C.actualCellWindow_disjoint Y angle vbar hH hne).mono
        (filter_subset _ _) (filter_subset _ _)
    calc
      _ ≤ ∑ c : ↥(C.actualCellNumbers Y angle),
          (C.actualCellMembers Y s w angle vbar L0 r c).card := by
        apply sum_le_sum
        intro c hc
        exact (paperCellPivotCount_le_card _ _ _ _ _ _ _).trans_eq (by simp)
      _ = ∑ c ∈ C.actualCellNumbers Y angle,
          (C.actualCellMembers Y s w angle vbar L0 r c).card := by
        exact sum_coe_sort (C.actualCellNumbers Y angle)
          (fun c => (C.actualCellMembers Y s w angle vbar L0 r c).card)
      _ = ((C.actualCellNumbers Y angle).biUnion
          (C.actualCellMembers Y s w angle vbar L0 r)).card := (card_biUnion hdisj).symm
      _ ≤ Fintype.card ↥(Ioc 0 (C.J Y)) := card_le_univ _
      _ = C.J Y := by simp
  · have hzero : poissonCellHeight (C.mean Y) = 0 := by omega
    have hemp : C.actualCellNumbers Y angle = ∅ := by
      simp [actualCellNumbers, paperCellNumbers, hzero]
    haveI : IsEmpty ↥(C.actualCellNumbers Y angle) := ⟨fun c => by
      have hm : c.val ∈ (∅ : Finset ℤ) :=
        (congrArg (fun S : Finset ℤ => c.val ∈ S) hemp).mp c.property
      simpa using hm⟩
    simp [actualRowPivotCount]

def actualPivotCounts (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) : C.PivotRecord Y :=
  fun r => ⟨C.actualRowPivotCount Y s w angle vbar L0 k τ x r,
    Nat.lt_succ_of_le (C.actualRowPivotCount_le Y s w angle vbar L0 k τ x r)⟩

def actualRawProtocol (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ) (L0 : ℕ) :=
  rawCellProtocol (C.ActualCellSites Y s w angle vbar L0)
    (C.actualCellLocation Y s w angle vbar L0)
    (fun c u => siteOffset angle vbar (u.val : ℕ))

/-- Paper: X:atom, exact finite pivot counts on the actual member cells.
-/
theorem actualRawProtocol_height_multisets (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (x : C.Source Y) :
    (C.actualRawProtocol Y s w angle vbar L0 x).1 =
      fun c => valueMultiset (C.actualCellHeight Y s w angle vbar L0 x c) := rfl

/-- Paper: X:atom, exact finite pivot counts on the actual member cells.
-/
theorem actualPivotCounts_eq_of_rawProtocol (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) {x y : C.Source Y}
    (he : C.actualRawProtocol Y s w angle vbar L0 x =
      C.actualRawProtocol Y s w angle vbar L0 y) :
    C.actualPivotCounts Y s w angle vbar L0 k τ x =
      C.actualPivotCounts Y s w angle vbar L0 k τ y := by
  have hm := congrArg Prod.fst he
  rw [C.actualRawProtocol_height_multisets, C.actualRawProtocol_height_multisets] at hm
  funext r
  apply Fin.ext
  change C.actualRowPivotCount Y s w angle vbar L0 k τ x r =
    C.actualRowPivotCount Y s w angle vbar L0 k τ y r
  apply sum_congr rfl
  intro c hc
  exact paperCellPivotCount_univ_eq_of_multiset _ _ (congrFun hm (r, c)) _ _ _ _ _

#print axioms actualRowPivotCount_le
#print axioms actualRawProtocol_height_multisets
#print axioms actualPivotCounts_eq_of_rawProtocol

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
