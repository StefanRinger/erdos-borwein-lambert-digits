import LambertDigits.Rates.Pisot.EndpointOrbit
import LambertDigits.Pisot.Parry.ParryMass
import Mathlib.Data.Finset.Max

/-!
# The actual finite interval partition for a Pisot beta transformation

The states are consecutive pairs in the
finite set of endpoint orbit points and digit discontinuities. No symbolic
presentation or Markov assumption enters the definition.
-/
noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry
open scoped Classical
namespace LambertDigits.Rates.Pisot

/-- A finite collection of cuts containing both endpoints of the unit interval. -/
structure IntervalPartition where
  cuts : Finset ℝ
  zero_mem : 0 ∈ cuts
  one_mem : 1 ∈ cuts
  mem_unit : ∀ x ∈ cuts, x ∈ Icc (0:ℝ) 1

namespace IntervalPartition

variable (P : IntervalPartition)

/-- Consecutive cuts, with no arbitrary enumeration of the partition. -/
abbrev Cell := {p : {x : ℝ // x ∈ P.cuts} × {x : ℝ // x ∈ P.cuts} //
  p.1.val < p.2.val ∧ ∀ z ∈ P.cuts, z ≤ p.1.val ∨ p.2.val ≤ z}

instance : Fintype P.Cell := inferInstance
instance : DecidableEq P.Cell := Classical.decEq _

abbrev left (i : P.Cell) : ℝ := i.val.1.val
abbrev right (i : P.Cell) : ℝ := i.val.2.val

/-- The literal half-open atom of the interval partition. -/
def cell (i : P.Cell) : Set ℝ := Ico (P.left i) (P.right i)

theorem left_mem (i : P.Cell) : P.left i ∈ P.cuts := i.val.1.property
theorem right_mem (i : P.Cell) : P.right i ∈ P.cuts := i.val.2.property
theorem left_lt_right (i : P.Cell) : P.left i < P.right i := i.property.1

theorem cut_outside (i : P.Cell) {z : ℝ} (hz : z ∈ P.cuts) :
    z ≤ P.left i ∨ P.right i ≤ z := i.property.2 z hz

theorem left_nonneg (i : P.Cell) : 0 ≤ P.left i := (P.mem_unit _ (P.left_mem i)).1
theorem right_le_one (i : P.Cell) : P.right i ≤ 1 := (P.mem_unit _ (P.right_mem i)).2

theorem cell_subset_unit (i : P.Cell) : P.cell i ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  exact ⟨(P.left_nonneg i).trans hx.1, hx.2.trans_le (P.right_le_one i)⟩

theorem cell_nonempty (i : P.Cell) : (P.cell i).Nonempty :=
  ⟨P.left i, le_rfl, P.left_lt_right i⟩

theorem measurable_cell (i : P.Cell) : MeasurableSet (P.cell i) := measurableSet_Ico

/-- Every point of the half-open unit interval belongs to an actual atom. -/
theorem exists_cell {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : ∃ i : P.Cell, x ∈ P.cell i := by
  let lo := P.cuts.filter (fun z => z ≤ x)
  let hi := P.cuts.filter (fun z => x < z)
  have hlo : lo.Nonempty := ⟨0, by simp only [lo, mem_filter]; exact ⟨P.zero_mem,hx.1⟩⟩
  have hhi : hi.Nonempty := ⟨1, by simp only [hi, mem_filter]; exact ⟨P.one_mem,hx.2⟩⟩
  let l := lo.max' hlo
  let r := hi.min' hhi
  have hl := mem_filter.mp (lo.max'_mem hlo)
  have hr := mem_filter.mp (hi.min'_mem hhi)
  have hneighbor : ∀ z ∈ P.cuts, z ≤ l ∨ r ≤ z := by
    intro z hz
    by_cases hzx : z ≤ x
    · exact Or.inl (lo.le_max' z (mem_filter.mpr ⟨hz,hzx⟩))
    · exact Or.inr (hi.min'_le z (mem_filter.mpr ⟨hz,lt_of_not_ge hzx⟩))
  exact ⟨⟨(⟨l,hl.1⟩,⟨r,hr.1⟩),hl.2.trans_lt hr.2,hneighbor⟩,hl.2,hr.2⟩

/-- An atom is determined by any point in it. -/
theorem cell_eq_of_mem {i j : P.Cell} {x : ℝ}
    (hi : x ∈ P.cell i) (hj : x ∈ P.cell j) : i = j := by
  have hl : P.left i = P.left j := by
    apply le_antisymm
    · rcases P.cut_outside j (P.left_mem i) with h | h
      · exact h
      · exact False.elim (not_lt_of_ge (h.trans hi.1) hj.2)
    · rcases P.cut_outside i (P.left_mem j) with h | h
      · exact h
      · exact False.elim (not_lt_of_ge (h.trans hj.1) hi.2)
  have hr : P.right i = P.right j := by
    apply le_antisymm
    · rcases P.cut_outside i (P.right_mem j) with h | h
      · exact False.elim (not_lt_of_ge (h.trans hi.1) hj.2)
      · exact h
    · rcases P.cut_outside j (P.right_mem i) with h | h
      · exact False.elim (not_lt_of_ge (h.trans hj.1) hi.2)
      · exact h
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext hl
  · exact Subtype.ext hr

theorem pairwise_disjoint : Pairwise (fun i j : P.Cell => Disjoint (P.cell i) (P.cell j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij (P.cell_eq_of_mem hi hj)

theorem iUnion_cell : (⋃ i : P.Cell, P.cell i) = Ico (0:ℝ) 1 := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,hi⟩ => P.cell_subset_unit i hi, fun hx => P.exists_cell hx⟩

instance : Nonempty P.Cell := by
  obtain ⟨i,_⟩ := P.exists_cell (x:=0) (by constructor <;> norm_num)
  exact ⟨i⟩

end IntervalPartition

/-- The actual digit discontinuities, including zero. -/
def digitCuts (β : ℝ) : Finset ℝ :=
  (Finset.Icc (0:ℤ) ⌊β⌋).image (fun j : ℤ => (j:ℝ)/β)

theorem digitCuts_mem_unit {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : x ∈ digitCuts β) :
    x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := Finset.mem_Icc.mp hj
  constructor
  · exact div_nonneg (by exact_mod_cast hj'.1) hβ.le
  · rw [div_le_one hβ]
    exact (by exact_mod_cast hj'.2 : (j:ℝ) ≤ (⌊β⌋:ℝ)).trans (Int.floor_le β)

theorem mem_digitCuts_of_int {β : ℝ} {j : ℤ} (hj : 0 ≤ j) (hjb : (j:ℝ) ≤ β) :
    (j:ℝ)/β ∈ digitCuts β := by
  exact mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj,Int.le_floor.mpr hjb⟩,rfl⟩

/-- The finite cut set for the Pisot partition. -/
def pisotCuts {β : ℝ} (hβ : IsPisot β) : Finset ℝ :=
  insert 0 ((endpointOrbit_finite hβ).toFinset ∪ digitCuts β)

theorem orbit_mem_pisotCuts {β : ℝ} (hβ : IsPisot β) (n : ℕ) :
    (betaMap β)^[n] 1 ∈ pisotCuts hβ := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  exact (endpointOrbit_finite hβ).mem_toFinset.mpr ⟨n,rfl⟩

theorem digit_mem_pisotCuts {β : ℝ} (hβ : IsPisot β) {x : ℝ}
    (hx : x ∈ digitCuts β) : x ∈ pisotCuts hβ :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

/-- The concrete Pisot partition, with its finite state type. -/
def pisotPartition {β : ℝ} (hβ : IsPisot β) : IntervalPartition where
  cuts := pisotCuts hβ
  zero_mem := mem_insert_self _ _
  one_mem := by simpa using orbit_mem_pisotCuts hβ 0
  mem_unit := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · constructor <;> norm_num
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨n,rfl⟩ := (endpointOrbit_finite hβ).mem_toFinset.mp hx
      exact betaMap_iterate_one_mem_Icc β n
    · exact digitCuts_mem_unit (lt_trans zero_lt_one hβ.1) hx

/-- Every cut maps to a cut under the actual greedy beta transformation. -/
theorem betaMap_mem_pisotCuts {β : ℝ} (hβ : IsPisot β) {x : ℝ}
    (hx : x ∈ pisotCuts hβ) : betaMap β x ∈ pisotCuts hβ := by
  rcases mem_insert.mp hx with rfl | hx
  · simp [betaMap, pisotCuts]
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨n,rfl⟩ := (endpointOrbit_finite hβ).mem_toFinset.mp hx
    simpa only [Function.iterate_succ_apply'] using orbit_mem_pisotCuts hβ (n+1)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hb : β ≠ 0 := ne_of_gt (lt_trans zero_lt_one hβ.1)
    have he : betaMap β ((j:ℝ)/β)=0 := by simp [betaMap, mul_div_cancel₀ _ hb]
    rw [he]
    exact mem_insert_self _ _

#print axioms pisotPartition
#print axioms betaMap_mem_pisotCuts
end LambertDigits.Rates.Pisot
