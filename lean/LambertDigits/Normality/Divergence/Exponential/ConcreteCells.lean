import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.Resonance.Geometry.Converse.RowsIdentity
import LambertDigits.Normality.Divergence.Exponential.Members

/-! Concrete member cells and their actual read geometry for the divergence class. -/

namespace LambertDigits.Normality.Divergence.Exponential.ModelData

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

def actualCellNumbers (Y : ℕ) (angle : ℝ) : Finset ℤ :=
  paperCellNumbers angle (C.mean Y) (C.L Y) (poissonCellHeight (C.mean Y))

def actualCellWindow (Y : ℕ) (angle : ℝ) (vbar k : ℤ) : Finset ↥(Ioc 0 (C.J Y)) :=
  univ.filter (fun j => InPaperCell angle (C.mean Y)
    (gridCellLower (poissonCellHeight (C.mean Y)) k) (poissonCellHeight (C.mean Y))
      vbar (j : ℕ))

def actualCellBase (Y s : ℕ) (angle : ℝ) (vbar : ℤ)
    (r : C.Dilation Y) (k : ℤ) : Finset ↥(Ioc 0 (C.J Y)) :=
  (C.actualCellWindow Y angle vbar k).filter
    (fun j => RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ)))

def actualCellMembers (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (r : C.Dilation Y) (k : ℤ) : Finset ↥(Ioc 0 (C.J Y)) :=
  (C.actualCellWindow Y angle vbar k).filter (C.PaperMember Y s w vbar L0 r)

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem mem_actualCellWindow (Y : ℕ) (angle : ℝ) (vbar k : ℤ)
    (j : ↥(Ioc 0 (C.J Y))) :
    j ∈ C.actualCellWindow Y angle vbar k ↔ InPaperCell angle (C.mean Y)
      (gridCellLower (poissonCellHeight (C.mean Y)) k) (poissonCellHeight (C.mean Y))
        vbar (j : ℕ) := by
  simp only [actualCellWindow, mem_filter, mem_univ, true_and]

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem mem_actualCellMembers (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (r : C.Dilation Y) (k : ℤ) (j : ↥(Ioc 0 (C.J Y))) :
    j ∈ C.actualCellMembers Y s w angle vbar L0 r k ↔
      InPaperCell angle (C.mean Y) (gridCellLower (poissonCellHeight (C.mean Y)) k)
        (poissonCellHeight (C.mean Y)) vbar (j : ℕ) ∧ C.PaperMember Y s w vbar L0 r j := by
  simp only [actualCellMembers, mem_filter, C.mem_actualCellWindow]

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellMembers_subset_base (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (r : C.Dilation Y) (k : ℤ) :
    C.actualCellMembers Y s w angle vbar L0 r k ⊆ C.actualCellBase Y s angle vbar r k := by
  intro j hj
  obtain ⟨hwindow, hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hwindow, hm.1⟩

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellWindow_disjoint (Y : ℕ) (angle : ℝ) (vbar : ℤ)
    (hH : 0 < poissonCellHeight (C.mean Y)) {k k' : ℤ} (hne : k ≠ k') :
    Disjoint (C.actualCellWindow Y angle vbar k) (C.actualCellWindow Y angle vbar k') := by
  apply disjoint_left.mpr
  intro j hj hj'
  exact hne (gridCell_unique hH ((C.mem_actualCellWindow Y angle vbar k j).mp hj)
    ((C.mem_actualCellWindow Y angle vbar k' j).mp hj'))

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellWindow_partition (Y : ℕ) (angle : ℝ) (vbar : ℤ)
    (hH : 0 < poissonCellHeight (C.mean Y)) :
    (C.actualCellNumbers Y angle).biUnion (C.actualCellWindow Y angle vbar) =
      univ.filter (fun j : ↥(Ioc 0 (C.J Y)) =>
        ⌊(C.mean Y + (vbar : ℝ) - ((j : ℕ) : ℝ) * angle) /
          (poissonCellHeight (C.mean Y) : ℝ)⌋ ∈ C.actualCellNumbers Y angle) := by
  ext j
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, C.mem_actualCellWindow]
  constructor
  · rintro ⟨k, hk, hj⟩
    have hf := (gridCell_iff_floor hH k).mp hj
    simpa only [Int.cast_natCast] using (hf.symm ▸ hk)
  · intro hj
    refine ⟨_, hj, ?_⟩
    exact (gridCell_iff_floor hH _).mpr rfl

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellMembers_partition (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (r : C.Dilation Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) :
    (C.actualCellNumbers Y angle).biUnion (C.actualCellMembers Y s w angle vbar L0 r) =
      univ.filter (fun j : ↥(Ioc 0 (C.J Y)) => C.PaperMember Y s w vbar L0 r j ∧
        ⌊(C.mean Y + (vbar : ℝ) - ((j : ℕ) : ℝ) * angle) /
          (poissonCellHeight (C.mean Y) : ℝ)⌋ ∈ C.actualCellNumbers Y angle) := by
  ext j
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, C.mem_actualCellMembers]
  constructor
  · rintro ⟨k, hk, hj, hm⟩
    have hf := (gridCell_iff_floor hH k).mp hj
    exact ⟨hm, by simpa only [Int.cast_natCast] using (hf.symm ▸ hk)⟩
  · rintro ⟨hm, hj⟩
    exact ⟨_, hj, (gridCell_iff_floor hH _).mpr rfl, hm⟩

abbrev ActualCell (Y : ℕ) (angle : ℝ) := C.Dilation Y × ↥(C.actualCellNumbers Y angle)

abbrev ActualCellSites (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ) (L0 : ℕ)
    (c : C.ActualCell Y angle) :=
  ↥(C.actualCellMembers Y s w angle vbar L0 c.1 c.2.val)

def actualCellLocation (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ) (L0 : ℕ) :
    (Σ c : C.ActualCell Y angle, C.ActualCellSites Y s w angle vbar L0 c) → C.ReadOffset Y :=
  fun v => C.site Y s v.1.1 v.2.val

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellLocation_injective (Y s : ℕ) (w : C.Remainder Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (hH : 0 < poissonCellHeight (C.mean Y)) :
    Function.Injective (C.actualCellLocation Y s w angle vbar L0) := by
  rintro ⟨⟨r, k⟩, u⟩ ⟨⟨r', k'⟩, u'⟩ he
  have hu := (C.mem_actualCellMembers Y s w angle vbar L0 r k u.val).mp u.property
  have hu' := (C.mem_actualCellMembers Y s w angle vbar L0 r' k' u'.val).mp u'.property
  have he' : C.site Y s r u.val = C.site Y s r' u'.val := he
  obtain ⟨hr, hj⟩ := C.paperMember_unshared hu.2 r' u'.val he'.symm
  have hw' := hu'.1
  rw [hj] at hw'
  have hk : k = k' := Subtype.ext (gridCell_unique hH hu.1 hw')
  cases hr
  cases hk
  congr 1
  apply Subtype.ext
  exact hj.symm

def actualCellReadGeometry (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (hH : 0 < poissonCellHeight (C.mean Y)) :
    CellReadGeometry (C.ActualCellSites Y s w angle vbar L0) (C.Dilation Y)
      (C.ReadOffset Y) (C.J Y) where
  owner := Prod.fst
  site := C.site Y s
  loc := C.actualCellLocation Y s w angle vbar L0
  jmap := fun c u => u.val
  loc_injective := C.actualCellLocation_injective Y s w angle vbar L0 hH
  loc_eq := fun c u => rfl
  unshared := fun r j c u he => C.paperMember_unshared
    ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).2 r j he

def actualCellExponent (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ) (L0 : ℕ)
    (c : C.ActualCell Y angle) (u : C.ActualCellSites Y s w angle vbar L0 c) : ℤ :=
  Classical.choose ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).2.2

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellExponent_spec (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 : ℕ) (c : C.ActualCell Y angle) (u : C.ActualCellSites Y s w angle vbar L0 c) :
    C.coefficient Y s w c.1 u.val = (d.coeff 1 : ℝ) *
        (a : ℝ) ^ C.actualCellExponent Y s w angle vbar L0 c u ∧
      |C.actualCellExponent Y s w angle vbar L0 c u - vbar| ≤ (L0 : ℤ) :=
  Classical.choose_spec
    ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).2.2

def actualCellIndex (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) :
    Fin (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2) :=
  cellWindowIndex angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
    ⟨(u.val : ℕ), (mem_integerCellWindow_iff hangle (C.mean Y) vbar
      (poissonCellHeight (C.mean Y)) c.2 _).mpr
        ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).1⟩

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellIndex_spec (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (hangle : 0 < angle) (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) :
    ((u.val : ℕ) : ℤ) =
      cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 +
        (C.actualCellIndex Y s w angle hangle vbar L0 c u : ℕ) := by
  let j : ↥(integerCellWindow angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2) :=
    ⟨(u.val : ℕ), (mem_integerCellWindow_iff hangle (C.mean Y) vbar
      (poissonCellHeight (C.mean Y)) c.2 _).mpr
        ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).1⟩
  change j.val = cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 +
    (cellWindowIndex angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 j : ℕ)
  exact cellWindowIndex_spec angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 j

/-- Paper: lem:cells (Lemma F.16), actual member-cell read geometry. -/
theorem actualCellIndex_injective (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (hangle : 0 < angle) (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle) :
    Function.Injective (C.actualCellIndex Y s w angle hangle vbar L0 c) := by
  intro u v he
  have hu := C.actualCellIndex_spec Y s w angle hangle vbar L0 c u
  have hv := C.actualCellIndex_spec Y s w angle hangle vbar L0 c v
  rw [he] at hu
  have hn : ((u.val : ℕ) : ℤ) = ((v.val : ℕ) : ℤ) := hu.trans hv.symm
  apply Subtype.ext
  apply Subtype.ext
  exact_mod_cast hn

#print axioms actualCellWindow_partition
#print axioms actualCellMembers_partition
#print axioms actualCellLocation_injective
#print axioms actualCellReadGeometry
#print axioms actualCellExponent_spec
#print axioms actualCellIndex_spec
#print axioms actualCellIndex_injective

end
end LambertDigits.Normality.Divergence.Exponential.ModelData
