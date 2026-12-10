import LambertDigits.MultiValue.Model.Exponential.Members
import LambertDigits.MultiValue.Model.Exponential.CardGeometry
import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.Resonance.Geometry.Converse.RowsIdentity

/-! # Actual disjoint full-card cells of the multi-value model

The windows use the complete logarithmic mean,
while their height is determined only by the chosen pivot mean. Members
are determined by the common arithmetic remainder, before typicality of
reference cards is tested.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

/-- The concrete cell parameters at one scale, allowing the pivot class
to change with that scale. Numerical bounds are proved separately. -/
structure CellParameters (rank : ℕ) where
  pivot : Fin rank
  angle : ℝ
  theta : Fin rank → ℝ
  center : Fin rank → ℤ
  H : ℕ
  L0 : ℕ

namespace CellParameters
variable {rank : ℕ} (P : CellParameters rank)

/-- The mean entering the scalar pivot Poisson comparison. -/
def effectiveMean (mean : Fin rank → ℝ) : ℝ :=
  mean P.pivot + otherMeanSize (pivot := P.pivot) P.theta mean P.center

/-- the complete logarithmic mean M.
-/
def totalMean (mean : Fin rank → ℝ) : ℝ :=
  P.effectiveMean mean + P.center P.pivot

end CellParameters

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def actualCellNumbers (Y : ℕ) (P : CellParameters rank) : Finset ℤ :=
  paperCellNumbers P.angle (P.totalMean (C.mean Y)) (C.L Y) P.H

def actualCellWindow (Y : ℕ) (P : CellParameters rank) (k : ℤ) :
    Finset ↥(Ioc 0 (C.J Y)) :=
  univ.filter (fun j => InPaperCell P.angle (P.effectiveMean (C.mean Y))
    (gridCellLower P.H k) P.H (P.center P.pivot) (j : ℕ))

def actualCellBase (Y s : ℕ) (P : CellParameters rank)
    (r : C.Dilation Y) (k : ℤ) : Finset ↥(Ioc 0 (C.J Y)) :=
  (C.actualCellWindow Y P k).filter
    (fun j => RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ)))

def actualCellMembers (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (r : C.Dilation Y) (k : ℤ) : Finset ↥(Ioc 0 (C.J Y)) :=
  (C.actualCellWindow Y P k).filter (C.PaperMember Y s w P.center P.L0 r)

theorem mem_actualCellWindow (Y : ℕ) (P : CellParameters rank) (k : ℤ)
    (j : ↥(Ioc 0 (C.J Y))) :
    j ∈ C.actualCellWindow Y P k ↔ InMultiCell (pivot := P.pivot) P.theta (C.mean Y) P.center
      P.angle (gridCellLower P.H k) P.H (j : ℕ) := by
  simp only [actualCellWindow, mem_filter, mem_univ, true_and]
  rfl

theorem mem_actualCellMembers (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (r : C.Dilation Y) (k : ℤ) (j : ↥(Ioc 0 (C.J Y))) :
    j ∈ C.actualCellMembers Y s w P r k ↔
      InMultiCell (pivot := P.pivot) P.theta (C.mean Y) P.center
        P.angle (gridCellLower P.H k) P.H (j : ℕ) ∧ C.PaperMember Y s w P.center P.L0 r j := by
  simp only [actualCellMembers, mem_filter, C.mem_actualCellWindow]

theorem actualCellMembers_subset_base (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (r : C.Dilation Y) (k : ℤ) :
    C.actualCellMembers Y s w P r k ⊆ C.actualCellBase Y s P r k := by
  intro j hj
  obtain ⟨hwindow, hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hwindow, hm.1⟩

/-- Distinct actual cells are disjoint, with the half-open endpoint convention. -/
theorem actualCellWindow_disjoint (Y : ℕ) (P : CellParameters rank)
    (hH : 0 < P.H) {k k' : ℤ} (hne : k ≠ k') :
    Disjoint (C.actualCellWindow Y P k) (C.actualCellWindow Y P k') := by
  apply disjoint_left.mpr
  intro j hj hj'
  exact hne (gridCell_unique hH ((C.mem_actualCellWindow Y P k j).mp hj)
    ((C.mem_actualCellWindow Y P k' j).mp hj'))

/-- Exact partition by the grid index of the complete logarithmic mean. -/
theorem actualCellWindow_partition (Y : ℕ) (P : CellParameters rank) (hH : 0 < P.H) :
    (C.actualCellNumbers Y P).biUnion (C.actualCellWindow Y P) =
      univ.filter (fun j : ↥(Ioc 0 (C.J Y)) =>
        ⌊(P.totalMean (C.mean Y) - ((j : ℕ) : ℝ) * P.angle) / (P.H : ℝ)⌋ ∈
          C.actualCellNumbers Y P) := by
  ext j
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, C.mem_actualCellWindow]
  constructor
  · rintro ⟨k, hk, hj⟩
    have hf := (gridCell_iff_floor hH k).mp hj
    simpa only [CellParameters.totalMean, Int.cast_natCast] using (hf.symm ▸ hk)
  · intro hj
    refine ⟨_, hj, ?_⟩
    exact (gridCell_iff_floor hH _).mpr rfl

abbrev ActualCell (Y : ℕ) (P : CellParameters rank) :=
  C.Dilation Y × ↥(C.actualCellNumbers Y P)

abbrev ActualCellSites (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (c : C.ActualCell Y P) := ↥(C.actualCellMembers Y s w P c.1 c.2.val)

def actualCellLocation (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank) :
    (Σ c : C.ActualCell Y P, C.ActualCellSites Y s w P c) → C.ReadOffset Y :=
  fun v => C.site Y s v.1.1 v.2.val

/-- Actual rough sites identify the row and position; the half-open
window then identifies the cell. -/
theorem actualCellLocation_injective (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (hH : 0 < P.H) :
    Function.Injective (C.actualCellLocation Y s w P) := by
  rintro ⟨⟨r, k⟩, u⟩ ⟨⟨r', k'⟩, u'⟩ he
  have hu := (C.mem_actualCellMembers Y s w P r k u.val).mp u.property
  have hu' := (C.mem_actualCellMembers Y s w P r' k' u'.val).mp u'.property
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

def actualCellReadGeometry (Y s : ℕ) (w : C.Remainder Y s)
    (P : CellParameters rank) (hH : 0 < P.H) :
    CellReadGeometry (C.ActualCellSites Y s w P) (C.Dilation Y) (C.ReadOffset Y) (C.J Y) where
  owner := Prod.fst
  site := C.site Y s
  loc := C.actualCellLocation Y s w P
  jmap := fun _ u => u.val
  loc_injective := C.actualCellLocation_injective Y s w P hH
  loc_eq := fun _ _ => rfl
  unshared := fun r j c u he => C.paperMember_unshared
    ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).2 r j he

/-- Every actual member retains its complete arithmetic outside vector. -/
def actualCellExponent (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) : Fin rank → ℤ :=
  Classical.choose ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).2.2

theorem actualCellExponent_spec (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
    C.coefficient Y s w c.1 u.val = (d.coeff 1 : ℝ) *
        (∏ b, (a b : ℝ) ^ C.actualCellExponent Y s w P c u b) ∧
      ∀ b, |C.actualCellExponent Y s w P c u b - P.center b| ≤ (P.L0 : ℤ) :=
  Classical.choose_spec
    ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).2.2

def actualCellIndex (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (hangle : 0 < P.angle) (c : C.ActualCell Y P)
    (u : C.ActualCellSites Y s w P c) :
    Fin (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2) :=
  cellWindowIndex P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2
    ⟨(u.val : ℕ), (mem_integerCellWindow_iff hangle (P.effectiveMean (C.mean Y))
      (P.center P.pivot) P.H c.2 _).mpr
        ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).1⟩

theorem actualCellIndex_spec (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (hangle : 0 < P.angle) (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
    ((u.val : ℕ) : ℤ) =
      cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2 +
        (C.actualCellIndex Y s w P hangle c u : ℕ) := by
  let j : ↥(integerCellWindow P.angle (P.effectiveMean (C.mean Y))
      (P.center P.pivot) P.H c.2) :=
    ⟨(u.val : ℕ), (mem_integerCellWindow_iff hangle (P.effectiveMean (C.mean Y))
      (P.center P.pivot) P.H c.2 _).mpr
        ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).1⟩
  exact cellWindowIndex_spec P.angle (P.effectiveMean (C.mean Y))
    (P.center P.pivot) P.H c.2 j

theorem actualCellIndex_injective (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (hangle : 0 < P.angle) (c : C.ActualCell Y P) :
    Function.Injective (C.actualCellIndex Y s w P hangle c) := by
  intro u v he
  have hu := C.actualCellIndex_spec Y s w P hangle c u
  have hv := C.actualCellIndex_spec Y s w P hangle c v
  rw [he] at hu
  have hn : ((u.val : ℕ) : ℤ) = ((v.val : ℕ) : ℤ) := hu.trans hv.symm
  apply Subtype.ext
  apply Subtype.ext
  exact_mod_cast hn

#print axioms actualCellWindow_partition
#print axioms actualCellLocation_injective
#print axioms actualCellReadGeometry
#print axioms actualCellExponent_spec
#print axioms actualCellIndex_spec

end ModelData
end LambertDigits.MultiValue.Model.Exponential
