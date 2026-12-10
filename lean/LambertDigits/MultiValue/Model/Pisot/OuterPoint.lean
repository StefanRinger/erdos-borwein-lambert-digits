import LambertDigits.MultiValue.Model.Pisot.BilateralCoefficients
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticUnpartitioned
import LambertDigits.MultiValue.Model.Exponential.ConcreteCells
import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

set_option backward.isDefEq.respectTransparency false

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeFullEmbedding (Y : ℕ) :
    multiplicativeForwardOffset d Y ↪ ↥(multiplicativeShifts d Y) :=
  ⟨multiplicativeForwardIndex d Y, multiplicative_forward_index_injective d Y⟩

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeSelectionMask {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (P : CellParameters rank) : Finset ↥(multiplicativeShifts d Y) :=
  let C := multiplicativeArithmeticData d theta pivot
  cellSiteMask (C.ActualCellSites Y s w P)
    (fun t => multiplicativeFullEmbedding d Y
      (C.actualCellLocation Y s w P t))

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_backward_index_non_selected {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (P : CellParameters rank) (r : multiplicativeDilation d Y)
    {j : ℤ} (hj : j ∈ Icc (-(multiplicativeH d Y : ℤ)) 0) :
    multiplicativeReadIndex d Y s r j ∉
      multiplicativeSelectionMask d theta pivot Y s w P := by
  let C := multiplicativeArithmeticData d theta pivot
  have hfull : j ∈ multiplicativeReadWindow d Y := by
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp hj).1, ?_⟩
    exact (mem_Icc.mp hj).2.trans (by positivity)
  intro hmem
  obtain ⟨t, _, he⟩ := mem_image.mp hmem
  have hmember := (C.mem_actualCellMembers Y s w P
    t.1.1 t.1.2.val t.2.val).mp t.2.property
  have hR : RoughAt (multiplicativeD d Y)
      (ceilIndex t.1.1.val s + t.2.val.val) := hmember.2.1
  have hpos : 0 < t.2.val.val := (mem_Ioc.mp t.2.val.property).1
  have hez := congrArg Subtype.val he
  rw [multiplicative_read_index_value d r hfull] at hez
  change (ceilingSourceOffset t.1.1.val s t.2.val.val : ℤ) =
    activeRowsOffset r.val s j at hez
  exact (rough_positive_offset_ne_backward_row t.1.1.property r.property hR hpos j
    (mem_Icc.mp hj).2) hez.symm

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeBackwardPoint {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (kernel : ℕ → Fin q → ℝ) (x : multiplicativeField d Y)
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ)),
    ((∏ b : Fin rank, (a b : ℝ) ^ x (multiplicativeReadIndex d Y s r j.val, b)) *
      multiplicativeSignedCoefficient d Y s w r j.val) • kernel (-j.val).toNat

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
def multiplicativeExteriorPoint {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (P : CellParameters rank) (kernel : ℕ → Fin q → ℝ)
    (outside : FullOutsideCounts (rank := rank)
      ((multiplicativeArithmeticData d theta pivot).ActualCellSites Y s w P)
      (fun t => multiplicativeFullEmbedding d Y
        ((multiplicativeArithmeticData d theta pivot).actualCellLocation Y s w P t)))
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ)),
    ((∏ b : Fin rank, (a b : ℝ) ^ outside ⟨(multiplicativeReadIndex d Y s r j.val, b),
        fun h => multiplicative_backward_index_non_selected d theta pivot Y s w P r j.property
          ((full_cell_mask_mem_iff _ _ b).mp h)⟩) *
      multiplicativeSignedCoefficient d Y s w r j.val) • kernel (-j.val).toNat

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_exterior_point_at_full_field {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (P : CellParameters rank) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField d Y) (r : multiplicativeDilation d Y) :
    let C := multiplicativeArithmeticData d theta pivot
    multiplicativeExteriorPoint d theta pivot Y s w P kernel
      (outsideCounts (fun c => C.ActualCellSites Y s w P c × Fin rank)
        (fullCellLoc (C.ActualCellSites Y s w P)
          (fun t => multiplicativeFullEmbedding d Y (C.actualCellLocation Y s w P t))) x) r =
      multiplicativeBackwardPoint d Y s w kernel x r := by
  rfl

/-- Genuine signed backward coordinates and actual cube itineraries.
-/
theorem multiplicative_backward_point_eq_read_sum {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField d Y) (r : multiplicativeDilation d Y) :
    multiplicativeBackwardPoint d Y s w kernel x r =
      -∑ j ∈ Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ),
        ((∏ b : Fin rank, (a b : ℝ) ^ x (multiplicativeReadIndex d Y s r j, b)) *
          multiplicativeSignedCoefficient d Y s w r j) • kernel (-j).toNat := by
  unfold multiplicativeBackwardPoint
  apply congrArg (fun z : Fin q → ℝ => -z)
  exact sum_coe_sort (Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ))
    (fun j : ℤ => ((∏ b : Fin rank, (a b : ℝ) ^ x (multiplicativeReadIndex d Y s r j, b)) *
      multiplicativeSignedCoefficient d Y s w r j) • kernel (-j).toNat)

end LambertDigits.MultiValue.Model.Pisot

#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_backward_index_non_selected
#print axioms LambertDigits.MultiValue.Model.Pisot.multiplicative_exterior_point_at_full_field
