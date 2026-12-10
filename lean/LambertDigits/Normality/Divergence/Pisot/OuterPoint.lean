import LambertDigits.Normality.Divergence.Pisot.BilateralCoefficients
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticUnpartitioned
import LambertDigits.Normality.Divergence.Exponential.ConcreteCells

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ} (d : MStarDataDiv a)

set_option backward.isDefEq.respectTransparency false

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeFullEmbedding (Y : ℕ) :
    multiplicativeForwardOffset d Y ↪ ↥(multiplicativeShifts d Y) :=
  ⟨multiplicativeForwardIndex d Y, multiplicative_forward_index_injective d Y⟩

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeSelectionMask {a : ℕ} (d : MStarDataDiv a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) : Finset ↥(multiplicativeShifts d Y) :=
  let C := multiplicativeArithmeticData d theta pivot
  cellSiteMask (C.ActualCellSites Y s w angle vbar L0)
    (fun t => multiplicativeFullEmbedding d Y
      (C.actualCellLocation Y s w angle vbar L0 t))

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_backward_index_non_selected {a : ℕ} (d : MStarDataDiv a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (r : multiplicativeDilation d Y)
    {j : ℤ} (hj : j ∈ Icc (-(multiplicativeH d Y : ℤ)) 0) :
    multiplicativeReadIndex d Y s r j ∉
      multiplicativeSelectionMask d theta pivot Y s w angle vbar L0 := by
  let C := multiplicativeArithmeticData d theta pivot
  have hfull : j ∈ multiplicativeReadWindow d Y := by
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp hj).1, ?_⟩
    exact (mem_Icc.mp hj).2.trans (by positivity)
  intro hmem
  obtain ⟨t, _, he⟩ := mem_image.mp hmem
  have hmember := (C.mem_actualCellMembers Y s w angle vbar L0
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

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeBackwardPoint {a q : ℕ} (d : MStarDataDiv a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (kernel : ℕ → Fin q → ℝ) (x : multiplicativeField d Y)
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ)),
    ((a : ℝ) ^ x (multiplicativeReadIndex d Y s r j.val) *
      multiplicativeSignedCoefficient d Y s w r j.val) • kernel (-j.val).toNat

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
def multiplicativeExteriorPoint {a q : ℕ} (d : MStarDataDiv a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (kernel : ℕ → Fin q → ℝ)
    (outside : ExcludedExponents (multiplicativeSelectionMask d theta pivot Y s w angle vbar L0))
    (r : multiplicativeDilation d Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ)),
    ((a : ℝ) ^ outside ⟨multiplicativeReadIndex d Y s r j.val,
        multiplicative_backward_index_non_selected d theta pivot Y s w angle vbar L0 r j.property⟩ *
      multiplicativeSignedCoefficient d Y s w r j.val) • kernel (-j.val).toNat

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_exterior_point_at_full_field {a q : ℕ} (d : MStarDataDiv a) 
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d)
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField d Y) (r : multiplicativeDilation d Y) :
    let C := multiplicativeArithmeticData d theta pivot
    multiplicativeExteriorPoint d theta pivot Y s w angle vbar L0 kernel
      (outsideCounts (C.ActualCellSites Y s w angle vbar L0)
        (fun t => multiplicativeFullEmbedding d Y (C.actualCellLocation Y s w angle vbar L0 t)) x) r =
      multiplicativeBackwardPoint d Y s w kernel x r := by
  rfl

/-- Paper: thm:J (Theorem 7.1), genuine signed backward coordinates and actual cube itineraries. -/
theorem multiplicative_backward_point_eq_read_sum {a q : ℕ} (d : MStarDataDiv a) 
    (Y s : ℕ) (w : multiplicativeRemainderCode d Y s) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField d Y) (r : multiplicativeDilation d Y) :
    multiplicativeBackwardPoint d Y s w kernel x r =
      -∑ j ∈ Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ),
        ((a : ℝ) ^ x (multiplicativeReadIndex d Y s r j) *
          multiplicativeSignedCoefficient d Y s w r j) • kernel (-j).toNat := by
  unfold multiplicativeBackwardPoint
  apply congrArg (fun z : Fin q → ℝ => -z)
  exact sum_coe_sort (Icc (-(multiplicativeH d Y : ℤ)) (0 : ℤ))
    (fun j : ℤ => ((a : ℝ) ^ x (multiplicativeReadIndex d Y s r j) *
      multiplicativeSignedCoefficient d Y s w r j) • kernel (-j).toNat)

end LambertDigits.Normality.Divergence.Pisot

#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_backward_index_non_selected
#print axioms LambertDigits.Normality.Divergence.Pisot.multiplicative_exterior_point_at_full_field
