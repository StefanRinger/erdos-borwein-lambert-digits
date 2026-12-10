import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticBilateral
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticUnpartitioned
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteCells

/-!
# The contracting point is a function of the actual excluded counts

Every selected forward member is rough.  The signed unshared-site lemma
therefore excludes every nonpositive backward position, even in another
row.  The complete contracting point factors through the literal outside
field of the same raw Poisson fiber.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def multiplicativeFullEmbedding (η c : ℝ) (Y : ℕ) :
    multiplicativeForwardOffset η c Y ↪ ↥(multiplicativeShifts η c Y) :=
  ⟨multiplicativeForwardIndex η c Y, multiplicative_forward_index_injective η c Y⟩

def multiplicativeSelectionMask {a : ℕ} (d : MStarData a) (η c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d η c)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) : Finset ↥(multiplicativeShifts η c Y) :=
  let C := multiplicativeArithmeticData d η c theta pivot
  cellSiteMask (C.ActualCellSites Y s w angle vbar L0)
    (fun t => multiplicativeFullEmbedding η c Y
      (C.actualCellLocation Y s w angle vbar L0 t))

theorem multiplicative_backward_index_non_selected {a : ℕ} (d : MStarData a)
    (η c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d η c)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (r : multiplicativeDilation Y)
    {j : ℤ} (hj : j ∈ Icc (-(multiplicativeH η c Y : ℤ)) 0) :
    multiplicativeReadIndex η c Y s r j ∉
      multiplicativeSelectionMask d η c theta pivot Y s w angle vbar L0 := by
  let C := multiplicativeArithmeticData d η c theta pivot
  have hfull : j ∈ multiplicativeReadWindow η c Y := by
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp hj).1, ?_⟩
    exact (mem_Icc.mp hj).2.trans (by positivity)
  intro hmem
  obtain ⟨t, _, he⟩ := mem_image.mp hmem
  have hmember := (C.mem_actualCellMembers Y s w angle vbar L0
    t.1.1 t.1.2.val t.2.val).mp t.2.property
  have hR : RoughAt (multiplicativeD Y)
      (ceilIndex t.1.1.val s + t.2.val.val) := hmember.2.1
  have hpos : 0 < t.2.val.val := (mem_Ioc.mp t.2.val.property).1
  have hez := congrArg Subtype.val he
  rw [multiplicative_read_index_value r hfull] at hez
  change (ceilingSourceOffset t.1.1.val s t.2.val.val : ℤ) =
    activeRowsOffset r.val s j at hez
  exact (rough_positive_offset_ne_backward_row t.1.1.property r.property hR hpos j
    (mem_Icc.mp hj).2) hez.symm

def multiplicativeBackwardPoint {a q : ℕ} (d : MStarData a) (η c : ℝ)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s)
    (kernel : ℕ → Fin q → ℝ) (x : multiplicativeField η c Y)
    (r : multiplicativeDilation Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH η c Y : ℤ)) (0 : ℤ)),
    ((a : ℝ) ^ x (multiplicativeReadIndex η c Y s r j.val) *
      multiplicativeSignedCoefficient d η c Y s w r j.val) • kernel (-j.val).toNat

/-- The exact outer-point argument required by the full raw-fiber atom
theorem.  It reads only the field coordinates outside the selected mask. -/
def multiplicativeExteriorPoint {a q : ℕ} (d : MStarData a) (η c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d η c)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (kernel : ℕ → Fin q → ℝ)
    (outside : ExcludedExponents (multiplicativeSelectionMask d η c theta pivot Y s w angle vbar L0))
    (r : multiplicativeDilation Y) : Fin q → ℝ :=
  -∑ j : ↥(Icc (-(multiplicativeH η c Y : ℤ)) (0 : ℤ)),
    ((a : ℝ) ^ outside ⟨multiplicativeReadIndex η c Y s r j.val,
        multiplicative_backward_index_non_selected d η c theta pivot Y s w angle vbar L0 r j.property⟩ *
      multiplicativeSignedCoefficient d η c Y s w r j.val) • kernel (-j.val).toNat

theorem multiplicative_exterior_point_at_full_field {a q : ℕ} (d : MStarData a) (η c : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d η c)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField η c Y) (r : multiplicativeDilation Y) :
    let C := multiplicativeArithmeticData d η c theta pivot
    multiplicativeExteriorPoint d η c theta pivot Y s w angle vbar L0 kernel
      (outsideCounts (C.ActualCellSites Y s w angle vbar L0)
        (fun t => multiplicativeFullEmbedding η c Y (C.actualCellLocation Y s w angle vbar L0 t)) x) r =
      multiplicativeBackwardPoint d η c Y s w kernel x r := by
  rfl

theorem multiplicative_backward_point_eq_read_sum {a q : ℕ} (d : MStarData a) (η c : ℝ)
    (Y s : ℕ) (w : multiplicativeRemainderCode d η c Y s) (kernel : ℕ → Fin q → ℝ)
    (x : multiplicativeField η c Y) (r : multiplicativeDilation Y) :
    multiplicativeBackwardPoint d η c Y s w kernel x r =
      -∑ j ∈ Icc (-(multiplicativeH η c Y : ℤ)) (0 : ℤ),
        ((a : ℝ) ^ x (multiplicativeReadIndex η c Y s r j) *
          multiplicativeSignedCoefficient d η c Y s w r j) • kernel (-j).toNat := by
  unfold multiplicativeBackwardPoint
  apply congrArg (fun z : Fin q → ℝ => -z)
  exact sum_coe_sort (Icc (-(multiplicativeH η c Y : ℤ)) (0 : ℤ))
    (fun j : ℤ => ((a : ℝ) ^ x (multiplicativeReadIndex η c Y s r j) *
      multiplicativeSignedCoefficient d η c Y s w r j) • kernel (-j).toNat)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_backward_index_non_selected
#print axioms LambertDigits.Pisot.Transfer.multiplicative_exterior_point_at_full_field
