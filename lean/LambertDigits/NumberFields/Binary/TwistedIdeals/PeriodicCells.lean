import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic

/-! # Exact periodic lattice cells

In case IV, complete lattice cells have exactly the finite residue mean. Only cells
meeting the boundary can contribute an error. This file keeps the actual
integer points and actual finite sums throughout.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.NumberFields.Binary.TwistedIdeals

variable {d : ℕ}

/-- The actual integer point in a cell with side length `M`. -/
def cellPoint (M : ℕ) (z : Fin d → ℤ) (r : Fin d → Fin M) : Fin d → ℤ :=
  fun i => (M : ℤ) * z i + (r i).val

/-- The cell index under Euclidean integer division. -/
def cellIndex (M : ℕ) (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / (M : ℤ)

/-- The residue of a literal lattice point in its cell. -/
def cellResidue (M : ℕ) (hM : 0 < M) (x : Fin d → ℤ) : Fin d → Fin M :=
  fun i => ⟨(x i % (M : ℤ)).toNat, by
    have hpos : (0 : ℤ) < M := by exact_mod_cast hM
    have hlo := Int.emod_nonneg (x i) hpos.ne'
    have hhi := Int.emod_lt_of_pos (x i) hpos
    omega⟩

@[simp] theorem cellPoint_index_residue (M : ℕ) (hM : 0 < M) (x : Fin d → ℤ) :
    cellPoint M (cellIndex M x) (cellResidue M hM x) = x := by
  funext i
  simp only [cellPoint, cellIndex, cellResidue]
  have hpos : (0 : ℤ) < M := by exact_mod_cast hM
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  exact Int.mul_ediv_add_emod (x i) M

@[simp] theorem cellIndex_cellPoint (M : ℕ) (hM : 0 < M)
    (z : Fin d → ℤ) (r : Fin d → Fin M) : cellIndex M (cellPoint M z r) = z := by
  funext i
  have hpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hr : (0 : ℤ) ≤ (r i).val ∧ ((r i).val : ℤ) < M := by
    exact ⟨by positivity, by exact_mod_cast (r i).isLt⟩
  simp only [cellIndex, cellPoint]
  rw [Int.mul_add_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt hr.1 hr.2, add_zero]

/-- Distinct residues are distinct actual lattice points. -/
theorem cellPoint_injective (M : ℕ) (z : Fin d → ℤ) :
    Function.Injective (cellPoint M z) := by
  intro r s h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp [cellPoint] at hi
  omega

/-- A complete actual lattice cell. -/
def latticeCell (M : ℕ) (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (cellPoint M z)

@[simp] theorem mem_latticeCell (M : ℕ) (hM : 0 < M)
    (z x : Fin d → ℤ) : x ∈ latticeCell M z ↔ cellIndex M x = z := by
  constructor
  · intro hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact cellIndex_cellPoint M hM z r
  · intro hx
    refine Finset.mem_image.mpr ⟨cellResidue M hM x, Finset.mem_univ _, ?_⟩
    rw [← hx, cellPoint_index_residue]

@[simp] theorem latticeCell_card (M : ℕ) (z : Fin d → ℤ) :
    (latticeCell M z).card = M ^ d := by
  rw [latticeCell, Finset.card_image_of_injective _ (cellPoint_injective M z)]
  simp

/-- Complete cells of distinct indices are disjoint. -/
theorem latticeCell_disjoint (M : ℕ) (hM : 0 < M)
    {z y : Fin d → ℤ} (hzy : z ≠ y) : Disjoint (latticeCell M z) (latticeCell M y) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hzy ((mem_latticeCell M hM z x).mp hx |>.symm.trans
    ((mem_latticeCell M hM y x).mp hy))

/-- The exact residue sum of a weight constant under translations by `M`. -/
theorem sum_latticeCell (M : ℕ) (z : Fin d → ℤ) (w : (Fin d → ℤ) → ℝ)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    ∑ x ∈ latticeCell M z, w x = ∑ r : Fin d → Fin M, w (fun i => (r i).val) := by
  rw [latticeCell, Finset.sum_image]
  · exact Finset.sum_congr rfl fun r _ => hperiod z r
  · exact fun _ _ _ _ h => cellPoint_injective M z h

/-- The literal average over one residue cube. -/
def residueMean (M : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  (∑ r : Fin d → Fin M, w (fun i => (r i).val)) / (M : ℝ) ^ d

/-- The residue mean lies in the same unit interval as the original real weights. -/
theorem abs_residueMean_le (M : ℕ) (hM : 0 < M) (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ x, |w x| ≤ 1) : |residueMean M w| ≤ 1 := by
  have hpow : 0 < (M : ℝ) ^ d := pow_pos (by exact_mod_cast hM) _
  rw [residueMean, abs_div, abs_of_pos hpow, div_le_one hpow]
  calc
    |∑ r : Fin d → Fin M, w (fun i => (r i).val)| ≤
        ∑ r : Fin d → Fin M, |w (fun i => (r i).val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin d → Fin M, (1 : ℝ) := Finset.sum_le_sum fun r _ => hw _
    _ = (M : ℝ) ^ d := by simp

end LambertDigits.NumberFields.Binary.TwistedIdeals
