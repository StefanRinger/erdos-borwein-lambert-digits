import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.SafeCell
import Mathlib.Logic.Equiv.Prod

/-!
# The actual product of safe-cell Poisson permutation weights

All exponent matrices are constructed from integer offsets and position
multisets. Safety proves that every reassignment remains nonnegative.
A selected cell is split off by a concrete equivalence; exchanging its two
labels leaves every other factor unchanged.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset
open scoped Classical
noncomputable section

structure SafePoissonCell (α : Type*) where
  A : α → ℤ
  q : α → ℤ
  aLo : ℝ
  aHi : ℝ
  μ : ℝ
  H : ℝ
  R : ℝ
  D : ℝ
  mean_pos : 0 < μ
  bulk_pos : H < μ
  rank_diameter_nonneg : 0 ≤ R
  offset_diameter_nonneg : 0 ≤ D
  offset_bounds : ∀ u, aLo ≤ (A u : ℝ) ∧ (A u : ℝ) ≤ aHi
  safe : safePositions q aLo aHi μ H
  row_bound : ∀ u v, |(A v : ℝ) - A u| ≤ D
  column_bound : ∀ r t, |(q t : ℝ) - q r| ≤ R

namespace SafePoissonCell

variable {α : Type*} [Fintype α] [DecidableEq α] (F : SafePoissonCell α)

def weight (σ : Equiv.Perm α) : ℝ :=
  poissonAssignmentWeight F.μ (safeExponents F.A F.q) σ

def cost : ℝ := F.R * F.D / (F.μ - F.H)

omit [DecidableEq α] in
theorem weight_pos (σ : Equiv.Perm α) : 0 < F.weight σ :=
  assignmentWeight_pos (fun u r => poissonWeight F.μ (safeExponents F.A F.q u r))
    (fun _ _ => poissonWeight_pos F.mean_pos _) σ

omit [Fintype α] [DecidableEq α] in
theorem exponent_nonnegative (u r : α) : 0 ≤ F.A u - F.q r :=
  safe_position_pair_nonneg F.A F.q F.bulk_pos F.offset_bounds F.safe u r

theorem weight_swap_le (u v : α) (σ : Equiv.Perm α) :
    F.weight σ ≤ Real.exp F.cost * F.weight (swapLabels u v σ) := by
  apply poissonAssignmentWeight_swap_le F.mean_pos (sub_pos.mpr F.bulk_pos)
    F.rank_diameter_nonneg F.offset_diameter_nonneg (safeExponents F.A F.q)
    (safeExponents_rectangle F.A F.q F.exponent_nonnegative)
  · intro u r
    rw [safeExponents_cast F.A F.q F.exponent_nonnegative]
    have hh := (safe_position_pair_bulk F.A F.q F.offset_bounds F.safe u r).1
    linarith
  · exact safeExponents_row_bound F.A F.q F.exponent_nonnegative F.row_bound
  · exact safeExponents_column_bound F.A F.q F.exponent_nonnegative F.column_bound

end SafePoissonCell

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

abbrev OtherCellAssignments (c : κ) := ∀ d : {d : κ // d ≠ c}, Equiv.Perm (α d)

def cellFactorEquiv (c : κ) :
    (∀ d, Equiv.Perm (α d)) ≃ OtherCellAssignments α c × Equiv.Perm (α c) :=
  (Equiv.piSplitAt c (fun d => Equiv.Perm (α d))).trans (Equiv.prodComm _ _)

omit [Fintype κ] [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)] in
@[simp] theorem cellFactorEquiv_symm_self (c : κ) (z : OtherCellAssignments α c)
    (σ : Equiv.Perm (α c)) : (cellFactorEquiv α c).symm (z, σ) c = σ := by
  simp [cellFactorEquiv, Equiv.piSplitAt]

omit [Fintype κ] [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)] in
@[simp] theorem cellFactorEquiv_symm_other (c d : κ) (hcd : d ≠ c)
    (z : OtherCellAssignments α c) (σ : Equiv.Perm (α c)) :
    (cellFactorEquiv α c).symm (z, σ) d = z ⟨d, hcd⟩ := by
  simp [cellFactorEquiv, Equiv.piSplitAt, hcd]

def poissonCellProduct (F : ∀ c, SafePoissonCell (α c))
    (σ : ∀ c, Equiv.Perm (α c)) : ℝ := ∏ c, (F c).weight (σ c)

omit [DecidableEq κ] [∀ c, DecidableEq (α c)] in
theorem poissonCellProduct_pos (F : ∀ c, SafePoissonCell (α c))
    (σ : ∀ c, Equiv.Perm (α c)) : 0 < poissonCellProduct α F σ :=
  prod_pos fun c _ => (F c).weight_pos _

/-- The genuinely constructed product law inherits the one-cell swap factor;
every other cell cancels exactly, without a bound involving its size. -/
theorem poissonCellProduct_swap_le (F : ∀ c, SafePoissonCell (α c))
    (c : κ) (z : OtherCellAssignments α c) (u v : α c) (σ : Equiv.Perm (α c)) :
    poissonCellProduct α F ((cellFactorEquiv α c).symm (z, σ)) ≤
      Real.exp (F c).cost *
        poissonCellProduct α F ((cellFactorEquiv α c).symm (z, swapLabels u v σ)) := by
  have hsplit (τ : Equiv.Perm (α c)) :
      poissonCellProduct α F ((cellFactorEquiv α c).symm (z, τ)) =
        (F c).weight τ * ∏ d ∈ univ.erase c,
          (F d).weight ((cellFactorEquiv α c).symm (z, σ) d) := by
    unfold poissonCellProduct
    rw [← mul_prod_erase univ _ (mem_univ c), cellFactorEquiv_symm_self]
    congr 1
    apply prod_congr rfl
    intro d hd
    have hdc : d ≠ c := (mem_erase.mp hd).1
    rw [cellFactorEquiv_symm_other α c d hdc, cellFactorEquiv_symm_other α c d hdc]
  rw [hsplit σ, hsplit (swapLabels u v σ)]
  have ht : 0 ≤ ∏ d ∈ univ.erase c,
      (F d).weight ((cellFactorEquiv α c).symm (z, σ) d) :=
    prod_nonneg fun d _ => ((F d).weight_pos _).le
  have hh := mul_le_mul_of_nonneg_right ((F c).weight_swap_le u v σ) ht
  simpa only [mul_assoc] using hh

theorem poissonCellProduct_swap_le_uniform (F : ∀ c, SafePoissonCell (α c))
    (ε : ℝ) (hcost : ∀ c, (F c).cost ≤ ε)
    (c : κ) (z : OtherCellAssignments α c) (u v : α c) (σ : Equiv.Perm (α c)) :
    poissonCellProduct α F ((cellFactorEquiv α c).symm (z, σ)) ≤
      Real.exp ε *
        poissonCellProduct α F ((cellFactorEquiv α c).symm (z, swapLabels u v σ)) :=
  (poissonCellProduct_swap_le α F c z u v σ).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hcost c))
      (poissonCellProduct_pos α F _).le)

end
end LambertDigits.Digits.Foundation.PoissonCells
