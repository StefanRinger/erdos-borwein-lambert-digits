import LambertDigits.NumberFields.Binary.TwistedIdeals.PeriodicCells

/-! # Exact cancellation away from partially occupied lattice cells -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ}

/-- The actual cell indices hit by the finite set of lattice points. -/
def cellIndices (M : ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  S.image (cellIndex M)

/-- The actual lattice points of the finite set within one cell. -/
def cellSlice (M : ℕ) (S : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    Finset (Fin d → ℤ) := S.filter (fun x => cellIndex M x = z)

/-- Cells hit by the set which are not completely contained in it. -/
def partialCells (M : ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (cellIndices M S).filter (fun z => ¬ latticeCell M z ⊆ S)

/-- The actual fiber is contained in the complete lattice cell. -/
theorem cellSlice_subset (M : ℕ) (hM : 0 < M) (S : Finset (Fin d → ℤ))
    (z : Fin d → ℤ) : cellSlice M S z ⊆ latticeCell M z := by
  intro x hx
  exact (mem_latticeCell M hM z x).mpr (Finset.mem_filter.mp hx).2

/-- An occupied full cell has no missing points. -/
theorem cellSlice_eq_of_full (M : ℕ) (hM : 0 < M) (S : Finset (Fin d → ℤ))
    (z : Fin d → ℤ) (hz : latticeCell M z ⊆ S) :
    cellSlice M S z = latticeCell M z := by
  apply Finset.Subset.antisymm (cellSlice_subset M hM S z)
  intro x hx
  exact Finset.mem_filter.mpr ⟨hz hx, (mem_latticeCell M hM z x).mp hx⟩

/-- Exact decomposition of any finite weighted sum by the actual cell index. -/
theorem sum_cellSlice (M : ℕ) (S : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ cellIndices M S, ∑ x ∈ cellSlice M S z, w x = ∑ x ∈ S, w x := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun x hx => Finset.mem_image_of_mem (cellIndex M) hx) w

/-- Centering by the residue mean annihilates each complete lattice cell. -/
theorem sum_centered_latticeCell (M : ℕ) (hM : 0 < M) (z : Fin d → ℤ)
    (w : (Fin d → ℤ) → ℝ)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    ∑ x ∈ latticeCell M z, (w x - residueMean M w) = 0 := by
  rw [Finset.sum_sub_distrib, sum_latticeCell M z w hperiod]
  simp only [Finset.sum_const, nsmul_eq_mul, latticeCell_card, Nat.cast_pow]
  rw [residueMean, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))]
  exact sub_self _

/-- The centered actual sum is supported on the actual partially occupied cells. -/
theorem sum_centered_eq_partial (M : ℕ) (hM : 0 < M) (S : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    ∑ x ∈ S, (w x - residueMean M w) =
      ∑ z ∈ partialCells M S, ∑ x ∈ cellSlice M S z, (w x - residueMean M w) := by
  rw [← sum_cellSlice M S]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hn
  have hfull : latticeCell M z ⊆ S := by
    simpa [partialCells, hz] using hn
  rw [cellSlice_eq_of_full M hM S z hfull]
  exact sum_centered_latticeCell M hM z w hperiod

/-- Literal periodic lattice sums differ from their residue mean by at most
`2 M^d` times the number of partially occupied cells. -/
theorem periodic_sum_deviation_le_partialCells
    (M : ℕ) (hM : 0 < M) (S : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    |(∑ x ∈ S, w x) - residueMean M w * S.card| ≤
      2 * (partialCells M S).card * (M : ℝ) ^ d := by
  have heq : (∑ x ∈ S, w x) - residueMean M w * S.card =
      ∑ x ∈ S, (w x - residueMean M w) := by
    simp [Finset.sum_sub_distrib, mul_comm]
  rw [heq, sum_centered_eq_partial M hM S w hperiod]
  calc
    _ ≤ ∑ z ∈ partialCells M S,
        |∑ x ∈ cellSlice M S z, (w x - residueMean M w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ partialCells M S, (2 * (M : ℝ) ^ d) := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        _ ≤ ∑ x ∈ cellSlice M S z, |w x - residueMean M w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ cellSlice M S z, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hbound := (abs_sub (w x) (residueMean M w)).trans
            (add_le_add (hw x) (abs_residueMean_le M hM w hw))
          linarith
        _ = 2 * (cellSlice M S z).card := by simp [mul_comm]
        _ ≤ 2 * (M : ℝ) ^ d := by
          have hc := Finset.card_le_card (cellSlice_subset M hM S z)
          rw [latticeCell_card] at hc
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)
    _ = _ := by simp; ring

end LambertDigits.NumberFields.Binary.TwistedIdeals
