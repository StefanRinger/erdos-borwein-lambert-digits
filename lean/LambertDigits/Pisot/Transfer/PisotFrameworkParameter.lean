import LambertDigits.Pisot.Transfer.Basis
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly

/-! # Existence of the fixed cube and bilateral contraction parameters -/

noncomputable section

namespace LambertDigits.Pisot.Transfer

theorem exists_admissibleGrid {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) :
    ∃ (J : ℕ) (hJ : 0 < J), admissibleGrid A J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt
    (max 1 (4 * (1 + LambertDigits.Pisot.Geometry.integerMatrixMaxRowMass A)))
  have hJ1 : (1 : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  refine ⟨J, by exact_mod_cast hJ0, ?_⟩
  unfold admissibleGrid
  apply (div_lt_iff₀ hJ0).mpr
  have hm := lt_of_le_of_lt (le_max_right _ _) hJ
  linarith

theorem exists_pisot_cut_parameters {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    ∃ B ρ c : ℝ, 0 ≤ B ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < c ∧
      c ≤ Real.log β ∧ c ≤ -Real.log ρ ∧
      ∀ j : ℕ, ‖LambertDigits.Pisot.Geometry.pisotStableSums hβ j‖ ≤ B * ρ ^ j := by
  obtain ⟨B,hB,ρ,hρ0,hρ1,hdecay⟩ := LambertDigits.Pisot.Geometry.pisotStableSums_exponential_decay hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ.1
  have hlogρ : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  refine ⟨B,ρ,min (Real.log β) (-Real.log ρ),hB.le,hρ0,hρ1,
    lt_min hlogβ hlogρ,min_le_left _ _,min_le_right _ _,hdecay⟩

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.exists_admissibleGrid
#print axioms LambertDigits.Pisot.Transfer.exists_pisot_cut_parameters
