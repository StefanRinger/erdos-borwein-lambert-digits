import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.ModulusBounds

/-!
# Large prime squares in the actual sample

Paper: `eq:arith-squares`.
The finite count in the positive prefix even gives the majorant 6 λ⁻⁹.
The pure plus case does not need squarefreeness for its identity with ω;
the exceptional set specified in the paper is nevertheless checked.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

def squareMass (Y : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n *
    if ∃ t ∈ candidates Y, ∃ p : ℕ,
      p.Prime ∧ P Y < p ∧ p ^ 2 ∣ n + t then (1 : ℝ) else 0

theorem squareMass_nonneg (Y : ℝ) : 0 ≤ squareMass Y := by
  apply sum_nonneg
  intro n hn
  apply mul_nonneg
  · rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  · split_ifs <;> norm_num

theorem squareMass_le {Y : ℝ} (hP : 0 < P Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hT : ∀ t ∈ candidates Y, (t : ℝ) ≤ N Y) :
    squareMass Y ≤ 6 * (candidates Y).card / (P Y : ℝ) := by
  unfold squareMass
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  exact sample_large_squares_le (Q_pos Y) hP hN (candidates Y) hT

theorem eventually_squareMass_le :
    ∀ᶠ Y : ℝ in atTop, squareMass Y ≤ 6 / lambda Y ^ 9 := by
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    eventually_four_Q_le_N, eventually_candidates_bounds] with Y hlam hN hT
  have hP : 0 < P Y := Nat.ceil_pos.mpr (pow_pos hlam 12)
  have hcard := hT.1
  have hbase := squareMass_le hP hN hT.2
  have hPbound : lambda Y ^ 12 ≤ (P Y : ℝ) := Nat.le_ceil _
  calc
    squareMass Y ≤ 6 * (candidates Y).card / (P Y : ℝ) := hbase
    _ ≤ 6 * lambda Y ^ 3 / (P Y : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ ≤ 6 * lambda Y ^ 3 / lambda Y ^ 12 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam 12) hPbound
    _ = 6 / lambda Y ^ 9 := by field_simp

theorem squareMass_tendsto : Tendsto squareMass atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => 6 / lambda Y ^ 9) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (9 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 6
  exact squeeze_zero' (Filter.Eventually.of_forall squareMass_nonneg)
    eventually_squareMass_le hh

/-- The paper's stronger o(λ⁻⁵) comparison error, in an explicit limit form. -/
theorem lambda_five_squareMass_tendsto :
    Tendsto (fun Y => lambda Y ^ 5 * squareMass Y) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => 6 / lambda Y ^ 4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 6
  apply squeeze_zero' ?_ ?_ hh
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlam
    exact mul_nonneg (pow_nonneg hlam _) (squareMass_nonneg Y)
  · filter_upwards [lambda_tendsto.eventually_gt_atTop 0, eventually_squareMass_le]
      with Y hlam hs
    calc
      lambda Y ^ 5 * squareMass Y ≤ lambda Y ^ 5 * (6 / lambda Y ^ 9) :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg hlam.le _)
      _ = 6 / lambda Y ^ 4 := by field_simp

theorem square_mass_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → squareMass Y ≤ ε := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp
    (squareMass_tendsto.eventually (ge_mem_nhds hε))
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms square_mass_threshold
#print axioms lambda_five_squareMass_tendsto

end LambertDigits.Arithmetic.Model.PaperArray
