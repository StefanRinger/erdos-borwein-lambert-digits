import LambertDigits.Poisson.Hits.Window
import LambertDigits.Probability.Window

/-!
# Deterministic restoration of bounded window tests

Changing a count vector on a set of cells affects only windows
containing one of those cells. With overlap at most `R`, each restored
incidence costs at most `2 R` in the sum of a complex test bounded by
one. The theorem is two sided and applies to arbitrary bounded tests,
in particular to all Fourier parameters.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Poisson.Hits

def perturbedWindow {J r : ℕ} (V : Finset (Fin r → Fin J))
    (A : Finset (Fin J)) : Finset (Fin r → Fin J) :=
  V.filter fun w => ∃ j, w j ∈ A

theorem card_perturbed_window_le {J r : ℕ} (V : Finset (Fin r → Fin J))
    (A : Finset (Fin J)) (b : ℕ)
    (hueber : ∀ a ∈ A, (V.filter fun w => ∃ j, w j = a).card ≤ b) :
    (perturbedWindow V A).card ≤ b * A.card := by
  have he : perturbedWindow V A =
      A.biUnion (fun a => V.filter fun w => ∃ j, w j = a) := by
    ext w
    simp only [perturbedWindow, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hw, j, hj⟩
      exact ⟨w j, hj, hw, j, rfl⟩
    · rintro ⟨a, ha, hw, j, hj⟩
      exact ⟨hw, j, hj.symm ▸ ha⟩
  rw [he]
  apply card_biUnion_le.trans
  calc
    (∑ a ∈ A, (V.filter fun w => ∃ j, w j = a).card) ≤ ∑ _a ∈ A, b :=
      sum_le_sum hueber
    _ = b * A.card := by simp [Nat.mul_comm]

/-- An unnormalized two sided test bound over the windows actually affected. -/
theorem window_test_sum_deviation_le {J r : ℕ}
    (V : Finset (Fin r → Fin J)) (A : Finset (Fin J))
    (N N' : Fin J → ℕ) (Psi : (Fin r → ℕ) → ℂ) (C : ℝ)
    (hPsi : ∀ v, ‖Psi v‖ ≤ C)
    (hgleich : ∀ a, a ∉ A → N a = N' a) :
    ‖(∑ w ∈ V, Psi (fun j => N (w j))) -
      ∑ w ∈ V, Psi (fun j => N' (w j))‖ ≤
        2 * C * ((perturbedWindow V A).card : ℝ) := by
  rw [← sum_sub_distrib]
  have hrestrict :
      (∑ w ∈ perturbedWindow V A,
        (Psi (fun j => N (w j)) - Psi (fun j => N' (w j)))) =
      ∑ w ∈ V, (Psi (fun j => N (w j)) - Psi (fun j => N' (w j))) := by
    apply sum_subset (filter_subset _ _)
    intro w hw hnot
    have hno : ¬ ∃ j, w j ∈ A := by
      intro hh
      exact hnot (mem_filter.mpr ⟨hw, hh⟩)
    have he : (fun j => N (w j)) = (fun j => N' (w j)) := by
      funext j
      exact hgleich (w j) (fun h => hno ⟨j, h⟩)
    rw [he, sub_self]
  rw [← hrestrict]
  calc
    _ ≤ ∑ w ∈ perturbedWindow V A,
        ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ perturbedWindow V A, (2 * C) := by
      apply sum_le_sum
      intro w _
      calc
        ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖ ≤
            ‖Psi (fun j => N (w j))‖ + ‖Psi (fun j => N' (w j))‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hPsi (fun j => N (w j)), hPsi (fun j => N' (w j))]
    _ = 2 * C * ((perturbedWindow V A).card : ℝ) := by simp; ring

def windowTestMean {J r : ℕ} (V : Finset (Fin r → Fin J))
    (N : Fin J → ℕ) (Psi : (Fin r → ℕ) → ℂ) : ℂ :=
  (∑ w ∈ V, Psi (fun j => N (w j))) / (V.card : ℂ)

/-- The stronger pointwise norm sum: the absolute value already precedes
the window average. This is the input for Jensen at each dilation. -/
theorem window_test_sum_norm_differences_le {J r : ℕ}
    (V : Finset (Fin r → Fin J)) (A : Finset (Fin J))
    (N N' : Fin J → ℕ) (Psi : (Fin r → ℕ) → ℂ) (C : ℝ)
    (hPsi : ∀ v, ‖Psi v‖ ≤ C)
    (hgleich : ∀ a, a ∉ A → N a = N' a) :
    (∑ w ∈ V, ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖) ≤
      2 * C * ((perturbedWindow V A).card : ℝ) := by
  have hrestrict :
      (∑ w ∈ perturbedWindow V A,
        ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖) =
      ∑ w ∈ V, ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖ := by
    apply sum_subset (filter_subset _ _)
    intro w hw hnot
    have hno : ¬ ∃ j, w j ∈ A := by
      intro hh
      exact hnot (mem_filter.mpr ⟨hw, hh⟩)
    have he : (fun j => N (w j)) = (fun j => N' (w j)) := by
      funext j
      exact hgleich (w j) (fun h => hno ⟨j, h⟩)
    simp only [he, sub_self, norm_zero]
  rw [← hrestrict]
  calc
    _ ≤ ∑ _w ∈ perturbedWindow V A, (2 * C) := by
      apply sum_le_sum
      intro w _
      calc
        ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖ ≤
            ‖Psi (fun j => N (w j))‖ + ‖Psi (fun j => N' (w j))‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hPsi (fun j => N (w j)), hPsi (fun j => N' (w j))]
    _ = _ := by simp; ring

/-- The average pointwise test error from a changed cell set. -/
theorem window_test_deviation_mean_le {J r : ℕ}
    (V : Finset (Fin r → Fin J)) (A : Finset (Fin J)) (b : ℕ)
    (hueber : ∀ a ∈ A, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (N N' : Fin J → ℕ) (Psi : (Fin r → ℕ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C)
    (hgleich : ∀ a, a ∉ A → N a = N' a) :
    (∑ w ∈ V, ‖Psi (fun j => N (w j)) - Psi (fun j => N' (w j))‖) / V.card ≤
      2 * C * b * A.card / V.card := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (window_test_sum_norm_differences_le V A N N' Psi C hPsi hgleich).trans
  have hc : ((perturbedWindow V A).card : ℝ) ≤ (b : ℝ) * A.card := by
    exact_mod_cast card_perturbed_window_le V A b hueber
  calc
    2 * C * ((perturbedWindow V A).card : ℝ) ≤ 2 * C * ((b : ℝ) * A.card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * C * b * A.card := by ring

/-- Each changed cell costs at most the overlap factor. -/
theorem window_test_mean_deviation_le {J r : ℕ}
    (V : Finset (Fin r → Fin J)) (A : Finset (Fin J)) (b : ℕ)
    (hueber : ∀ a ∈ A, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (N N' : Fin J → ℕ) (Psi : (Fin r → ℕ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C)
    (hgleich : ∀ a, a ∉ A → N a = N' a) :
    ‖windowTestMean V N Psi - windowTestMean V N' Psi‖ ≤
      2 * C * b * A.card / V.card := by
  unfold windowTestMean
  rw [← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (window_test_sum_deviation_le V A N N' Psi C hPsi hgleich).trans
  have hc : ((perturbedWindow V A).card : ℝ) ≤ (b : ℝ) * A.card := by
    exact_mod_cast card_perturbed_window_le V A b hueber
  calc
    2 * C * ((perturbedWindow V A).card : ℝ) ≤ 2 * C * ((b : ℝ) * A.card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * C * b * A.card := by ring

/-- Cells gaining hits when passing from `x` to `y`. -/
def restoredCells {J k : ℕ}
    (x y : Fin k → Finset (Fin J)) : Finset (Fin J) :=
  univ.biUnion fun i => y i \ x i

theorem card_restored_cells_le {J k : ℕ}
    (x y : Fin k → Finset (Fin J)) :
    (restoredCells x y).card ≤ ∑ i, (y i \ x i).card :=
  card_biUnion_le

theorem hits_equal_outside_recovery {J k : ℕ}
    (x y : Fin k → Finset (Fin J)) (hsub : ∀ i, x i ⊆ y i)
    (a : Fin J) (ha : a ∉ restoredCells x y) :
    LambertDigits.Arithmetic.Model.ReadField.hits x a = LambertDigits.Arithmetic.Model.ReadField.hits y a := by
  unfold LambertDigits.Arithmetic.Model.ReadField.hits
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    exact hsub i hi
  · intro hiy
    by_contra hix
    apply ha
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hiy, hix⟩⟩

/-- General incidence restoration for a bounded window test. -/
theorem window_test_mean_lists_recovery {J k r : ℕ}
    (V : Finset (Fin r → Fin J)) (b : ℕ)
    (hueber : ∀ a, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (x y : Fin k → Finset (Fin J)) (hsub : ∀ i, x i ⊆ y i)
    (Psi : (Fin r → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C) :
    ‖windowTestMean V (LambertDigits.Arithmetic.Model.ReadField.hits x) Psi -
      windowTestMean V (LambertDigits.Arithmetic.Model.ReadField.hits y) Psi‖ ≤
      2 * C * b * (∑ i, ((y i \ x i).card : ℝ)) / V.card := by
  apply (window_test_mean_deviation_le V (restoredCells x y) b
    (fun a _ => hueber a) (LambertDigits.Arithmetic.Model.ReadField.hits x) (LambertDigits.Arithmetic.Model.ReadField.hits y)
    Psi C hC hPsi (hits_equal_outside_recovery x y hsub)).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hc : ((restoredCells x y).card : ℝ) ≤
      ∑ i, ((y i \ x i).card : ℝ) := by
    exact_mod_cast card_restored_cells_le x y
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- The full incidence bound with the absolute value before all window averages. -/
theorem window_test_deviation_mean_lists_recovery {J k r : ℕ}
    (V : Finset (Fin r → Fin J)) (b : ℕ)
    (hueber : ∀ a, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (x y : Fin k → Finset (Fin J)) (hsub : ∀ i, x i ⊆ y i)
    (Psi : (Fin r → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C) :
    (∑ w ∈ V,
      ‖Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits x (w j)) -
        Psi (fun j => LambertDigits.Arithmetic.Model.ReadField.hits y (w j))‖) / V.card ≤
      2 * C * b * (∑ i, ((y i \ x i).card : ℝ)) / V.card := by
  apply (window_test_deviation_mean_le V (restoredCells x y) b
    (fun a _ => hueber a) (LambertDigits.Arithmetic.Model.ReadField.hits x) (LambertDigits.Arithmetic.Model.ReadField.hits y)
    Psi C hC hPsi (hits_equal_outside_recovery x y hsub)).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hc : ((restoredCells x y).card : ℝ) ≤
      ∑ i, ((y i \ x i).card : ℝ) := by
    exact_mod_cast card_restored_cells_le x y
  exact mul_le_mul_of_nonneg_left hc (by positivity)

#print axioms card_perturbed_window_le
#print axioms window_test_mean_deviation_le
#print axioms window_test_mean_lists_recovery
#print axioms window_test_deviation_mean_lists_recovery

end LambertDigits.Poisson.Hits
