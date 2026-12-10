import LambertDigits.Collision.TwoShiftExpectation

/-!
# From exact source probability to normalization by u

The source sample
is `(floor u,floor (2u)]`; its cardinality may differ from u.
This difference is accounted for as an actual error.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def uVectorMean (u : ℝ) (T P : Finset ℕ)
    (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) : ℂ :=
  (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, F (LambertDigits.Arithmetic.Model.ModelImport.count T P n)) / (u : ℂ)

theorem sample_normalization_factor {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ ((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u ∧
      ((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u ≤ 2 ∧
      |((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u - 1| ≤ 1 / u := by
  have hu0 : 0 < u := by linarith
  have hc := LambertDigits.Arithmetic.Model.sample_card_error hu0.le
  refine ⟨div_nonneg (Nat.cast_nonneg _) hu0.le, ?_, ?_⟩
  · apply (div_le_iff₀ hu0).mpr
    linarith [(abs_lt.mp hc).2]
  · have he : ((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u - 1 =
        (((LambertDigits.Arithmetic.Model.sample u).card : ℝ) - u) / u := by
      field_simp
    rw [he, abs_div, abs_of_pos hu0]
    exact div_le_div_of_nonneg_right hc.le hu0.le

theorem norm_rescaled_difference {A B : ℂ} {m ε M : ℝ}
    (hm : 0 ≤ m) (hε : ‖A - B‖ ≤ ε) (hM : ‖B‖ ≤ M) :
    ‖(m : ℂ) * A - B‖ ≤ m * ε + |m - 1| * M := by
  have he : (m : ℂ) * A - B =
      (m : ℂ) * (A - B) + ((m - 1 : ℝ) : ℂ) * B := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖(m : ℂ) * (A - B)‖ + ‖((m - 1 : ℝ) : ℂ) * B‖ := norm_add_le _ _
    _ = m * ‖A - B‖ + |m - 1| * ‖B‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hε hm)
      (mul_le_mul_of_nonneg_left hM (abs_nonneg _))

theorem u_vector_mean_eq_mass_mul {u : ℝ} (hu : 2 ≤ u)
    (T P : Finset ℕ) (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ) :
    uVectorMean u T P F =
      Complex.ofReal (((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u) *
        arithVectorMean u 1 T P 0 F := by
  have hS : (LambertDigits.Arithmetic.Model.sample u).Nonempty := by
    simpa only [sample_one] using sample_one_nonempty hu
  have hc : ((LambertDigits.Arithmetic.Model.sample u).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hu0 : (u : ℂ) ≠ 0 := by
    have hur : u ≠ 0 := by linarith
    exact_mod_cast hur
  unfold uVectorMean arithVectorMean
  rw [sample_one, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

/-- The model test with exactly the analytic normalization `1/u`.
The rounding cost is visible in addition to the coupling cost. -/
theorem model_test_error_u {u xi : ℝ} {T P : Finset ℕ}
    (C : LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u xi 1 T P 0)
    (hu : 2 ≤ u) (F : (LambertDigits.Arithmetic.Model.ModelImport.Offset T → ℕ) → ℂ)
    {M : ℝ} (hF : ∀ z, ‖F z‖ ≤ M) :
    ‖uVectorMean u T P F - poissonVectorMean T P F‖ ≤
      16 * M / xi ^ 4 + M / u := by
  have hS := sample_one_nonempty hu
  have hM : 0 ≤ M := (norm_nonneg (F (fun _ => 0))).trans (hF _)
  have hu0 : 0 < u := by linarith
  have hm := sample_normalization_factor (by linarith : 1 ≤ u)
  have hε := model_test_error C hS F hF
  have hp := norm_poisson_vector_mean_le C hS F hF
  rw [u_vector_mean_eq_mass_mul hu]
  calc
    _ ≤ (((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u) * (8 * M / xi ^ 4) +
        |((LambertDigits.Arithmetic.Model.sample u).card : ℝ) / u - 1| * M :=
      norm_rescaled_difference hm.1 hε hp
    _ ≤ 2 * (8 * M / xi ^ 4) + (1 / u) * M :=
      add_le_add (mul_le_mul_of_nonneg_right hm.2.1 (by positivity))
        (mul_le_mul_of_nonneg_right hm.2.2 hM)
    _ = _ := by ring

#print axioms model_test_error_u

end LambertDigits.Collision
