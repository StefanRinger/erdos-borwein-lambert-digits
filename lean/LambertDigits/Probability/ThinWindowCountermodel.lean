import LambertDigits.Probability.ThinWindow
import LambertDigits.Probability.PermutationPrefix

/-! # Concrete thin permutation windows, Paper Remark

The uniform permutation source is inserted into the affine geometry.
The zero row is a family of q singleton windows in q² cells fixed in
advance. Its absolute characteristic-function error does not vanish.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

/-- The concrete permutation source in the affine list geometry. -/
def thinWindowField : ReadField Unit (q * q) q := affineField q (permutationLaw q)

def thinWindowSchema : WindowScheme (thinWindowField q) 1 (1 / (q : ℝ)) 1 :=
  affineZeroRowsSchema q (permutationLaw q)

theorem thin_window_geometry :
    Geometry (thinWindowField q) (q * q) 1 q (fun _ _ => q) :=
  affine_field_geometry q (permutationLaw q)

theorem thin_window_p2 : (thinWindowField q).P2 = (q : ℝ) * ((q : ℝ) - 1) :=
  affine_field_p2 q (permutationLaw q)

theorem thin_window_p2_le : (thinWindowField q).P2 ≤ (q * q : ℕ) := by
  rw [thin_window_p2 q]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

theorem thin_window_b : (thinWindowField q).b = 1 :=
  affine_field_b q (permutationLaw q)

theorem thin_window_kbar :
    (thinWindowField q).Kbar = (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ) := by
  rw [show (thinWindowField q).Kbar =
      kl (permutationLaw q).mass (fun _ => ∏ _ : Fin q, 1 / (q : ℝ)) from
    affine_field_kbar q (permutationLaw q)]
  exact permutation_KL (Fact.out : q.Prime).pos

theorem thin_window_reference_hits (i : Fin q) (a : Fin (q * q)) :
    (thinWindowField q).referenceHits () i a = 1 / (q : ℝ) :=
  affine_field_reference_hits q (permutationLaw q) i a

/-- The family has exactly q windows, hence fraction 1/q of the q² cells. -/
theorem thin_window_window_count : ((thinWindowSchema q).window ()).card = q :=
  affine_zero_rows_schema_card q (permutationLaw q)

theorem thin_window_density_exact :
    (((thinWindowSchema q).window ()).card : ℝ) / (q * q : ℕ) = 1 / (q : ℝ) := by
  rw [thin_window_window_count q]
  simpa only [affine_zero_row_card] using affine_zero_row_density q

/-- Every zero-row cell is singly occupied on the actual reading-field support. -/
theorem thin_window_n_one (a : Fin q) (y : path (q * q) q)
    (hy : (thinWindowField q).P () y ≠ 0) :
    N y (finProdFinEquiv (affineZero q, a)) = 1 :=
  affine_field_zero_row_one q (permutationLaw q)
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx) a y hy

/-- The fixed test θ=π has the same strictly positive error for every prime q. -/
theorem thin_window_error_pi :
    (thinWindowField q).windowError (thinWindowSchema q)
      (fun _ _ => 1) (fun _ => Real.pi) = 1 + Real.exp (-2) :=
  affine_zero_rows_schema_error_pi q (permutationLaw q)
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx)

theorem thin_window_error_gt_one :
    1 < (thinWindowField q).windowError (thinWindowSchema q)
      (fun _ _ => 1) (fun _ => Real.pi) := by
  rw [thin_window_error_pi q]
  exact lt_add_of_pos_right _ (Real.exp_pos _)

/-- Every cell has mean one, while the site values are dependent. -/
theorem thin_window_mean_one (a : Fin (q * q)) :
    expectation ((thinWindowField q).P ()) (fun y => N y a) = 1 :=
  affine_field_mean_one q (permutationLaw q)
    (fun i z => permutation_coordinate_uniform i z) a

theorem thin_window_flambda_one :
    (thinWindowField q).Flambda (fun _ _ => 1) = (q * q : ℕ) := by
  simp only [ReadField.Flambda, Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [show (thinWindowField q).π () = 1 from rfl, one_mul]
  simp only [thin_window_mean_one q]
  simp

theorem thin_window_qlambda_one :
    (thinWindowField q).Qlambda (fun _ _ => 1) = (q * q : ℕ) := by
  simp only [ReadField.Qlambda, Finset.univ_unique, Finset.sum_singleton, one_pow]
  rw [show (thinWindowField q).π () = 1 from rfl, one_mul]
  simp

/-- The upper pair bound for fixed targets one is even strictly undershot by q. -/
theorem thin_window_pair_surplus :
    (thinWindowField q).P2 - (thinWindowField q).Qlambda (fun _ _ => 1) = -(q : ℝ) := by
  rw [thin_window_p2 q, thin_window_qlambda_one q]
  push_cast
  ring

#print axioms thin_window_geometry
#print axioms thin_window_kbar
#print axioms thin_window_error_pi
end LambertDigits.Probability
