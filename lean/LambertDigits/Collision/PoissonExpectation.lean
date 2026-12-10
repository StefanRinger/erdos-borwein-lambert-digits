import LambertDigits.Collision.TwoShiftConnection
import LambertDigits.Collision.PoissonDifference

/-!
# Expectation rules for the actual Poisson difference

The product mass is an actual probability mass. Bounded tests are
summable, finite sums may be interchanged with their expectations,
and expectation does not increase the uniform norm.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def poissonPairLaw (mu : ℝ) (hmu : 0 ≤ mu) : LambertDigits.Arithmetic.Model.DiscreteDistribution (ℕ × ℕ) where
  mass := poissonPairMass mu
  nonneg := poisson_pair_mass_nonneg hmu
  sum := poisson_pair_mass_has_sum hmu

theorem poisson_difference_mean_eq_complex_mean {mu : ℝ} (hmu : 0 ≤ mu) (F : ℤ → ℂ) :
    poissonDifferenceMean mu F =
      complexMean (poissonPairLaw mu hmu) (fun nm => F ((nm.2 : ℤ) - nm.1)) := rfl

theorem poisson_difference_mean_summable {mu : ℝ} (hmu : 0 ≤ mu)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    Summable (fun nm : ℕ × ℕ => Complex.ofReal (poissonPairMass mu nm) *
      F ((nm.2 : ℤ) - nm.1)) :=
  complex_mean_summable (poissonPairLaw mu hmu) _ (fun _ => hF _)

theorem norm_poisson_difference_mean_le {mu : ℝ} (hmu : 0 ≤ mu)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖poissonDifferenceMean mu F‖ ≤ M :=
  norm_complex_mean_le (poissonPairLaw mu hmu) _ (fun _ => hF _)

theorem poisson_difference_mean_sub {mu : ℝ} (hmu : 0 ≤ mu)
    (F G : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) (hG : ∀ j, ‖G j‖ ≤ M) :
    poissonDifferenceMean mu F - poissonDifferenceMean mu G =
      poissonDifferenceMean mu (fun j => F j - G j) :=
  complex_mean_sub (poissonPairLaw mu hmu) _ _ (fun _ => hF _) (fun _ => hG _)

theorem poisson_difference_mean_add {mu : ℝ} (hmu : 0 ≤ mu)
    (F G : ℤ → ℂ) {MF MG : ℝ} (hF : ∀ j, ‖F j‖ ≤ MF) (hG : ∀ j, ‖G j‖ ≤ MG) :
    poissonDifferenceMean mu (fun j => F j + G j) =
      poissonDifferenceMean mu F + poissonDifferenceMean mu G := by
  unfold poissonDifferenceMean
  simp_rw [mul_add]
  exact (poisson_difference_mean_summable hmu F hF).tsum_add
    (poisson_difference_mean_summable hmu G hG)

theorem poisson_difference_mean_const_mul (mu : ℝ) (c : ℂ) (F : ℤ → ℂ) :
    poissonDifferenceMean mu (fun j => c * F j) = c * poissonDifferenceMean mu F := by
  unfold poissonDifferenceMean
  calc
    _ = ∑' nm : ℕ × ℕ, c * (Complex.ofReal
        (LambertDigits.Arithmetic.Model.PaperParameter.poissonMass mu nm.1 *
          LambertDigits.Arithmetic.Model.PaperParameter.poissonMass mu nm.2) * F ((nm.2 : ℤ) - nm.1)) := by
      apply tsum_congr
      intro nm
      ring
    _ = _ := tsum_mul_left

theorem poisson_difference_mean_const {mu : ℝ} (hmu : 0 ≤ mu) (c : ℂ) :
    poissonDifferenceMean mu (fun _ => c) = c := by
  unfold poissonDifferenceMean
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  change Complex.ofReal (∑' nm, poissonPairMass mu nm) * c = c
  rw [(poisson_pair_mass_has_sum hmu).tsum_eq, Complex.ofReal_one, one_mul]

theorem poisson_difference_mean_finset_sum {mu : ℝ} (hmu : 0 ≤ mu)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) :
    poissonDifferenceMean mu (fun j => ∑ i ∈ S, F i j) =
      ∑ i ∈ S, poissonDifferenceMean mu (F i) := by
  unfold poissonDifferenceMean
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => poisson_difference_mean_summable hmu (F i) (hF i hi))

/-- A test already summed is controlled directly; its norm may therefore
be independent of the size of the finite index set. -/
theorem norm_sum_poisson_difference_mean_le {mu : ℝ} (hmu : 0 ≤ mu)
    {I : Type} (S : Finset I) (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i) {B : ℝ}
    (hB : ∀ j, ‖∑ i ∈ S, F i j‖ ≤ B) :
    ‖∑ i ∈ S, poissonDifferenceMean mu (F i)‖ ≤ B := by
  rw [← poisson_difference_mean_finset_sum hmu S F M hF]
  exact norm_poisson_difference_mean_le hmu _ hB

#print axioms poisson_difference_mean_finset_sum
#print axioms norm_sum_poisson_difference_mean_le

end LambertDigits.Collision
