import LambertDigits.MultiValue.Model.Exponential.CardGeometry
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-! # Exact centered moments of the nonpivot Poisson contribution

The local-mass argument uses the complete
nonpivot Poisson vector. Its centered weighted sum has mean zero and
variance exactly the sum of the squared weights times the class means.
The statements below derive these moments from the literal product
weights and include vanishing means.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite product moments from the actual independent Poisson weights. -/
theorem hasSum_poisson_product_moment {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (f : ι → ℕ → ℝ) (moment : ι → ℝ) (hf : ∀ i n, 0 ≤ f i n)
    (hlocal : ∀ i, HasSum (fun n => poissonWeight (mean i) n * f i n) (moment i)) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * ∏ i, f i (x i))
      (∏ i, moment i) := by
  have h := hasSum_finite_pi_product ι (fun _ => ℕ)
    (fun i n => poissonWeight (mean i) n * f i n) moment
    (fun i n => mul_nonneg (poissonWeight_nonneg (hmean i) n) (hf i n)) hlocal
  simpa only [Finset.prod_mul_distrib, poissonProductWeight, finiteProductWeight] using h

/-- An arbitrary nonnegative one-coordinate moment is unchanged by
the other normalized Poisson coordinates. -/
theorem hasSum_poisson_coordinate_moment {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (i : ι) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {moment : ℝ}
    (hlocal : HasSum (fun n => poissonWeight (mean i) n * f n) moment) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * f (x i)) moment := by
  let F : ι → ℕ → ℝ := fun j n => if j = i then f n else 1
  let M : ι → ℝ := fun j => if j = i then moment else 1
  have hF : ∀ j n, 0 ≤ F j n := by
    intro j n
    by_cases hj : j = i <;> simp [F, hj, hf]
  have hM : ∀ j, HasSum (fun n => poissonWeight (mean j) n * F j n) (M j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [F, M, if_true] using hlocal
    · simpa only [F, M, if_neg hj, mul_one] using hasSum_poissonWeight (hmean j)
  simpa only [F, M, Fintype.prod_ite_eq'] using
    hasSum_poisson_product_moment hmean F M hF hM

/-- Exact first moment of one coordinate in the full Poisson source. -/
theorem hasSum_poisson_product_first {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i) (i : ι) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * (x i : ℝ)) (mean i) := by
  apply hasSum_poisson_coordinate_moment hmean i (fun n => (n : ℝ)) (fun n => Nat.cast_nonneg n)
  simpa only [mul_comm] using hasSum_poisson_first_moment (hmean i)

/-- Exact mixed first moment of two distinct Poisson coordinates. -/
theorem hasSum_poisson_product_pair {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (i j : ι) (hij : i ≠ j) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * ((x i : ℝ) * (x j : ℝ)))
      (mean i * mean j) := by
  let F : ι → ℕ → ℝ := fun b n =>
    (if b = i then (n : ℝ) else 1) * (if b = j then (n : ℝ) else 1)
  let M : ι → ℝ := fun b => (if b = i then mean i else 1) * (if b = j then mean j else 1)
  have hF : ∀ b n, 0 ≤ F b n := by
    intro b n
    dsimp only [F]
    split_ifs <;> positivity
  have hM : ∀ b, HasSum (fun n => poissonWeight (mean b) n * F b n) (M b) := by
    intro b
    by_cases hbi : b = i
    · subst b
      simpa only [F, M, if_true, if_neg hij, mul_one, mul_comm] using
        hasSum_poisson_first_moment (hmean i)
    · by_cases hbj : b = j
      · subst b
        simpa only [F, M, if_true, if_neg hbi, one_mul, mul_one, mul_comm] using
          hasSum_poisson_first_moment (hmean j)
      · simpa only [F, M, if_neg hbi, if_neg hbj, one_mul, mul_one] using
          hasSum_poissonWeight (hmean b)
  simpa only [F, M, Finset.prod_mul_distrib, Fintype.prod_ite_eq'] using
    hasSum_poisson_product_moment hmean F M hF hM

/-- Exact centered first moment of one actual product coordinate. -/
theorem hasSum_poisson_product_centered {mean : ι → ℝ}
    (hmean : ∀ i, 0 ≤ mean i) (i : ι) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * ((x i : ℝ) - mean i)) 0 := by
  have h := (hasSum_poisson_product_first hmean i).sub
    ((hasSum_poissonProductWeight hmean).mul_right (mean i))
  convert h using 1
  · funext x
    ring
  · ring

/-- The centered covariance is zero off the diagonal and equals the
class mean on the diagonal, including zero class means. -/
theorem hasSum_poisson_product_centered_pair {mean : ι → ℝ}
    (hmean : ∀ i, 0 ≤ mean i) (i j : ι) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x *
      (((x i : ℝ) - mean i) * ((x j : ℝ) - mean j))) (if i = j then mean i else 0) := by
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    have h := hasSum_poisson_coordinate_moment hmean i
      (fun n => ((n : ℝ) - mean i)^2) (fun n => sq_nonneg _) (by
        simpa only [mul_comm] using hasSum_poisson_variance (hmean i))
    simpa only [pow_two] using h
  · rw [if_neg hij]
    have h := (((hasSum_poisson_product_pair hmean i j hij).sub
        ((hasSum_poisson_product_first hmean i).mul_right (mean j))).sub
        ((hasSum_poisson_product_first hmean j).mul_right (mean i))).add
        ((hasSum_poissonProductWeight hmean).mul_right (mean i * mean j))
    convert h using 1
    · funext x
      ring
    · ring

/-- The centered linear contribution of a finite Poisson count vector. -/
def centeredPoissonLinearForm (theta mean : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∑ i, theta i * ((x i : ℝ) - mean i)

/-- exact zero mean of the full centered contribution.
-/
theorem hasSum_centeredPoissonLinearForm {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (theta : ι → ℝ) :
    HasSum (fun x : ι → ℕ => poissonProductWeight mean x * centeredPoissonLinearForm theta mean x) 0 := by
  have h := hasSum_sum (s := (univ : Finset ι)) (fun i _ =>
    (hasSum_poisson_product_centered hmean i).mul_left (theta i))
  simp only [mul_zero, sum_const_zero] at h
  convert h using 1
  funext x
  unfold centeredPoissonLinearForm
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- the exact variance of the full independent
weighted Poisson vector, derived from its literal weights.
-/
theorem hasSum_centeredPoissonLinearForm_sq {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (theta : ι → ℝ) :
    HasSum (fun x : ι → ℕ =>
      poissonProductWeight mean x * (centeredPoissonLinearForm theta mean x)^2)
      (∑ i, (theta i)^2 * mean i) := by
  have h := hasSum_sum (s := (univ : Finset (ι × ι))) (fun ij _ =>
    (hasSum_poisson_product_centered_pair hmean ij.1 ij.2).mul_left (theta ij.1 * theta ij.2))
  have hconstant : (∑ ij : ι × ι,
      theta ij.1 * theta ij.2 * (if ij.1 = ij.2 then mean ij.1 else 0)) =
      ∑ i, (theta i)^2 * mean i := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, pow_two]
  rw [hconstant] at h
  convert h using 1
  funext x
  unfold centeredPoissonLinearForm
  rw [pow_two, Fintype.sum_prod_type, Fintype.sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Chebyshev's bound for the actual centered
weighted vector, with no supplied moment or independence hypothesis.
-/
theorem centeredPoissonLinearForm_chebyshev {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (theta : ι → ℝ) {radius : ℝ} (hradius : 0 < radius) :
    weightedEventMass (poissonProductWeight mean)
        {x | radius < |centeredPoissonLinearForm theta mean x|} ≤
      (∑ i, (theta i)^2 * mean i) / radius^2 := by
  let E : Set (ι → ℕ) := {x | radius < |centeredPoissonLinearForm theta mean x|}
  have hs := hasSum_centeredPoissonLinearForm_sq hmean theta
  have hweight := (hasSum_poissonProductWeight hmean).summable
  apply (le_div_iff₀ (sq_pos_of_pos hradius)).mpr
  change (∑' x, E.indicator (poissonProductWeight mean) x) * radius^2 ≤ _
  rw [← tsum_mul_right]
  have hpoint : ∀ x : ι → ℕ,
      E.indicator (poissonProductWeight mean) x * radius^2 ≤
        poissonProductWeight mean x * (centeredPoissonLinearForm theta mean x)^2 := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_left _ (poissonProductWeight_nonneg hmean x)
      have h := (sq_le_sq₀ hradius.le (abs_nonneg _)).mpr (le_of_lt hx)
      simpa only [sq_abs] using h
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact mul_nonneg (poissonProductWeight_nonneg hmean x) (sq_nonneg _)
  exact (Summable.tsum_le_tsum hpoint ((hweight.indicator E).mul_right _) hs.summable).trans_eq hs.tsum_eq

/-- The complementary good-shift mass is at least one half whenever
twice the exact variance is at most the squared radius. -/
theorem centeredPoissonLinearForm_good_mass_half {mean : ι → ℝ}
    (hmean : ∀ i, 0 ≤ mean i) (theta : ι → ℝ) {radius : ℝ}
    (hradius : 0 < radius) (hvariance : 2 * (∑ i, (theta i)^2 * mean i) ≤ radius^2) :
    (1 / 2 : ℝ) ≤ weightedEventMass (poissonProductWeight mean)
      {x | |centeredPoissonLinearForm theta mean x| ≤ radius} := by
  have hbad := centeredPoissonLinearForm_chebyshev hmean theta hradius
  have hhalf : (∑ i, (theta i)^2 * mean i) / radius^2 ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hradius)).mpr
    linarith
  have hcomp := weightedEventMass_compl (hasSum_poissonProductWeight hmean)
    {x | radius < |centeredPoissonLinearForm theta mean x|}
  have he : {x : ι → ℕ | radius < |centeredPoissonLinearForm theta mean x|}ᶜ =
      {x | |centeredPoissonLinearForm theta mean x| ≤ radius} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
  rw [he] at hcomp
  linarith

variable {rank : ℕ} {pivot : Fin rank}

/-- The nonpivot card deviation is literally the centered linear form
of its retained complete nonpivot count vector. -/
theorem cardDeviation_eq_centeredPoissonLinearForm (theta mean : Fin rank → ℝ)
    (card : MultiCard pivot) :
    cardDeviation theta mean card =
      centeredPoissonLinearForm (fun b : NonPivot pivot => theta b)
        (fun b : NonPivot pivot => mean b) card.otherCounts := rfl

#print axioms hasSum_poisson_product_centered_pair
#print axioms hasSum_centeredPoissonLinearForm_sq
#print axioms centeredPoissonLinearForm_chebyshev
#print axioms centeredPoissonLinearForm_good_mass_half

end LambertDigits.MultiValue.Model.Exponential
