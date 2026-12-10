import LambertDigits.NumberFields.Galois.ResonanceCoupling
import LambertDigits.Collision.TwoShiftConnection
import LambertDigits.Collision.MarksClassesMean
import LambertDigits.Collision.PoissonDifferenceRates

/-!
# A joint two-Poisson model for active prime windows

For fixed outer X and inner u, the mean depends neither on the distance b
nor on an initial class. The statement asserts no joint independence
of the arithmetic remainders. The full product law is used through all
bounded tests, not merely through two moments.
-/

noncomputable section
open Finset Filter LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois

def middleActiveWindow (P₀ : Set ℕ) (X u : ℝ) : Finset ℕ :=
  (twoShiftPrimeWindow X u).filter (fun p => p ∈ P₀)

def windowCount (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (fun p => p ∣ n)).card

def windowDifference (P : Finset ℕ) (n b : ℕ) : ℤ :=
  (windowCount P (n + b) : ℤ) - (windowCount P n : ℤ)

def activeTwoMean (P₀ : Set ℕ) (X u : ℝ) : ℝ :=
  LambertDigits.Arithmetic.Model.ModelImport.mean (middleActiveWindow P₀ X u)

theorem active_two_mean_nonneg (P₀ : Set ℕ) (X u : ℝ) :
    0 ≤ activeTwoMean P₀ X u := LambertDigits.Arithmetic.Model.ModelImport.mean_nonneg _

theorem active_two_mean_uniform_le_two_lambda :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      activeTwoMean P₀ X u ≤ 2 * lambda X := by
  filter_upwards [two_shift_mean_uniform_le_two_lambda] with X hX
  intro P₀ u hu
  exact (active_mean_le (twoShiftPrimeWindow X u) P₀).trans (hX u hu)

theorem active_two_coupling_uniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ s : Fin Q,
        Nonempty (LambertDigits.Arithmetic.Model.ModelImport.CountCoupling u (lambda X) Q
          (twoShiftSet b) (middleActiveWindow P₀ X u) s) := by
  obtain ⟨N₀, ξ₀, _, _, hUniform⟩ := lemma26_subset
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      Real.tendsto_sqrt_atTop).eventually_ge_atTop (Q : ℝ),
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
      lambda_tendsto).eventually_ge_atTop (Q : ℝ)] with X hsqrt hlam hlog hQpow hQlam
  intro P₀ u hu b hb hbH s
  change (Q : ℝ) ≤ lambda X ^ 12 at hQlam
  have huN : N₀ ≤ u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀ ≤ lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right ξ₀ 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  have hQu : (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) := hQpow.trans
    (Real.rpow_le_rpow (Real.sqrt_nonneg X) hu.1 (by norm_num))
  apply hUniform u (lambda X) huN hξ (hlog u hu.1) Q hQ hQu
    (twoShiftSet b) (twoShiftPrimeWindow X u) P₀ hT hdiam
  · intro p hp
    obtain ⟨hprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
    refine ⟨hprime, hlow, hhigh, (hprime.coprime_iff_not_dvd).mpr ?_⟩
    intro hdiv
    have hpQ : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ hdiv
    linarith

theorem two_difference_window (P : Finset ℕ) (n b : ℕ) :
    twoDifference b (LambertDigits.Arithmetic.Model.ModelImport.count (twoShiftSet b) P n) =
      windowDifference P n b := by
  simp only [twoDifference, twoShiftRight, twoShiftZero,
    LambertDigits.Arithmetic.Model.ModelImport.count, windowDifference, windowCount, Nat.add_zero]
  rfl

/-- Without a periodic weight, only the existing rounding error
from normalization by u is added. The full pair product is retained here too. -/
theorem active_test_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ (F : ℤ → ℂ) (M : ℝ),
        (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => F
            (windowDifference (middleActiveWindow P₀ X u) n b)) -
          poissonDifferenceMean (activeTwoMean P₀ X u) F‖ ≤
            16 * M / lambda X ^ 4 + M / u := by
  filter_upwards [active_two_coupling_uniform (by decide : 0 < 1),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 2] with X hCoupling hsize
  intro P₀ u hu b hb hbH F M hF
  let C := (hCoupling P₀ u hu b hb hbH 0).some
  have hh := model_test_error_u C (hsize.trans hu.1)
    (fun z => F (twoDifference b z)) (fun z => hF _)
  rw [poisson_vector_mean_two (by omega : b ≠ 0)] at hh
  simpa only [uVectorMean, sourcesMean, two_difference_window,
    activeTwoMean] using hh

/-- The actual periodic class test with the same pair product law
for all classes and distances at the fixed inner u. -/
theorem active_periodic_test_uniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ (F : ℤ → ℂ) (M : ℝ), (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => g n * F
            (windowDifference (middleActiveWindow P₀ X u) n b)) -
          sourcesMean u g * poissonDifferenceMean (activeTwoMean P₀ X u) F‖ ≤
            16 * M / lambda X ^ 4 := by
  filter_upwards [active_two_coupling_uniform hQ,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * (Q : ℝ))]
    with X hCoupling hsize
  intro P₀ u hu b hb hbH g hg hperiod F M hF
  have hQu : 2 * (Q : ℝ) ≤ u := hsize.trans hu.1
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hu1 : 1 ≤ u := by linarith
  let C := fun s : Fin Q => (hCoupling P₀ u hu b hb hbH s).some
  have hS (s : Fin Q) : (LambertDigits.Arithmetic.Model.ModelImport.probe u Q s).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty hQ hQu
  have hh := model_test_periodic_weight hu1 hQ C hS g hg hperiod
    (fun z => F (twoDifference b z)) (fun z => hF _)
  rw [poisson_vector_mean_two (by omega : b ≠ 0)] at hh
  simpa only [two_difference_window, activeTwoMean] using hh

/-- The variance is 2μ for the actual independent pair product. -/
theorem active_poisson_difference_second_moment (P₀ : Set ℕ) (X u : ℝ) :
    HasSum (fun nm : ℕ × ℕ => poissonPairMass (activeTwoMean P₀ X u) nm *
      poissonDifference nm ^ (2 : ℕ)) (2 * activeTwoMean P₀ X u) :=
  poisson_difference_second_moment_has_sum (active_two_mean_nonneg P₀ X u)

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.active_two_coupling_uniform
#print axioms LambertDigits.NumberFields.Galois.active_periodic_test_uniform
#print axioms LambertDigits.NumberFields.Galois.active_poisson_difference_second_moment
