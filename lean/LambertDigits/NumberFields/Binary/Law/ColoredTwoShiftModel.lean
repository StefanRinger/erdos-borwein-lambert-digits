import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftSource
import LambertDigits.Collision.PoissonDifferenceRates

/-! # The uniform colored two-site model

all prime classes are coupled simultaneously with
their actual means. Bounded periodic tests have error `16 M / λ⁴`.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law

variable {ι : Type} [Fintype ι]

/-- Class separation preserves the full prime mass exactly. -/
theorem colored_means_sum (P : Finset ℕ) (color : ℕ → ι) :
    (∑ i, coloredMeans P color i) = ModelImport.mean P := by
  unfold coloredMeans colorMean
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  simpa only [ModelImport.mean, one_div] using
    Finset.sum_coe_sort P (fun p => (p : ℝ)⁻¹)

/-- The entire class mass satisfies the original window estimate. -/
theorem colored_means_uniform_le_two_lambda :
    ∀ᶠ X : ℝ in atTop, ∀ color : ℕ → ι, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      (∑ i, coloredMeans (twoShiftPrimeWindow X u) color i) ≤ 2 * lambda X := by
  filter_upwards [two_shift_mean_uniform_le_two_lambda] with X hX
  intro color u hu
  rw [colored_means_sum]
  exact hX u hu

/-- The full source coupling is uniform in the coloring, inner scale,
pair gap and residue class. -/
theorem colored_two_coupling_uniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ color : ℕ → ι, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X → ∀ s : Fin Q,
        Nonempty (ColorModelCoupling u (lambda X) Q
          (twoShiftSet b) (twoShiftPrimeWindow X u) (fun p => color p.val) s) := by
  obtain ⟨N₀, ξ₀, _, _, hUniform⟩ := LambertDigits.Sieve.model_lemma26_colored
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      Real.tendsto_sqrt_atTop).eventually_ge_atTop (Q : ℝ),
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
      lambda_tendsto).eventually_ge_atTop (Q : ℝ)] with X hsqrt hlam hlog hQpow hQlam
  intro color u hu b hb hbH s
  change (Q : ℝ) ≤ lambda X ^ 12 at hQlam
  have huN : N₀ ≤ u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀ ≤ lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right ξ₀ 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  have hQu : (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) := hQpow.trans
    (Real.rpow_le_rpow (Real.sqrt_nonneg X) hu.1 (by norm_num))
  apply hUniform u (lambda X) huN hξ (hlog u hu.1) Q hQ hQu
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam ?_ ι (fun p => color p.val) s
  intro p hp
  obtain ⟨hprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
  refine ⟨hprime, hlow, hhigh, (hprime.coprime_iff_not_dvd).mpr ?_⟩
  intro hdiv
  have hpQ : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ hdiv
  linarith

/-- The genuine weighted prime difference converges to the full weighted
Poisson difference under every bounded periodic mark, with the original
dimension-free error `16 M / λ⁴`. -/
theorem colored_periodic_test_uniform {Q : ℕ} (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∀ color : ℕ → ι, ∀ weight : ι → ℕ,
      ∀ u ∈ Set.Icc (Real.sqrt X) X, ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ (F : ℤ → ℂ) (M : ℝ), (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => g n * F
            (weightedWindowDifference (twoShiftPrimeWindow X u) color weight n b)) -
          sourcesMean u g * WeightedPoisson.mean weight
            (coloredMeans (twoShiftPrimeWindow X u) color)
            (colored_means_nonneg _ _) F‖ ≤ 16 * M / lambda X ^ 4 := by
  filter_upwards [colored_two_coupling_uniform (ι := ι) hQ,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * (Q : ℝ))]
    with X hCoupling hsize
  intro color weight u hu b hb hbH g hg hperiod F M hF
  have hQu : 2 * (Q : ℝ) ≤ u := hsize.trans hu.1
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hu1 : 1 ≤ u := by linarith
  have hb0 : b ≠ 0 := by omega
  let C := fun s : Fin Q => (hCoupling color u hu b hb hbH s).some
  have hS (s : Fin Q) : (probe u Q s).Nonempty := initial_class_nonempty hQ hQu
  have hh := colored_model_test_periodic_weight hu1 hQ C hS g hg hperiod
    (fun z => F (WeightedPoisson.difference weight (coloredTwoSourceEquiv hb0 z)))
    (fun z => hF _)
  rw [colored_poisson_mean_two hb0] at hh
  simpa only [colored_two_difference] using hh

/-- A bound for the actual weighted variance uses only the largest weight,
not the number of classes. -/
theorem colored_variance_uniform_le {W : ℕ} (weight : ι → ℕ)
    (hweight : ∀ i, weight i ≤ W) :
    ∀ᶠ X : ℝ in atTop, ∀ color : ℕ → ι, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      WeightedPoisson.variance weight (coloredMeans (twoShiftPrimeWindow X u) color) ≤
        4 * (W : ℝ)^2 * lambda X := by
  filter_upwards [colored_means_uniform_le_two_lambda (ι := ι)] with X hX
  intro color u hu
  have hsum : (∑ i, (weight i : ℝ)^2 * coloredMeans (twoShiftPrimeWindow X u) color i) ≤
      (W : ℝ)^2 * ∑ i, coloredMeans (twoShiftPrimeWindow X u) color i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (colored_means_nonneg _ _ _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hweight i) 2
  unfold WeightedPoisson.variance
  calc
    _ ≤ 2 * ((W : ℝ)^2 * (2 * lambda X)) :=
      mul_le_mul_of_nonneg_left (hsum.trans
        (mul_le_mul_of_nonneg_left (hX color u hu) (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

#print axioms colored_two_coupling_uniform
#print axioms colored_periodic_test_uniform
#print axioms colored_variance_uniform_le
end LambertDigits.NumberFields.Binary.Law
