import LambertDigits.Partial.OriginalRealKernel

/-! # Uniform active coupling for a varying source period

The same exact source coupling is used for every admissible period. The source period is quantified
after the asymptotic threshold. Its size and coprimality hypotheses are
explicit, precisely as in Lemma and the common collision proof.
The arithmetic source is never conditioned on a good event.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), common proof of
prop:res-collision-upper (Proposition 3.4). The threshold precedes both
the active prime set and the source period.
-/
theorem dynamicActivePairCoupling :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) →
        (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
      ∀ s : Fin Q,
        Nonempty (ModelImport.CountCoupling u (lambda X) Q
          (twoShiftSet b) (middleActiveWindow P₀ X u) s) := by
  obtain ⟨N₀, ξ₀, _, _, hUniform⟩ := lemma26_subset
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u] with X hsqrt hlam hlog
  intro P₀ u hu b hb hbH Q hQ hQu hcoprime s
  have huN : N₀ ≤ u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2 ≤ u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀ ≤ lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2 ≤ lambda X := (le_max_right ξ₀ 2).trans hlam
  obtain ⟨hT, hdiam⟩ := two_shift_parameter hlam2 hb hbH
  apply hUniform u (lambda X) huN hξ (hlog u hu.1) Q hQ hQu
    (twoShiftSet b) (twoShiftPrimeWindow X u) P₀ hT hdiam
  intro p hp
  obtain ⟨hprime, hlow, hhigh, _⟩ := two_shift_prime_window_mem (by linarith) hp
  exact ⟨hprime, hlow, hhigh, hcoprime p hp⟩

/-- Paper: thm:res-partial (Theorem 3.19(ii)), common proof of
prop:res-collision-upper (Proposition 3.4). The dynamically periodic
weight uses actual class masses; no factor equal to the period occurs.
-/
theorem dynamicActivePeriodicTest :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ Q : ℕ, 0 < Q → 2 * (Q : ℝ) ≤ u →
        (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) →
        (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ F : ℤ → ℂ, ∀ M : ℝ, (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => g n * F
            (windowDifference (middleActiveWindow P₀ X u) n b)) -
          sourcesMean u g * poissonDifferenceMean
            (activeTwoMean P₀ X u) F‖ ≤ 16 * M / lambda X ^ 4 := by
  filter_upwards [dynamicActivePairCoupling] with X hCoupling
  intro P₀ u hu b hb hbH Q hQ hQu hQpow hcoprime g hg hperiod F M hF
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hu1 : 1 ≤ u := by linarith
  let C := fun s : Fin Q => (hCoupling P₀ u hu b hb hbH Q hQ hQpow hcoprime s).some
  have hS (s : Fin Q) : (ModelImport.probe u Q s).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty hQ hQu
  have hh := model_test_periodic_weight hu1 hQ C hS g hg hperiod
    (fun z => F (twoDifference b z)) (fun z => hF _)
  rw [poisson_vector_mean_two (by omega : b ≠ 0)] at hh
  simpa only [two_difference_window, activeTwoMean] using hh

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), original real-target
middle kernel with a dynamic source period and common active mean.
-/
theorem dynamicMiddleRealKernelModel :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ Q : ℕ, 0 < Q → 2 * (Q : ℝ) ≤ u →
        (Q : ℝ) ≤ u ^ (1 / 8 : ℝ) →
        (∀ p ∈ twoShiftPrimeWindow X u, p.Coprime Q) →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → Function.Periodic g Q →
      ∀ target M : ℝ, (∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M) →
        ‖middleRealKernelMean d X u b target g -
          sourcesMean u g * poissonDifferenceMean
            (activeTwoMean d.factors.P₀ X u)
              (fun J => kernel (L₀ X) ((J : ℝ) - target))‖ ≤
          16 * M / lambda X ^ 4 := by
  filter_upwards [dynamicActivePeriodicTest] with X hX
  intro u hu b hb hbH Q hQ hQu hQpow hcoprime g hg hperiod target M hM
  simpa only [middleRealKernelMean, middleRealDefect] using
    hX d.factors.P₀ u hu b hb hbH Q hQ hQu hQpow hcoprime
      g hg hperiod (fun J => kernel (L₀ X) ((J : ℝ) - target)) M (fun J => hM _)

end LambertDigits.Partial
