import LambertDigits.Pairs.Arithmetic.CountingWindowDefinitions

/-! # Exact restrictions of joint Poisson characteristic functions -/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem sumSelected {k n : ℕ} (e : Fin k ↪ Fin n) {A : Type*} [AddCommMonoid A] (F : Fin n → A)
    (hzero : ∀ i, (¬ ∃ j, e j = i) → F i = 0) :
    (∑ i, F i) = ∑ j, F (e j) := by
  calc
    _ = ∑ i ∈ univ.image e, F i := by
      symm
      apply sum_subset (subset_univ _)
      intro i hi hnot
      apply hzero i
      simpa only [mem_image, mem_univ, true_and] using hnot
    _ = _ := sum_image (fun _ _ _ _ h => e.injective h)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem selectedVectorTest {k n : ℕ} (e : Fin k ↪ Fin n) (θ : Fin k → ℝ)
    (a : Fin n → ℕ) :
    windowVectorTest (Function.extend e θ (fun _ => 0)) a =
      windowVectorTest θ (fun j => a (e j)) := by
  unfold windowVectorTest
  congr 1
  have he : (∑ i, ((Function.extend e θ (fun _ => 0) i) : ℝ) * (a i : ℝ)) =
      ∑ j, ((Function.extend e θ (fun _ => 0) (e j)) : ℝ) * (a (e j) : ℝ) :=
    sumSelected e _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; simp)
  simpa only [Function.Injective.extend_apply e.injective] using he

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem selectedPoissonCF {k n : ℕ} (e : Fin k ↪ Fin n)
    (μ : Fin n → ℝ≥0) (θ : Fin k → ℝ) :
    poissonVectorCF μ (Function.extend e θ (fun _ => 0)) =
      poissonVectorCF (fun j => μ (e j)) θ := by
  unfold poissonVectorCF
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have he := sumSelected e
    (fun i => (μ i : ℂ) * (LambertDigits.Digits.Laws.expI (Function.extend e θ (fun _ => 0) i) - 1))
    (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; simp [LambertDigits.Digits.Laws.expI])
  simpa only [Function.Injective.extend_apply e.injective] using he

end LambertDigits.Pairs.Arithmetic
