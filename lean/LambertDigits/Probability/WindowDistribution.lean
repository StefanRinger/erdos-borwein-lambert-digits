import LambertDigits.Probability.WindowCharBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Weak convergence of the actual window-count law

For a fixed nonnegative target vector, the Poisson product measure
is a fixed limit distribution. The already established mean absolute
error controls the characteristic function of the actual mixed window
experiment; Mathlib's Lévy continuity theorem then yields weak convergence.
-/
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open Finset Filter MeasureTheory Asymptotics
namespace LambertDigits.Probability

/-- The fixed independent Poisson limit distribution. -/
def poissonVectorDistribution {r : ℕ} (mu : Fin r → ℝ≥0) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
  ⟨poissonVectorMass mu, inferInstance⟩

namespace ReadField
variable {S : Type*} [Fintype S] {J k r : ℕ} {kap bw : ℝ}
  (F : ReadField S J k) (W : WindowScheme F r kap bw)

/-- The actual mixed count measure, as a point in the space of probability measures. -/
def windowDistribution (hJ : 0 < J) (hkap : 0 < kap) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
  ⟨F.windowCountingMass W hJ hkap, inferInstance⟩

end ReadField

/-- The Lévy connection for the already controlled absolute window errors. -/
theorem window_weak_of_characteristic
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {J k : ℕ → ℕ}
    (F : ∀ n, ReadField (S n) (J n) (k n)) (hJ : ∀ n, 0 < J n)
    {r : ℕ} {kap bw : ℝ} (W : ∀ n, WindowScheme (F n) r kap bw) (hkap : 0 < kap)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (mu : Fin r → ℝ≥0)
    (hfix : ∀ n s w, w ∈ (W n).window s → ∀ j, lam n s (w j) = (mu j : ℝ))
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (fun n => (F n).windowError (W n) (lam n) theta) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (W n) (hJ n) hkap) atTop
      (𝓝 (poissonVectorDistribution mu)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro theta
  exact window_mass_char_fun_tendsto F hJ W hkap lam mu hfix hchar theta

/-- Theorem with actual weak convergence for a fixed target vector.
All probabilistic inputs come from the already established array contracts;
no new assumption is introduced beyond the precise fixed-target-vector condition.
-/
theorem array_window_weak
    {S : ℕ → Type*} [∀ n, Fintype (S n)]
    {J k I c mStar : ℕ → ℕ}
    (F : ∀ n, ReadField (S n) (J n) (k n))
    {m : ∀ n, S n → Fin (k n) → ℕ}
    (G : ∀ n, Geometry (F n) (I n) (c n) (mStar n) (m n))
    (hJ : ∀ n, 0 < J n)
    {r : ℕ} {kap bw : ℝ} (W : ∀ n, WindowScheme (F n) r kap bw)
    (hkap : 0 < kap) (hbw : 0 ≤ bw)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (mu : Fin r → ℝ≥0)
    (hfix : ∀ n s w, w ∈ (W n).window s → ∀ j, lam n s (w j) = (mu j : ℝ))
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (W n) (hJ n) hkap) atTop
      (𝓝 (poissonVectorDistribution mu)) := by
  apply window_weak_of_characteristic F hJ W hkap lam mu hfix
  intro theta
  exact array_window_zero F G hJ W hkap hbw lam L hlam0 hlamL hI hK hS2 hfirst hpair theta

#print axioms window_weak_of_characteristic
#print axioms array_window_weak
end LambertDigits.Probability
