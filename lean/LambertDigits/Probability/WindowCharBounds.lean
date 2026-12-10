import LambertDigits.Probability.WindowMass
import LambertDigits.Probability.PoissonVector
import LambertDigits.Probability.ArrayWindow

/-! Convergence of the characteristic function of the actual mixed window-count measure. -/
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open Finset Filter MeasureTheory Asymptotics
namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k r : ℕ} {kap bw : ℝ}
  (F : ReadField S J k) (W : WindowScheme F r kap bw)

/-- A fixed target vector makes all conditional window kernels identical. -/
theorem poisson_kernel_fixed_vector (lam : S → Fin J → ℝ) (mu : Fin r → ℝ≥0)
    (hfix : ∀ s w, w ∈ W.window s → ∀ j, lam s (w j) = (mu j : ℝ))
    (s : S) (w : Fin r → Fin J) (hw : w ∈ W.window s) (theta : Fin r → ℝ) :
    F.poissonKernel s w lam theta = Complex.exp (∑ j, (mu j : ℂ) *
      (Complex.exp (Complex.I * (theta j : ℂ)) - 1)) := by
  unfold poissonKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hfix s w hw j]

/-- The existing absolute conditional error controls the actual measure characteristic function. -/
theorem window_counting_mass_poisson_error_le (hJ : 0 < J) (hkap : 0 < kap)
    (lam : S → Fin J → ℝ) (mu : Fin r → ℝ≥0)
    (hfix : ∀ s w, w ∈ W.window s → ∀ j, lam s (w j) = (mu j : ℝ))
    (theta : EuclideanSpace ℝ (Fin r)) :
    ‖charFun (F.windowCountingMass W hJ hkap) theta -
        charFun (poissonVectorMass mu) theta‖ ≤
      F.windowError W lam (fun j => theta j) := by
  rw [F.window_counting_mass_char_fun W hJ hkap, poisson_vector_mass_char_fun]
  exact F.window_mixed_char_error_le W hJ hkap lam (fun j => theta j) _
    (fun s w hw => F.poisson_kernel_fixed_vector W lam mu hfix s w hw _)

end ReadField

/-- Pointwise characteristic-function convergence of the actual mixed count measure. -/
theorem window_mass_char_fun_tendsto
    {S : ℕ → Type*} [∀ n, Fintype (S n)] {J k : ℕ → ℕ}
    (F : ∀ n, ReadField (S n) (J n) (k n)) (hJ : ∀ n, 0 < J n)
    {r : ℕ} {kap bw : ℝ} (W : ∀ n, WindowScheme (F n) r kap bw) (hkap : 0 < kap)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (mu : Fin r → ℝ≥0)
    (hfix : ∀ n s w, w ∈ (W n).window s → ∀ j, lam n s (w j) = (mu j : ℝ))
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (fun n => (F n).windowError (W n) (lam n) theta) atTop (𝓝 0))
    (theta : EuclideanSpace ℝ (Fin r)) :
    Tendsto (fun n => charFun ((F n).windowCountingMass (W n) (hJ n) hkap) theta) atTop
      (𝓝 (charFun (poissonVectorMass mu) theta)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ (hchar (fun j => theta j))
  intro n
  exact (F n).window_counting_mass_poisson_error_le (W n) (hJ n) hkap
    (lam n) mu (hfix n) theta

#print axioms ReadField.window_counting_mass_poisson_error_le
#print axioms window_mass_char_fun_tendsto
end LambertDigits.Probability
