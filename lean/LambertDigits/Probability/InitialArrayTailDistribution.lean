import LambertDigits.Probability.InitialArrayTailWindow
import LambertDigits.Probability.InitialWindowDistribution

/-!
# Weak measure convergence with an eventually integrable KL budget

The actual probability measures are defined for every index, so J_n>0
remains global here. Only integrability is required eventually.
As before, the fixed target vector is needed only for the distributional
conclusion.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open MeasureTheory Finset Filter Asymptotics
namespace LambertDigits.Probability
section Arrays
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J k : ℕ → ℕ}
  (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  (hJ : ∀ n, 0 < J n)
  {r : ℕ} {κ bw L : ℝ} (W : ∀ n, MeasurableWindowScheme (F n) r κ bw)
  (hκ : 0 < κ) (hbw : 0 ≤ bw)
  (lam : ∀ n, Ω n → Fin (J n) → ℝ)
  (hlam : ∀ n a, Measurable (fun s => lam n s a))
  (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
  (v : Fin r → ℝ≥0)
  (hfix : ∀ n s w, w ∈ ((W n).schema s).window () →
    ∀ j, lam n s (w j) = (v j : ℝ))
include hbw hlam hlam0 hlamL hfix

/-- The same actual weak measure convergence after omitting finitely many KL exceptions. -/
theorem initial_array_window_weak_tail {I c mStar : ℕ → ℕ}
    {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
    (hKint : ∀ᶠ n in atTop, Integrable (fun s => ((F n).field s).K ()) (μ n))
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (μ n) (W n) (hJ n) hκ) atTop
      (𝓝 (poissonVectorDistribution v)) := by
  apply initial_window_weak_of_characteristic F μ hJ W hκ hbw lam hlam hlam0 hlamL v hfix
  intro theta
  exact initial_array_window_tail F μ G (hKint.mono (fun n hn => ⟨hn, hJ n⟩))
    W hκ hbw lam hlam hlam0 hlamL hI hK hS2 hfirst hpair (fun _ => theta)

/-- The same actual weak measure convergence after omitting finitely many KL exceptions. -/
theorem initial_array_window_weak_little_o_tail {I c mStar : ℕ → ℕ}
    {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
    (hKint : ∀ᶠ n in atTop, Integrable (fun s => ((F n).field s).K ()) (μ n))
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).kMean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).s2Mean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (μ n) (W n) (hJ n) hκ) atTop
      (𝓝 (poissonVectorDistribution v)) := by
  apply initial_window_weak_of_characteristic F μ hJ W hκ hbw lam hlam hlam0 hlamL v hfix
  intro theta
  exact initial_array_window_little_o_tail F μ G (hKint.mono (fun n hn => ⟨hn, hJ n⟩))
    W hκ hbw lam hlam hlam0 hlamL hI hK hS2 hfirst hpair (fun _ => theta)

end Arrays
#print axioms initial_array_window_weak_tail
#print axioms initial_array_window_weak_little_o_tail
end LambertDigits.Probability
