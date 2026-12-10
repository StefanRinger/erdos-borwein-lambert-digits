import LambertDigits.Probability.InitialWindowMass
import LambertDigits.Probability.InitialArrayWindow
import LambertDigits.Probability.WindowDistribution

/-!
# Weak window convergence with arbitrary measurable initial spaces

Ω and its original probability law may vary with n. The fixed target
vector condition identifies the Poisson limit law; the modulus remains
inside the average until after the fiber and window estimates.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical ENNReal NNReal Topology
open MeasureTheory Finset Filter Asymptotics
namespace LambertDigits.Probability
namespace MeasurableReadField

variable {Ω : Type*} [MeasurableSpace Ω] {J k r : ℕ} {κ bw : ℝ}
  (F : MeasurableReadField Ω J k) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (W : MeasurableWindowScheme F r κ bw)

/-- The actual mixed count law as a probability measure. -/
def windowDistribution (hJ : 0 < J) (hκ : 0 < κ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
  ⟨F.windowCountingMass μ W hJ hκ, inferInstance⟩

end MeasurableReadField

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

/-- The actual measure characteristic functions converge from the absolute fiber errors. -/
theorem initial_window_mass_char_fun_tendsto
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) theta) atTop (𝓝 0))
    (theta : EuclideanSpace ℝ (Fin r)) :
    Tendsto (fun n => charFun ((F n).windowCountingMass (μ n) (W n) (hJ n) hκ) theta) atTop
      (𝓝 (charFun (poissonVectorMass v) theta)) := by
  have hL := MeasurableReadField.target_bound_nonneg (μ 0) (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ (hchar (fun j => theta j))
  intro n
  exact (F n).window_counting_mass_poisson_error_le (μ n) (W n) (hJ n) hκ hbw
    (lam n) (hlam n) hL (hlam0 n) (hlamL n) v (hfix n) theta

/-- Lévy continuity for the actual mixed window-count law. -/
theorem initial_window_weak_of_characteristic
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) theta) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (μ n) (W n) (hJ n) hκ) atTop
      (𝓝 (poissonVectorDistribution v)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro theta
  exact initial_window_mass_char_fun_tendsto F μ hJ W hκ hbw lam hlam hlam0 hlamL
    v hfix hchar theta

/-- The compensator connection needs no additional budget assumption. -/
theorem initial_array_window_weak_of_compensator
    (hComp : Tendsto (fun n => (F n).compensatorErrorMean (μ n) (lam n)) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).windowDistribution (μ n) (W n) (hJ n) hκ) atTop
      (𝓝 (poissonVectorDistribution v)) := by
  apply initial_window_weak_of_characteristic F μ hJ W hκ hbw lam hlam hlam0 hlamL v hfix
  intro theta
  exact initial_array_window_of_compensator F μ hJ W hκ hbw lam hlam hlam0 hlamL
    hComp hS2 (fun _ => theta)

/-- Theorem with actual weak convergence over arbitrary initial spaces.
Only the original integrable KL budget is used.
-/
theorem initial_array_window_weak {I c mStar : ℕ → ℕ}
    {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
    (hKint : ∀ n, Integrable (fun s => ((F n).field s).K ()) (μ n))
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
  exact initial_array_window F μ G hKint hJ W hκ hbw lam hlam hlam0 hlamL
    hI hK hS2 hfirst hpair (fun _ => theta)

/-- The same conclusion with the two separate little-o hypotheses. -/
theorem initial_array_window_weak_little_o {I c mStar : ℕ → ℕ}
    {m : ∀ n, Ω n → Fin (k n) → ℕ}
    (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
    (hKint : ∀ n, Integrable (fun s => ((F n).field s).K ()) (μ n))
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
  exact initial_array_window_little_o F μ G hKint hJ W hκ hbw lam hlam hlam0 hlamL
    hI hK hS2 hfirst hpair (fun _ => theta)

end Arrays
#print axioms initial_window_weak_of_characteristic
#print axioms initial_array_window_weak_of_compensator
#print axioms initial_array_window_weak
#print axioms initial_array_window_weak_little_o
end LambertDigits.Probability
