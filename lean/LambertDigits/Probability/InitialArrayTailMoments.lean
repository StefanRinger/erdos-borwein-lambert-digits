import LambertDigits.Probability.InitialArrayTailBasis
import LambertDigits.Probability.InitialArrayCompensator

/-!
# Collision and compensator limits on a tail sequence

Only integrability of the original KL budget and J>0 are weakened to
eventual assumptions. The one-sided pair condition, original mean
intensity and all quantitative limits remain unchanged.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics MeasureTheory
namespace LambertDigits.Probability
section Arrays
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, MeasurableReadField (Ω n) (J n) (k n))
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {m : ∀ n, Ω n → Fin (k n) → ℕ}
  (G : ∀ n s, Geometry ((F n).field s) (I n) (c n) (mStar n) (fun _ => m n s))
  (hTail : ∀ᶠ n in atTop, Integrable (fun s => ((F n).field s).K ()) (μ n) ∧ 0 < J n)
include G hTail

/-- The same numerical bound after removing finitely many initial indices. -/
theorem initial_array_variable_collision_tail (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (((F n).qlambdaMean (μ n) (lam n) -
      (F n).p2Mean (μ n)) / J n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_variable_collision
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2) (fun n => lam (n + N)) L
    (fun n => hlam (n + N)) (fun n => hlam0 (n + N)) (fun n => hlamL (n + N))
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hfirst.comp hs)

/-- The same numerical bound after removing finitely many initial indices. -/
theorem initial_array_mean_collision_tail
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (((F n).bMean (μ n)) ^ 2 -
      (F n).p2Mean (μ n) / J n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_mean_collision
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2)
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs)

/-- The same numerical bound after removing finitely many initial indices. -/
theorem initial_array_remainder_zero_tail (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).remainderAMean (μ n) (I n) (c n) (L + 2)
      ((F n).s2Mean (μ n)) (lam n) / J n) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_remainder_zero
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2) (fun n => lam (n + N)) L
    (fun n => hlam (n + N)) (fun n => hlam0 (n + N)) (fun n => hlamL (n + N))
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hfirst.comp hs) (hpair.comp hs)

/-- The same numerical bound after removing finitely many initial indices. -/
theorem initial_array_compensator_zero_tail (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).compensatorErrorMean (μ n) (lam n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_compensator_zero
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2) (fun n => lam (n + N)) L
    (fun n => hlam (n + N)) (fun n => hlam0 (n + N)) (fun n => hlamL (n + N))
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hfirst.comp hs) (hpair.comp hs)

/-- The same numerical bound after removing finitely many initial indices. -/
theorem initial_array_mean_compensator_tail
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 ((F n).p2Mean (μ n) / J n -
      ((F n).bMean (μ n)) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).compensatorErrorMean (μ n)
      (fun _ _ => (F n).bMean (μ n))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_mean_compensator
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2)
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hpair.comp hs)

end Arrays
#print axioms initial_array_variable_collision_tail
#print axioms initial_array_mean_collision_tail
#print axioms initial_array_remainder_zero_tail
#print axioms initial_array_compensator_zero_tail
#print axioms initial_array_mean_compensator_tail
end LambertDigits.Probability
