import LambertDigits.Probability.InitialArrayTailMoments
import LambertDigits.Probability.InitialArrayWindow

/-!
# Absolute window error with an eventual integrability contract

The entire tail has positive cell counts and an integrable original
KL budget. After transfer back, the error sequence and uniform statement
in theta again refer to all original array indices.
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

/-- Theorem for the average absolute error, also with varying theta.
-/
theorem initial_array_window_tail {r : ℕ} {κ bw L : ℝ}
    (W : ∀ n, MeasurableWindowScheme (F n) r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : ∀ n, Ω n → Fin (J n) → ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0))
    (theta : ℕ → Fin r → ℝ) :
    Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) (theta n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact initial_array_window
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2)
    (fun n => W (n + N)) hκ hbw (fun n => lam (n + N))
    (fun n => hlam (n + N)) (fun n => hlam0 (n + N)) (fun n => hlamL (n + N))
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hfirst.comp hs) (hpair.comp hs)
    (fun n => theta (n + N))

/-- A common terminal index for all real frequencies. -/
theorem initial_array_window_uniform_tail {r : ℕ} {κ bw L : ℝ}
    (W : ∀ n, MeasurableWindowScheme (F n) r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : ∀ n, Ω n → Fin (J n) → ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0)) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ theta : Fin r → ℝ,
      (F n).windowErrorMean (μ n) (W n) (lam n) theta < epsilon := by
  obtain ⟨N, hN⟩ := initial_array_tail_start hTail
  have hs := tendsto_add_atTop_nat N
  have ht := initial_array_window_uniform
    (fun n => F (n + N)) (fun n => μ (n + N)) (fun n => G (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2)
    (fun n => W (n + N)) hκ hbw (fun n => lam (n + N))
    (fun n => hlam (n + N)) (fun n => hlam0 (n + N)) (fun n => hlamL (n + N))
    (hI.comp_tendsto hs) (hK.comp hs) (hS2.comp hs) (hfirst.comp hs) (hpair.comp hs)
  intro epsilon hepsilon
  obtain ⟨N0, hN0⟩ := ht epsilon hepsilon
  apply eventually_atTop.mp
  rw [← map_add_atTop_eq_nat N]
  change ∀ᶠ n in atTop, ∀ theta : Fin r → ℝ,
    (F (n + N)).windowErrorMean (μ (n + N)) (W (n + N)) (lam (n + N)) theta < epsilon
  exact eventually_atTop.mpr ⟨N0, hN0⟩

/-- Both small quantities remain separate little-o assumptions. -/
theorem initial_array_window_little_o_tail {r : ℕ} {κ bw L : ℝ}
    (W : ∀ n, MeasurableWindowScheme (F n) r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : ∀ n, Ω n → Fin (J n) → ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).kMean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).s2Mean (μ n)) =o[atTop] (fun n => (J n : ℝ)))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) atTop (𝓝 0))
    (theta : ℕ → Fin r → ℝ) :
    Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) (theta n)) atTop (𝓝 0) := by
  have hJ := hTail.mono (fun _ hn => hn.2)
  exact initial_array_window_tail F μ G hTail W hκ hbw lam hlam hlam0 hlamL hI
    (initial_array_quotient_zero_of_little_o hJ hK)
    (initial_array_quotient_zero_of_little_o hJ hS2) hfirst hpair theta

end Arrays
#print axioms initial_array_window_tail
#print axioms initial_array_window_uniform_tail
#print axioms initial_array_window_little_o_tail
end LambertDigits.Probability
