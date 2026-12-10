import LambertDigits.Probability.InitialArrayCompensator
import LambertDigits.Probability.InitialWindow

/-!
Uniform window characteristic-function limits on arbitrary measurable initial spaces.
The frequency theta may even vary with the array index; the average absolute modulus
converges to zero uniformly over all real frequencies.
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
  (hKint : ∀ n, Integrable (fun s => ((F n).field s).K ()) (μ n))
  (hJ : ∀ n, 0 < J n)
include hJ

/-- The actual window conclusion needs only the two average limits already established. -/
theorem initial_array_window_of_compensator {r : ℕ} {κ bw L : ℝ}
    (W : ∀ n, MeasurableWindowScheme (F n) r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : ∀ n, Ω n → Fin (J n) → ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hComp : Tendsto (fun n => (F n).compensatorErrorMean (μ n) (lam n)) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (theta : ℕ → Fin r → ℝ) :
    Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) (theta n)) atTop (𝓝 0) := by
  have hL := MeasurableReadField.target_bound_nonneg (μ 0) (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hUpper := (hComp.add hS2).const_mul (windowConstant r L * (bw / κ))
  simp only [add_zero, mul_zero] at hUpper
  apply squeeze_zero
    (fun n => (F n).window_error_mean_nonneg (μ n) (W n) (lam n) (theta n)) _ hUpper
  intro n
  exact (F n).window_error_mean_le_basis (μ n) (hJ n) (W n) hκ hbw (lam n)
    (hlam n) hL (hlam0 n) (hlamL n) (theta n)

/-- The sequence of error bounds is independent of theta. -/
theorem initial_array_window_uniform_of_compensator {r : ℕ} {κ bw L : ℝ}
    (W : ∀ n, MeasurableWindowScheme (F n) r κ bw) (hκ : 0 < κ) (hbw : 0 ≤ bw)
    (lam : ∀ n, Ω n → Fin (J n) → ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hComp : Tendsto (fun n => (F n).compensatorErrorMean (μ n) (lam n)) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0)) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ theta : Fin r → ℝ,
      (F n).windowErrorMean (μ n) (W n) (lam n) theta < epsilon := by
  have hL := MeasurableReadField.target_bound_nonneg (μ 0) (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hUpper := (hComp.add hS2).const_mul (windowConstant r L * (bw / κ))
  simp only [add_zero, mul_zero] at hUpper
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hUpper).2 epsilon hepsilon)
  refine ⟨N, fun n hn theta => ?_⟩
  exact ((F n).window_error_mean_le_basis (μ n) (hJ n) (W n) hκ hbw (lam n)
    (hlam n) hL (hlam0 n) (hlamL n) theta).trans_lt (hN n hn)

include G hKint in
/-- The window form of Theorem, with an arbitrarily varying real frequency.
-/
theorem initial_array_window {r : ℕ} {κ bw L : ℝ}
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
    Tendsto (fun n => (F n).windowErrorMean (μ n) (W n) (lam n) (theta n)) atTop (𝓝 0) :=
  initial_array_window_of_compensator F μ hJ W hκ hbw lam hlam hlam0 hlamL
    (initial_array_compensator_zero F μ G hKint hJ lam L hlam hlam0 hlamL hI hK hS2 hfirst hpair)
    hS2 theta

include G hKint in
/-- Full uniformity in theta, stronger than pointwise characteristic-function convergence. -/
theorem initial_array_window_uniform {r : ℕ} {κ bw L : ℝ}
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
      (F n).windowErrorMean (μ n) (W n) (lam n) theta < epsilon :=
  initial_array_window_uniform_of_compensator F μ hJ W hκ hbw lam hlam hlam0 hlamL
    (initial_array_compensator_zero F μ G hKint hJ lam L hlam hlam0 hlamL hI hK hS2 hfirst hpair) hS2

include G hKint in
/-- The little-o formulation with two explicitly separate small quantities. -/
theorem initial_array_window_little_o {r : ℕ} {κ bw L : ℝ}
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
  have hne (n : ℕ) : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
  apply initial_array_window F μ G hKint hJ W hκ hbw lam hlam hlam0 hlamL hI
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hK
  · exact (isLittleO_iff_tendsto (fun n hn => False.elim (hne n hn))).mp hS2
  · exact hfirst
  · exact hpair
end Arrays

#print axioms initial_array_window
#print axioms initial_array_window_uniform
#print axioms initial_array_window_little_o
end LambertDigits.Probability
