import LambertDigits.Probability.InitialArrayCollision
import LambertDigits.Probability.InitialCompensator

/-! The compensator limit uses only the positive pair excess. -/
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
include G hKint hJ

/-- The full remainder vanishes without an assumption on the negative part of the pair error. -/
theorem initial_array_remainder_zero (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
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
  have hL := MeasurableReadField.target_bound_nonneg (μ 0) (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hd := initial_array_dv_zero F μ hJ hI hK (L + 2) (by linarith)
  have he := (hpair.add (hfirst.abs.const_mul 2)).add (hS2.add (hd.const_mul 2))
  simp only [abs_zero, mul_zero, add_zero] at he
  have hnon (n : ℕ) : 0 ≤ (F n).remainderAMean (μ n) (I n) (c n) (L + 2)
      ((F n).s2Mean (μ n)) (lam n) / J n := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    have hs0 : 0 ≤ ∫ s, ((F n).field s).stopError (L + 2) L (fun _ => lam n s) ∂(μ n) :=
      integral_nonneg (fun s => ((F n).field s).stop_error_nonneg (L + 2) L (fun _ => lam n s))
    exact hs0.trans ((F n).proposition38_measurable (μ n) (G n) (hKint n) (hJ n)
      (lam n) (hlam n) (hlam0 n) (hlamL n) (by linarith : L + 1 < L + 2))
  apply squeeze_zero hnon _ he
  intro n
  have hp := le_max_right 0 (((F n).p2Mean (μ n) - (F n).qlambdaMean (μ n) (lam n)) / J n)
  have hf := neg_le_abs (((F n).flambdaMean (μ n) (lam n) -
    (F n).qlambdaMean (μ n) (lam n)) / J n)
  have heq : (F n).remainderAMean (μ n) (I n) (c n) (L + 2) ((F n).s2Mean (μ n)) (lam n) / J n =
      (((F n).p2Mean (μ n) - (F n).qlambdaMean (μ n) (lam n)) / J n) -
      2 * (((F n).flambdaMean (μ n) (lam n) - (F n).qlambdaMean (μ n) (lam n)) / J n) +
      (F n).s2Mean (μ n) / J n +
      2 * (((c n : ℝ) * (F n).kMean (μ n) +
        2 * Real.sqrt ((c n : ℝ) * (L + 2) * I n * (F n).kMean (μ n))) / J n) := by
    unfold MeasurableReadField.remainderAMean
    ring
  rw [heq]
  linarith

/-- Theorem: the averaged capped absolute compensator error tends to zero.
-/
theorem initial_array_compensator_zero (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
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
  have hr := initial_array_remainder_zero F μ G hKint hJ lam L hlam hlam0 hlamL hI hK hS2 hfirst hpair
  have hs := (Real.continuous_sqrt.tendsto 0).comp hr
  simp only [Real.sqrt_zero] at hs
  have he := hr.add hs
  simp only [add_zero] at he
  apply squeeze_zero (fun n => (F n).compensator_error_mean_nonneg (μ n) (lam n)) _ he
  intro n
  exact (F n).compensator_mean_finite (μ n) (G n) (hKint n) (hJ n) (lam n)
    (hlam n) (hlam0 n) (hlamL n) le_rfl

/-- The actual global mean intensity as target; only the positive pair
excess above b² is required to vanish asymptotically. -/
theorem initial_array_mean_compensator
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 ((F n).p2Mean (μ n) / J n -
      ((F n).bMean (μ n)) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).compensatorErrorMean (μ n)
      (fun _ _ => (F n).bMean (μ n))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCI⟩ := big_o_quotient_bound
    (fun n => (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hI
  have hCb : ∀ᶠ n in atTop, (F n).bMean (μ n) ≤ C :=
    hCI.mono (fun n hn => ((F n).b_mean_le_incidence (μ n) (G n)).trans hn)
  let lam : ∀ n, Ω n → Fin (J n) → ℝ := fun n _ _ => min C ((F n).bMean (μ n))
  have hlam : ∀ n a, Measurable (fun s => lam n s a) := fun _ _ => measurable_const
  have hlam0 : ∀ n s a, 0 ≤ lam n s a :=
    fun n _ _ => le_min hC.le ((F n).b_mean_nonneg (μ n))
  have hlamC : ∀ n s a, lam n s a ≤ C := fun _ _ _ => min_le_left _ _
  have hlamEq : ∀ᶠ n in atTop, lam n = (fun _ _ => (F n).bMean (μ n)) := by
    filter_upwards [hCb] with n hn
    funext s a
    exact min_eq_right hn
  have hfirstEq : (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [hlamEq] with n hn
    rw [hn, (F n).flambda_mean_b_eq_qlambda (μ n) (hJ n), sub_self, zero_div]
  have hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0) :=
    (tendsto_congr' hfirstEq).mpr tendsto_const_nhds
  have hpairEq : (fun n => max 0 (((F n).p2Mean (μ n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n)) =ᶠ[atTop]
      (fun n => max 0 ((F n).p2Mean (μ n) / J n - ((F n).bMean (μ n)) ^ 2)) := by
    filter_upwards [hlamEq] with n hn
    have hJne : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
    rw [hn, (F n).qlambda_mean_constant, sub_div, mul_div_cancel_right₀ _ hJne]
  have ht := initial_array_compensator_zero F μ G hKint hJ lam C hlam hlam0 hlamC
    hI hK hS2 hfirst ((tendsto_congr' hpairEq).mpr hpair)
  have hEq : (fun n => (F n).compensatorErrorMean (μ n) (lam n)) =ᶠ[atTop]
      (fun n => (F n).compensatorErrorMean (μ n) (fun _ _ => (F n).bMean (μ n))) := by
    filter_upwards [hlamEq] with n hn
    rw [hn]
  exact (tendsto_congr' hEq).mp ht

end Arrays
#print axioms initial_array_remainder_zero
#print axioms initial_array_compensator_zero
#print axioms initial_array_mean_compensator
end LambertDigits.Probability
