import LambertDigits.Probability.InitialArrayVoid
import LambertDigits.Probability.ArrayCollision

/-! Collision limits on arbitrary measurable initial spaces, without an upper pair bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- F4 retains only a lower pair bound even for a general initial mixture. -/
theorem collision_deficit_mean_le {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J) {A L : ℝ}
    (lam : Ω → Fin J → ℝ) (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    max 0 ((F.qlambdaMean μ lam - F.p2Mean μ) / J) ≤
      F.s2Mean μ / J + 2 * (((c : ℝ) * F.kMean μ +
        2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) / J) +
      2 * |(F.flambdaMean μ lam - F.qlambdaMean μ lam) / J| := by
  have hbase := F.collision_lower_value_mean μ G hK hJ lam hlam hlam0 hlamL hA
  have hdiv := div_le_div_of_nonneg_right hbase (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
  have hdiff : (F.qlambdaMean μ lam - F.p2Mean μ) / J ≤
      F.s2Mean μ / J + 2 * (((c : ℝ) * F.kMean μ +
        2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) / J) -
      2 * ((F.flambdaMean μ lam - F.qlambdaMean μ lam) / J) := by
    ring_nf at hdiv ⊢
    linarith only [hdiv]
  have habs := neg_le_abs ((F.flambdaMean μ lam - F.qlambdaMean μ lam) / J)
  have hdv : 0 ≤ (c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (F.k_mean_nonneg μ))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  apply max_le
  · exact add_nonneg
      (add_nonneg (div_nonneg (F.s2_mean_nonneg μ) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (div_nonneg hdv (Nat.cast_nonneg _))))
      (mul_nonneg (by norm_num) (abs_nonneg _))
  · linarith

/-- A constant target remains a constant factor under the initial average. -/
theorem flambda_mean_constant (t : ℝ) (hJ : 0 < J) :
    F.flambdaMean μ (fun _ _ => t) = t * F.bMean μ * J := by
  calc
    _ = ∫ s, t * (F.field s).b * J ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => (F.field s).flambda_constant t hJ)
    _ = _ := by rw [integral_mul_const, integral_const_mul]; rfl

theorem qlambda_mean_constant (t : ℝ) :
    F.qlambdaMean μ (fun _ _ => t) = t ^ 2 * J := by
  calc
    _ = ∫ _s : Ω, t ^ 2 * (J : ℝ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => (F.field s).qlambda_constant t)
    _ = _ := by simp

theorem flambda_mean_b_eq_qlambda (hJ : 0 < J) :
    F.flambdaMean μ (fun _ _ => F.bMean μ) =
      F.qlambdaMean μ (fun _ _ => F.bMean μ) := by
  rw [F.flambda_mean_constant μ (F.bMean μ) hJ,
    F.qlambda_mean_constant μ (F.bMean μ)]
  ring
end MeasurableReadField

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

/-- The normalized F2 remainder vanishes at a fixed stopping threshold. -/
theorem initial_array_dv_zero
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun n => ((c n : ℝ) * (F n).kMean (μ n) +
      2 * Real.sqrt ((c n : ℝ) * A * I n * (F n).kMean (μ n))) / J n) atTop (𝓝 0) := by
  have hs := initial_array_root_error_zero F μ hJ hI hK
  have ht := hK.add ((hs.const_mul (Real.sqrt A)).const_mul 2)
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  funext n
  rw [show (c n : ℝ) * A * I n * (F n).kMean (μ n) =
    A * ((c n : ℝ) * I n * (F n).kMean (μ n)) by ring, Real.sqrt_mul hA]
  ring

include G hKint in
/-- Theorem with measurable variable targets, still without an upper pair assumption.
-/
theorem initial_array_variable_collision (lam : ∀ n, Ω n → Fin (J n) → ℝ) (L : ℝ)
    (hlam : ∀ n a, Measurable (fun s => lam n s a))
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).flambdaMean (μ n) (lam n) -
      (F n).qlambdaMean (μ n) (lam n)) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (((F n).qlambdaMean (μ n) (lam n) -
      (F n).p2Mean (μ n)) / J n)) atTop (𝓝 0) := by
  have hL := MeasurableReadField.target_bound_nonneg (μ 0) (hJ 0) (lam 0) (hlam0 0) (hlamL 0)
  have hd := initial_array_dv_zero F μ hJ hI hK (L + 2) (by linarith)
  have he := (hS2.add (hd.const_mul 2)).add (hfirst.abs.const_mul 2)
  simp only [abs_zero, mul_zero, add_zero] at he
  apply squeeze_zero (fun n => le_max_left _ _) _ he
  intro n
  exact (F n).collision_deficit_mean_le (μ n) (G n) (hKint n) (hJ n) (lam n)
    (hlam n) (hlam0 n) (hlamL n) (show L + 1 < L + 2 by linarith)

include G hKint in
/-- The actual global mean intensity likewise needs no upper pair bound. -/
theorem initial_array_mean_collision
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).kMean (μ n) / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).s2Mean (μ n) / J n) atTop (𝓝 0)) :
    Tendsto (fun n => max 0 (((F n).bMean (μ n)) ^ 2 -
      (F n).p2Mean (μ n) / J n)) atTop (𝓝 0) := by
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
  have ht := initial_array_variable_collision F μ G hKint hJ lam C hlam hlam0 hlamC hI hK hS2 hfirst
  have heq : (fun n => max 0 (((F n).qlambdaMean (μ n) (lam n) -
      (F n).p2Mean (μ n)) / J n)) =ᶠ[atTop]
      (fun n => max 0 (((F n).bMean (μ n)) ^ 2 - (F n).p2Mean (μ n) / J n)) := by
    filter_upwards [hlamEq] with n hn
    have hJne : (J n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hJ n))
    rw [hn, (F n).qlambda_mean_constant, sub_div, mul_div_cancel_right₀ _ hJne]
  exact (tendsto_congr' heq).mp ht
end Arrays

#print axioms initial_array_variable_collision
#print axioms initial_array_mean_collision
end LambertDigits.Probability
