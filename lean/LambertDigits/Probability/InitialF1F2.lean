import LambertDigits.Probability.InitialMeasurable

/-! F1 and F2 over an arbitrary measurable initial space. -/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- F1 after actual integration over the initial space; only the original
KL budget is assumed integrable. S₂ is automatically integrable. -/
theorem antipinning_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {η : ℝ} (hη : 0 < η) (hηsmall : η ≤ Real.exp (-6))
    (hq : ∀ s, (F.field s).smallReference η) :
    F.s2Mean μ ≤ (I : ℝ) * Real.sqrt η +
      3 * mStar * F.kMean μ / Real.log (1 / η) := by
  have hB : Integrable (fun s => (I : ℝ) * Real.sqrt η +
      3 * mStar * (F.field s).K () / Real.log (1 / η)) μ :=
    (integrable_const _).add ((hK.const_mul _).div_const _)
  have hbound (s : Ω) : (F.field s).S2 ≤ (I : ℝ) * Real.sqrt η +
      3 * mStar * (F.field s).K () / Real.log (1 / η) := by
    rw [F.unit_s2]
    exact (F.field s).antipinning_at (G s) hη hηsmall (hq s) ()
  calc
    F.s2Mean μ ≤ ∫ s, (I : ℝ) * Real.sqrt η +
        3 * mStar * (F.field s).K () / Real.log (1 / η) ∂μ :=
      integral_mono (F.S2_integrable μ) hB hbound
    _ = _ := by
      rw [integral_add (integrable_const _) ((hK.const_mul _).div_const _),
        integral_div, integral_const_mul]
      simp [kMean, integral_const_mul]

/-- Nonnegative compensators are bounded by the finite number of sites. -/
theorem lambda_bounds (s : Ω) (x : path J k) (a : Fin J) :
    0 ≤ (F.field s).Lambda () x a ∧ (F.field s).Lambda () x a ≤ k := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => (F.field s).p_nonneg () i x a)
  · calc
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (F.field s).p_le_one () i x a)
      _ = k := by simp

/-- Stopped innovations are uniformly bounded by the number of sites. -/
theorem m_before_abs_le (A : ℝ) (s : Ω) (x : path J k) (a : Fin J) :
    |(F.field s).mBefore A () x a| ≤ k := by
  rw [ReadField.m_before_eq_weighted_sum]
  calc
    _ ≤ ∑ i, |(F.field s).stopWeight A () i x a *
        (hits x i a - (F.field s).p () i x a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : (F.field s).beforeStop A () x a i
      · simp only [ReadField.stopWeight, h, if_true, one_mul]
        apply abs_le.mpr
        have h0 := (F.field s).p_nonneg () i x a
        have h1 := (F.field s).p_le_one () i x a
        have hn := hits_nonneg x i a
        have hu := hits_le_one x i a
        constructor <;> linarith
      · simp [ReadField.stopWeight, h]
    _ = k := by simp

/-- The conditional F2 cross-response, before integration over initial data. -/
def innovationResponse (A : ℝ) (lam : Ω → Fin J → ℝ) (s : Ω) : ℝ :=
  ∑ a, expectation ((F.field s).P ()) (fun x =>
    ((F.field s).Lambda () x a - lam s a) * (F.field s).mBefore A () x a)

/-- The fixed centering vanishes exactly within each fiber already.
Thus F2 itself requires no integrability assumption on the target values. -/
theorem innovation_response_zero_target (A : ℝ) (lam : Ω → Fin J → ℝ) (s : Ω) :
    F.innovationResponse A lam s = F.innovationResponse A (fun _ _ => 0) s := by
  unfold innovationResponse
  apply Finset.sum_congr rfl
  intro a _
  rw [(F.field s).thinning_cell_identity A () a (lam s a),
    (F.field s).thinning_cell_identity A () a 0]

theorem innovation_response_measurable (A : ℝ) (lam : Ω → Fin J → ℝ) :
    Measurable (F.innovationResponse A lam) := by
  have he : F.innovationResponse A lam = F.innovationResponse A (fun _ _ => 0) :=
    funext (F.innovation_response_zero_target A lam)
  rw [he]
  unfold innovationResponse
  apply Finset.measurable_sum
  intro a _
  apply F.expectation_measurable
  intro x
  exact ((F.lambda_measurable x a).sub measurable_const).mul (F.m_before_measurable A x a)

theorem innovation_response_abs_le (A : ℝ) (lam : Ω → Fin J → ℝ) (s : Ω) :
    |F.innovationResponse A lam s| ≤ (J : ℝ) * (k : ℝ)^2 := by
  rw [F.innovation_response_zero_target A lam]
  unfold innovationResponse
  calc
    _ ≤ ∑ a, |expectation ((F.field s).P ()) (fun x =>
        ((F.field s).Lambda () x a - 0) * (F.field s).mBefore A () x a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin J, (k : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply abs_expectation_le_constant ((F.field s).law ())
      intro x
      simp only [sub_zero, abs_mul, abs_of_nonneg (F.lambda_bounds s x a).1]
      calc
        _ ≤ (k : ℝ) * k := mul_le_mul (F.lambda_bounds s x a).2
          (F.m_before_abs_le A s x a) (abs_nonneg _) (Nat.cast_nonneg k)
        _ = _ := by ring
    _ = (J : ℝ) * (k : ℝ)^2 := by simp

theorem innovation_response_integrable (A : ℝ) (lam : Ω → Fin J → ℝ) :
    Integrable (F.innovationResponse A lam) μ :=
  integrable_of_abs_bound μ (F.innovation_response_measurable A lam)
    ((J : ℝ) * (k : ℝ)^2) (F.innovation_response_abs_le A lam)

/-- F2 with arbitrary admissible θ after integration of the actual initial mixture. -/
theorem thinning_mean_theta {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {A θ : ℝ} (hA : 0 < A) (lam : Ω → Fin J → ℝ)
    (hθ : 0 < θ) (hθc : θ ≤ 1 / (c : ℝ)) :
    |∫ s, F.innovationResponse A lam s ∂μ| ≤
      F.kMean μ / θ + θ * c * A * I := by
  have hB : Integrable (fun s => (F.field s).K () / θ + θ * c * A * I) μ :=
    (hK.div_const θ).add (integrable_const _)
  have hbound (s : Ω) : |F.innovationResponse A lam s| ≤
      (F.field s).K () / θ + θ * c * A * I :=
    (F.field s).thinning_theta_at (G s) hA (fun _ => lam s) () hθ hθc
  calc
    _ ≤ ∫ s, |F.innovationResponse A lam s| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (F.innovationResponse A lam)
    _ ≤ ∫ s, (F.field s).K () / θ + θ * c * A * I ∂μ :=
      integral_mono (F.innovation_response_integrable μ A lam).abs hB hbound
    _ = _ := by
      rw [integral_add (hK.div_const θ) (integrable_const _), integral_div]
      simp [kMean, integral_const_mul]

/-- Optimized F2: the same constant as for a finite initial space.
Optimization is performed only after integration over the initial space. -/
theorem thinning_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {A : ℝ} (hA : 0 < A) (lam : Ω → Fin J → ℝ) :
    |∫ s, F.innovationResponse A lam s ∂μ| ≤
      (c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ
  have hc := (G s).c_pos
  apply entropy_bound_optimized
    (show (0 : ℝ) < c by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hc)
    (F.k_mean_nonneg μ) (show 0 ≤ (c : ℝ) * A * I by positivity)
  intro θ hθ hθc
  convert F.thinning_mean_theta μ G hK hA lam hθ hθc using 1 <;> ring

#print axioms antipinning_mean
#print axioms thinning_mean_theta
#print axioms thinning_mean
end MeasurableReadField
end LambertDigits.Probability
