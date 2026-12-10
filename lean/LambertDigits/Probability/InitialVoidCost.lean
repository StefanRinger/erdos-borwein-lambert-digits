import LambertDigits.Probability.InitialVoidMeasurable

/-! The original rate response, tilted costs and both freezing losses after initial integration. -/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The F5 rate response after integration over the initial space; θ remains free initially. -/
theorem void_response_mean_theta {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {B θ : ℝ} (hB : 1 ≤ B) (hθ : 0 < θ) (hθC : θ * (2 * B * c) ≤ 1) :
    |∫ s, (F.field s).rateResponse B ∂μ| ≤
      F.kMean μ / θ + θ * (2 * B * c) * (2 * B) * I := by
  have hBnd : Integrable (fun s => (F.field s).K () / θ +
      θ * (2 * B * c) * (2 * B) * I) μ :=
    (hK.div_const θ).add (integrable_const _)
  have hpoint (s : Ω) : |(F.field s).rateResponse B| ≤
      (F.field s).K () / θ + θ * (2 * B * c) * (2 * B) * I := by
    have h := (F.field s).weighted_dv_theta (G s) ((F.field s).voidBeta B)
      (show 0 ≤ 2 * B by linarith) (show 0 ≤ 2 * B by linarith)
      ((F.field s).void_beta_predictable B)
      (fun t i x a _ => (F.field s).void_beta_bounds hB t i x a)
      (fun t x a _ => (F.field s).voidBeta_budget hB t x a) hθ hθC
    rw [(F.field s).void_beta_response, abs_neg, F.unit_kbar] at h
    exact h
  calc
    _ ≤ ∫ s, |(F.field s).rateResponse B| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun s => (F.field s).rateResponse B)
    _ ≤ ∫ s, (F.field s).K () / θ + θ * (2 * B * c) * (2 * B) * I ∂μ :=
      integral_mono (F.rateResponse_integrable μ hB).abs hBnd hpoint
    _ = _ := by
      rw [integral_add (hK.div_const θ) (integrable_const _), integral_div]
      simp [kMean]

/-- The optimized F5 rate response with the unchanged original budget. -/
theorem void_response_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    {B : ℝ} (hB : 1 ≤ B) :
    |∫ s, (F.field s).rateResponse B ∂μ| ≤
      2 * B * c * F.kMean μ + 4 * B * Real.sqrt ((c : ℝ) * I * F.kMean μ) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (G s).c_pos
  have hC : 0 < 2 * B * c := mul_pos (by linarith) hc
  have h := entropy_bound_optimized hC (F.k_mean_nonneg μ)
    (show 0 ≤ (2 * B * c) * (2 * B) * I by positivity)
    (fun θ hθ hcap => by
      have ht := F.void_response_mean_theta μ G hK hB hθ ((le_div_iff₀ hC).mp hcap)
      convert ht using 1 <;> ring)
  have hsqrt : Real.sqrt ((2 * B * c) * (2 * B) * I * F.kMean μ) =
      2 * B * Real.sqrt ((c : ℝ) * I * F.kMean μ) := by
    calc
      _ = Real.sqrt ((2 * B)^2 * ((c : ℝ) * I * F.kMean μ)) := by congr 1 <;> ring
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  rw [hsqrt] at h
  nlinarith only [h]

/-- The fiber costs after the measure change are integrated under the original initial measure. -/
def costMean (B : ℝ) : ℝ := ∫ s, F.voidCost B s ∂μ

def deltaVMean (I c : ℕ) (B : ℝ) : ℝ :=
  (2 * B * c * F.kMean μ + 4 * B * Real.sqrt ((c : ℝ) * I * F.kMean μ)) / J

def kappaVMean (I c : ℕ) (B S2Bound : ℝ) : ℝ :=
  F.bMean μ + F.deltaVMean μ I c B + 4 * B * S2Bound / J

def alphaVMean (I c : ℕ) (B S2Bound : ℝ) : ℝ :=
  1 - F.kappaVMean μ I c B S2Bound / Real.log B - 8 * B * S2Bound / J

/-- The exact fiber costs are integrated first; no KL budget under Q is assumed. -/
theorem cost_mean_le_response (hJ : 0 < J) {B : ℝ} (hB : 1 ≤ B) :
    F.costMean μ B ≤ F.bMean μ +
      (∫ s, (F.field s).rateResponse B ∂μ) / J + 4 * B * F.s2Mean μ / J := by
  have hb := F.b_integrable μ
  have hr := (F.rateResponse_integrable μ hB).div_const (J : ℝ)
  have hs := ((F.S2_integrable μ).const_mul (4 * B)).div_const (J : ℝ)
  have h := integral_mono (F.void_cost_integrable μ hJ hB) ((hb.add hr).add hs)
    (fun s => (F.field s).kl_shared_q_p_le hB)
  change F.costMean μ B ≤
    (∫ s, (F.field s).b + (F.field s).rateResponse B / J + 4 * B * (F.field s).S2 / J ∂μ) at h
  have e1 : (∫ s, (F.field s).b + (F.field s).rateResponse B / J ∂μ) =
      (∫ s, (F.field s).b ∂μ) + (∫ s, (F.field s).rateResponse B / J ∂μ) := integral_add hb hr
  have e2 : (∫ s, (F.field s).b + (F.field s).rateResponse B / J +
      4 * B * (F.field s).S2 / J ∂μ) =
      (∫ s, (F.field s).b + (F.field s).rateResponse B / J ∂μ) +
      (∫ s, 4 * B * (F.field s).S2 / J ∂μ) := integral_add (hb.add hr) hs
  rw [e2, e1, integral_div, integral_div, integral_const_mul] at h
  exact h

/-- Integrated F5 costs under an arbitrary bound on the actual conditional S₂. -/
theorem cost_mean_le {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {B S2Bound : ℝ} (hB : 1 ≤ B) (hS2 : F.s2Mean μ ≤ S2Bound) :
    F.costMean μ B ≤ F.kappaVMean μ I c B S2Bound := by
  have hbase := F.cost_mean_le_response μ hJ hB
  have hr := div_le_div_of_nonneg_right
    ((le_abs_self _).trans (F.void_response_mean μ G hK hB)) (Nat.cast_nonneg J)
  have hs := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 4 * B by linarith)) (Nat.cast_nonneg J)
  unfold kappaVMean deltaVMean
  linarith

theorem empty_q_measurable (B : ℝ) : Measurable (fun s => (F.field s).emptyQ B) := by
  unfold ReadField.emptyQ expectation
  exact Finset.measurable_sum _ (fun u _ => (F.shared_q_measurable B u).mul measurable_const)

theorem empty_q_bounds (hJ : 0 < J) (B : ℝ) (s : Ω) :
    0 ≤ (F.field s).emptyQ B ∧ (F.field s).emptyQ B ≤ 1 := by
  have h := event_mass_mem_icc ((F.field s).shared_q_nonneg B)
    ((F.field s).shared_q_sum B hJ) (F.field s).emptyEvent
  rw [(F.field s).empty_event_sum] at h
  exact h

theorem empty_q_integrable (hJ : 0 < J) (B : ℝ) :
    Integrable (fun s => (F.field s).emptyQ B) μ :=
  integrable_of_abs_bound μ (F.empty_q_measurable B) 1
    (fun s => by rw [abs_of_nonneg (F.empty_q_bounds hJ B s).1]; exact (F.empty_q_bounds hJ B s).2)

/-- The mean void mass of the actual tilted fibers. -/
def emptyQMean (B : ℝ) : ℝ := ∫ s, (F.field s).emptyQ B ∂μ

/-- Both freezing losses remain visible after integration over the initial space. -/
theorem empty_q_mean_lower_bound (hJ : 0 < J) {B : ℝ} (hB : 1 < B) :
    1 - F.costMean μ B / Real.log B - 8 * B * F.s2Mean μ / J ≤ F.emptyQMean μ B := by
  have hk := (F.void_cost_integrable μ hJ hB.le).div_const (Real.log B)
  have hs := ((F.S2_integrable μ).const_mul (8 * B)).div_const (J : ℝ)
  have h := integral_mono (((integrable_const 1).sub hk).sub hs)
    (F.empty_q_integrable μ hJ B) (fun s => (F.field s).void_q_mass_lower_bound hJ hB)
  change (∫ s, 1 - F.voidCost B s / Real.log B - 8 * B * (F.field s).S2 / J ∂μ) ≤
    F.emptyQMean μ B at h
  have e1 : (∫ s, 1 - F.voidCost B s / Real.log B ∂μ) =
      (∫ _s : Ω, (1 : ℝ) ∂μ) - (∫ s, F.voidCost B s / Real.log B ∂μ) :=
    integral_sub (integrable_const 1) hk
  have e2 : (∫ s, 1 - F.voidCost B s / Real.log B - 8 * B * (F.field s).S2 / J ∂μ) =
      (∫ s, 1 - F.voidCost B s / Real.log B ∂μ) -
      (∫ s, 8 * B * (F.field s).S2 / J ∂μ) := integral_sub ((integrable_const 1).sub hk) hs
  rw [e2, e1, integral_div, integral_div, integral_const_mul] at h
  simpa only [integral_const, probReal_univ, one_smul, costMean, s2Mean] using h

/-- The common α majorant is an actual lower bound on the mixed Q void mass. -/
theorem alpha_v_mean_le_empty_q {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {B S2Bound : ℝ} (hB : 1 < B) (hS2 : F.s2Mean μ ≤ S2Bound) :
    F.alphaVMean μ I c B S2Bound ≤ F.emptyQMean μ B := by
  have hk := div_le_div_of_nonneg_right (F.cost_mean_le μ G hK hJ hB.le hS2)
    (Real.log_pos hB).le
  have hs := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 8 * B by linarith)) (Nat.cast_nonneg J)
  have h := F.empty_q_mean_lower_bound μ hJ hB
  unfold alphaVMean
  linarith

#print axioms void_response_mean
#print axioms cost_mean_le
#print axioms empty_q_mean_lower_bound
#print axioms alpha_v_mean_le_empty_q
end MeasurableReadField
end LambertDigits.Probability
