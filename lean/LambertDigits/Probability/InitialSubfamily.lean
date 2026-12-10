import LambertDigits.Probability.InitialSubfamilyMeasurable

/-!
# F2 and F3 for measurable initial spaces and initial subfamilies

All expectations and conditional rates belong to the original fiber
`F.field s`. The subfamily is merely masked in the cell sums.
The common θ is optimized only after integration over the initial space.
-/
noncomputable section
open scoped BigOperators Classical
open Finset MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Integrated F2 with free θ on a measurably selected subfamily. -/
theorem subfamily_thinning_mean_theta {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A theta : ℝ} (hA : 0 < A) (lam : Ω → Fin J → ℝ)
    (htheta : 0 < theta) (hcap : theta ≤ 1 / (c : ℝ)) :
    |∫ s, F.partialInnovationResponse T A lam s ∂μ| ≤
      F.kMean μ / theta + theta * c * A * I := by
  have hB : Integrable (fun s => (F.field s).K () / theta + theta * c * A * I) μ :=
    (hK.div_const theta).add (integrable_const _)
  have hbound (s : Ω) : |F.partialInnovationResponse T A lam s| ≤
      (F.field s).K () / theta + theta * c * A * I := by
    have h := (F.field s).subfamily_thinning_theta (G s)
      (fun _ => T s) hA (fun _ => lam s) htheta hcap
    simpa only [Fintype.sum_unique, F.unit_π, one_mul, F.unit_kbar,
      partialInnovationResponse] using h
  calc
    _ ≤ ∫ s, |F.partialInnovationResponse T A lam s| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (F.partialInnovationResponse T A lam)
    _ ≤ ∫ s, (F.field s).K () / theta + theta * c * A * I ∂μ :=
      integral_mono (F.partial_innovation_response_integrable μ T hT A lam).abs hB hbound
    _ = _ := by
      rw [integral_add (hK.div_const theta) (integrable_const _), integral_div]
      simp [kMean, integral_const_mul]

/-- Optimized F2 with the unchanged constant and the original budget. -/
theorem subfamily_thinning_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A : ℝ} (hA : 0 < A) (lam : Ω → Fin J → ℝ) :
    |∫ s, F.partialInnovationResponse T A lam s ∂μ| ≤
      (c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ
  have hc := (G s).c_pos
  apply entropy_bound_optimized
    (show (0 : ℝ) < c by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hc)
    (F.k_mean_nonneg μ) (show 0 ≤ (c : ℝ) * A * I by positivity)
  intro theta htheta hcap
  convert F.subfamily_thinning_mean_theta μ G hK T hT hA lam htheta hcap using 1 <;> ring

/-- The original random stopping set remains entirely inside the expectation,
also in the expanded partial cell sum. -/
theorem partial_stop_fiber_unstopped (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) (s : Ω) :
    F.partialStopFiber T A L lam s = expectation ((F.field s).P ()) (fun x =>
      (∑ a ∈ (T s \ (F.field s).stopCells A () x),
        ((F.field s).Lambda () x a - lam s a)^2) +
      (A - 1 - L)^2 * (((T s ∩ (F.field s).stopCells A () x)).card : ℝ)) := by
  unfold partialStopFiber
  apply congrArg (expectation ((F.field s).P ()))
  funext x
  have hyes : (T s).filter (fun a => a ∈ (F.field s).stopCells A () x) =
      (T s ∩ (F.field s).stopCells A () x) := by ext a; simp
  have hno : (T s).filter (fun a => a ∉ (F.field s).stopCells A () x) =
      (T s \ (F.field s).stopCells A () x) := by ext a; simp
  rw [Finset.sum_ite, hyes, hno]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

def partialStopErrorMean (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) : ℝ := ∫ s, F.partialStopFiber T A L lam s ∂μ

def partialP2Mean (T : Ω → targetList J) : ℝ := ∫ s, F.partialP2Fiber T s ∂μ

def partialFlambdaMean (T : Ω → targetList J) (lam : Ω → Fin J → ℝ) : ℝ :=
  ∫ s, F.partialFlambdaFiber T lam s ∂μ

def partialQlambdaMean (T : Ω → targetList J) (lam : Ω → Fin J → ℝ) : ℝ :=
  ∫ s, F.partialQlambdaFiber T lam s ∂μ

/-- The separate restricted square sum of the unchanged conditional rates. -/
def partialS2Mean (T : Ω → targetList J) : ℝ := ∫ s, F.partialS2Fiber T s ∂μ

theorem partial_s2_mean_nonneg (T : Ω → targetList J) : 0 ≤ F.partialS2Mean μ T :=
  integral_nonneg (F.partial_s2_fiber_nonneg T)

theorem partial_s2_mean_le (T : Ω → targetList J)
    (hT : ∀ a, MeasurableSet {s | a ∈ T s}) : F.partialS2Mean μ T ≤ F.s2Mean μ :=
  integral_mono (F.partial_s2_fiber_integrable μ T hT) (F.S2_integrable μ) (F.partial_s2_fiber_le T)

theorem partial_stop_error_mean_nonneg (T : Ω → targetList J) (A L : ℝ)
    (lam : Ω → Fin J → ℝ) : 0 ≤ F.partialStopErrorMean μ T A L lam :=
  integral_nonneg (F.partial_stop_fiber_nonneg T A L lam)

/-- F3 on a measurable subfamily, with targets bounded only there. -/
theorem subfamily_stopped_cell_inequality_mean
    {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A L : ℝ} (hA0 : 0 < A) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    F.partialStopErrorMean μ T A L lam ≤
      F.partialP2Mean μ T - 2 * F.partialFlambdaMean μ T lam +
        F.partialQlambdaMean μ T lam + F.partialS2Mean μ T +
        2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) := by
  have hP := F.partial_p2_fiber_integrable μ T hT
  have hF := F.partial_flambda_fiber_integrable μ T hT lam hlam hlam0 hlamL
  have hQ := F.partial_qlambda_fiber_integrable μ T hT lam hlam hlam0 hlamL
  have hS := F.partial_s2_fiber_integrable μ T hT
  have hR := F.partial_innovation_response_integrable μ T hT A lam
  have hSt := F.partial_stop_fiber_integrable μ T hT A L lam hlam hlam0 hlamL hA
  have h := integral_mono (hSt.add (hR.const_mul 2))
    (((hP.sub (hF.const_mul 2)).add hQ).add hS)
    (F.partial_stopped_fiber_without_dv T A L lam hlam0 hlamL hA)
  change (∫ s, F.partialStopFiber T A L lam s + 2 * F.partialInnovationResponse T A lam s ∂μ) ≤
    (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s +
      F.partialQlambdaFiber T lam s + F.partialS2Fiber T s ∂μ) at h
  rw [integral_add hSt (hR.const_mul 2), integral_const_mul] at h
  have e1 : (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s ∂μ) =
      (∫ s, F.partialP2Fiber T s ∂μ) - 2 * (∫ s, F.partialFlambdaFiber T lam s ∂μ) := by
    calc
      _ = (∫ s, F.partialP2Fiber T s ∂μ) - (∫ s, 2 * F.partialFlambdaFiber T lam s ∂μ) :=
        integral_sub hP (hF.const_mul 2)
      _ = _ := by rw [integral_const_mul]
  have e2 : (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s +
      F.partialQlambdaFiber T lam s ∂μ) =
      (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s ∂μ) +
        (∫ s, F.partialQlambdaFiber T lam s ∂μ) :=
    integral_add (hP.sub (hF.const_mul 2)) hQ
  have e3 : (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s +
      F.partialQlambdaFiber T lam s + F.partialS2Fiber T s ∂μ) =
      (∫ s, F.partialP2Fiber T s - 2 * F.partialFlambdaFiber T lam s +
        F.partialQlambdaFiber T lam s ∂μ) + (∫ s, F.partialS2Fiber T s ∂μ) :=
    integral_add ((hP.sub (hF.const_mul 2)).add hQ) hS
  rw [e3, e2, e1] at h
  have hD := (abs_le.mp (F.subfamily_thinning_mean μ G hK T hT hA0 lam)).1
  change F.partialStopErrorMean μ T A L lam +
    2 * (∫ s, F.partialInnovationResponse T A lam s ∂μ) ≤
      F.partialP2Mean μ T - 2 * F.partialFlambdaMean μ T lam +
        F.partialQlambdaMean μ T lam + F.partialS2Mean μ T at h
  linarith

/-- The same F3 statement with the random unstopped subset written out explicitly. -/
theorem subfamily_stopped_cell_inequality_explicit
    {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A L : ℝ} (hA0 : 0 < A) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    (∫ s, expectation ((F.field s).P ()) (fun x =>
      (∑ a ∈ (T s \ (F.field s).stopCells A () x),
        ((F.field s).Lambda () x a - lam s a)^2) +
      (A - 1 - L)^2 * (((T s ∩ (F.field s).stopCells A () x)).card : ℝ)) ∂μ) ≤
      F.partialP2Mean μ T - 2 * F.partialFlambdaMean μ T lam +
        F.partialQlambdaMean μ T lam + F.partialS2Mean μ T +
        2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) := by
  simpa only [partialStopErrorMean, F.partial_stop_fiber_unstopped] using
    F.subfamily_stopped_cell_inequality_mean μ G hK T hT hA0 lam hlam hlam0 hlamL hA

/-- F4 on T, with the original partial S₂ and unchanged entropy term. -/
theorem subfamily_collision_lower_value_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A L : ℝ} (hA0 : 0 < A) (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.partialFlambdaMean μ T lam - F.partialQlambdaMean μ T lam -
      F.partialS2Mean μ T -
      2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) ≤
        F.partialP2Mean μ T := by
  have h := F.subfamily_stopped_cell_inequality_mean μ G hK T hT hA0 lam hlam hlam0 hlamL hA
  have h0 := F.partial_stop_error_mean_nonneg μ T A L lam
  linarith

/-- For globally bounded targets and J>0, A>0 follows as in the full F3 contract. -/
theorem subfamily_proposition38_measurable {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    (T : Ω → targetList J) (hT : ∀ a, MeasurableSet {s | a ∈ T s})
    {A L : ℝ} (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A) :
    F.partialStopErrorMean μ T A L lam ≤
      F.partialP2Mean μ T - 2 * F.partialFlambdaMean μ T lam +
        F.partialQlambdaMean μ T lam + F.partialS2Mean μ T +
        2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) := by
  have hL := target_bound_nonneg μ hJ lam hlam0 hlamL
  exact F.subfamily_stopped_cell_inequality_mean μ G hK T hT (by linarith) lam hlam
    (fun s a _ => hlam0 s a) (fun s a _ => hlamL s a) hA

#print axioms subfamily_thinning_mean_theta
#print axioms subfamily_thinning_mean
#print axioms partial_stop_fiber_unstopped
#print axioms partial_s2_mean_le
#print axioms subfamily_stopped_cell_inequality_mean
#print axioms subfamily_stopped_cell_inequality_explicit
#print axioms subfamily_collision_lower_value_mean
#print axioms subfamily_proposition38_measurable
end MeasurableReadField
end LambertDigits.Probability
