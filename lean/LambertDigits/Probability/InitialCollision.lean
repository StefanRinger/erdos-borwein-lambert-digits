import LambertDigits.Probability.InitialF3

/-! Collision and the S-K interface formulation for measurable initial mixtures. -/
noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace LambertDigits.Probability
namespace MeasurableReadField
variable {Ω : Type*} [MeasurableSpace Ω] {J k : ℕ} (F : MeasurableReadField Ω J k)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- For J>0, the nonnegative target bound already follows from the original data. -/
theorem target_bound_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] (hJ : 0 < J) (lam : Ω → Fin J → ℝ) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) : 0 ≤ L := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ
  exact (hlam0 s ⟨0, hJ⟩).trans (hlamL s ⟨0, hJ⟩)

/-- The full F3 formulation without a redundant additional A>0 assumption. -/
theorem proposition38_measurable {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {A L : ℝ} (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    (∫ s, (F.field s).stopError A L (fun _ => lam s) ∂μ) ≤
      F.p2Mean μ - 2 * F.flambdaMean μ lam + F.qlambdaMean μ lam + F.s2Mean μ +
      2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) := by
  have hL := target_bound_nonneg μ hJ lam hlam0 hlamL
  exact F.stopped_cell_inequality_mean μ G hK (by linarith) lam hlam hlam0 hlamL hA

/-- F4 from nonnegativity of the unchanged random stopping error. -/
theorem collision_lower_value_mean {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {A L : ℝ} (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    2 * F.flambdaMean μ lam - F.qlambdaMean μ lam - F.s2Mean μ -
      2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) ≤ F.p2Mean μ := by
  have h := F.proposition38_measurable μ G hK hJ lam hlam hlam0 hlamL hA
  have h0 : 0 ≤ ∫ s, (F.field s).stopError A L (fun _ => lam s) ∂μ :=
    integral_nonneg (fun s => (F.field s).stop_error_nonneg A L (fun _ => lam s))
  linarith

/-- The antipinning majorant for the same measurable initial mixture. -/
def s2StarMean (I mStar : ℕ) (η : ℝ) : ℝ :=
  I * Real.sqrt η + 3 * mStar * F.kMean μ / Real.log (1 / η)

/-- S-K as an additional adapter; the mandatory finite S-K signature remains unchanged. -/
theorem interface_sk_measurable {I c mStar : ℕ} {m : Ω → Fin k → ℕ}
    (G : ∀ s, Geometry (F.field s) I c mStar (fun _ => m s))
    (hK : Integrable (fun s => (F.field s).K ()) μ) (hJ : 0 < J)
    {η : ℝ} (hη : 0 < η) (hηsmall : η ≤ Real.exp (-6))
    (hq : ∀ s, (F.field s).smallReference η)
    {A L : ℝ} (lam : Ω → Fin J → ℝ)
    (hlam : ∀ a, Measurable (fun s => lam s a))
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    2 * F.flambdaMean μ lam - F.qlambdaMean μ lam - F.s2StarMean μ I mStar η -
      2 * ((c : ℝ) * F.kMean μ + 2 * Real.sqrt ((c : ℝ) * A * I * F.kMean μ)) ≤ F.p2Mean μ := by
  have h := F.collision_lower_value_mean μ G hK hJ lam hlam hlam0 hlamL hA
  have hs := F.antipinning_mean μ G hK hη hηsmall hq
  change F.s2Mean μ ≤ F.s2StarMean μ I mStar η at hs
  linarith

#print axioms proposition38_measurable
#print axioms collision_lower_value_mean
#print axioms interface_sk_measurable
end MeasurableReadField
end LambertDigits.Probability
