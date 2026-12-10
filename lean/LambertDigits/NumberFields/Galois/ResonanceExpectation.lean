import LambertDigits.Poisson.Hits.MomentsTauWeights

/-! # Integration of a weighted landing loss -/
noncomputable section
open LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois

/-- A pointwise weighted loss integrates under the original probability
law; no conditioning on successful or admissible sources is used. -/
theorem mean_weighted_loss {A : Type} (p : DiscreteDistribution A)
    (W T : A → ℝ) (C I L : ℝ)
    (hW : Summable (fun a => p.mass a * W a))
    (hT : Summable (fun a => p.mass a * T a))
    (hpoint : ∀ a, 0 ≤ C - W a ∧ C - W a ≤ L * (I - T a)) :
    0 ≤ C - p.mean W ∧ C - p.mean W ≤ L * (I - p.mean T) := by
  have hC := p.sum.summable.mul_right C
  have hI := p.sum.summable.mul_right I
  have hD : Summable (fun a => p.mass a * (C - W a)) := by
    simpa only [mul_sub] using hC.sub hW
  have hE : Summable (fun a => p.mass a * (L * (I - T a))) := by
    simpa only [mul_sub, mul_left_comm] using (hI.sub hT).mul_left L
  have hd : p.mean (fun a => C - W a) = C - p.mean W := by
    unfold DiscreteDistribution.mean
    simp only [mul_sub]
    rw [hC.tsum_sub hW]
    rw [← DiscreteDistribution.mean, p.mean_const]
  have he : p.mean (fun a => L * (I - T a)) = L * (I - p.mean T) := by
    unfold DiscreteDistribution.mean
    calc
      _ = L * ∑' a, p.mass a * (I - T a) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro a
        ring
      _ = _ := by
        simp only [mul_sub]
        rw [hI.tsum_sub hT]
        rw [← DiscreteDistribution.mean, p.mean_const]
        ring
  constructor
  · rw [← hd]
    exact tsum_nonneg (fun a => mul_nonneg (p.nonneg a) (hpoint a).1)
  · rw [← hd, ← he]
    exact p.mean_le_mean _ _ hD hE (fun a => (hpoint a).2)

#print axioms mean_weighted_loss
end LambertDigits.NumberFields.Galois
