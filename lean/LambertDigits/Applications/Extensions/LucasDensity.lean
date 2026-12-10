

import LambertDigits.Applications.Extensions.LucasNonnormal

/-! # Natural-density convergence of the literal two-coordinate Lucas orbit -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

/-- The exceptional fraction of natural indices, with the actual torus metric. -/
def lucasPairBadFrequency (k : ℤ) (ε : ℝ) (N : ℕ) : ℝ :=
  (((range N).filter (fun m => ε ≤ dist
    (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) 2 m) 0)).card : ℝ) / N

/-- Markov's inequality transfers the proved Cesaro mean bound to natural
density convergence, for every positive neighbourhood threshold. -/
theorem lucasPlus_pair_converges_in_density {k : ℤ} (hk : 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (lucasPairBadFrequency k ε) atTop (𝓝 0) := by
  classical
  have hmean := (lucasPlus_pair_mean_zero hk).const_mul ε⁻¹
  simp only [mul_zero] at hmean
  apply squeeze_zero
    (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N => ?_) hmean
  simp only [lucasPairBadFrequency, LambertDigits.Pisot.Geometry.torusMeanDistance]
  rw [Finset.natCast_card_filter]
  calc
    _ ≤ (∑ m ∈ range N, ε⁻¹ * dist
        (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
          (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) 2 m) 0) / N := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      apply sum_le_sum
      intro m hm
      split_ifs with hdist
      · have hh := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hε.le)
        simpa only [inv_mul_cancel₀ (ne_of_gt hε)] using hh
      · exact mul_nonneg (inv_nonneg.mpr hε.le) dist_nonneg
    _ = _ := by rw [← mul_sum]; ring

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.lucasPlus_pair_converges_in_density
