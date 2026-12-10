/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedCharacteristic

/-! The Fourier floor left by the moving lower cutoff has the same
integrated order as the decaying term. No logarithmic loss remains. -/

namespace LambertDigits.Correlation.Construction

open MeasureTheory Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:anticoncentration (Lemma E.7), finite-law smoothing with a reciprocal-scale floor. -/
theorem finiteLawUnitSmallBallWithFloor {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ.average (fun x => Real.cos (t * Z x)) ≤
        C * ((1 + L * t) ^ (-6 / 5 : ℝ) + 1 / L)) :
    μ.probability (fun x => |Z x| ≤ 1) ≤ 24 * C / L := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + L * t := by
    have ht0 := ht.1
    positivity
  have hpow : IntervalIntegrable (fun t : ℝ => (1 + L * t) ^ (-6 / 5 : ℝ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := by norm_num)
    intro t ht
    have hpt := hp t ht
    have hc : ContinuousAt (fun t : ℝ => 1 + L * t) t := by fun_prop
    exact (hc.rpow_const (Or.inl hpt.ne')).continuousWithinAt
  have hg : IntervalIntegrable
      (fun t : ℝ => C * ((1 + L * t) ^ (-6 / 5 : ℝ) + 1 / L)) volume 0 1 :=
    (hpow.add intervalIntegrable_const).const_mul C
  have hf : IntervalIntegrable
      (fun t : ℝ => (1 - t) * μ.average (fun x => Real.cos (t * Z x))) volume 0 1 := by
    unfold FiniteLaw.average
    exact (by fun_prop : Continuous
      (fun t : ℝ => (1 - t) * ∑ x, μ.weight x * Real.cos (t * Z x))).intervalIntegrable _ _
  have hm : (∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x))) ≤
      C * (6 / L) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, C * ((1 + L * t) ^ (-6 / 5 : ℝ) + 1 / L) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hf hg
        intro t ht
        have hh := mul_le_mul_of_nonneg_left (hchar t ht) (sub_nonneg.mpr ht.2)
        have hn : 0 ≤ C * ((1 + L * t) ^ (-6 / 5 : ℝ) + 1 / L) := by
          exact mul_nonneg hC (add_nonneg (Real.rpow_nonneg (hp t ht).le _) (by positivity))
        nlinarith [mul_nonneg ht.1 hn]
      _ = C * ((∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) + 1 / L) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hpow intervalIntegrable_const]
        simp
      _ ≤ C * (5 / L + 1 / L) :=
        mul_le_mul_of_nonneg_left (add_le_add (padding_power_integral L hL) le_rfl) hC
      _ = _ := by ring
  apply (μ.unit_small_ball_le Z).trans
  calc
    _ ≤ 4 * (C * (6 / L)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring

/-- Paper: as:anticoncentration (Lemma E.7), sharp small-ball probability for the literal truncated law. -/
theorem truncatedPaddingSmallBall :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, Real.exp 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (paddingDifferenceLaw (truncatedPaddingSupply L)
        (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).probability
          (fun x => |paddingDifferenceValue (truncatedPaddingSupply L) x| ≤ 1) ≤ C / L := by
  obtain ⟨C, hC, hdecay⟩ := truncatedPaddingCharacteristicDecay
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp eventually_truncatedFourierFloor
  refine ⟨24 * C, by positivity, max (Real.exp 1) L₁, le_max_left _ _, fun L hL => ?_⟩
  have hexp : Real.exp 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := (Real.exp_pos 1).trans_le hexp
  have hfloor := hL₁ L ((le_max_right _ _).trans hL)
  apply finiteLawUnitSmallBallWithFloor _ _ L C hLp hC.le
  intro t ht
  rw [paddingDifference_cosine]
  have ht2 : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hh := hdecay L t hexp ht2
  rw [abs_of_nonneg ht.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfloor) hC.le)

#print axioms finiteLawUnitSmallBallWithFloor
#print axioms truncatedPaddingSmallBall

end LambertDigits.Correlation.Construction
