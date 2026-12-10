import LambertDigits.Normality.Divergence.ActiveTail
import LambertDigits.Normality.Divergence.CeilingSource
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APSeriesNormality

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), the actual arithmetic-class average
    is the probability of the event on the explicit residue mixture. -/
theorem averageAPBadProbability_eq_sourceMass {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (E : ℕ → ℕ → Prop) :
    averageAPBadProbability E N Q =
      ∑ ω ∈ (residueMixtureSample N Q hQ hN).s.filter
        (fun ω => E ω.1 ω.2), (residueMixtureSample N Q hQ hN).w ω := by
  let S := residueMixtureSample N Q hQ hN
  have hmass : (∑ ω ∈ S.s.filter (fun ω => E ω.1 ω.2), S.w ω) =
      S.expectation (fun ω => if E ω.1 ω.2 then 1 else 0) := by
    simp only [Sample.expectation, sum_filter]
    apply sum_congr rfl
    intro ω _
    split_ifs <;> simp
  change averageAPBadProbability E N Q =
    ∑ ω ∈ S.s.filter (fun ω => E ω.1 ω.2), S.w ω
  rw [hmass]
  change averageAPBadProbability E N Q =
    ((prefixSample Q hQ).mixture (fun a => apSample N Q a hQ hN)).expectation _
  rw [Sample.mixture_expectation]
  simp only [prefixSample, apSample_expectation, averageAPBadProbability,
    ← mul_sum]
  ring

/-- Paper: lem:tail (Lemma F.5), actual ceiling rows under the same
    arithmetic-progression mixture, with prefix four times the sample size. -/
theorem activeResidueTailMomentBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
      {e : ℕ}, 0 < e → ∀ r H : ℕ, r ≤ N → ∀ β : ℝ, 1 < β →
      let S := residueMixtureSample N Q hQ hN
      (∑ ω ∈ S.s, S.w ω *
        (scaledForwardTail u β (ceilIndex e ω.2) r H) ^ d.tailExponent) ≤
        (C * (e : ℝ) * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2)) *
          ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
            (1 - (β ^ d.tailExponent)⁻¹) +
          fractionalForwardError β d.tailExponent T (2 * N) := by
  obtain ⟨C, T, hC, hT, htail⟩ := activeForwardTailBound d hu
  refine ⟨C, T, hC, hT, ?_⟩
  intro N Q hQ hN e he r H hr β hβ
  let S := residueMixtureSample N Q hQ hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by omega)
  exact htail S.s S.w (fun ω => ceilIndex e ω.2) e (2 * N) r H (N : ℝ) β
    hN1 hβ (by push_cast; rfl) S.w_nonneg S.sum_w.le
    (fun ω _ => residueMixture_weight_le hQ hN ω)
    (fun ω hω => (ceilIndex_le_index he ω.2).trans
      ((residueMixture_mem hQ hN ω).mp hω).2.1.2)
    (fun k => residueMixture_ceil_fiber_card_le hQ hN he k) (by omega)

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.averageAPBadProbability_eq_sourceMass
#print axioms LambertDigits.Normality.Divergence.averageAPBadProbability_eq_sourceMass
#check LambertDigits.Normality.Divergence.activeResidueTailMomentBound
#print axioms LambertDigits.Normality.Divergence.activeResidueTailMomentBound
