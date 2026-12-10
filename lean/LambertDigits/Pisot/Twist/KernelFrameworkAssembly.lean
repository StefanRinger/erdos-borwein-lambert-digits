import LambertDigits.Pisot.Twist.KernelFrameworkData

/-!
# Assembly of the actual twist framework fields

Only the three concrete geometric-probabilistic connections are supplied:
reconstruction, the word atom bound, and the expected gain. All arithmetic,
measurable, and scalar fields are established on the same previously
defined framework instance.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

theorem twist_framework_assembly {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀) {f : ℕ → ℤ}
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    let F := twistFramework hβ χ k₀ hk f C hC c hbound J hJ
    ∀ (hrek : Tendsto (fun Y => (F.scale Y).reconstructionCost
        (cubeThetaMeasure (pisotDegree β) J) F.a /
        ((F.scale Y).M * (F.scale Y).ell : ℝ)) atTop (𝓝 0))
      (hatom : ∀ᶠ Y : ℝ in atTop, ∀ θ s w z e,
        (∑' ω, if (F.scale Y).modelName θ s w ((F.scale Y).zStar s ω) = z ∧
            (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
          then (F.scale Y).p s ω else 0) ≤
        (∑' ω, if (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
          then (F.scale Y).p s ω else 0) * (2 : ℝ) ^ (-(F.scale Y).gain s w e))
      (hgewinn : ∀ᶠ Y : ℝ in atTop,
        (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
          (F.scale Y).middleGain),
      F.MeasurableAssumptions (cubeThetaMeasure (pisotDegree β) J) Set.univ := by
  dsimp only
  intro hrek hatom hgewinn
  have hfilter : FrameworkData.scalesFilter (Set.univ : Set ℝ) = atTop := by
    simp only [FrameworkData.scalesFilter, Filter.principal_univ, inf_top_eq]
  have hquelle := eventually_active_source_fields hc hbound hdiv
  refine {
    unbounded := ?_
    h_pos := ?_
    alphabetNames := twist_framework_alphabet_names hβ χ k₀ hk f C hC c hbound J hJ
    alphabet_card := (active_alphabet_k_spec hβ J hJ).2.1
    alphabet_rate := (active_alphabet_k_spec hβ J hJ).2.2
    D_tendsto := ?_
    ell_tendsto := ?_
    ellSmall := ?_
    modulusSmall := ?_
    errorZero := ?_
    gainErrorZero := ?_
    laws := ?_
    sourceUniform := ?_
    modelFinite := ?_
    coupling := ?_
    remainderFinite := ?_
    remainderSmall := ?_
    modelAlphabet := ?_
    reconstruct := ?_
    gain_nonneg := ?_
    atomBound := ?_
    gain := ?_
    symbolsMeasurable := ?_
    modelCoordinatesMeasurable := ?_
  }
  · rw [hfilter]
    infer_instance
  · exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) hβ.1
  · simpa only [hfilter, twistFramework, twistFrameworkScale] using active_d_tendsto hdiv
  · simpa only [hfilter, twistFramework, twistFrameworkScale] using active_ell_tendsto hdiv
  · simpa only [hfilter, twistFramework, twistFrameworkScale] using active_ell_div_y_tendsto hdiv
  · simpa only [hfilter, twistFramework, twistFrameworkScale, FrameworkScale.N, activeN] using
      active_modulus_plus_d_div_n_tendsto hdiv
  · simpa only [hfilter, twistFramework] using active_sieve_error_tendsto hdiv
  · have hh := (active_gain_rate_tendsto hβ.1 hC hbound hdiv).const_sub 1
    simpa only [hfilter, twistFramework, sub_self] using hh
  · rw [hfilter]
    exact Eventually.of_forall (fun Y s =>
      ⟨active_mass_nat_nonneg f C c hbound Y s, active_mass_nat_has_sum f C c hbound Y s⟩)
  · rw [hfilter]
    filter_upwards [hquelle] with Y hY s n
    exact congrFun (hY s).2.2.1 n
  · rw [hfilter]
    filter_upwards [hquelle] with Y hY s
    exact (hY s).2.2.2.1
  · rw [hfilter]
    filter_upwards [hquelle] with Y hY s
    exact (hY s).2.2.2.2
  · rw [hfilter]
    exact Eventually.of_forall (fun Y s ω => twistWNat_mem k₀ hk f C c Y s ω)
  · simpa only [hfilter, twistFramework, twistFrameworkScale, FrameworkScale.M,
      FrameworkScale.meanRemainderEntropy, twistMeanRemainderEntropy] using
      twist_mean_remainder_entropy_tendsto k₀ hk (by linarith : 0 ≤ C) hc hbound hdiv
  · rw [hfilter]
    exact Eventually.of_forall (fun Y => twist_framework_model_alphabet hβ χ k₀ hk f C hC c hbound J hJ Y)
  · simpa only [hfilter] using hrek
  · simpa only [hfilter, twistFramework, twistFrameworkScale] using
      eventually_active_gain_nat_nonneg (c := c) hC hbound hdiv
  · simpa only [hfilter] using hatom
  · simpa only [hfilter] using hgewinn
  · intro m
    exact measurable_cubeFrameSymbols (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ
      (powerPoint β (betaSeries β (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n))) m
  · rw [hfilter]
    exact Eventually.of_forall (fun Y s w z d k =>
      twist_model_name_measurable hβ χ k₀ hk f C c J hJ Y s w z d k)

#print axioms twist_framework_assembly

end LambertDigits.Pisot.Twist
