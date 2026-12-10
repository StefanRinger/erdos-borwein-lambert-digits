import LambertDigits.Pisot.Transfer.AdditiveFrameworkData

/-!
# Assembly of the actual additive frame fields

Only the three concrete geometric and probabilistic interfaces are supplied:
reconstruction, the word-atom bound, and the expected gain. All arithmetic,
measurable, and scalar fields have been proved for the same previously
defined frame instance.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem additive_framework_assembly {β : ℝ} (hβ : IsPisot β) {f : ℕ → ℤ}
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    let F := additiveFramework hβ f C hC c hbound J hJ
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
    alphabetNames := additive_framework_alphabet_names hβ f C hC c hbound J hJ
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
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale] using active_d_tendsto hdiv
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale] using active_ell_tendsto hdiv
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale] using active_ell_div_y_tendsto hdiv
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale, FrameworkScale.N, activeN] using
      active_modulus_plus_d_div_n_tendsto hdiv
  · simpa only [hfilter, additiveFramework] using active_sieve_error_tendsto hdiv
  · have hh := (active_gain_rate_tendsto hβ.1 hC hbound hdiv).const_sub 1
    simpa only [hfilter, additiveFramework, sub_self] using hh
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
    exact Eventually.of_forall (fun Y s ω => active_w_nat_mem f C c Y s ω)
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale, FrameworkScale.M,
      FrameworkScale.meanRemainderEntropy, activeMeanRemainderEntropy] using
      active_mean_remainder_entropy_tendsto (by linarith : 0 ≤ C) hc hbound hdiv
  · rw [hfilter]
    exact Eventually.of_forall (fun Y => additive_framework_model_alphabet hβ f C hC c hbound J hJ Y)
  · simpa only [hfilter] using hrek
  · simpa only [hfilter, additiveFramework, additiveFrameworkScale] using
      eventually_active_gain_nat_nonneg (c := c) hC hbound hdiv
  · simpa only [hfilter] using hatom
  · simpa only [hfilter] using hgewinn
  · intro m
    exact measurable_cubeFrameSymbols (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ
      (powerPoint β (betaSeries β (LambertDigits.Averages.stronglyAdditiveCompanion f))) m
  · rw [hfilter]
    exact Eventually.of_forall (fun Y s w z d k =>
      active_model_name_measurable hβ f C c J hJ Y s w z d k)

#print axioms additive_framework_assembly

end LambertDigits.Pisot.Transfer
