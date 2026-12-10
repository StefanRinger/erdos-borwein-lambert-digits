import LambertDigits.Foundations.Canonical.Foundations_Entropy.CountableSamplesContinuity
import LambertDigits.Foundations.Canonical.Foundations_Entropy.DilationSelection
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.SequencesNames
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy
import LambertDigits.Foundations.Entropy.FrameworkLimit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkClass
import LambertDigits.Foundations.Entropy.FrameworkParameter
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ResidueClassesPositions

/-!
# The general itinerary argument

The original framework data and hypotheses are retained.
-/

open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.FrameworkData

/-!
# From the reference gain to the actual joint names

The remainder is kept together with the model under exactly their given
joint distribution. Averaging over residue classes and over the parameter
space occurs only after the argument for each class. In particular,
no product coupling of the model and remainder is introduced anywhere.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: prop:frame (Proposition F.11).
Averaging (frame:class), coupling, and entropy concavity.
The statement is quantitative at a single scale. -/
theorem mixtureEntropyLower {Θ : Type*} (S : FrameworkScale Θ)
    (θ : Θ) (C : Finset (Fin S.ell → ℕ)) (K : ℕ) (hC : C.card ≤ K)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hW : ∀ s ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ s w z d, S.modelName θ s w z d ∈ C)
    (hg : ∀ s w e, 0 ≤ S.gain s w e)
    (hatom : ∀ s w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
        S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
        (2 : ℝ) ^ (-S.gain s w e))
    {δ : ℝ} (hkopplung : ∀ s,
      (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤ δ) :
    S.middleGain - S.meanRemainderEntropy -
      (1 + δ * (S.M : ℝ) * logb 2 K) ≤
      discreteEntropyBit S.mixedMass (S.reconstructedNames θ) := by
  have hQ : 0 < frameworkModulus S.D := framework_modulus_pos S.D
  have hQr : (0 : ℝ) < frameworkModulus S.D := by exact_mod_cast hQ
  have hklassen := sum_le_sum (s := (univ : Finset (Fin (frameworkModulus S.D))))
    (fun s _ => framework_class_entropy S θ s C K hC
      (hp s) (hs s) (hW s) (hA s) (hg s) (hatom s) (hkopplung s))
  have hgeteilt := div_le_div_of_nonneg_right hklassen hQr.le
  have hlinks :
      (∑ s : Fin (frameworkModulus S.D),
        ((∑' ω, S.p s ω * S.gain s (S.W s ω)
          (S.eta s (S.W s ω) (S.zStar s ω))) -
          discreteEntropyBit (S.p s) (S.W s) -
          (1 + δ * (S.M : ℝ) * logb 2 K))) / (frameworkModulus S.D : ℝ) =
        S.middleGain - S.meanRemainderEntropy -
          (1 + δ * (S.M : ℝ) * logb 2 K) := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, FrameworkScale.middleGain, FrameworkScale.meanRemainderEntropy]
    field_simp [hQr.ne'] <;> ring
  rw [hlinks] at hgeteilt
  have hmisch := discrete_entropy_bit_mixture hQ S.p hp hs
    (S.reconstructedNames θ) (jointNamesAlphabet S C)
    (fun x => Fintype.mem_piFinset.mpr (fun d => hA x.1 _ _ d))
  exact hgeteilt.trans hmisch

/-- Paper: prop:frame (Proposition F.11).
Reconstruction and integration over the full parameter space.
This is the same proof step for torus itineraries as well. -/
theorem integratedGainLower {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (S : FrameworkScale Θ)
    (a : Θ → ℕ → ℕ) (C : Θ → Finset (Fin S.ell → ℕ))
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hA : ∀ θ s w z d, S.modelName θ s w z d ∈ C θ)
    (htrue : ∀ θ m, name (a θ) S.ell m ∈ C θ)
    {g : ℝ}
    (hgain : ∀ θ, g ≤ discreteEntropyBit S.mixedMass (S.reconstructedNames θ))
    (hI : Integrable (fun θ => discreteEntropyBit S.mixedMass (S.trueNames a θ)) μ)
    (hR : Integrable (fun θ => conditionalEntropyBit S.mixedMass
      (S.reconstructedNames θ) (S.trueNames a θ)) μ) :
    g - S.reconstructionCost μ a ≤
      ∫ θ, discreteEntropyBit S.mixedMass (S.trueNames a θ) ∂μ := by
  have hQ := framework_modulus_pos S.D
  have hmp : ∀ x, 0 ≤ S.mixedMass x := uniform_mixed_mass_nonneg S.p hp
  have hms : HasSum S.mixedMass 1 := uniform_mixed_mass_has_sum hQ S.p hp hs
  have hpoint (θ : Θ) : g ≤
      discreteEntropyBit S.mixedMass (S.trueNames a θ) +
        conditionalEntropyBit S.mixedMass (S.reconstructedNames θ) (S.trueNames a θ) := by
    apply (hgain θ).trans
    exact discrete_entropy_bit_recovery hmp hms
      (S.reconstructedNames θ) (S.trueNames a θ)
      (jointNamesAlphabet S (C θ)) (jointNamesAlphabet S (C θ))
      (fun x => Fintype.mem_piFinset.mpr (fun d => hA θ x.1 _ _ d))
      (fun x => Fintype.mem_piFinset.mpr (fun d => htrue θ (S.start x.1 x.2 d)))
  have hint := integral_mono (integrable_const g) (hI.add hR) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_const, integral_add hI hR] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  unfold FrameworkScale.reconstructionCost
  linarith

end LambertDigits.Profiles.Adaptive.PositiveFramework
end

/-! # Integrated alphabet, scale and short-word comparisons -/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: prop:frame (Proposition F.11). -/
theorem empiricalEntropyBounds (a : ℕ → ℕ) (r : ℕ)
    (C : Finset (Fin r → ℕ)) (hn : ∀ m, name a r m ∈ C)
    {K : ℕ} (hK : C.card ≤ K) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ empiricalNamesEntropy a r Y ∧
      empiricalNamesEntropy a r Y ≤ logb 2 K := by
  rw [empirical_names_entropy_eq_dyadic_sample a r Y hY]
  refine ⟨(LambertDigits.Averages.dyadicSample Y hY).H_nonneg _, ?_⟩
  have h := (LambertDigits.Averages.dyadicSample Y hY).H_le_logb_card (name a r) C
    (fun m _ => hn m)
  apply h.trans
  unfold logb
  have hc : (0 : ℝ) < C.card := by exact_mod_cast card_pos.mpr ⟨name a r 0, hn 0⟩
  exact div_le_div_of_nonneg_right
    (log_le_log hc (by exact_mod_cast hK)) (log_pos one_lt_two).le

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

/-- Paper: prop:frame (Proposition F.11). -/
theorem entropyBounds (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ F.H μ r Y ∧ F.H μ r Y ≤ logb 2 (F.K r) := by
  have hp (θ : Θ) := empiricalEntropyBounds (F.a θ) r (F.alphabet r θ)
    (hF.alphabetNames r θ) (hF.alphabet_card r θ) hY
  refine ⟨integral_nonneg (fun θ => (hp θ).1), ?_⟩
  have hi := integral_mono (hF.names_measurable r Y)
    (integrable_const (logb 2 (F.K r))) (fun θ => (hp θ).2)
  simpa only [H, integral_const, probReal_univ, one_smul] using hi

/-- Paper: prop:frame (Proposition F.11).
The integrated scale comparison has the same uniform alphabet cost. -/
theorem nearbyScaleEntropy (r : ℕ) {θ Y V : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hY : 4 / θ ≤ Y)
    (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y) :
    F.H μ r V ≤ F.H μ r Y + (1 + 14 * θ * logb 2 (F.K r)) := by
  let c : ℝ := 1 + 14 * θ * logb 2 (F.K r)
  have hp (t : Θ) : empiricalNamesEntropy (F.a t) r V ≤
      empiricalNamesEntropy (F.a t) r Y + c := by
    have hh := empirical_entropy_near_scale (F.a t) r (F.alphabet r t)
      (hF.alphabetNames r t) (hF.alphabet_card r t) hθ hθ1 hY hYV hV
    have hh' := (abs_le.mp hh).1
    dsimp only [c]
    linarith
  have hi := integral_mono (hF.names_measurable r V)
    ((hF.names_measurable r Y).add (integrable_const c)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hF.names_measurable r Y) (integrable_const c), integral_const] at hi
  simpa only [H, probReal_univ, one_smul, c] using hi

/-- Paper: prop:frame (Proposition F.11). -/
def shortWordError (r : ℕ) (Y : ℝ) : ℝ :=
  (binEntropy (8 * ((F.scale Y).ell : ℝ) / Y) / log 2 +
    (8 * ((F.scale Y).ell : ℝ) / Y) * logb 2 (F.K r)) / (r : ℝ) +
    (r : ℝ) * logb 2 (F.K 1) / ((F.scale Y).ell : ℝ)

/-- Paper: prop:frame (Proposition F.11). -/
theorem shortWordErrorTendsto (r : ℕ) :
    Tendsto (shortWordError (F := F) r) (scalesFilter 𝒴) (𝓝 0) := by
  have he : Tendsto (fun Y => 8 * ((F.scale Y).ell : ℝ) / Y)
      (scalesFilter 𝒴) (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hF.ellSmall.const_mul 8
  have hb : Tendsto (fun Y => binEntropy (8 * ((F.scale Y).ell : ℝ) / Y))
      (scalesFilter 𝒴) (𝓝 0) := by
    simpa only [binEntropy_zero, Function.comp_def] using
      (binEntropy_continuous.tendsto 0).comp he
  have hshort := ((hb.div_const (log 2)).add (he.mul_const (logb 2 (F.K r)))).div_const (r : ℝ)
  have hrest := (inverse_length_tendsto hF).const_mul ((r : ℝ) * logb 2 (F.K 1))
  unfold shortWordError
  simpa only [shortWordError, zero_div, zero_mul, add_zero, mul_zero, mul_one_div]
    using hshort.add hrest

/-- Paper: prop:frame (Proposition F.11).
The integrated long-word entropy is controlled by fixed short words
with an explicitly vanishing error. -/
theorem longToShortEntropy (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ Y in scalesFilter 𝒴,
      F.H μ (F.scale Y).ell Y / ((F.scale Y).ell : ℝ) ≤
        F.H μ r Y / (r : ℝ) + shortWordError (F := F) r Y := by
  have he : Tendsto (fun Y => 8 * ((F.scale Y).ell : ℝ) / Y)
      (scalesFilter 𝒴) (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hF.ellSmall.const_mul 8
  filter_upwards [(eventual_positive_dimensions hF),
    (framework_scales_tendsto 𝒴).eventually_ge_atTop 2,
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with Y hdim hY hsmall
  let ell := (F.scale Y).ell
  let err : ℝ := (binEntropy (8 * (ell : ℝ) / Y) / log 2 +
    (8 * (ell : ℝ) / Y) * logb 2 (F.K r)) / (r : ℝ) +
    (r : ℝ) * logb 2 (F.K 1) / (ell : ℝ)
  have hp (θ : Θ) : empiricalNamesEntropy (F.a θ) ell Y / (ell : ℝ) ≤
      empiricalNamesEntropy (F.a θ) r Y / (r : ℝ) + err := by
    have hh := sequences_entropy_dyadic (F.a θ) hr hdim.1
      (F.alphabet 1 θ) (hF.alphabetNames 1 θ) (hF.alphabet_card 1 θ)
      (F.alphabet r θ) (hF.alphabetNames r θ) (hF.alphabet_card r θ) hY hsmall.le
    dsimp only [err, ell]
    linarith
  have hi := integral_mono ((hF.names_measurable ell Y).div_const (ell : ℝ))
    (((hF.names_measurable r Y).div_const (r : ℝ)).add (integrable_const err)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add ((hF.names_measurable r Y).div_const (r : ℝ)) (integrable_const err),
    integral_div, integral_div, integral_const] at hi
  simpa only [H, probReal_univ, one_smul, shortWordError, err, ell] using hi

end LambertDigits.Profiles.Adaptive.PositiveFramework
end

/-!
# From joint names to the actual dilated word laws

The event comparison is performed before entropy continuity is used.
Its cost therefore depends only logarithmically on the alphabet size.
The constant twelve collects the explicit boundary errors.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: prop:frame (Proposition F.11). -/
def positionError {Θ : Type*} (S : FrameworkScale Θ) (Y : ℝ) : ℝ :=
  12 * ((frameworkModulus S.D : ℝ) + S.D) / S.N Y

/-- Paper: prop:frame (Proposition F.11). -/
theorem rowEntropyUpper {Θ : Type*} (S : FrameworkScale Θ)
    (a : ℕ → ℕ) (C : Finset (Fin S.ell → ℕ))
    (hnamen : ∀ m, name a S.ell m ∈ C) {K : ℕ} (hC : C.card ≤ K)
    {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (d : ↥(dilations S.D)) :
    discreteEntropyBit S.mixedMass (fun x => name a S.ell (S.start x.1 x.2 d)) ≤
      empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ)) +
        (1 + positionError S Y * logb 2 K) := by
  have hV : 1 ≤ S.N Y / (d.val : ℝ) :=
    (by linarith : 1 ≤ Y).trans (split_framework_scale_ge S (by linarith) d)
  let T := LambertDigits.Averages.dyadicSample (S.N Y / (d.val : ℝ)) hV
  have he := discrete_entropy_bit_coarse_alphabet
    (uniform_mixed_mass_nonneg S.p hp) (samples_mass_nonneg T)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs) (samples_mass_has_sum T)
    (fun x => name a S.ell (S.start x.1 x.2 d)) (name a S.ell) C
    (fun x => hnamen _) hnamen hC (ε := positionError S Y) ?_
  · rw [discrete_entropy_bit_sample,
      ← empirical_names_entropy_eq_dyadic_sample a S.ell (S.N Y / (d.val : ℝ)) hV] at he
    have hupper := (abs_le.mp he).2
    change discreteEntropyBit (uniformMixedMass S.p)
      (fun x => name a S.ell (S.start x.1 x.2 d)) ≤ _
    linarith
  · intro F
    rw [image_mass_sample]
    have ht := framework_positions_comparison S hp hs hN hY hquelle d
      (fun n => F (name a S.ell n)) true
    apply ht.trans
    have hQr : (1 : ℝ) ≤ frameworkModulus S.D := by exact_mod_cast framework_modulus_pos S.D
    have hdD : (d.val : ℝ) ≤ S.D := by exact_mod_cast dilatation_le d.property
    have hNp : 0 ≤ S.N Y := by linarith
    unfold positionError
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hNp
    have hD0 : (0 : ℝ) ≤ S.D := Nat.cast_nonneg _
    linarith

/-- Paper: prop:frame (Proposition F.11).
Subadditivity followed by the actual-law position comparison. -/
theorem jointEntropyUpper {Θ : Type*}
    (S : FrameworkScale Θ) (a : Θ → ℕ → ℕ) (θ : Θ)
    (C : Finset (Fin S.ell → ℕ)) (hnamen : ∀ m, name (a θ) S.ell m ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n) :
    discreteEntropyBit S.mixedMass (S.trueNames a θ) ≤
      (∑ d : ↥(dilations S.D),
        empiricalNamesEntropy (a θ) S.ell (S.N Y / (d.val : ℝ))) +
        (S.M : ℝ) * (1 + positionError S Y * logb 2 K) := by
  have hsub := discrete_entropy_bit_pi_le_sum
    (uniform_mixed_mass_nonneg S.p hp)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (S.trueNames a θ) (fun _ => C) (fun x d => hnamen _)
  have hrows := sum_le_sum (s := (univ : Finset ↥(dilations S.D)))
    (fun d _ => rowEntropyUpper S (a θ) C hnamen hC hY hp hs hN hquelle d)
  have hmasse : S.mixedMass = uniformMixedMass S.p := by
    funext x
    rfl
  rw [hmasse] at hrows
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hrows
  apply hsub.trans
  simpa only [FrameworkScale.M, FrameworkScale.mixedMass, uniformMixedMass,
    FrameworkScale.trueNames, mul_add, mul_one] using hrows

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

/-- Paper: prop:frame (Proposition F.11). -/
theorem positionErrorTendsto :
    Tendsto (fun Y => positionError (F.scale Y) Y) (scalesFilter 𝒴) (𝓝 0) := by
  simpa only [positionError, mul_zero, mul_div_assoc] using hF.modulusSmall.const_mul 12

/-- Paper: prop:frame (Proposition F.11). -/
theorem largeSourceEventually :
    ∀ᶠ Y in scalesFilter 𝒴,
      2 ≤ Y ∧ 2 * (frameworkModulus (F.scale Y).D : ℝ) ≤ (F.scale Y).N Y := by
  filter_upwards [(framework_scales_tendsto 𝒴).eventually_ge_atTop 2,
    (eventual_positive_dimensions hF),
    hF.modulusSmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with Y hY hdim hsmall
  refine ⟨hY, ?_⟩
  have hh : (frameworkModulus (F.scale Y).D : ℝ) + (F.scale Y).D <
      (1 / 2 : ℝ) * (F.scale Y).N Y := (div_lt_iff₀ hdim.2.2).mp hsmall
  have hD0 : (0 : ℝ) ≤ (F.scale Y).D := Nat.cast_nonneg _
  linarith

/-- Paper: prop:frame (Proposition F.11). -/
theorem integratedJointEntropyUpper :
    ∀ᶠ Y in scalesFilter 𝒴,
      (∫ θ, discreteEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).trueNames F.a θ) ∂μ) ≤
      (∑ d : ↥(dilations (F.scale Y).D),
        F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ))) +
        ((F.scale Y).M : ℝ) *
          (1 + positionError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell)) := by
  filter_upwards [hF.laws, hF.sourceUniform, (largeSourceEventually hF), hF.trueMeasurable]
    with Y hg hquelle hprobe htrue
  let S := F.scale Y
  let c : ℝ := (S.M : ℝ) * (1 + positionError S Y * logb 2 (F.K S.ell))
  have hsumI : Integrable (fun θ => ∑ d : ↥(dilations S.D),
      empiricalNamesEntropy (F.a θ) S.ell (S.N Y / (d.val : ℝ))) μ :=
    integrable_finsetSum univ (fun d _ => hF.names_measurable S.ell (S.N Y / (d.val : ℝ)))
  have hp (θ : Θ) := jointEntropyUpper S F.a θ
    (F.alphabet S.ell θ) (hF.alphabetNames S.ell θ) (hF.alphabet_card S.ell θ)
    hprobe.1 (fun s => (hg s).1) (fun s => (hg s).2) hprobe.2 hquelle
  have hi := integral_mono htrue (hsumI.add (integrable_const c)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add hsumI (integrable_const c),
    integral_finsetSum univ (fun d _ => hF.names_measurable S.ell (S.N Y / (d.val : ℝ))),
    integral_const] at hi
  simpa only [H, probReal_univ, one_smul, c, S] using hi

end LambertDigits.Profiles.Adaptive.PositiveFramework
end

/-! # The mean long-block entropy gain in Proposition
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

variable {Θ : Type*} [MeasurableSpace Θ] (F : FrameworkData Θ) (μ : Measure Θ)

/-- Paper: prop:frame (Proposition F.11). -/
def capacityRate (Y : ℝ) : ℝ :=
  logb 2 (F.K (F.scale Y).ell) / ((F.scale Y).ell : ℝ)

/-- Paper: prop:frame (Proposition F.11). -/
def dilationRate (Y : ℝ) : ℝ :=
  (∑ d : ↥(dilations (F.scale Y).D),
    F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ))) /
      ((F.scale Y).M * (F.scale Y).ell : ℝ)

/-- Paper: prop:frame (Proposition F.11). -/
def lowerDilationRate (Y : ℝ) : ℝ :=
  (1 - F.gainError Y) * F.h -
    (F.scale Y).meanRemainderEntropy / ((F.scale Y).M * (F.scale Y).ell : ℝ) -
    (1 / ((F.scale Y).M * (F.scale Y).ell : ℝ) + F.error Y * (capacityRate F) Y) -
    (F.scale Y).reconstructionCost μ F.a / ((F.scale Y).M * (F.scale Y).ell : ℝ) -
    (1 / ((F.scale Y).ell : ℝ) + positionError (F.scale Y) Y * (capacityRate F) Y)

/-- Paper: prop:frame (Proposition F.11). -/
def meanDeficit (Y : ℝ) : ℝ := (capacityRate F) Y - (dilationRate F) μ Y

variable {F μ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ} (hF : F.Assumptions μ 𝒴)

include hF

/-- Paper: prop:frame (Proposition F.11). -/
theorem integratedReferenceGain :
    ∀ᶠ Y in scalesFilter 𝒴,
      (F.scale Y).middleGain - (F.scale Y).meanRemainderEntropy -
        (1 + F.error Y * ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell)) -
        (F.scale Y).reconstructionCost μ F.a ≤
      ∫ θ, discreteEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).trueNames F.a θ) ∂μ := by
  filter_upwards [hF.laws, hF.remainderFinite, hF.modelAlphabet,
    hF.gain_nonneg, hF.atomBound, hF.coupling,
    hF.trueMeasurable, hF.costMeasurable]
    with Y hg hW hA hgain hatom hcouple htrue hcost
  apply integratedGainLower μ (F.scale Y) F.a (F.alphabet (F.scale Y).ell)
    (fun s => (hg s).1) (fun s => (hg s).2) hA
    (fun θ => hF.alphabetNames (F.scale Y).ell θ)
    _ htrue hcost
  intro θ
  exact mixtureEntropyLower (F.scale Y) θ (F.alphabet (F.scale Y).ell θ)
    (F.K (F.scale Y).ell) (hF.alphabet_card (F.scale Y).ell θ)
    (fun s => (hg s).1) (fun s => (hg s).2) hW (hA θ) hgain (hatom θ) hcouple

/-- Paper: prop:frame (Proposition F.11). -/
theorem dilationRateLower :
    ∀ᶠ Y in scalesFilter 𝒴, (lowerDilationRate F) μ Y ≤ (dilationRate F) μ Y := by
  filter_upwards [(integratedReferenceGain hF),
    (integratedJointEntropyUpper hF),
    hF.gain, (eventual_positive_dimensions hF)] with Y hgain hposition hbase hdim
  have hM : (0 : ℝ) < (F.scale Y).M := by exact_mod_cast hdim.2.1
  have hell : (0 : ℝ) < (F.scale Y).ell := by exact_mod_cast hdim.1
  have hraw :
      (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h -
        (F.scale Y).meanRemainderEntropy -
        (1 + F.error Y * ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell)) -
        (F.scale Y).reconstructionCost μ F.a -
        ((F.scale Y).M : ℝ) *
          (1 + positionError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell)) ≤
      ∑ d : ↥(dilations (F.scale Y).D),
        F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ)) := by linarith
  have hd := div_le_div_of_nonneg_right hraw (mul_pos hM hell).le
  unfold lowerDilationRate dilationRate capacityRate
  calc
    _ = ((1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h -
        (F.scale Y).meanRemainderEntropy -
        (1 + F.error Y * ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell)) -
        (F.scale Y).reconstructionCost μ F.a -
        ((F.scale Y).M : ℝ) *
          (1 + positionError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell))) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) := by
      field_simp [hM.ne', hell.ne']
      <;> ring
    _ ≤ _ := hd

/-- Paper: prop:frame (Proposition F.11). -/
theorem lowerDilationRateTendsto :
    Tendsto ((lowerDilationRate F) μ) (scalesFilter 𝒴) (𝓝 F.h) := by
  have hmain := (hF.gainErrorZero.const_sub 1).mul_const F.h
  have hposition := (inverse_length_tendsto hF).add
    ((positionErrorTendsto hF).mul (capacity_rate_tendsto hF))
  have h := (((hmain.sub hF.remainderSmall).sub (coupling_cost_tendsto hF)).sub
    hF.reconstruct).sub hposition
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h.congr' (Eventually.of_forall fun Y => by rfl)

/-- Paper: prop:frame (Proposition F.11). -/
theorem dilationRateUpper :
    ∀ᶠ Y in scalesFilter 𝒴, (dilationRate F) μ Y ≤ (capacityRate F) Y := by
  filter_upwards [(eventual_positive_dimensions hF),
    (framework_scales_tendsto 𝒴).eventually_ge_atTop 1] with Y hdim hY
  have hM : (0 : ℝ) < (F.scale Y).M := by exact_mod_cast hdim.2.1
  have hell : (0 : ℝ) < (F.scale Y).ell := by exact_mod_cast hdim.1
  have hrows (d : ↥(dilations (F.scale Y).D)) :
      F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ)) ≤
        logb 2 (F.K (F.scale Y).ell) :=
    ((entropyBounds hF) (F.scale Y).ell
      (hY.trans (split_framework_scale_ge (F.scale Y) (by linarith) d))).2
  have hs := sum_le_sum (s := (univ : Finset ↥(dilations (F.scale Y).D))) (fun d _ => hrows d)
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hs
  have hd := div_le_div_of_nonneg_right hs (mul_pos hM hell).le
  unfold dilationRate capacityRate
  calc
    _ ≤ (((dilations (F.scale Y).D).card : ℝ) * logb 2 (F.K (F.scale Y).ell)) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) := hd
    _ = _ := by
      change ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) = _
      field_simp [hM.ne', hell.ne']
      <;> ring

/-- Paper: prop:frame (Proposition F.11).
The deficit of the averaged actual long words tends to zero. -/
theorem meanDeficitTendsto :
    Tendsto ((meanDeficit F) μ) (scalesFilter 𝒴) (𝓝 0) := by
  apply squeeze_zero' ((dilationRateUpper hF).mono fun Y hY => sub_nonneg.mpr hY)
    ((dilationRateLower hF).mono fun Y hY => sub_le_sub_left hY _)
  simpa only [sub_self, capacityRate] using
    (capacity_rate_tendsto hF).sub (lowerDilationRateTendsto hF)

end LambertDigits.Profiles.Adaptive.PositiveFramework

end

/-! # Proposition: the complete itinerary framework

After the mean entropy gain, a positive set of dilations near D is used.
The auxiliary comparison has explicit constant 14, which disappears
in the final limit θ→0. The conclusion is the full proposition for real
scales, arbitrary parameter probability spaces, and arbitrary remainder
coupling.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

omit hF in
/-- Paper: prop:frame (Proposition F.11). -/
theorem meanDeficitEqSum {Y : ℝ}
    (hD : 0 < (F.scale Y).D) (hell : 0 < (F.scale Y).ell) :
    (∑ d ∈ dilations (F.scale Y).D,
      ((capacityRate F) Y - F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d : ℝ)) /
        ((F.scale Y).ell : ℝ))) / ((dilations (F.scale Y).D).card : ℝ) =
      (meanDeficit F) μ Y := by
  have hM : ((dilations (F.scale Y).D).card : ℝ) ≠ 0 := by
    exact_mod_cast (dilations_card_pos hD).ne'
  have hl : ((F.scale Y).ell : ℝ) ≠ 0 := by exact_mod_cast hell.ne'
  unfold meanDeficit dilationRate
  rw [Finset.sum_coe_sort (dilations (F.scale Y).D)
    (fun d : ℕ => F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d : ℝ))),
    sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  dsimp only [FrameworkScale.M]
  field_simp [hM, hl]
  <;> ring

/-- Paper: prop:frame (Proposition F.11).
The averaged deficit controls the entropy at the original scale. -/
theorem longEntropyLower (θ : ℝ) (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) :
    ∀ᶠ Y in scalesFilter 𝒴,
      (1 - 14 * θ) * (capacityRate F) Y -
        3 * (meanDeficit F) μ Y / θ - 1 / ((F.scale Y).ell : ℝ) ≤
      F.H μ (F.scale Y).ell Y / ((F.scale Y).ell : ℝ) := by
  filter_upwards [hF.D_tendsto.eventually_gt_atTop 0,
    hF.ell_tendsto.eventually_gt_atTop 0,
    (framework_scales_tendsto 𝒴).eventually_ge_atTop (4 / θ)]
    with Y hD hell hY
  let S := F.scale Y
  have hθ1 : θ ≤ 1 := by linarith
  have hY1 : 1 ≤ Y := near_scale_one_le hθ hθ1 hY
  have hY0 : 0 ≤ Y := by linarith
  have hellr : (0 : ℝ) < S.ell := by exact_mod_cast hell
  let H : ℕ → ℝ := fun d => F.H μ S.ell (S.N Y / (d : ℝ)) / (S.ell : ℝ)
  have hcap (d : ℕ) (hd : d ∈ dilations S.D) : H d ≤ (capacityRate F) Y := by
    have hV := split_framework_scale_ge S hY0 ⟨d, hd⟩
    exact div_le_div_of_nonneg_right ((entropyBounds hF) S.ell (hY1.trans hV)).2 hellr.le
  have hclose (d : ℕ) (hd : d ∈ Icc ⌈(S.D : ℝ) / (1 + θ)⌉₊ S.D) :
      H d ≤ F.H μ S.ell Y / (S.ell : ℝ) +
        14 * θ * (capacityRate F) Y + 1 / (S.ell : ℝ) := by
    have hsubset := LambertDigits.Averages.octave_near_right_subset hD hθ (by linarith : θ ≤ 1 / 2)
    have hd' : d ∈ dilations S.D := hsubset hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast dilatation_pos hd'
    have hVlo := split_framework_scale_ge S hY0 ⟨d, hd'⟩
    have hdlo : (S.D : ℝ) / (1 + θ) ≤ d :=
      (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hd).1)
    have hprod := (div_le_iff₀ (by linarith : 0 < 1 + θ)).mp hdlo
    have hmul := mul_le_mul_of_nonneg_right hprod hY0
    have hVhi : S.N Y / (d : ℝ) ≤ (1 + θ) * Y := by
      apply (div_le_iff₀ hdpos).mpr
      unfold FrameworkScale.N
      nlinarith
    have hh := (nearbyScaleEntropy hF) S.ell hθ hθ1 hY hVlo hVhi
    have hdiv := div_le_div_of_nonneg_right hh hellr.le
    dsimp only [H, capacityRate]
    calc
      _ ≤ (F.H μ S.ell Y + (1 + 14 * θ * logb 2 (F.K S.ell))) / (S.ell : ℝ) := hdiv
      _ = _ := by ring
  have h := long_entropy_localize hD hθ hθmax ((capacityRate F) Y)
    (1 / (S.ell : ℝ)) (F.H μ S.ell Y / (S.ell : ℝ)) H hcap hclose
  dsimp only [H, S] at h
  rw [meanDeficitEqSum hD hell] at h
  exact h

/-- Paper: prop:frame (Proposition F.11). Full conclusion for every fixed word length. -/
theorem itineraryFrameConclusion : F.conclusion μ 𝒴 := by
  letI : (scalesFilter 𝒴).NeBot := hF.unbounded
  intro r hr
  let kurz := fun Y => F.H μ r Y / (r : ℝ)
  let lang := fun Y => F.H μ (F.scale Y).ell Y / ((F.scale Y).ell : ℝ)
  have hoben : (scalesFilter 𝒴).IsBoundedUnder (· ≤ ·) kurz := by
    apply isBoundedUnder_of_eventually_le (a := logb 2 (F.K r) / (r : ℝ))
    filter_upwards [(framework_scales_tendsto 𝒴).eventually_ge_atTop 1] with Y hY
    exact div_le_div_of_nonneg_right ((entropyBounds hF) r hY).2 (Nat.cast_nonneg r)
  exact framework_liminf_lower_bound hF.h_pos
    (capacityRate F) ((meanDeficit F) μ) (fun Y => 1 / ((F.scale Y).ell : ℝ))
    (shortWordError (F := F) r) lang kurz (capacity_rate_tendsto hF)
    (meanDeficitTendsto hF) (inverse_length_tendsto hF) ((shortWordErrorTendsto hF) r)
    (fun θ hθ hmax => (longEntropyLower hF) θ hθ hmax) ((longToShortEntropy hF) r hr) hoben

end LambertDigits.Profiles.Adaptive.PositiveFramework

end
