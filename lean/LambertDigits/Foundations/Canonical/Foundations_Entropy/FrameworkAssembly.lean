

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.CountableSamplesContinuity
import LambertDigits.Foundations.Entropy.Assumptions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.DilationSelection
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropySequences
import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropyMass
import LambertDigits.Foundations.Canonical.Foundations_Entropy.SequencesNames
import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropyFramework
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityAdapter
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonCentral
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Samples
import LambertDigits.Foundations.Entropy.FrameworkLimit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkClass
import LambertDigits.Foundations.Entropy.FrameworkParameter
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ResidueClassesPositions
import LambertDigits.Foundations.Entropy.Tower
import LambertDigits.Foundations.Entropy.TowerDiscrete
import LambertDigits.Foundations.Canonical.Foundations_Entropy.TowerFinite

section FrameworkAssembly_000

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

namespace LambertDigits.Foundations.Entropy

/-- Averaging of (frame:class), coupling and entropy concavity.
The statement is quantitative at a single scale. -/
theorem framework_mixture_entropy {Θ : Type*} (S : FrameworkScale Θ)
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

/-- Reconstruction and integration over the entire parameter space.
This is the same proof step for torus itineraries. -/
theorem framework_integrated_gain {Θ : Type*} [MeasurableSpace Θ]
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

#print axioms framework_mixture_entropy
#print axioms framework_integrated_gain

end LambertDigits.Foundations.Entropy
end
end FrameworkAssembly_000

section FrameworkAssembly_001

/-! # Integrated alphabet, scale and short-word comparisons -/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy

theorem empirical_entropy_bounds (a : ℕ → ℕ) (r : ℕ)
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

namespace FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

theorem h_bounds (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ F.H μ r Y ∧ F.H μ r Y ≤ logb 2 (F.K r) := by
  have hp (θ : Θ) := empirical_entropy_bounds (F.a θ) r (F.alphabet r θ)
    (hF.alphabetNames r θ) (hF.alphabet_card r θ) hY
  refine ⟨integral_nonneg (fun θ => (hp θ).1), ?_⟩
  have hi := integral_mono (hF.names_measurable r Y)
    (integrable_const (logb 2 (F.K r))) (fun θ => (hp θ).2)
  simpa only [H, integral_const, probReal_univ, one_smul] using hi

/-- The integrated scale comparison has the same uniform alphabet cost. -/
theorem h_near_scale (r : ℕ) {θ Y V : ℝ}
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

def shortWordError (r : ℕ) (Y : ℝ) : ℝ :=
  (binEntropy (8 * ((F.scale Y).ell : ℝ) / Y) / log 2 +
    (8 * ((F.scale Y).ell : ℝ) / Y) * logb 2 (F.K r)) / (r : ℝ) +
    (r : ℝ) * logb 2 (F.K 1) / ((F.scale Y).ell : ℝ)

theorem short_word_error_tendsto (r : ℕ) :
    Tendsto (F.shortWordError r) (scalesFilter 𝒴) (𝓝 0) := by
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

/-- The integrated long-word entropy is controlled by fixed short words
with an explicitly vanishing error. -/
theorem h_long_le_short (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ Y in scalesFilter 𝒴,
      F.H μ (F.scale Y).ell Y / ((F.scale Y).ell : ℝ) ≤
        F.H μ r Y / (r : ℝ) + F.shortWordError r Y := by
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

end FrameworkData

#print axioms FrameworkData.h_bounds
#print axioms FrameworkData.short_word_error_tendsto
#print axioms FrameworkData.h_long_le_short

end LambertDigits.Foundations.Entropy
end
end FrameworkAssembly_001

section FrameworkAssembly_002

/-!
# From joint names to the actual dilated word laws

The event comparison is performed before entropy continuity is used.
Its cost therefore depends only logarithmically on the alphabet size.
The constant twelve collects the explicit boundary errors.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy

def positionsError {Θ : Type*} (S : FrameworkScale Θ) (Y : ℝ) : ℝ :=
  12 * ((frameworkModulus S.D : ℝ) + S.D) / S.N Y

theorem framework_rows_entropy {Θ : Type*} (S : FrameworkScale Θ)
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
        (1 + positionsError S Y * logb 2 K) := by
  have hV : 1 ≤ S.N Y / (d.val : ℝ) :=
    (by linarith : 1 ≤ Y).trans (split_framework_scale_ge S (by linarith) d)
  let T := LambertDigits.Averages.dyadicSample (S.N Y / (d.val : ℝ)) hV
  have he := discrete_entropy_bit_coarse_alphabet
    (uniform_mixed_mass_nonneg S.p hp) (samples_mass_nonneg T)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs) (samples_mass_has_sum T)
    (fun x => name a S.ell (S.start x.1 x.2 d)) (name a S.ell) C
    (fun x => hnamen _) hnamen hC (ε := positionsError S Y) ?_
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
    unfold positionsError
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hNp
    have hD0 : (0 : ℝ) ≤ S.D := Nat.cast_nonneg _
    linarith

/-- Subadditivity followed by the actual-law position comparison. -/
theorem framework_joint_entropy_le_dilations {Θ : Type*}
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
        (S.M : ℝ) * (1 + positionsError S Y * logb 2 K) := by
  have hsub := discrete_entropy_bit_pi_le_sum
    (uniform_mixed_mass_nonneg S.p hp)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (S.trueNames a θ) (fun _ => C) (fun x d => hnamen _)
  have hrows := sum_le_sum (s := (univ : Finset ↥(dilations S.D)))
    (fun d _ => framework_rows_entropy S (a θ) C hnamen hC hY hp hs hN hquelle d)
  have hmasse : S.mixedMass = uniformMixedMass S.p := by
    funext x
    rfl
  rw [hmasse] at hrows
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hrows
  apply hsub.trans
  simpa only [FrameworkScale.M, FrameworkScale.mixedMass, uniformMixedMass,
    FrameworkScale.trueNames, mul_add, mul_one] using hrows

namespace FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

theorem positions_error_tendsto :
    Tendsto (fun Y => positionsError (F.scale Y) Y) (scalesFilter 𝒴) (𝓝 0) := by
  simpa only [positionsError, mul_zero, mul_div_assoc] using hF.modulusSmall.const_mul 12

theorem eventual_large_sample :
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

theorem integrated_joint_entropy_le_dilations :
    ∀ᶠ Y in scalesFilter 𝒴,
      (∫ θ, discreteEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).trueNames F.a θ) ∂μ) ≤
      (∑ d : ↥(dilations (F.scale Y).D),
        F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ))) +
        ((F.scale Y).M : ℝ) *
          (1 + positionsError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell)) := by
  filter_upwards [hF.laws, hF.sourceUniform, (eventual_large_sample hF), hF.trueMeasurable]
    with Y hg hquelle hprobe htrue
  let S := F.scale Y
  let c : ℝ := (S.M : ℝ) * (1 + positionsError S Y * logb 2 (F.K S.ell))
  have hsumI : Integrable (fun θ => ∑ d : ↥(dilations S.D),
      empiricalNamesEntropy (F.a θ) S.ell (S.N Y / (d.val : ℝ))) μ :=
    integrable_finsetSum univ (fun d _ => hF.names_measurable S.ell (S.N Y / (d.val : ℝ)))
  have hp (θ : Θ) := framework_joint_entropy_le_dilations S F.a θ
    (F.alphabet S.ell θ) (hF.alphabetNames S.ell θ) (hF.alphabet_card S.ell θ)
    hprobe.1 (fun s => (hg s).1) (fun s => (hg s).2) hprobe.2 hquelle
  have hi := integral_mono htrue (hsumI.add (integrable_const c)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add hsumI (integrable_const c),
    integral_finsetSum univ (fun d _ => hF.names_measurable S.ell (S.N Y / (d.val : ℝ))),
    integral_const] at hi
  simpa only [H, probReal_univ, one_smul, c, S] using hi

end FrameworkData

#print axioms framework_joint_entropy_le_dilations
#print axioms FrameworkData.integrated_joint_entropy_le_dilations

end LambertDigits.Foundations.Entropy
end
end FrameworkAssembly_002

section FrameworkAssembly_003

/-! # The mean long-word entropy gain in Proposition
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy.FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] (F : FrameworkData Θ) (μ : Measure Θ)

def capacityRate (Y : ℝ) : ℝ :=
  logb 2 (F.K (F.scale Y).ell) / ((F.scale Y).ell : ℝ)

def dilatationsRate (Y : ℝ) : ℝ :=
  (∑ d : ↥(dilations (F.scale Y).D),
    F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ))) /
      ((F.scale Y).M * (F.scale Y).ell : ℝ)

def lowerDilationRate (Y : ℝ) : ℝ :=
  (1 - F.gainError Y) * F.h -
    (F.scale Y).meanRemainderEntropy / ((F.scale Y).M * (F.scale Y).ell : ℝ) -
    (1 / ((F.scale Y).M * (F.scale Y).ell : ℝ) + F.error Y * F.capacityRate Y) -
    (F.scale Y).reconstructionCost μ F.a / ((F.scale Y).M * (F.scale Y).ell : ℝ) -
    (1 / ((F.scale Y).ell : ℝ) + positionsError (F.scale Y) Y * F.capacityRate Y)

def middleDeficit (Y : ℝ) : ℝ := F.capacityRate Y - F.dilatationsRate μ Y

variable {F μ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ} (hF : F.Assumptions μ 𝒴)

include hF

theorem integrated_reference_gain :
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
  apply framework_integrated_gain μ (F.scale Y) F.a (F.alphabet (F.scale Y).ell)
    (fun s => (hg s).1) (fun s => (hg s).2) hA
    (fun θ => hF.alphabetNames (F.scale Y).ell θ)
    _ htrue hcost
  intro θ
  exact framework_mixture_entropy (F.scale Y) θ (F.alphabet (F.scale Y).ell θ)
    (F.K (F.scale Y).ell) (hF.alphabet_card (F.scale Y).ell θ)
    (fun s => (hg s).1) (fun s => (hg s).2) hW (hA θ) hgain (hatom θ) hcouple

theorem dilation_rate_lower_bound :
    ∀ᶠ Y in scalesFilter 𝒴, F.lowerDilationRate μ Y ≤ F.dilatationsRate μ Y := by
  filter_upwards [(integrated_reference_gain hF),
    (integrated_joint_entropy_le_dilations hF),
    hF.gain, (eventual_positive_dimensions hF)] with Y hgain hposition hbase hdim
  have hM : (0 : ℝ) < (F.scale Y).M := by exact_mod_cast hdim.2.1
  have hell : (0 : ℝ) < (F.scale Y).ell := by exact_mod_cast hdim.1
  have hraw :
      (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h -
        (F.scale Y).meanRemainderEntropy -
        (1 + F.error Y * ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell)) -
        (F.scale Y).reconstructionCost μ F.a -
        ((F.scale Y).M : ℝ) *
          (1 + positionsError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell)) ≤
      ∑ d : ↥(dilations (F.scale Y).D),
        F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ)) := by linarith
  have hd := div_le_div_of_nonneg_right hraw (mul_pos hM hell).le
  unfold lowerDilationRate dilatationsRate capacityRate
  calc
    _ = ((1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h -
        (F.scale Y).meanRemainderEntropy -
        (1 + F.error Y * ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell)) -
        (F.scale Y).reconstructionCost μ F.a -
        ((F.scale Y).M : ℝ) *
          (1 + positionsError (F.scale Y) Y * logb 2 (F.K (F.scale Y).ell))) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) := by
      field_simp [hM.ne', hell.ne']
      <;> ring
    _ ≤ _ := hd

theorem lower_dilation_rate_tendsto :
    Tendsto (F.lowerDilationRate μ) (scalesFilter 𝒴) (𝓝 F.h) := by
  have hmain := (hF.gainErrorZero.const_sub 1).mul_const F.h
  have hposition := (inverse_length_tendsto hF).add
    ((positions_error_tendsto hF).mul (capacity_rate_tendsto hF))
  have h := (((hmain.sub hF.remainderSmall).sub (coupling_cost_tendsto hF)).sub
    hF.reconstruct).sub hposition
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h.congr' (Eventually.of_forall fun Y => by rfl)

theorem dilation_rate_upper_bound :
    ∀ᶠ Y in scalesFilter 𝒴, F.dilatationsRate μ Y ≤ F.capacityRate Y := by
  filter_upwards [(eventual_positive_dimensions hF),
    (framework_scales_tendsto 𝒴).eventually_ge_atTop 1] with Y hdim hY
  have hM : (0 : ℝ) < (F.scale Y).M := by exact_mod_cast hdim.2.1
  have hell : (0 : ℝ) < (F.scale Y).ell := by exact_mod_cast hdim.1
  have hrows (d : ↥(dilations (F.scale Y).D)) :
      F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d.val : ℝ)) ≤
        logb 2 (F.K (F.scale Y).ell) :=
    ((h_bounds hF) (F.scale Y).ell
      (hY.trans (split_framework_scale_ge (F.scale Y) (by linarith) d))).2
  have hs := sum_le_sum (s := (univ : Finset ↥(dilations (F.scale Y).D))) (fun d _ => hrows d)
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hs
  have hd := div_le_div_of_nonneg_right hs (mul_pos hM hell).le
  unfold dilatationsRate capacityRate
  calc
    _ ≤ (((dilations (F.scale Y).D).card : ℝ) * logb 2 (F.K (F.scale Y).ell)) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) := hd
    _ = _ := by
      change ((F.scale Y).M : ℝ) * logb 2 (F.K (F.scale Y).ell) /
        ((F.scale Y).M * (F.scale Y).ell : ℝ) = _
      field_simp [hM.ne', hell.ne']
      <;> ring

/-- The deficit of the averaged actual long words tends to zero. -/
theorem middle_deficit_tendsto :
    Tendsto (F.middleDeficit μ) (scalesFilter 𝒴) (𝓝 0) := by
  apply squeeze_zero' ((dilation_rate_upper_bound hF).mono fun Y hY => sub_nonneg.mpr hY)
    ((dilation_rate_lower_bound hF).mono fun Y hY => sub_le_sub_left hY _)
  simpa only [sub_self, capacityRate] using
    (capacity_rate_tendsto hF).sub (lower_dilation_rate_tendsto hF)

end LambertDigits.Foundations.Entropy.FrameworkData

#print axioms LambertDigits.Foundations.Entropy.FrameworkData.integrated_reference_gain
#print axioms LambertDigits.Foundations.Entropy.FrameworkData.middle_deficit_tendsto
end
end FrameworkAssembly_003

section FrameworkAssembly_004

/-! # Proposition: the complete itinerary framework

After the mean entropy gain, a positive set of dilations near D is used.
The auxiliary comparison has the explicit constant 14; it disappears
in the final limit θ→0. The conclusion is the full proposition for real
scales, arbitrary probability parameter spaces and arbitrary remainder coupling.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy.FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ}
    {μ : Measure Θ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}
    (hF : F.Assumptions μ 𝒴)

include hF

omit hF in
theorem middle_deficit_eq_sum {Y : ℝ}
    (hD : 0 < (F.scale Y).D) (hell : 0 < (F.scale Y).ell) :
    (∑ d ∈ dilations (F.scale Y).D,
      (F.capacityRate Y - F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d : ℝ)) /
        ((F.scale Y).ell : ℝ))) / ((dilations (F.scale Y).D).card : ℝ) =
      F.middleDeficit μ Y := by
  have hM : ((dilations (F.scale Y).D).card : ℝ) ≠ 0 := by
    exact_mod_cast (dilations_card_pos hD).ne'
  have hl : ((F.scale Y).ell : ℝ) ≠ 0 := by exact_mod_cast hell.ne'
  unfold middleDeficit dilatationsRate
  rw [Finset.sum_coe_sort (dilations (F.scale Y).D)
    (fun d : ℕ => F.H μ (F.scale Y).ell ((F.scale Y).N Y / (d : ℝ))),
    sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  dsimp only [FrameworkScale.M]
  field_simp [hM, hl]
  <;> ring

/-- The averaged deficit controls the entropy at the original scale. -/
theorem h_long_lower_bound (θ : ℝ) (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) :
    ∀ᶠ Y in scalesFilter 𝒴,
      (1 - 14 * θ) * F.capacityRate Y -
        3 * F.middleDeficit μ Y / θ - 1 / ((F.scale Y).ell : ℝ) ≤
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
  have hcap (d : ℕ) (hd : d ∈ dilations S.D) : H d ≤ F.capacityRate Y := by
    have hV := split_framework_scale_ge S hY0 ⟨d, hd⟩
    exact div_le_div_of_nonneg_right ((h_bounds hF) S.ell (hY1.trans hV)).2 hellr.le
  have hclose (d : ℕ) (hd : d ∈ Icc ⌈(S.D : ℝ) / (1 + θ)⌉₊ S.D) :
      H d ≤ F.H μ S.ell Y / (S.ell : ℝ) +
        14 * θ * F.capacityRate Y + 1 / (S.ell : ℝ) := by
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
    have hh := (h_near_scale hF) S.ell hθ hθ1 hY hVlo hVhi
    have hdiv := div_le_div_of_nonneg_right hh hellr.le
    dsimp only [H, capacityRate]
    calc
      _ ≤ (F.H μ S.ell Y + (1 + 14 * θ * logb 2 (F.K S.ell))) / (S.ell : ℝ) := hdiv
      _ = _ := by ring
  have h := long_entropy_localize hD hθ hθmax (F.capacityRate Y)
    (1 / (S.ell : ℝ)) (F.H μ S.ell Y / (S.ell : ℝ)) H hcap hclose
  dsimp only [H, S] at h
  rw [middle_deficit_eq_sum hD hell] at h
  exact h

/-- Full conclusion of the itinerary frame, for every fixed word length. -/
theorem prop_frame_kernel : F.conclusion μ 𝒴 := by
  letI : (scalesFilter 𝒴).NeBot := hF.unbounded
  intro r hr
  let kurz := fun Y => F.H μ r Y / (r : ℝ)
  let lang := fun Y => F.H μ (F.scale Y).ell Y / ((F.scale Y).ell : ℝ)
  have hoben : (scalesFilter 𝒴).IsBoundedUnder (· ≤ ·) kurz := by
    apply isBoundedUnder_of_eventually_le (a := logb 2 (F.K r) / (r : ℝ))
    filter_upwards [(framework_scales_tendsto 𝒴).eventually_ge_atTop 1] with Y hY
    exact div_le_div_of_nonneg_right ((h_bounds hF) r hY).2 (Nat.cast_nonneg r)
  exact framework_liminf_lower_bound hF.h_pos
    F.capacityRate (F.middleDeficit μ) (fun Y => 1 / ((F.scale Y).ell : ℝ))
    (F.shortWordError r) lang kurz (capacity_rate_tendsto hF)
    (middle_deficit_tendsto hF) (inverse_length_tendsto hF) ((short_word_error_tendsto hF) r)
    (fun θ hθ hmax => (h_long_lower_bound hF) θ hθ hmax) ((h_long_le_short hF) r hr) hoben

end LambertDigits.Foundations.Entropy.FrameworkData

#print axioms LambertDigits.Foundations.Entropy.FrameworkData.prop_frame_kernel
end
end FrameworkAssembly_004

section FrameworkAssembly_005

/-!
# Measurability and integrability of the entropy families

The measurable countable observations in the paper have measurable
image masses and Shannon entropies. A common finite alphabet then gives
a uniform bound and hence the integrability used in the framework.
The source and its law stay fixed as the parameter varies;
no independent coupling is constructed.
-/

open Finset Real MeasureTheory
open scoped Classical Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Entropy

/-- Each individual observed mass is measurable in the outer parameter. -/
theorem image_mass_measurable {Θ Ω α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (p : Ω → ℝ) (X : Θ → Ω → α)
    (hX : ∀ ω, Measurable (fun θ => X θ ω)) (a : α) :
    Measurable (fun θ => imageMass p (X θ) a) := by
  unfold imageMass
  apply Measurable.tsum
  intro ω
  apply Measurable.ite _ measurable_const measurable_const
  exact (hX ω) (measurableSet_singleton a)

/-- Countable summation preserves measurability, including the conventional
value of the real tsum when a series is not summable. -/
theorem discrete_entropy_bit_measurable {Θ Ω α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Ω → ℝ) (X : Θ → Ω → α)
    (hX : ∀ ω, Measurable (fun θ => X θ ω)) :
    Measurable (fun θ => discreteEntropyBit p (X θ)) := by
  change Measurable (fun θ =>
    (∑' a, negMulLog (imageMass p (X θ) a)) / log 2)
  apply Measurable.div_const
  apply Measurable.tsum
  intro a
  exact continuous_negMulLog.measurable.comp (image_mass_measurable p X hX a)

/-- The uniform alphabet bound is valid even when its actual finite set
varies with the external parameter. -/
theorem discrete_entropy_bit_le_log_k {Ω α : Type*}
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C)
    {K : ℕ} (hcard : C.card ≤ K) :
    discreteEntropyBit p X ≤ logb 2 K := by
  let Xf : Ω → ↥C := fun ω => ⟨X ω, hX ω⟩
  obtain ⟨v, _⟩ :=
    (LambertDigits.Digits.Foundation.EntropyTransfer.finiteObservableSample p hp hs Xf).support_nonempty
  have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨v.val, v.property⟩
  apply (discrete_entropy_bit_le_log_card hp hs X C hX).trans
  unfold logb
  exact div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast hCpos) (by exact_mod_cast hcard))
    (log_pos one_lt_two).le

/-- The elementary finite-measure bridge used by all entropy families. -/
theorem integrable_of_measurable_nonneg_le_const {Θ : Type*}
    [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (f : Θ → ℝ) (hf : Measurable f) (C : ℝ)
    (h0 : ∀ θ, 0 ≤ f θ) (hC : ∀ θ, f θ ≤ C) : Integrable f μ := by
  apply (integrable_const (μ := μ) C).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]
    exact hC θ)

/-- Literal measurability and a finite alphabet imply entropy integrability. -/
theorem discrete_entropy_bit_integrable {Θ Ω α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Θ) [IsFiniteMeasure μ]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Θ → Ω → α) (hX : ∀ ω, Measurable (fun θ => X θ ω))
    (C : Θ → Finset α) (hC : ∀ θ ω, X θ ω ∈ C θ)
    (K : ℕ) (hcard : ∀ θ, (C θ).card ≤ K) :
    Integrable (fun θ => discreteEntropyBit p (X θ)) μ := by
  exact integrable_of_measurable_nonneg_le_const μ _
    (discrete_entropy_bit_measurable p X hX) (logb 2 K)
    (fun θ => discrete_entropy_bit_nonneg hp hs (X θ) (C θ) (hC θ))
    (fun θ => discrete_entropy_bit_le_log_k hp hs (X θ) (C θ) (hC θ) (hcard θ))

/-- Conditional entropy is integrable as the difference of two finite
observable entropy families, on the same actual joint source. -/
theorem conditional_entropy_bit_integrable {Θ Ω α β : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Θ) [IsFiniteMeasure μ]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (X : Θ → Ω → α) (Y : Θ → Ω → β)
    (hX : ∀ ω, Measurable (fun θ => X θ ω))
    (hY : ∀ ω, Measurable (fun θ => Y θ ω))
    (C : Θ → Finset α) (R : Θ → Finset β)
    (hC : ∀ θ ω, X θ ω ∈ C θ) (hR : ∀ θ ω, Y θ ω ∈ R θ)
    (K J : ℕ) (hcardC : ∀ θ, (C θ).card ≤ K) (hcardR : ∀ θ, (R θ).card ≤ J) :
    Integrable (fun θ => conditionalEntropyBit p (X θ) (Y θ)) μ := by
  have hpair := discrete_entropy_bit_integrable μ hp hs
    (fun θ ω => (X θ ω, Y θ ω)) (fun ω => (hX ω).prodMk (hY ω))
    (fun θ => (C θ).product (R θ))
    (fun θ ω => Finset.mem_product.mpr ⟨hC θ ω, hR θ ω⟩)
    (K * J) (fun θ => by
      calc
        ((C θ).product (R θ)).card = (C θ).card * (R θ).card :=
          Finset.card_product (C θ) (R θ)
        _ ≤ K * J := Nat.mul_le_mul (hcardC θ) (hcardR θ))
  exact hpair.sub (discrete_entropy_bit_integrable μ hp hs Y hY R hR J hcardR)

/-- Finite words inherit literal coordinate measurability. -/
theorem names_measurable {Θ : Type*} [MeasurableSpace Θ]
    (a : Θ → ℕ → ℕ) (ha : ∀ m, Measurable (fun θ => a θ m)) (r m : ℕ) :
    Measurable (fun θ => name (a θ) r m) := by
  apply measurable_pi_lambda
  intro j
  exact ha (m + j.val)

/-- The actual uniform dyadic probe is integrable on every real scale.
Empty probes, including negative scales, have entropy zero. -/
theorem empirical_names_entropy_integrable {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ]
    (a : Θ → ℕ → ℕ) (ha : ∀ m, Measurable (fun θ => a θ m))
    (r : ℕ) (Y : ℝ) (C : Θ → Finset (Fin r → ℕ))
    (hC : ∀ θ m, name (a θ) r m ∈ C θ)
    (K : ℕ) (hcard : ∀ θ, (C θ).card ≤ K) :
    Integrable (fun θ => empiricalNamesEntropy (a θ) r Y) μ := by
  by_cases hS : (positions Y).Nonempty
  · exact discrete_entropy_bit_integrable μ (uniform_mass_nonneg (positions Y))
      (uniform_mass_has_sum (positions Y) hS)
      (fun θ => name (a θ) r) (fun m => names_measurable a ha r m) C hC K hcard
  · have hzero : positions Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [empiricalNamesEntropy, uniformMass, discreteEntropyBit, imageMass, hzero]

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_integrable
#print axioms LambertDigits.Foundations.Entropy.discrete_entropy_bit_integrable
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.empirical_names_entropy_integrable
#print axioms LambertDigits.Foundations.Entropy.empirical_names_entropy_integrable
end
end FrameworkAssembly_005

section FrameworkAssembly_006

/-!
# The framework under literal measurability hypotheses

This constructor does not replace the four explicit integrability fields
by new assumptions: it derives them from measurability of the individual
symbols and model coordinates, together with the unchanged finite-alphabet
and probability conditions. Every other field is exactly the same
hypothesis as in the original framework.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy

namespace FrameworkScale

/-- A fixed scale: every entropy family needed for integration is
integrable from the literal coordinate measurability of the paper. -/
theorem entropy_families_integrable {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] (S : FrameworkScale Θ)
    (a : Θ → ℕ → ℕ) (ha : ∀ m, Measurable (fun θ => a θ m))
    (C : Θ → Finset (Fin S.ell → ℕ)) (K : ℕ)
    (hcard : ∀ θ, (C θ).card ≤ K)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hA : ∀ θ s w z d, S.modelName θ s w z d ∈ C θ)
    (htrue : ∀ θ m, name (a θ) S.ell m ∈ C θ)
    (hmess : ∀ s w z d j, Measurable (fun θ => S.modelName θ s w z d j)) :
    Integrable (fun θ => discreteEntropyBit S.mixedMass (S.reconstructedNames θ)) μ ∧
    Integrable (fun θ => discreteEntropyBit S.mixedMass (S.trueNames a θ)) μ ∧
    Integrable (fun θ => conditionalEntropyBit S.mixedMass
      (S.reconstructedNames θ) (S.trueNames a θ)) μ := by
  have hQ := framework_modulus_pos S.D
  have hmp : ∀ x, 0 ≤ S.mixedMass x := uniform_mixed_mass_nonneg S.p hp
  have hms : HasSum S.mixedMass 1 := uniform_mixed_mass_has_sum hQ S.p hp hs
  let E : Θ → Finset (↥(dilations S.D) → Fin S.ell → ℕ) :=
    fun θ => jointNamesAlphabet S (C θ)
  have hEcard (θ : Θ) : (E θ).card ≤ K ^ S.M := by
    rw [joint_names_alphabet_card]
    exact Nat.pow_le_pow_left (hcard θ) S.M
  have hX : ∀ x, Measurable (fun θ => S.reconstructedNames θ x) := by
    intro x
    apply measurable_pi_lambda
    intro d
    apply measurable_pi_lambda
    intro j
    exact hmess x.1 (S.W x.1 x.2) (S.Z x.1 x.2) d j
  have hY : ∀ x, Measurable (fun θ => S.trueNames a θ x) := by
    intro x
    apply measurable_pi_lambda
    intro d
    exact LambertDigits.Foundations.Entropy.names_measurable a ha S.ell (S.start x.1 x.2 d)
  have hXE : ∀ θ x, S.reconstructedNames θ x ∈ E θ :=
    fun θ x => Fintype.mem_piFinset.mpr (fun d => hA θ x.1 _ _ d)
  have hYE : ∀ θ x, S.trueNames a θ x ∈ E θ :=
    fun θ x => Fintype.mem_piFinset.mpr (fun d => htrue θ (S.start x.1 x.2 d))
  exact ⟨discrete_entropy_bit_integrable μ hmp hms S.reconstructedNames hX
      E hXE (K ^ S.M) hEcard,
    discrete_entropy_bit_integrable μ hmp hms (S.trueNames a) hY E hYE (K ^ S.M) hEcard,
    conditional_entropy_bit_integrable μ hmp hms S.reconstructedNames (S.trueNames a)
      hX hY E E hXE hYE (K ^ S.M) (K ^ S.M) hEcard hEcard⟩

end FrameworkScale

namespace FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] (F : FrameworkData Θ) (μ : Measure Θ)

/-- The paper hypotheses with actual measurable symbols and model maps.
The fields other than integrability are copied literally from the original hypotheses structure. -/
structure MeasurableAssumptions (𝒴 : Set ℝ) : Prop where
  unbounded : (scalesFilter 𝒴).NeBot
  h_pos : 0 < F.h
  alphabetNames : ∀ r θ m, name (F.a θ) r m ∈ F.alphabet r θ
  alphabet_card : ∀ r θ, (F.alphabet r θ).card ≤ F.K r
  alphabet_rate : Tendsto (fun r : ℕ => Real.logb 2 (F.K r) / (r : ℝ)) atTop (𝓝 F.h)
  D_tendsto : Tendsto (fun Y => (F.scale Y).D) (scalesFilter 𝒴) atTop
  ell_tendsto : Tendsto (fun Y => (F.scale Y).ell) (scalesFilter 𝒴) atTop
  ellSmall : Tendsto (fun Y => ((F.scale Y).ell : ℝ) / Y) (scalesFilter 𝒴) (𝓝 0)
  modulusSmall : Tendsto (fun Y =>
    ((frameworkModulus (F.scale Y).D : ℝ) + (F.scale Y).D) / (F.scale Y).N Y)
    (scalesFilter 𝒴) (𝓝 0)
  errorZero : Tendsto F.error (scalesFilter 𝒴) (𝓝 0)
  gainErrorZero : Tendsto F.gainError (scalesFilter 𝒴) (𝓝 0)
  laws : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, (∀ ω, 0 ≤ (F.scale Y).p s ω) ∧ HasSum ((F.scale Y).p s) 1
  sourceUniform : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s n, imageMass ((F.scale Y).p s) ((F.scale Y).source s) n =
      uniformMass (residueClassesSample ((F.scale Y).N Y) (frameworkModulus (F.scale Y).D) s) n
  modelFinite : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, finiteEntropy ((F.scale Y).p s) ((F.scale Y).zStar s)
  coupling : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, (∑' ω, if (F.scale Y).Z s ω ≠ (F.scale Y).zStar s ω
      then (F.scale Y).p s ω else 0) ≤ F.error Y
  remainderFinite : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s ω, (F.scale Y).W s ω ∈ (F.scale Y).restAlphabet
  remainderSmall : Tendsto (fun Y => (F.scale Y).meanRemainderEntropy /
    ((F.scale Y).M * (F.scale Y).ell : ℝ)) (scalesFilter 𝒴) (𝓝 0)
  modelAlphabet : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ θ s w z d, (F.scale Y).modelName θ s w z d ∈ F.alphabet (F.scale Y).ell θ
  reconstruct : Tendsto (fun Y => (F.scale Y).reconstructionCost μ F.a /
    ((F.scale Y).M * (F.scale Y).ell : ℝ)) (scalesFilter 𝒴) (𝓝 0)
  gain_nonneg : ∀ᶠ Y in scalesFilter 𝒴, ∀ s w e, 0 ≤ (F.scale Y).gain s w e
  atomBound : ∀ᶠ Y in scalesFilter 𝒴, ∀ θ s w c e,
    (∑' ω, if (F.scale Y).modelName θ s w ((F.scale Y).zStar s ω) = c ∧
      (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) ≤
    (∑' ω, if (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) * (2 : ℝ) ^ (-(F.scale Y).gain s w e)
  gain : ∀ᶠ Y in scalesFilter 𝒴,
    (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
      (F.scale Y).middleGain
  symbolsMeasurable : ∀ m, Measurable (fun θ => F.a θ m)
  modelCoordinatesMeasurable : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s w z d j, Measurable (fun θ => (F.scale Y).modelName θ s w z d j)

variable {F μ} [IsProbabilityMeasure μ] {𝒴 : Set ℝ}

/-- Every integrability field follows from literal measurability and
finite uniform alphabet bounds; the actual coupling is unchanged. -/
theorem MeasurableAssumptions.to_assumptions
    (h : F.MeasurableAssumptions μ 𝒴) : F.Assumptions μ 𝒴 := by
  have hfamilien : ∀ᶠ Y in scalesFilter 𝒴,
      Integrable (fun θ => discreteEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).reconstructedNames θ)) μ ∧
      Integrable (fun θ => discreteEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).trueNames F.a θ)) μ ∧
      Integrable (fun θ => conditionalEntropyBit (F.scale Y).mixedMass
        ((F.scale Y).reconstructedNames θ) ((F.scale Y).trueNames F.a θ)) μ := by
    filter_upwards [h.laws, h.modelAlphabet, h.modelCoordinatesMeasurable]
      with Y hges hA hmess
    exact FrameworkScale.entropy_families_integrable μ (F.scale Y) F.a h.symbolsMeasurable
      (F.alphabet (F.scale Y).ell) (F.K (F.scale Y).ell)
      (h.alphabet_card (F.scale Y).ell)
      (fun s => (hges s).1) (fun s => (hges s).2) hA
      (fun θ m => h.alphabetNames (F.scale Y).ell θ m) hmess
  exact {
    unbounded := h.unbounded
    h_pos := h.h_pos
    alphabetNames := h.alphabetNames
    alphabet_card := h.alphabet_card
    alphabet_rate := h.alphabet_rate
    D_tendsto := h.D_tendsto
    ell_tendsto := h.ell_tendsto
    ellSmall := h.ellSmall
    modulusSmall := h.modulusSmall
    errorZero := h.errorZero
    gainErrorZero := h.gainErrorZero
    laws := h.laws
    sourceUniform := h.sourceUniform
    modelFinite := h.modelFinite
    coupling := h.coupling
    remainderFinite := h.remainderFinite
    remainderSmall := h.remainderSmall
    modelAlphabet := h.modelAlphabet
    reconstruct := h.reconstruct
    gain_nonneg := h.gain_nonneg
    atomBound := h.atomBound
    gain := h.gain
    names_measurable := fun r Y => empirical_names_entropy_integrable μ F.a
      h.symbolsMeasurable r Y (F.alphabet r) (h.alphabetNames r) (F.K r) (h.alphabet_card r)
    modelMeasurable := hfamilien.mono (fun _ hY => hY.1)
    trueMeasurable := hfamilien.mono (fun _ hY => hY.2.1)
    costMeasurable := hfamilien.mono (fun _ hY => hY.2.2)
  }

end FrameworkData
end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.FrameworkData.MeasurableAssumptions.to_assumptions
#print axioms LambertDigits.Foundations.Entropy.FrameworkData.MeasurableAssumptions.to_assumptions
end
end FrameworkAssembly_006

section FrameworkAssembly_007

/-!
# The itinerary frame for the actual digits of a real number

Frame names are tuples of natural number symbols, whereas the given
normality predicate counts integer floor/fractional-part word codes.
The two observations determine each other exactly. The transfer therefore
establishes ordinary normality of the actual real number.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Foundations.Entropy

/-- Equality of the actual digit tuples is exactly equality of the
floor/fract word codes; the empty word length is included. -/
theorem digits_name_eq_iff_word_at_eq {B : ℕ} (hB : 0 < B)
    (r : ℕ) (x : ℝ) (m n : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m =
        name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x m = LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n := by
  change _ ↔ LambertDigits.Averages.wordCode B r ((B : ℝ) ^ m * x) =
    LambertDigits.Averages.wordCode B r ((B : ℝ) ^ n * x)
  rw [LambertDigits.Averages.wordCode_eq_iff_digit_eq hB]
  constructor
  · intro h j hj
    have hh := congrFun h ⟨j, hj⟩
    simpa only [name, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt, LambertDigits.Averages.digit,
      pow_add, mul_left_comm, mul_assoc] using hh
  · intro h
    funext j
    have hh := h j.val j.isLt
    simpa only [name, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt, LambertDigits.Averages.digit,
      pow_add, mul_left_comm, mul_assoc] using hh

/-- The framework names and canonical digit-word codes have exactly
the same entropy in bits on every finite weighted sample. -/
theorem digits_names_entropy_eq {B : ℕ} (hB : 0 < B)
    (S : LambertDigits.Averages.Sample ℕ) (r : ℕ) (x : ℝ) :
    S.H (name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r) =
      S.H (LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x) := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro m _ n _ h
    exact (digits_name_eq_iff_word_at_eq hB r x n m).mpr h
  · apply S.H_le_of_determined
    intro m _ n _ h
    exact (digits_name_eq_iff_word_at_eq hB r x n m).mp h

/-- The dyadic framework entropy of the actual digits is exactly the
word entropy in Lemma, at the same real scale.
-/
theorem empirical_digits_entropy_eq {B : ℕ} (hB : 0 < B)
    (r : ℕ) (x Y : ℝ) (hY : 1 ≤ Y) :
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y =
      wordEntropy B r x Y := by
  rw [empirical_names_entropy_eq_dyadic_sample _ _ _ hY,
    digits_names_entropy_eq hB]
  unfold wordEntropy
  rw [LambertDigits.Averages.blockEntropy_dyadicFreq_eq hB r x Y hY]
  rfl

/-- A full entropy lower bound for the actual digit names gives ordinary
normality. The trivial alphabet upper bound supplies the missing limsup
bound and hence the full limit. -/
theorem normality_from_digits_entropy_liminf {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ)
    (hH : ∀ r : ℕ, 1 ≤ r → logb 2 B ≤
      liminf (fun Y : ℝ =>
        empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y / (r : ℝ)) atTop) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  apply (lem_deficit hB x).mpr
  intro r hr
  have hB0 : 0 < B := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  let H : ℝ → ℝ := fun Y =>
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y / (r : ℝ)
  have hbounds : ∀ᶠ Y : ℝ in atTop, 0 ≤ H Y ∧ H Y ≤ logb 2 B := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    dsimp only [H]
    rw [empirical_digits_entropy_eq hB0 r x Y hY]
    refine ⟨div_nonneg (LambertDigits.Averages.blockEntropy_dyadicFreq_nonneg
      hB0 r x Y hY) hr0.le, ?_⟩
    exact (div_le_iff₀ hr0).mpr (by
      simpa only [wordEntropy, mul_comm] using
        LambertDigits.Averages.blockEntropy_dyadicFreq_le hB0 r x Y hY)
  have hupper : atTop.IsBoundedUnder (· ≤ ·) H :=
    ⟨logb 2 B, hbounds.mono fun _ h => h.2⟩
  have hlower : atTop.IsBoundedUnder (· ≥ ·) H :=
    ⟨0, hbounds.mono fun _ h => h.1⟩
  have hlimsup : limsup H atTop ≤ logb 2 B :=
    limsup_le_of_le hlower.isCoboundedUnder_le (hbounds.mono fun _ h => h.2)
  have hrate : Tendsto H atTop (𝓝 (logb 2 B)) :=
    tendsto_of_le_liminf_of_limsup_le (hH r hr) hlimsup hupper hlower
  have hc : 0 < (r : ℝ) * logb 2 B := word_capacity_pos hB hr
  have hcode : Tendsto (fun Y : ℝ => wordEntropy B r x Y)
      atTop (𝓝 ((r : ℝ) * logb 2 B)) := by
    have hmul := hrate.mul_const (r : ℝ)
    have heq : (fun Y : ℝ => H Y * (r : ℝ)) =ᶠ[atTop]
        fun Y : ℝ => wordEntropy B r x Y := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      dsimp only [H]
      rw [div_mul_cancel₀ _ hr0.ne', empirical_digits_entropy_eq hB0 r x Y hY]
    simpa only [mul_comm] using hmul.congr' heq
  have ht := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
      (hcode.div_const ((r : ℝ) * logb 2 B))
  simpa only [wordDeficit, div_self hc.ne', sub_self] using ht

/-- Full connection of Proposition to the actual real number.
The parameter space may be arbitrary, provided every itinerary reads the
same canonical digit sequence of the specified number.
-/
theorem normality_from_framework {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {F : FrameworkData Θ}
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hF : F.Assumptions μ Set.univ)
    (ha : ∀ θ, F.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x)
    (hh : F.h = logb 2 B) : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  apply normality_from_digits_entropy_liminf hB x
  intro r hr
  have h := FrameworkData.prop_frame_kernel hF r hr
  have hident (Y : ℝ) : F.H μ r Y =
      empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y := by
    unfold FrameworkData.H
    simp_rw [ha]
    simp only [integral_const, probReal_univ, one_smul]
  simpa only [hh, FrameworkData.scalesFilter, Filter.principal_univ,
    inf_top_eq, hident] using h

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.digits_name_eq_iff_word_at_eq
#print axioms LambertDigits.Foundations.Entropy.digits_name_eq_iff_word_at_eq
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.empirical_digits_entropy_eq
#print axioms LambertDigits.Foundations.Entropy.empirical_digits_entropy_eq
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.normality_from_framework
#print axioms LambertDigits.Foundations.Entropy.normality_from_framework
end
end FrameworkAssembly_007

section FrameworkAssembly_008

/-! # The entropy framework and actual normality of the omega series -/

noncomputable section
open MeasureTheory

namespace LambertDigits.Foundations.Entropy

/-- The actual real series is normal. The complete proof from the
preparation is used through the exact definitional and index adapters.
This theorem has no named unresolved input. -/
theorem example_omega_normal :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ) ^ n) :=
  example_omega_normal_preparation

/-- Proposition under its explicit data hypotheses.
The complete entropy passage is obtained here from the established core.
-/
theorem prop_frame
    (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (F : FrameworkData Θ) (𝒴 : Set ℝ) (hF : F.Assumptions μ 𝒴) :
    F.conclusion μ 𝒴 := FrameworkData.prop_frame_kernel hF

/-- The literal measurability formulation: every integrability field
is derived from measurable symbols and model coordinates. -/
theorem prop_frame_measurable
    (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (F : FrameworkData Θ) (𝒴 : Set ℝ) (hF : F.MeasurableAssumptions μ 𝒴) :
    F.conclusion μ 𝒴 := FrameworkData.prop_frame_kernel hF.to_assumptions

/-- Actual normality from a measurable framework instance, for an
arbitrary probability parameter space. -/
theorem normality_from_measurable_framework {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {F : FrameworkData Θ}
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hF : F.MeasurableAssumptions μ Set.univ)
    (ha : ∀ θ, F.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x)
    (hh : F.h = Real.logb 2 B) : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x :=
  normality_from_framework hB x hF.to_assumptions ha hh

/-- The argument is conditional on its explicitly named
arithmetic framework instance.
-/
theorem example_omega_normal_from_framework (h : exampleFrameworkInput) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ) ^ n) := by
  rcases h with ⟨F, hF, ha, hh⟩
  exact normality_from_framework (by decide : 2 ≤ 2) _ hF ha hh

set_option pp.proofs false in
#print example_omega_normal
#print axioms example_omega_normal
set_option pp.proofs false in
#print prop_frame
#print axioms prop_frame
set_option pp.proofs false in
#print prop_frame_measurable
#print axioms prop_frame_measurable
set_option pp.proofs false in
#print normality_from_measurable_framework
#print axioms normality_from_measurable_framework
set_option pp.proofs false in
#print example_omega_normal_from_framework
#print axioms example_omega_normal_from_framework
#print axioms lem_tower_condexp
#print axioms lem_tower_subset
#print axioms finite_tower_periodic
#print axioms entropy_sequences_inequality
#print axioms entropy_sequences_uniform_shift
#print axioms lem_deficit
#print axioms entropy_bit_mul_log_two
#print axioms entropy_E1_finite
#print axioms lem_tower_discrete
#print axioms entropy_E2
#print axioms entropy_E1_countable
#print axioms entropy_E1_measure
#print axioms cross_entropy_with_remainder
#print axioms poisson_central_tower

end LambertDigits.Foundations.Entropy
end
end FrameworkAssembly_008

section FrameworkAssembly_009

/-!
# Lossless encoding of a countable joint source

The sieve couplings already live on countable discrete spaces.
Representing the frame source on ℕ is therefore not an additional
independence assumption. This adapter preserves every joint pushforward
law; it encodes the entire source at once.
-/

open Real
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Entropy

/-- A code and a total decoder, exact on the original source. The mass
outside the code image is zero, so decoder values there are irrelevant. -/
structure SourcesCode (Ω : Type*) where
  code : Ω → ℕ
  decode : ℕ → Ω
  leftInverse : Function.LeftInverse decode code

/-- Every nonempty countable source admits such a code. -/
def natSourcesCode (Ω : Type*) [Countable Ω] [Nonempty Ω] : SourcesCode Ω :=
  let e := Classical.choose (exists_injective_nat Ω)
  let he := Classical.choose_spec (exists_injective_nat Ω)
  ⟨e, Function.invFun e, Function.leftInverse_invFun he⟩

/-- Composition of countable real pushforwards. The whole source is
pushed forward; no product law is substituted. -/
theorem image_mass_composition {Ω α β : Type*}
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) (Y : α → β) :
    imageMass (imageMass p X) Y = imageMass p (fun ω => Y (X ω)) := by
  simp only [image_mass_eq_weighted_pushforward]
  funext b
  change LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p X) {a | Y a = b} = _
  rw [LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_pushforward hs]
  rfl

/-- Coded source masses are nonnegative. -/
theorem encoded_mass_nonneg {Ω : Type*} (C : SourcesCode Ω)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    ∀ n, 0 ≤ imageMass p C.code n := by
  intro n
  rw [image_mass_eq_weighted_pushforward]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_nonneg hp _

/-- Coded source masses retain the original normalization. -/
theorem encoded_mass_has_sum {Ω : Type*} (C : SourcesCode Ω)
    {p : Ω → ℝ} {m : ℝ} (hs : HasSum p m) :
    HasSum (imageMass p C.code) m := by
  rw [image_mass_eq_weighted_pushforward]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.hasSum_weightedPushforward hs C.code

/-- Direct adapter for the discrete laws already supplied by LambertDigits.Arithmetic.Model and
LambertDigits.Sieve. Only the common source is recoded; all observations are decoded
through the same `C`.
-/
def SourcesCode.lawNat {Ω : Type} (C : SourcesCode Ω)
    (L : LambertDigits.Arithmetic.Model.DiscreteDistribution Ω) : LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ where
  mass := imageMass L.mass C.code
  nonneg := encoded_mass_nonneg C L.nonneg
  sum := encoded_mass_has_sum C L.sum

/-- Every observed law, including every joint tuple law, is unchanged. -/
theorem image_mass_encoding {Ω α : Type*} (C : SourcesCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) :
    imageMass (imageMass p C.code) (fun n => X (C.decode n)) = imageMass p X := by
  rw [image_mass_composition hs]
  congr 1
  funext ω
  rw [C.leftInverse ω]

theorem SourcesCode.law_nat_image_mass {Ω α : Type} (C : SourcesCode Ω)
    (L : LambertDigits.Arithmetic.Model.DiscreteDistribution Ω) (X : Ω → α) :
    imageMass (C.lawNat L).mass (fun n => X (C.decode n)) =
      imageMass L.mass X :=
  image_mass_encoding C L.sum.summable X

/-- Shannon entropy is preserved for any observation, with precisely
the same convention about the real entropy series on both sides. -/
theorem discrete_entropy_bit_encoding {Ω α : Type*} (C : SourcesCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) :
    discreteEntropyBit (imageMass p C.code) (fun n => X (C.decode n)) =
      discreteEntropyBit p X := by
  unfold discreteEntropyBit
  rw [image_mass_encoding C hs X]

/-- Conditional entropy is preserved under the same code on both
observations, so arbitrary dependence is retained. -/
theorem conditional_entropy_bit_encoding {Ω α β : Type*} (C : SourcesCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) (Y : Ω → β) :
    conditionalEntropyBit (imageMass p C.code)
      (fun n => X (C.decode n)) (fun n => Y (C.decode n)) =
      conditionalEntropyBit p X Y := by
  unfold conditionalEntropyBit
  rw [discrete_entropy_bit_encoding C hs (fun ω => (X ω, Y ω)),
    discrete_entropy_bit_encoding C hs Y]

/-- The pushforward of a weighted source is the coded source multiplied
by the decoded weight. This is a pointwise identity, without assumptions
of independence or boundedness. -/
theorem image_mass_weight_encoding {Ω : Type*} (C : SourcesCode Ω)
    (p g : Ω → ℝ) (n : ℕ) :
    imageMass (fun ω => p ω * g ω) C.code n =
      imageMass p C.code n * g (C.decode n) := by
  unfold imageMass
  rw [← tsum_mul_right]
  apply tsum_congr
  intro ω
  by_cases he : C.code ω = n
  · have hd : C.decode n = ω := by rw [← he, C.leftInverse ω]
    simp only [he, ite_true, hd]
  · simp only [he, ite_false, zero_mul]

/-- Every genuinely summable expected gain is unchanged by coding. -/
theorem expectation_encoding {Ω : Type*} (C : SourcesCode Ω)
    (p g : Ω → ℝ) (hg : Summable (fun ω => p ω * g ω)) :
    HasSum (fun n => imageMass p C.code n * g (C.decode n))
      (∑' ω, p ω * g ω) := by
  have h := encoded_mass_has_sum C hg.hasSum
  exact h.congr_fun (fun n => (image_mass_weight_encoding C p g n).symm)

/-- Injectivity makes each mass on the code image exactly its original
mass. This also allows summability to be recovered in the reverse direction. -/
theorem encoded_mass_code {Ω : Type*} (C : SourcesCode Ω)
    (p : Ω → ℝ) (ω : Ω) : imageMass p C.code (C.code ω) = p ω := by
  unfold imageMass
  rw [tsum_eq_single ω]
  · simp
  · intro b hb
    have he : C.code b ≠ C.code ω := fun h => hb (C.leftInverse.injective h)
    simp only [he, ite_false]

/-- No summability information is lost. Thus a summability conclusion
obtained after coding, for example from cross entropy, returns to the
original coupled source. -/
theorem summable_weight_encoding_iff {Ω : Type*} (C : SourcesCode Ω)
    (p g : Ω → ℝ) :
    Summable (fun n => imageMass p C.code n * g (C.decode n)) ↔
      Summable (fun ω => p ω * g ω) := by
  constructor
  · intro h
    have hc := h.comp_injective C.leftInverse.injective
    apply hc.congr
    intro ω
    change imageMass p C.code (C.code ω) * g (C.decode (C.code ω)) = p ω * g ω
    rw [encoded_mass_code, C.leftInverse ω]
  · intro h
    exact (expectation_encoding C p g h).summable

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.image_mass_encoding
#print axioms LambertDigits.Foundations.Entropy.image_mass_encoding
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.expectation_encoding
#print axioms LambertDigits.Foundations.Entropy.expectation_encoding
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.summable_weight_encoding_iff
#print axioms LambertDigits.Foundations.Entropy.summable_weight_encoding_iff
end
end FrameworkAssembly_009
