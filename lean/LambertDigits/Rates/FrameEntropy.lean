import LambertDigits.Rates.Definitions
import LambertDigits.Rates.CeilingPositions

/-!
# The fixed-scale entropy budget

The argument uses the original arbitrary
coupling, the actual remainder, the actual reconstruction cost, and the
literal dyadic laws at the reading scales.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Rates

/-- The literal error budget. -/
def frameError {Θ : Type*} (S : FrameworkScale Θ) (B : ℕ) (Y δ εW εR εG : ℝ) : ℝ :=
  (εG + δ + positionsError S Y) * logb 2 B + εW + εR + 2 / S.ell

/-- Average entropy deficit per letter, before normalization by `log₂ B`. -/
def meanLetterDeficit {Θ : Type*} (S : FrameworkScale Θ) (a : ℕ → ℕ)
    (B : ℕ) (Y : ℝ) : ℝ :=
  (∑ d : ↥(dilations S.D),
    (logb 2 B - empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ)) / S.ell)) / S.M

/-- Each actual reading row has the sharp `η_N` entropy comparison. -/
theorem framework_row_entropy {Θ : Type*} (S : FrameworkScale Θ)
    (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n < B) {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (d : ↥(dilations S.D)) :
    discreteEntropyBit S.mixedMass (fun x => name a S.ell (S.start x.1 x.2 d)) ≤
      empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ)) +
        (1 + positionsError S Y * ((S.ell : ℝ) * logb 2 B)) := by
  have hV : 1 ≤ S.N Y / (d.val : ℝ) :=
    (by linarith : 1 ≤ Y).trans (split_framework_scale_ge S (by linarith) d)
  let T := LambertDigits.Averages.dyadicSample (S.N Y / (d.val : ℝ)) hV
  have he := discrete_entropy_bit_coarse_alphabet
    (uniform_mixed_mass_nonneg S.p hp) (samples_mass_nonneg T)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs) (samples_mass_has_sum T)
    (fun x => name a S.ell (S.start x.1 x.2 d)) (name a S.ell) (digitsAlphabet B S.ell)
    (fun x => name_mem_digitsAlphabet ha _ _) (name_mem_digitsAlphabet ha S.ell)
    (le_of_eq (digits_alphabet_card B S.ell)) (ε := positionsError S Y) ?_
  · rw [discrete_entropy_bit_sample,
      ← empirical_names_entropy_eq_dyadic_sample a S.ell (S.N Y / (d.val : ℝ)) hV,
      word_log_capacity] at he
    have hupper := (abs_le.mp he).2
    change discreteEntropyBit (uniformMixedMass S.p) _ ≤ _
    linarith
  · intro F
    rw [image_mass_sample]
    exact framework_positions_comparison S hp hs hN hY hsource d
      (fun n => F (name a S.ell n)) true

/-- Subadditivity for all actual rows, retaining the explicit sharp boundary error. -/
theorem framework_true_entropy {Θ : Type*} (S : FrameworkScale Θ) (θ : Θ)
    (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n < B) {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n) :
    discreteEntropyBit S.mixedMass (S.trueNames (fun _ => a) θ) ≤
      (∑ d : ↥(dilations S.D), empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ))) +
        (S.M : ℝ) * (1 + positionsError S Y * ((S.ell : ℝ) * logb 2 B)) := by
  have hsub := discrete_entropy_bit_pi_le_sum
    (uniform_mixed_mass_nonneg S.p hp)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (S.trueNames (fun _ => a) θ) (fun _ => digitsAlphabet B S.ell)
    (fun x d => name_mem_digitsAlphabet ha _ _)
  have hrows := sum_le_sum (s := (univ : Finset ↥(dilations S.D)))
    (fun d _ => framework_row_entropy S a ha hY hp hs hN hsource d)
  have hmass : S.mixedMass = uniformMixedMass S.p := by funext x; rfl
  rw [← hmass] at hsub
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hrows
  apply hsub.trans
  simpa only [FrameworkScale.M, FrameworkScale.trueNames, mul_add, mul_one] using hrows

private theorem budget_algebra {M ell h δ η εW εR εG H : ℝ}
    (hM : 1 ≤ M) (hell : 0 < ell)
    (hbound : (1 - εG) * M * ell * h - εW * M * ell -
      (1 + δ * M * (ell * h)) ≤ H + M * (1 + η * (ell * h)) + εR * M * ell) :
    h - H / (M * ell) ≤ (εG + δ + η) * h + εW + εR + 2 / ell := by
  have hMp : 0 < M := by linarith
  have heq :
      (h - ((εG + δ + η) * h + εW + εR + 2 / ell)) * (M * ell) =
        (1 - εG) * M * ell * h - εW * M * ell - δ * M * (ell * h) -
          η * M * (ell * h) - εR * M * ell - 2 * M := by
    field_simp [hell.ne']
    <;> ring
  have hlow : (h - ((εG + δ + η) * h + εW + εR + 2 / ell)) * (M * ell) ≤ H := by
    rw [heq]
    nlinarith
  have hh := (le_div_iff₀ (mul_pos hMp hell)).mpr hlow
  linarith

/-- Entropy estimate for the original single-scale coupled model.
The named hypotheses here are exactly Q1--Q5 and the defining sample laws. -/
theorem frame_mean_deficit {Θ : Type*} (S : FrameworkScale Θ) (θ : Θ)
    (a : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) {Y : ℝ} (hY : 2 ≤ Y)
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y)
    (hsource : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (hW : ∀ s ω, S.W s ω ∈ S.restAlphabet)
    (hA : ∀ s w z d, S.modelName θ s w z d ∈ digitsAlphabet B S.ell)
    (hg : ∀ s w e, 0 ≤ S.gain s w e)
    (hatom : ∀ s w c e,
      (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
        S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
      (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0) *
        (2 : ℝ) ^ (-S.gain s w e))
    {δ εW εR εG : ℝ}
    (hQ1 : ∀ s, (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤ δ)
    (hQ2 : S.meanRemainderEntropy ≤ εW * S.M * S.ell)
    (hQ3 : conditionalEntropyBit S.mixedMass (S.reconstructedNames θ)
      (S.trueNames (fun _ => a) θ) ≤ εR * S.M * S.ell)
    (hQ5 : (1 - εG) * S.M * S.ell * logb 2 B ≤ S.middleGain) :
    meanLetterDeficit S a B Y ≤ frameError S B Y δ εW εR εG := by
  have hmix := framework_mixture_entropy S θ (digitsAlphabet B S.ell) (B ^ S.ell)
    (le_of_eq (digits_alphabet_card B S.ell)) hp hs hW hA hg hatom hQ1
  rw [word_log_capacity] at hmix
  have hrec := discrete_entropy_bit_recovery
    (uniform_mixed_mass_nonneg S.p hp)
    (uniform_mixed_mass_has_sum (framework_modulus_pos S.D) S.p hp hs)
    (S.reconstructedNames θ) (S.trueNames (fun _ => a) θ)
    (jointNamesAlphabet S (digitsAlphabet B S.ell))
    (jointNamesAlphabet S (digitsAlphabet B S.ell))
    (fun x => Fintype.mem_piFinset.mpr (fun d => hA x.1 _ _ d))
    (fun x => Fintype.mem_piFinset.mpr (fun d => name_mem_digitsAlphabet ha _ _))
  have hmass : S.mixedMass = uniformMixedMass S.p := by funext x; rfl
  rw [← hmass] at hrec
  have hrows := framework_true_entropy S θ a ha hY hp hs hN hsource
  have hbound :
      (1 - εG) * (S.M : ℝ) * S.ell * logb 2 B - εW * S.M * S.ell -
        (1 + δ * S.M * ((S.ell : ℝ) * logb 2 B)) ≤
      (∑ d : ↥(dilations S.D), empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ))) +
        S.M * (1 + positionsError S Y * ((S.ell : ℝ) * logb 2 B)) + εR * S.M * S.ell := by
    linarith
  have hMN : 0 < S.M := dilations_card_pos hD
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast hMN
  have hellR : (0 : ℝ) < S.ell := by exact_mod_cast hell
  have hfinal := budget_algebra hM hellR hbound
  have heq : meanLetterDeficit S a B Y = logb 2 B -
      (∑ d : ↥(dilations S.D), empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ))) /
        ((S.M : ℝ) * S.ell) := by
    unfold meanLetterDeficit
    rw [sum_sub_distrib, ← sum_div]
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    change (((S.M : ℝ) * logb 2 B) - _ / S.ell) / S.M = _
    field_simp [show (S.M : ℝ) ≠ 0 by exact_mod_cast hMN.ne', hellR.ne']
    <;> ring
  rw [heq]
  exact hfinal

#print axioms frame_mean_deficit

end LambertDigits.Rates
