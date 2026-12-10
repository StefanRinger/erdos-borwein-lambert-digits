import LambertDigits.Foundations.Canonical.Foundations_Entropy.Samples
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy
import LambertDigits.Foundations.Entropy.FrameworkParameter

/-!
# The actual residue-class sample and reading positions

The only input about the coupled arithmetic model is its source marginal:
in each residue class, the actually selected number is uniform.
The remainder and all model counts remain arbitrarily coupled.
The position bound holds for every discrete observable;
Bool-valued observables include all events in particular.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- The canonical integer residue class of a natural number is its
ordinary natural-number remainder. -/
theorem intResidue_nat_iff {Q : ℕ} (hQ : 0 < Q) (n : ℕ) (s : Fin Q) :
    LambertDigits.Averages.intResidue hQ (n : ℤ) = s ↔ n % Q = s.val := by
  rw [Fin.ext_iff]
  change ((n : ℤ) % (Q : ℤ)).toNat = s.val ↔ n % Q = s.val
  simp only [← Int.natCast_mod, Int.toNat_natCast]

/-- Exact set adapter between the natural framework sample and the
parametrized integer progression from the preparation. -/
theorem residue_classes_sample_int_image {N : ℝ} (hN : 0 ≤ N) {Q : ℕ}
    (hQ : 0 < Q) (s : Fin Q) :
    (residueClassesSample N Q s).image (fun n : ℕ => (n : ℤ)) =
      LambertDigits.Averages.progressionSet N Q s.val := by
  rw [LambertDigits.Averages.progressionSet_eq_filter hQ N s,
    LambertDigits.Averages.progressionSet_one_eq_natImage hN]
  change (((LambertDigits.Averages.dyadicSet N).filter (fun n => n % Q = s.val)).image
    (fun n : ℕ => (n : ℤ))) =
      ((LambertDigits.Averages.dyadicSet N).image (fun n : ℕ => (n : ℤ))).filter
        (fun n => LambertDigits.Averages.intResidue hQ n = s)
  ext z
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨n, ⟨hn, hmod⟩, rfl⟩
    exact ⟨⟨n, hn, rfl⟩, (intResidue_nat_iff hQ n s).mpr hmod⟩
  · rintro ⟨⟨n, hn, rfl⟩, hmod⟩
    exact ⟨n, ⟨hn, (intResidue_nat_iff hQ n s).mp hmod⟩, rfl⟩

theorem two_le_from_residue_classes_scale {Q : ℕ} {N : ℝ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) : 2 ≤ N := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  linarith

/-- Every residue-class sample is nonempty in the size range used. -/
theorem residue_classes_sample_nonempty {Q : ℕ} {N : ℝ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) : (residueClassesSample N Q s).Nonempty := by
  have hN0 : 0 ≤ N := by linarith [two_le_from_residue_classes_scale hQ hN]
  have h := LambertDigits.Averages.progressionSet_nonempty hQ hN (s.val : ℤ)
  rw [← residue_classes_sample_int_image hN0 hQ s] at h
  exact Finset.image_nonempty.mp h

/-- The two uniform residue-class laws give the same distribution
to every natural-number observable. -/
theorem image_mass_residue_classes_sample {α : Type*} [DecidableEq α]
    {Q : ℕ} {N : ℝ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (s : Fin Q) (X : ℕ → α) (a : α) :
    imageMass (uniformMass (residueClassesSample N Q s)) X a =
      (LambertDigits.Averages.progressionSample N Q s.val hQ hN).law
        (fun n => X n.toNat) a := by
  have hN0 : 0 ≤ N := by linarith [two_le_from_residue_classes_scale hQ hN]
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  rw [image_mass_uniform _ (residue_classes_sample_nonempty hQ hN s),
    LambertDigits.Averages.progressionSample, LambertDigits.Averages.Sample.uniformOn_law_eq_sum,
    ← residue_classes_sample_int_image hN0 hQ s,
    card_image_of_injective _ hinj, sum_image (fun _ _ _ _ h => hinj h)]
  simp only [Int.toNat_natCast, sum_boole]

/-- Observing the actual source depends only on its explicitly given
uniform marginal. -/
theorem source_observation_eq_progression {Θ α : Type*} [DecidableEq α]
    (S : FrameworkScale Θ) {N : ℝ}
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ N)
    (hs : ∀ s, HasSum (S.p s) 1)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample N (frameworkModulus S.D) s) n)
    (s : Fin (frameworkModulus S.D)) (X : ℕ → α) (a : α) :
    imageMass (S.p s) (fun ω => X (S.source s ω)) a =
      (LambertDigits.Averages.progressionSample N (frameworkModulus S.D) s.val
        (framework_modulus_pos S.D) hN).law (fun n => X n.toNat) a := by
  rw [image_mass_concatenation (hs s).summable (S.source s) X a]
  have hmass : imageMass (S.p s) (S.source s) =
      uniformMass (residueClassesSample N (frameworkModulus S.D) s) := funext (hquelle s)
  rw [hmass]
  exact image_mass_residue_classes_sample (framework_modulus_pos S.D) hN s X a

/-- The actual joint source of the residue-class mixture agrees exactly
with the mixed progression sample. No joint distribution of model counts
and remainder is used here. -/
theorem mixed_source_eq_progression_mixture {Θ α : Type*} [DecidableEq α]
    (S : FrameworkScale Θ) {N : ℝ}
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ N)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample N (frameworkModulus S.D) s) n)
    (X : ℕ → α) (a : α) :
    imageMass S.mixedMass (fun x => X (S.source x.1 x.2)) a =
      (LambertDigits.Averages.progressionMixture N (frameworkModulus S.D)
        (framework_modulus_pos S.D) hN).law (fun x => X x.2.toNat) a := by
  change imageMass (uniformMixedMass S.p) (fun x => X (S.source x.1 x.2)) a = _
  rw [image_mass_mixture (framework_modulus_pos S.D) S.p hp hs,
    LambertDigits.Averages.progressionMixture_law (framework_modulus_pos S.D) hN
      (fun n : ℤ => X n.toNat) a]
  simp_rw [source_observation_eq_progression S hN hs hquelle (X := X) (a := a)]
  rw [sum_div]
  apply sum_congr rfl
  intro s _
  ring

/-- Equally weighted residue classes are uniform on the entire actual
dyadic sample up to the explicit boundary error `2(Q+1)/N`. -/
theorem mixed_source_dyadic {Θ α : Type*} [DecidableEq α]
    (S : FrameworkScale Θ) {N : ℝ}
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ N)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample N (frameworkModulus S.D) s) n)
    (X : ℕ → α) (a : α) :
    |imageMass S.mixedMass (fun x => X (S.source x.1 x.2)) a -
      (LambertDigits.Averages.dyadicSample N
        (by linarith [two_le_from_residue_classes_scale (framework_modulus_pos S.D) hN])).law X a| ≤
        2 * ((frameworkModulus S.D : ℝ) + 1) / N := by
  have hN2 := two_le_from_residue_classes_scale (framework_modulus_pos S.D) hN
  rw [mixed_source_eq_progression_mixture S hp hs hN hquelle X a]
  have h := LambertDigits.Averages.abs_progressionMixture_law_sub_le_div
    (framework_modulus_pos S.D) hN hN2 (fun n : ℤ => X n.toNat) a
  rwa [LambertDigits.Averages.progressionSample_one_law_nat hN2 X a] at h

/-- The ceiling comparison from the preparation applies exactly to
natural reading positions; the explicit constant is eight. -/
theorem dyadic_ceil_positions {α : Type*} [DecidableEq α]
    {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ N / d)
    (X : ℕ → α) (a : α) :
    |(LambertDigits.Averages.dyadicSample N (by linarith)).law
        (fun n => X ⌈(n : ℝ) / d⌉₊) a -
      (LambertDigits.Averages.dyadicSample (N / d) (by linarith)).law X a| ≤
        8 * (d : ℝ) / N := by
  have h := LambertDigits.Averages.abs_dyadic_law_ceil_sub_le hd hN hNd
    (fun n : ℤ => X n.toNat) a
  have heq : (LambertDigits.Averages.progressionSample N 1 0 (by decide)
      (by simpa using hN)).law (fun n => X (⌈(n : ℝ) / d⌉ : ℤ).toNat) a =
      (LambertDigits.Averages.dyadicSample N (by linarith)).law
        (fun n => X ⌈(n : ℝ) / d⌉₊) a := by
    rw [← LambertDigits.Averages.progressionSample_one_law_nat hN
      (fun n => X ⌈(n : ℝ) / d⌉₊) a]
    apply LambertDigits.Averages.Sample.law_congr
    intro n hn
    have hn' := (LambertDigits.Averages.mem_progressionSet_iff (by decide : 0 < 1)
      (0 : ℤ) n).mp hn
    have hn0 : (0 : ℤ) ≤ n := by
      have hnR : (0 : ℝ) ≤ n := by linarith [hn'.1]
      exact_mod_cast hnR
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn0
    rw [Int.ceil_toNat, hcast]
  rwa [heq, LambertDigits.Averages.progressionSample_one_law_nat hNd X a] at h

/-- Every dilation used in the framework increases the output scale by
at most a factor two and never decreases it. Only the lower bound required
for the position sample is recorded here. -/
theorem split_framework_scale_ge {Θ : Type*} (S : FrameworkScale Θ)
    {Y : ℝ} (hY : 0 ≤ Y) (d : ↥(dilations S.D)) : Y ≤ S.N Y / (d.val : ℝ) := by
  have hd : (0 : ℝ) < d.val := by exact_mod_cast dilatation_pos d.property
  have hdD : (d.val : ℝ) ≤ S.D := by exact_mod_cast dilatation_le d.property
  apply (le_div_iff₀ hd).mpr
  unfold FrameworkScale.N
  calc
    Y * (d.val : ℝ) = (d.val : ℝ) * Y := mul_comm _ _
    _ ≤ (S.D : ℝ) * Y := mul_le_mul_of_nonneg_right hdD hY

/-- The complete position comparison for the actual sample μ_N.
It holds for every discrete observable and hence for all Bool-valued events.
Both boundary errors are stated without asymptotic abbreviation. -/
theorem framework_positions_comparison {Θ α : Type*} [DecidableEq α]
    (S : FrameworkScale Θ) {Y : ℝ}
    (hp : ∀ s ω, 0 ≤ S.p s ω) (hs : ∀ s, HasSum (S.p s) 1)
    (hN : 2 * (frameworkModulus S.D : ℝ) ≤ S.N Y) (hY : 2 ≤ Y)
    (hquelle : ∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N Y) (frameworkModulus S.D) s) n)
    (d : ↥(dilations S.D)) (X : ℕ → α) (a : α) :
    |imageMass S.mixedMass (fun x => X (S.start x.1 x.2 d)) a -
      (LambertDigits.Averages.dyadicSample (S.N Y / (d.val : ℝ))
        (by have hg := split_framework_scale_ge S (by linarith : 0 ≤ Y) d; linarith)).law X a| ≤
        2 * ((frameworkModulus S.D : ℝ) + 1) / S.N Y + 8 * (d.val : ℝ) / S.N Y := by
  have hN2 := two_le_from_residue_classes_scale (framework_modulus_pos S.D) hN
  have hNd : 2 ≤ S.N Y / (d.val : ℝ) :=
    hY.trans (split_framework_scale_ge S (by linarith) d)
  have hmix := mixed_source_dyadic S hp hs hN hquelle
    (fun n => X ⌈(n : ℝ) / (d.val : ℝ)⌉₊) a
  have hceil := dyadic_ceil_positions (dilatation_pos d.property) hN2 hNd X a
  change |imageMass S.mixedMass
    (fun x => X ⌈(S.source x.1 x.2 : ℝ) / (d.val : ℝ)⌉₊) a - _| ≤ _
  exact (abs_sub_le _ _ _).trans (add_le_add hmix hceil)

set_option pp.proofs false in
#print residue_classes_sample_int_image
#print axioms residue_classes_sample_int_image
set_option pp.proofs false in
#print mixed_source_eq_progression_mixture
#print axioms mixed_source_eq_progression_mixture
set_option pp.proofs false in
#print dyadic_ceil_positions
#print axioms dyadic_ceil_positions
set_option pp.proofs false in
#print framework_positions_comparison
#print axioms framework_positions_comparison

end LambertDigits.Foundations.Entropy
