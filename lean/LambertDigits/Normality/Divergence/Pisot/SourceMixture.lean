import LambertDigits.Normality.Divergence.Pisot.ModelBounds
import LambertDigits.Normality.Divergence.PisotSourceGeometry
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! Exact class mixture for the full signed arithmetic coupling. -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy
open scoped Classical BigOperators Topology
namespace LambertDigits.Normality.Divergence.Pisot
set_option backward.isDefEq.respectTransparency false

/-- Paper: thm:J (Theorem 7.1), exact uniform residue mixture. -/
theorem residue_classes_sample_eq_initial_class (N : ℝ) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    residueClassesSample N Q ⟨n % Q, Nat.mod_lt n hQ⟩ = LambertDigits.Arithmetic.Model.initialClass N Q n := by
  ext k
  simp only [residueClassesSample, LambertDigits.Arithmetic.Model.initialClass, mem_filter]
  rfl

/-- Paper: thm:J (Theorem 7.1), exact uniform residue mixture. -/
theorem uniform_residue_classes_mixture_eq_point_mass (N : ℝ) {Q : ℕ} (hQ : 0 < Q)
    (n : ℕ) :
    (∑ s : Fin Q, uniformMass (residueClassesSample N Q s) n) / (Q : ℝ) =
      LambertDigits.Arithmetic.Model.pointMass N Q n := by
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample N
  · let s₀ : Fin Q := ⟨n % Q, Nat.mod_lt n hQ⟩
    have hclass : n ∈ residueClassesSample N Q s₀ := by
      exact mem_filter.mpr ⟨hn, rfl⟩
    have hsum : (∑ s : Fin Q, uniformMass (residueClassesSample N Q s) n) =
        ((LambertDigits.Arithmetic.Model.initialClass N Q n).card : ℝ)⁻¹ := by
      rw [sum_eq_single s₀]
      · rw [uniformMass, if_pos hclass, residue_classes_sample_eq_initial_class N hQ n]
      · intro s _ hne
        apply if_neg
        intro hns
        have heq : s = s₀ := Fin.ext (mem_filter.mp hns).2.symm
        exact hne heq
      · intro hn₀
        exact (hn₀ (mem_univ s₀)).elim
    rw [hsum, LambertDigits.Arithmetic.Model.pointMass, if_pos hn]
    simp only [mul_inv_rev, div_eq_mul_inv, one_mul]
  · have hsum : (∑ s : Fin Q, uniformMass (residueClassesSample N Q s) n) = 0 := by
      apply sum_eq_zero
      intro s _
      apply if_neg
      intro hns
      exact hn (mem_filter.mp hns).1
    rw [hsum, zero_div, LambertDigits.Arithmetic.Model.pointMass, if_neg hn]

/-- Paper: thm:J (Theorem 7.1), exact uniform residue mixture. -/
theorem image_mass_residue_classes_mixture {Ω : Type*} (N : ℝ) {Q : ℕ} (hQ : 0 < Q)
    (p : Fin Q → Ω → ℝ) (hp : ∀ s ω, 0 ≤ p s ω)
    (hs : ∀ s, HasSum (p s) 1) (source : Fin Q → Ω → ℕ)
    (hsource : ∀ s, imageMass (p s) (source s) =
      uniformMass (residueClassesSample N Q s)) :
    imageMass (uniformMixedMass p) (fun x => source x.1 x.2) =
      LambertDigits.Arithmetic.Model.pointMass N Q := by
  funext n
  rw [image_mass_mixture hQ p hp hs]
  simp_rw [hsource]
  exact uniform_residue_classes_mixture_eq_point_mass N hQ n

/-- Paper: thm:J (Theorem 7.1), the actual uniformly mixed source. -/
def multiplicativeMixedMass {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) :
    Fin (frameworkModulus (multiplicativeD d Y)) × ℕ → ℝ :=
  uniformMixedMass (multiplicativeMassNat d Y)

/-- Paper: thm:J (Theorem 7.1), its original integer coordinate. -/
def multiplicativeMixedSource {a : ℕ} (d : MStarDataDiv a) (Y : ℕ)
    (x : Fin (frameworkModulus (multiplicativeD d Y)) × ℕ) : ℕ :=
  multiplicativeSourceNat d Y x.1 x.2

/-- Paper: thm:J (Theorem 7.1), positivity of the actual mixed law. -/
theorem multiplicative_mixed_mass_nonneg {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) :
    ∀ x, 0 ≤ multiplicativeMixedMass d Y x :=
  uniform_mixed_mass_nonneg _ (multiplicative_mass_nat_nonneg d Y)

/-- Paper: thm:J (Theorem 7.1), the mixed law has total mass one. -/
theorem multiplicative_mixed_mass_has_sum {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) :
    HasSum (multiplicativeMixedMass d Y) 1 :=
  uniform_mixed_mass_has_sum (framework_modulus_pos _) _
    (multiplicative_mass_nat_nonneg d Y) (multiplicative_mass_nat_has_sum d Y)

/-- Paper: thm:J (Theorem 7.1), exact two-stage arithmetic marginal. -/
theorem eventually_multiplicative_mixed_source_point_mass {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d Y) (multiplicativeMixedSource d Y) =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) := by
  filter_upwards [eventually_multiplicative_model d] with Y hY
  exact image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (multiplicativeMassNat d Y) (multiplicative_mass_nat_nonneg d Y)
    (multiplicative_mass_nat_has_sum d Y) (multiplicativeSourceNat d Y)
    (fun s => multiplicative_source_nat_uniform d Y s (hY s))

/-- Paper: thm:J (Theorem 7.1), the exact finite source used in M3. -/
theorem eventually_multiplicative_mixed_source_samples_mass {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d Y) (multiplicativeMixedSource d Y) =
        samplesMass (d.pisotArithmeticSourceSample Y) := by
  filter_upwards [eventually_multiplicative_mixed_source_point_mass d,
    d.eventually_pisotArithmeticSourceSample] with Y hY hS
  rw [hY]
  funext n
  rw [samplesMass, hS.1, hS.2]
  rw [framework_modulus_eq_dilation_crt_modulus]
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN d Y)
  · exact (if_pos hn).symm
  · simp only [LambertDigits.Arithmetic.Model.pointMass, hn, if_false]

/-- Paper: thm:J (Theorem 7.1), conditional entropy transported through
    exactly the same common arithmetic source, without independence. -/
theorem eventually_multiplicative_mixed_source_conditional_entropy {α γ : Type*}
    {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ (U : ℕ → α) (V : ℕ → γ),
      conditionalEntropyBit (multiplicativeMixedMass d Y)
        (fun x => U (multiplicativeMixedSource d Y x))
        (fun x => V (multiplicativeMixedSource d Y x)) =
      conditionalEntropyBit (samplesMass (d.pisotArithmeticSourceSample Y)) U V := by
  filter_upwards [eventually_multiplicative_mixed_source_samples_mass d] with Y hY U V
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d Y).summable
    (multiplicativeMixedSource d Y) (d.pisotArithmeticSourceSample Y) hY U V

#print axioms eventually_multiplicative_mixed_source_conditional_entropy
end LambertDigits.Normality.Divergence.Pisot
