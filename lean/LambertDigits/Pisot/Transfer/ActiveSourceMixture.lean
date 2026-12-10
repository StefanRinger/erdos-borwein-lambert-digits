import LambertDigits.Pisot.Transfer.ActiveSource
import LambertDigits.Pisot.Transfer.ActiveTorusTruncation

/-!
# The exact arithmetic marginal of the actual class mixture

The class label is first uniform, and within its class the original integer
is uniform.  This is exactly the source measure `pointMass`, including its
unequal class cardinalities.  No independence of the coupled model and the
arithmetic source is used.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Foundations.Entropy
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem residue_classes_sample_eq_initial_class (N : ℝ) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    residueClassesSample N Q ⟨n % Q, Nat.mod_lt n hQ⟩ = LambertDigits.Arithmetic.Model.initialClass N Q n := by
  ext k
  simp only [residueClassesSample, LambertDigits.Arithmetic.Model.initialClass, mem_filter]
  rfl

/-- The literal two-stage sampling law, at every scale and every source point. -/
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

def activeMixedMass (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    Fin (frameworkModulus (activeD f Y)) × ℕ → ℝ :=
  uniformMixedMass (activeMassNat f C c hbound Y)

def activeMixedSource (f : ℕ → ℤ) (C c Y : ℝ)
    (x : Fin (frameworkModulus (activeD f Y)) × ℕ) : ℕ :=
  activeSourceNat f C c Y x.1 x.2

theorem active_mixed_mass_nonneg (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    ∀ x, 0 ≤ activeMixedMass f C c hbound Y x :=
  uniform_mixed_mass_nonneg _ (active_mass_nat_nonneg f C c hbound Y)

theorem active_mixed_mass_has_sum (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    HasSum (activeMixedMass f C c hbound Y) 1 :=
  uniform_mixed_mass_has_sum (framework_modulus_pos _) _
    (active_mass_nat_nonneg f C c hbound Y) (active_mass_nat_has_sum f C c hbound Y)

theorem eventually_active_mixed_source_point_mass {f : ℕ → ℤ} {C c : ℝ}
    (hc : 0 < c) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      imageMass (activeMixedMass f C c hbound Y) (activeMixedSource f C c Y) =
        LambertDigits.Arithmetic.Model.pointMass (activeN f Y) (frameworkModulus (activeD f Y)) := by
  filter_upwards [eventually_active_model hc hbound hdiv] with Y hY
  exact image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (activeMassNat f C c hbound Y) (active_mass_nat_nonneg f C c hbound Y)
    (active_mass_nat_has_sum f C c hbound Y) (activeSourceNat f C c Y)
    (fun s => active_source_nat_uniform f C c hbound Y s (hY s))

/-- Exact pushforward to the finite source used in the joint M3 proof. -/
theorem eventually_active_mixed_source_samples_mass {f : ℕ → ℤ} {C c : ℝ}
    (hc : 0 < c) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop,
      imageMass (activeMixedMass f C c hbound Y) (activeMixedSource f C c Y) =
        samplesMass (activeArithmeticSourceSample f Y) := by
  filter_upwards [eventually_active_mixed_source_point_mass hc hbound hdiv,
    eventually_activeArithmeticSourceSample hdiv] with Y hY hS
  rw [hY]
  funext n
  rw [samplesMass, hS.1, hS.2]
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y)
  · exact (if_pos hn).symm
  · simp only [LambertDigits.Arithmetic.Model.pointMass, hn, if_false]

theorem eventually_active_mixed_source_conditional_entropy {α γ : Type*}
    {f : ℕ → ℤ} {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ (U : ℕ → α) (V : ℕ → γ),
      conditionalEntropyBit (activeMixedMass f C c hbound Y)
        (fun x => U (activeMixedSource f C c Y x))
        (fun x => V (activeMixedSource f C c Y x)) =
      conditionalEntropyBit (samplesMass (activeArithmeticSourceSample f Y)) U V := by
  filter_upwards [eventually_active_mixed_source_samples_mass hc hbound hdiv] with Y hY U V
  exact conditional_entropy_bit_source_law (active_mixed_mass_has_sum f C c hbound Y).summable
    (activeMixedSource f C c Y) (activeArithmeticSourceSample f Y) hY U V

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.uniform_residue_classes_mixture_eq_point_mass
#print axioms LambertDigits.Pisot.Transfer.eventually_active_mixed_source_samples_mass
#print axioms LambertDigits.Pisot.Transfer.eventually_active_mixed_source_conditional_entropy
