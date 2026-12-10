import LambertDigits.Profiles.Adaptive.ProfileCentering
import LambertDigits.Profiles.Adaptive.SampleEvents
import LambertDigits.Digits.Laws.Phases
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandExpectation

/-! # Phase comparison and exact centering on one finite source -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages (Sample)
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The good event controls the phase difference on the original finite sample.
-/
theorem phaseMeanComparison {A : Type*} (S : Sample A) (E : A → Prop) (x y : A → ℝ) :
    |‖S.complexMean (fun a => phaseChar (x a))‖ -
      ‖S.complexMean (fun a => phaseChar (y a))‖| ≤
      2 * (1 - sampleEvent S E) +
        2 * Real.pi * S.mean (fun a => if E a then |x a - y a| else 0) := by
  have hbad : S.mean (fun a => if E a then (0 : ℝ) else 1) = 1 - sampleEvent S E := by
    calc
      _ = S.mean (fun a => 1 - (if E a then (1 : ℝ) else 0)) := by
        apply S.mean_congr
        intro a _
        split_ifs <;> norm_num
      _ = _ := by rw [S.mean_sub, S.mean_const]; rfl
  let R : A → ℝ := fun a =>
    2 * (if E a then 0 else 1) + 2 * Real.pi * (if E a then |x a - y a| else 0)
  have hpoint : ∀ a ∈ S.s, ‖phaseChar (x a) - phaseChar (y a)‖ ≤ R a := by
    intro a _
    by_cases ha : E a
    · simpa only [R, ha, ite_true, mul_zero, zero_add] using norm_phaseChar_sub_le (x a) (y a)
    · have h := norm_sub_le (phaseChar (x a)) (phaseChar (y a))
      simpa only [R, ha, ite_false, mul_one, mul_zero, add_zero, norm_phaseChar,
        one_add_one_eq_two] using h
  calc
    _ ≤ ‖S.complexMean (fun a => phaseChar (x a)) -
        S.complexMean (fun a => phaseChar (y a))‖ := abs_norm_sub_norm_le _ _
    _ ≤ S.mean R := S.norm_complexMean_sub_le_mean _ _ R hpoint
    _ = _ := by dsimp only [R]; rw [S.mean_add, S.mean_const_mul, S.mean_const_mul, hbad]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
One common deterministic centering changes only a unit complex factor.
-/
theorem phaseMeanCentering {A : Type*} (S : Sample A) (x : A → ℝ) (z : ℝ) :
    ‖S.complexMean (fun a => phaseChar (x a - z))‖ =
      ‖S.complexMean (fun a => phaseChar (x a))‖ := by
  have heq : S.complexMean (fun a => phaseChar (x a - z)) =
      S.complexMean (fun a => phaseChar (x a)) * phaseChar (-z) := by
    simp only [Sample.complexMean, sub_eq_add_neg, phaseChar_add, sum_mul, mul_assoc]
  rw [heq, norm_mul, norm_phaseChar, mul_one]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The exact profile centering works at every integer frequency, including -1.
-/
theorem centeredOrbitMeanNorm {A : Type*} (S : Sample A) (m : A → ℕ)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (h : ℕ) (q : ℤ) :
    ‖S.complexMean (fun a => phaseChar ((q : ℝ) *
      profileOrbit B f (centeredCoefficients ψ h) (m a)))‖ =
      ‖S.complexMean (fun a => phaseChar ((q : ℝ) * profileOrbit B f ψ (m a)))‖ := by
  simp_rw [centeredProfileOrbit hf hK hB, mul_sub]
  exact phaseMeanCentering S (fun a => (q : ℝ) * profileOrbit B f ψ (m a))
    ((q : ℝ) * ((ψ h : ℝ) / ((B : ℝ) - 1)))

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.phaseMeanComparison
#print axioms LambertDigits.Profiles.Adaptive.phaseMeanCentering
#print axioms LambertDigits.Profiles.Adaptive.centeredOrbitMeanNorm
