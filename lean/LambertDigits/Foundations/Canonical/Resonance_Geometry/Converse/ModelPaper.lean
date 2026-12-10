import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ExponentialParameter

/-! # The full model approximation at the literal paper scales

`PaperParameter` records only the definition of the six scale functions.
Every analytic and arithmetic condition used in the model theorem is
proved in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ExponentialParameters`. In particular this interface contains
no model-approximation or total-variation premise.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

/-- The literal Section scales. These are definitional identifications,
not an estimate or a probabilistic assumption.
-/
structure PaperParameter (eta : ℝ) (B : ℕ) : Prop where
  D_eq : C.D = ExponentialParameters.D
  L_eq : C.L = ExponentialParameters.ell
  J_eq : C.J = ExponentialParameters.J eta B
  Q_eq : C.Q = ExponentialParameters.Q
  w_eq : C.w = ExponentialParameters.w
  z_eq : C.z = ExponentialParameters.z

theorem scale_eq_paper {eta : ℝ} {B : ℕ} (h : C.PaperParameter eta B) (Y : ℕ) :
    C.scale Y = ExponentialParameters.N Y := by
  simp only [scale, h.D_eq, ExponentialParameters.N]

theorem primes_eq_paper {eta : ℝ} {B : ℕ} (h : C.PaperParameter eta B) (Y : ℕ) :
    C.primes Y = activePrimeWindow d.P₀ (ExponentialParameters.w Y)
      (ExponentialParameters.z Y) := by
  simp only [primes, h.w_eq, h.z_eq]

theorem numericalModelConditions_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B) :
    C.NumericalModelConditions ExponentialParameters.lambda := by
  refine ⟨?_, ExponentialParameters.lambda_tendsto, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [C.scale_eq_paper h] using ExponentialParameters.N_tendsto
  · simpa only [C.scale_eq_paper h] using ExponentialParameters.lambda_upper_eventually
  · exact Eventually.of_forall (fun Y => by rw [h.Q_eq]; exact ExponentialParameters.Q_pos Y)
  · simpa only [C.scale_eq_paper h, h.Q_eq] using
      ExponentialParameters.Q_le_N_rpow_eventually (1 / 8) (by norm_num)
  · simpa only [h.D_eq, h.J_eq, ExponentialParameters.T] using
      ExponentialParameters.dimension_le_eventually heta hB
  · simpa only [C.primes_eq_paper h, C.scale_eq_paper h, h.Q_eq] using
      ExponentialParameters.primes_in_model_window_eventually d

/-- For every actual residue, the full count vector has distance at most
4/lambda^4 from the full independent Poisson law with the actual mean. -/
theorem actual_model_bound_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ s : Fin (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val)
        (C.reference Y) ≤ 4 / ExponentialParameters.lambda Y ^ 4 :=
  C.actual_model_bound_eventually ExponentialParameters.lambda
    (C.numericalModelConditions_of_paperParameters h heta hB)

/-- The optional model-approximation contract is proved, with its actual
AP source and complete read window, at the literal parameter scales. -/
theorem model_approximation_of_paper_parameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B) :
    C.modelApproximation :=
  C.model_approximation_of_numerical_scales ExponentialParameters.lambda
    (C.numericalModelConditions_of_paperParameters h heta hB)

#print axioms numericalModelConditions_of_paperParameters
#print axioms actual_model_bound_of_paperParameters
#print axioms model_approximation_of_paper_parameters

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
