import LambertDigits.Additive.Model.ClassesAdapter
import LambertDigits.Foundations.Canonical.Collision.HighFrequencyPlus

/-! # The elementary additive phases

General phase and plus-expression declarations with their pointwise
Fourier identities.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped BigOperators Topology
namespace LambertDigits.Additive.Model

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
def additivePhase (f : ℕ → ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  ePhase (θ * (f n : ℝ))

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
@[simp] theorem norm_additivePhase (f : ℕ → ℕ) (θ : ℝ) (n : ℕ) :
    ‖additivePhase f θ n‖ = 1 :=
  norm_ePhase _

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
theorem continuous_additivePhase_frequency (f : ℕ → ℕ) (n : ℕ) :
    Continuous (fun θ : ℝ => additivePhase f θ n) :=
  continuous_ePhase.comp (continuous_id.mul continuous_const)

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
theorem additivePhase_oneBoundedMultiplicative {f : ℕ → ℕ}
    (hf : additive f) (θ : ℝ) : OneBoundedMultiplicative (additivePhase f θ) :=
  additive_exponential_oneBoundedMultiplicative f (additive.map_one hf)
    (additive.all_coprime hf) θ

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
theorem additivePhase_prime {f : ℕ → ℕ} (hf : Class f)
    (θ : ℝ) {p : ℕ} (hp : p.Prime) : additivePhase f θ p = ePhase θ := by
  simp only [additivePhase, hf.prime p hp, Nat.cast_one, mul_one]

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
theorem additivePhase_omega (θ : ℝ) :
    additivePhase LambertDigits.Arithmetic.Model.omega θ = omegaTest θ := rfl

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
def fCorrelation (f : ℕ → ℕ) (θ : ℝ) (b : ℤ) (u : ℝ) : ℂ :=
  normalizedCorrelation (additivePhase f (-θ)) (additivePhase f θ) 1 0 0 b u

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
def highPlusContributionF (f : ℕ → ℕ) (X u : ℝ) : ℂ :=
  highPlusGeneral (fun θ => additivePhase f (-θ)) (additivePhase f) X u

/-- Paper: thm:additive-shift (Theorem 4.1), reused additive phase identity. -/
theorem high_plus_contribution_f_omega :
    highPlusContributionF LambertDigits.Arithmetic.Model.omega = highPlusContribution := rfl

end LambertDigits.Additive.Model
