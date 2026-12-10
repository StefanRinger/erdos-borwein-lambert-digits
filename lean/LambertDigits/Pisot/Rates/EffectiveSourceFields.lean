import LambertDigits.Pisot.Rates.EffectiveModelAtMass
import LambertDigits.Rates.Pisot.Arithmetic.FrameScale

/-! # Exact frame source fields at every larger active mass -/

noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- `thm:rate-pisot`: the genuine signed frame has the
required mass, source marginal, finite entropy and coupling error
above one literal arithmetic threshold.
-/
theorem frame_source_fields_of_mass {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) (hpadding : 0 ≤ padding)
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℝ)
    (kernel : ℕ → Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ LambertDigits.Rates.Arithmetic.lambda d Y) :
    let S := LambertDigits.Rates.Pisot.Arithmetic.multiplicativeNatFrameworkScale
      d padding bottom A β v kernel κ J hJ Y
    (∀ s ω, 0 ≤ S.p s ω) ∧ (∀ s, HasSum (S.p s) 1) ∧
    (∀ s n, imageMass (S.p s) (S.source s) n =
      uniformMass (residueClassesSample (S.N (Y : ℝ)) (frameworkModulus S.D) s) n) ∧
    (∀ s, finiteEntropy (S.p s) (S.zStar s)) ∧
    (∀ s, (∑' ω, if S.Z s ω ≠ S.zStar s ω then S.p s ω else 0) ≤
      4/LambertDigits.Rates.Arithmetic.lambda d Y^4) := by
  have hK := signed_model_of_mass d hpadding Y hmass
  refine ⟨fun s => multiplicative_mass_nat_nonneg d padding Y s,
    fun s => multiplicative_mass_nat_has_sum d padding Y s, ?_,
    fun s => multiplicative_z_star_nat_finite_entropy d padding Y s (hK s),
    fun s => multiplicative_coupling_error_nat d padding Y s (hK s)⟩
  intro s n
  have he :
      (multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y).N (Y : ℝ) =
        (multiplicativeN d padding Y : ℝ) := by
    change (multiplicativeD d padding Y : ℝ)*(Y : ℝ) =
      ((multiplicativeD d padding Y*Y : ℕ) : ℝ)
    simp only [Nat.cast_mul]
  rw [he]
  exact congrFun (LambertDigits.Rates.Pisot.Arithmetic.multiplicative_source_nat_uniform
    d padding Y s (hK s)) n

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.frame_source_fields_of_mass
