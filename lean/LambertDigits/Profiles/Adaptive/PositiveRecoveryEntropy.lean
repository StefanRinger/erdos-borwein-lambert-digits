import LambertDigits.Profiles.Adaptive.ProfileCentering
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! # Actual weighted profile means and tails
Selective profile-independent proofs; the square-root-window class is unchanged.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveRecovery
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Foundations.Entropy
/-- Paper: prop:positive (Proposition F.32), exact support transport.
-/
theorem pushforwardEqOnSupport {Ω α : Type*} (p : Ω → ℝ) (X Y : Ω → α)
    (h : ∀ ω, p ω ≠ 0 → X ω = Y ω) : imageMass p X = imageMass p Y := by
  funext a
  apply tsum_congr
  intro ω
  by_cases hp : p ω = 0
  · simp [hp]
  · rw [h ω hp]

/-- Paper: prop:positive (Proposition F.32), exact entropy transport.
-/
theorem conditionalEntropyEqOnSupport {Ω α β : Type*}
    (p : Ω → ℝ) (X X' : Ω → α) (Y Y' : Ω → β)
    (hX : ∀ ω, p ω ≠ 0 → X ω = X' ω)
    (hY : ∀ ω, p ω ≠ 0 → Y ω = Y' ω) :
    conditionalEntropyBit p X Y = conditionalEntropyBit p X' Y' := by
  have hpair := pushforwardEqOnSupport p (fun ω => (X ω,Y ω))
    (fun ω => (X' ω,Y' ω)) (fun ω hω => Prod.ext (hX ω hω) (hY ω hω))
  have hy := pushforwardEqOnSupport p Y Y' hY
  simp only [conditionalEntropyBit, discreteEntropyBit, hpair, hy]

/-- Paper: prop:positive (Proposition F.32), exact entropy transport.
-/
theorem entropyUnderEquivalence {Ω α β : Type*} (p : Ω → ℝ)
    (X : Ω → α) (e : α ≃ β) :
    discreteEntropyBit p (fun ω => e (X ω)) = discreteEntropyBit p X := by
  have hb (b : β) : imageMass p (fun ω => e (X ω)) b = imageMass p X (e.symm b) := by
    apply tsum_congr
    intro ω
    rw [e.apply_eq_iff_eq_symm_apply]
  unfold discreteEntropyBit
  simp_rw [hb]
  exact congrArg (fun x : ℝ => x / log 2)
    (e.symm.tsum_eq (fun a => -(imageMass p X a) * log (imageMass p X a)))

/-- Paper: prop:positive (Proposition F.32), exact entropy transport.
-/
theorem conditionalEntropyUnderEquivalence {Ω α β α' β' : Type*}
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (e : α ≃ α') (f : β ≃ β') :
    conditionalEntropyBit p (fun ω => e (X ω)) (fun ω => f (Y ω)) =
      conditionalEntropyBit p X Y := by
  unfold conditionalEntropyBit
  change discreteEntropyBit p (fun ω => (Equiv.prodCongr e f) (X ω,Y ω)) -
    discreteEntropyBit p (fun ω => f (Y ω)) = _
  rw [entropyUnderEquivalence, entropyUnderEquivalence]

/-- Paper: prop:positive (Proposition F.32).
 The same rows, enumerated by a finite ordinal instead of the dilation subtype.
-/
def rowEquivalence {A B C : Type*} (e : A ≃ B) : (A → C) ≃ (B → C) where
  toFun x b := x (e.symm b)
  invFun y a := y (e a)
  left_inv x := by funext a; simp
  right_inv y := by funext b; simp

end LambertDigits.Profiles.Adaptive.PositiveRecovery
