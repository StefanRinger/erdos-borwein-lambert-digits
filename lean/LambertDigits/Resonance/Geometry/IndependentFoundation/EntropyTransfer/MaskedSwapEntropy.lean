import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonMaskedSource

/-!
# A literal masked power sum with arbitrary outside terms

This is the missing fixed-ambient adapter. At fixed W the mask may change
individual coordinates, the selected local entropy theorem is used with
its actual selected Poisson law, and the entire complement is integrated
out. The final true law is allowed to couple W arbitrarily to the ambient
Poisson vector. The cost is exactly H(W), with no extra coarse entropy.

The local input is an unconditioned reference estimate uniform in a real
translation. It must be proved by the safe-cell arithmetic theorem for
the chosen mask; this adapter does not pretend that arbitrary masks retain
many pivots, or that arbitrary selected-coordinate perturbations preserve
the pure-power formula.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Pivot
open scoped Classical
noncomputable section

variable {ι β γ Ω : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

def finiteCircleWord (B ell : ℕ) (hB : 0 < B) (x : ℝ) : Fin (B ^ ell) :=
  ⟨wordCode B ell x, circleCode_lt (pow_pos hB ell) x⟩

def maskedPowerCode (a B ell : ℕ) (hB : 0 < B) (position : ι → ℕ)
    (mask : β → Finset ι) (extra : β → ι → ℕ)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ) (w : β) (x : ι → ℕ) : Fin (B ^ ell) :=
  finiteCircleWord B ell hB (maskedPowerValue a B position mask extra outside w x)

/-- The fixed-remainder model estimate with actual W-dependent individual
masks and arbitrary excluded-coordinate terms. -/
theorem masked_power_joint_atom_le {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (a B ell : ℕ) (hB : 0 < B) (position : ι → ℕ)
    (mask : β → Finset ι) (extra : β → ι → ℕ)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ)
    (coarse : ∀ w, SelectedExponents (mask w) → γ) (score : β → γ → ℝ)
    (hlocal : ∀ w sigma c e,
      weightedEventMass (poissonProductWeight fun i : ↥(mask w) => mu i)
        {z | finiteCircleWord B ell hB
          (sigma + ∑ i : ↥(mask w), (a : ℝ) ^ (z i + extra w i) / (B : ℝ) ^ position i) = c ∧
          coarse w z = e} ≤
      weightedEventMass (poissonProductWeight fun i : ↥(mask w) => mu i)
        {z | coarse w z = e} * Real.exp (-score w e))
    (w : β) (c : Fin (B ^ ell)) (e : γ) :
    weightedEventMass (poissonProductWeight mu)
      {x | maskedPowerCode a B ell hB position mask extra outside w x = c ∧
        coarse w (fun i => x i) = e} ≤
      weightedEventMass (poissonProductWeight mu)
        {x | coarse w (fun i => x i) = e} * Real.exp (-score w e) := by
  exact poisson_mask_joint_bound hmu (mask w)
    (fun y z => finiteCircleWord B ell hB
      (outside w y + ∑ i : ↥(mask w), (a : ℝ) ^ (z i + extra w i) / (B : ℝ) ^ position i))
    (coarse w) (fun e => Real.exp (-score w e))
    (fun y c e => hlocal w (outside w y) c e) c e

/-- End-to-end mask/outside/coupling adapter for the actual finite sum.
No conditioning of the independent source on W occurs anywhere. -/
theorem masked_power_entropy_transfer {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (Z : Ω → ι → ℕ) (W : Ω → β)
    (hmarginal : ∀ z, weightedPushforward p Z z = poissonProductWeight mu z)
    (a B ell : ℕ) (hB : 0 < B) (position : ι → ℕ)
    (mask : β → Finset ι) (extra : β → ι → ℕ)
    (outside : ∀ w, ExcludedExponents (mask w) → ℝ)
    (coarse : ∀ w, SelectedExponents (mask w) → γ) (score : β → γ → ℝ)
    (hlocal : ∀ w sigma c e,
      weightedEventMass (poissonProductWeight fun i : ↥(mask w) => mu i)
        {z | finiteCircleWord B ell hB
          (sigma + ∑ i : ↥(mask w), (a : ℝ) ^ (z i + extra w i) / (B : ℝ) ^ position i) = c ∧
          coarse w z = e} ≤
      weightedEventMass (poissonProductWeight fun i : ↥(mask w) => mu i)
        {z | coarse w z = e} * Real.exp (-score w e)) :
    let S := coupledObservableSample p hp hs Z W
      (maskedPowerCode a B ell hB position mask extra outside)
      (fun w x => coarse w (fun i => x i))
    S.expectation (fun a => score a.2.1 a.2.2) - S.H (fun a => a.2.1) ≤ S.H Prod.fst := by
  apply countable_model_entropy_transfer hp hs (poissonProductWeight mu) Z W
    (maskedPowerCode a B ell hB position mask extra outside)
    (fun w x => coarse w (fun i => x i)) hmarginal
    (poissonProductWeight_nonneg hmu) (hasSum_poissonProductWeight hmu) score
  exact masked_power_joint_atom_le hmu a B ell hB position mask extra outside coarse score hlocal

end
end LambertDigits.Digits.Foundation.EntropyTransfer
