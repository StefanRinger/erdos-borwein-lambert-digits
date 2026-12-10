import LambertDigits.Additive.ColoredPhaseField

/-! # Exact atom transport through the phase-list projection

The reference hit mass is read directly from the actual scalar reference
law. No KL hypothesis or independence of the arithmetic rest is required.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The finite projected reference hit mass is exactly its scalar preimage event. -/
theorem finiteProjectedHitMass {J : ℕ} (p : DiscreteDistribution ℕ)
    (A : ℕ → Finset (Fin J)) (alphabet : Finset (Finset (Fin J)))
    (hA : ∀ y, A y ∈ alphabet) (c : Fin J) :
    (∑ z ∈ alphabet, if c ∈ z then (p.image A).mass z else 0) =
      p.eventMass (fun y => c ∈ A y) := by
  rw [← event_mass_image p A (fun z => c ∈ z)]
  simp only [eventMass, tsum_fintype]
  calc
    _ = ∑ z : Finset (Fin J), if c ∈ z then (p.image A).mass z else 0 := by
      apply sum_subset (subset_univ alphabet)
      intro z _ hz
      have hzero := image_mass_zero_outside p A alphabet hA hz
      simp only [hzero, ite_self]
    _ = _ := by
      apply sum_congr rfl
      intro z _
      by_cases hz : c ∈ z <;> simp only [hz, ite_true, ite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Unique scalar read values transfer an atom cap to a projected hit mass. -/
theorem finiteProjectedHitAtomLe {J : ℕ} (p : DiscreteDistribution ℕ)
    (A : ℕ → Finset (Fin J)) (alphabet : Finset (Finset (Fin J)))
    (hA : ∀ y, A y ∈ alphabet) (c : Fin J)
    (hunique : ∀ y y', c ∈ A y → c ∈ A y' → y = y')
    {η : ℝ} (hη : 0 ≤ η) (hatom : ∀ y, p.mass y ≤ η) :
    (∑ z ∈ alphabet, if c ∈ z then (p.image A).mass z else 0) ≤ η := by
  rw [finiteProjectedHitMass p A alphabet hA c]
  by_cases hex : ∃ y, c ∈ A y
  · obtain ⟨y₀, hy₀⟩ := hex
    have heq (y : ℕ) : c ∈ A y ↔ y = y₀ := by
      constructor
      · exact fun h => hunique y y₀ h hy₀
      · intro h
        simpa only [h] using hy₀
    simpa only [eventMass, heq, tsum_ite_eq] using hatom y₀
  · have hn : ∀ y, c ∉ A y := by simpa using hex
    simpa only [eventMass, hn, ite_false, tsum_zero] using hη

section Field

variable (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The reference hit mass of the actual phase field keeps the exact reference
law formed from the weighted colour sum and its genuine rest marginal. -/
theorem coloredPhaseReferenceHit (a : Fin Q) (i : Fin T.card)
    (c : Fin (phaseCellCount ds x₀ ell g)) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c =
      ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q i).eventMass (fun y => c ∈ coloredPhaseList w ds x₀ ell L Q hg hx hphase
          a.val b (read a) (coloredOffsetEquiv T i).val y) :=
  finiteProjectedHitMass _ _ _
    (coloredPhaseListAdmissible w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val) c

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Any proved scalar atom cap transports to every cell of the actual phase field. -/
theorem coloredPhaseReferenceAtomLe (hpos : ∀ d ∈ ds, 0 < d)
    {η : ℝ} (hη : 0 ≤ η)
    (hatom : ∀ a i y,
      ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q i).mass y ≤ η)
    (a : Fin Q) (i : Fin T.card) (c : Fin (phaseCellCount ds x₀ ell g)) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c ≤ η :=
  finiteProjectedHitAtomLe _ _ _
    (coloredPhaseListAdmissible w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val) c
    (fun _ _ => coloredPhaseListOneReadValue w hpos hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val) hη (hatom a i)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every reference hit atom has the proved weighted Poisson cap, uniformly in
the initial class, offset and phase cell, with the dependent rest retained. -/
theorem coloredPhaseReferencePoissonAtomLe (hCpos : 0 < C)
    (hactive : ∀ p ∈ P, w p ≠ 0) (hmean : 2 * (C : ℝ) ≤ mean P)
    (hpos : ∀ d ∈ ds, 0 < d)
    (a : Fin Q) (i : Fin T.card) (c : Fin (phaseCellCount ds x₀ ell g)) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c ≤ 2 * Real.sqrt (C : ℝ) / Real.sqrt (mean P) := by
  apply coloredPhaseReferenceAtomLe w C cap upper ds T P hC x₀ ell L Q hQ
    hg hx hphase b K read hpos (by positivity)
  intro a i y
  exact coloredBudgetReferenceAtomLe w C cap hCpos upper T P hC hactive hmean
    (K a) (fun t => read a t.val) i y

end Field
end LambertDigits.Additive
